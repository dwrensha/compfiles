import Lean

/-!
Check extracted statements in isolation, sharing the cost of loading Mathlib.
Run with `lake env lean --run scripts/checkStatements.lean _extracted/problems/*.lean`.
-/

open Lean Elab

private def reportErrors (messages : MessageLog) : IO Unit := do
  for msg in messages.toList do
    if msg.severity == .error then
      IO.eprint (← msg.toString)

unsafe def main (files : List String) : IO Unit := do
  if files.isEmpty then
    throw (IO.userError "Expected paths to extracted Lean statements")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let opts := ({} : Options)
    |>.setBool `autoImplicit false
    |>.setBool `relaxedAutoImplicit false
    |>.setBool `Elab.async false
  let input := Parser.mkInputContext "module\npublic import Mathlib\n" "<shared header>"
  let (header, _, msgs) ← Parser.parseHeader input
  let (env, msgs) ← processHeader header opts msgs input (leakEnv := true)
  if msgs.hasErrors then
    reportErrors msgs
    IO.Process.exit 1

  let mut failed := 0
  for file in files do
    let input := Parser.mkInputContext (← IO.FS.readFile file) file
    let (h, parserState, msgs) ← Parser.parseHeader input
    unless HeaderSyntax.isModule h && headerToImports h == headerToImports header do
      throw (IO.userError s!"{file} must use the shared Mathlib header")
    -- Start each file from the original environment so a declaration from one
    -- problem cannot mask a missing definition in another.
    let name := Name.mkSimple (System.FilePath.mk file).fileStem.get!
    let state := Command.mkState (env.setMainModule name) msgs opts
    let result ← IO.processCommands input parserState state
    if result.commandState.messages.hasErrors then
      reportErrors result.commandState.messages
      failed := failed + 1
  IO.println s!"Checked {files.length} statements, {failed} failed."
  if failed != 0 then IO.Process.exit 1
