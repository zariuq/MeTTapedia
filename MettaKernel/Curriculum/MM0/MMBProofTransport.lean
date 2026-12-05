import Mettapedia.Logic.TierZero.Adequacy.MMBTransport

/-! Decode a binary MMB and check its actual proof programs through all three
Tier-0 presentations. Public declaration names are authenticated separately
against the companion MM0 text by the independent native verifier. -/

open Mettapedia.Logic.TierZero.Adequacy.MMBTransport
open Mettapedia.Languages.MM0.Formats.MMB

private def require {α : Type} (msg : String) : Option α → IO α
  | none => throw (IO.userError msg)
  | some a => pure a

private def cross (p : Program) (tag : String) : IO MachineState := do
  let a ← require s!"{tag}: MMB proof command refused" (compile p)
  unless decide (readback a = p.code) do throw (IO.userError "command round trip differs")
  unless dag p a && flat p a && frames p a do throw (IO.userError s!"{tag}: backend refusal")
  let reference ← require s!"{tag}: source machine refused" (run p.tables p.mode p.initial p.code)
  unless decide (reference = a.result) do throw (IO.userError s!"{tag}: source machine state differs")
  -- Corrupt the full causal proof, including any rows after the selected root.
  let bad := {a with rows := a.rows.push ⟨.advance p.code.length reference .refl,
    .checkpoint (p.code.length + 1) reference,[a.root]⟩}
  if dag p bad || flat p bad || frames p bad then throw (IO.userError "bad unused suffix admitted")
  let refs := a.rows.toList.filterMap (fun r => match r.rule, r.parents with
    | .advance ..,[_,source] => some source
    | _,_ => none)
  let mut changedHeap := false
  for (r,pc) in a.rows.zipIdx do
    if !changedHeap then
      if let .advance _ _ (.ref accessed) := r.rule then
        if let [previous,_] := r.parents then
          let earlier := (List.range pc).find? fun i =>
            match (a.rows[i]?).map Row.claim with
            | some (.slot other _) => other != accessed
            | _ => false
          if let some other := earlier then
            let wrong := {a with rows := a.rows.set! pc {r with parents := [previous,other]}}
            if dag p wrong || flat p wrong || frames p wrong then
              throw (IO.userError "reference to another published heap slot admitted")
            changedHeap := true
  IO.println s!"{tag}: commands={p.code.length} graph={a.rows.size} heap citations={refs.length} repeated citations={refs.length - refs.eraseDups.length} checked wrong published slot={changedHeap}"
  return a.result

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a binary MMB file")
  let (tables,source) ← require "invalid MMB bytes" (Decode.file (← IO.FS.readBinFile file))
  let mut ns := 0
  let mut nt := 0
  let mut nh := 0
  for event in source do
    let visible : Tables := ⟨tables.sorts.take ns,tables.terms.take nt,tables.thms.take nh⟩
    let st := event.statement
    match st.kind with
    | .sort =>
      unless ns < tables.sorts.length && st.proof.isEmpty do throw (IO.userError "invalid sort")
      ns := ns + 1
    | .term =>
      let decl ← require "unknown term" tables.terms[nt]?
      unless checkTermDecl visible decl st.proof do throw (IO.userError "invalid term declaration")
      if decl.value.isSome then
        let init ← require "term arguments" (loadArgs visible.sorts (decl.args ++ [decl.ret]))
        let _ ← cross ⟨visible,.definition,init.forTermProof decl.args.length,st.proof⟩ s!"definition {nt}"
      nt := nt + 1
    | .axiomDecl | .theoremDecl =>
      let decl ← require "unknown assertion" tables.thms[nh]?
      let init ← require "assertion arguments" (loadArgs visible.sorts decl.args)
      let after ← cross ⟨visible,.assertion,init,st.proof⟩ s!"assertion {nh}"
      unless finishAssertion visible decl after (st.kind == .axiomDecl) do
        throw (IO.userError "statement or dummy dependency refused")
      nh := nh + 1
  unless ns == tables.sorts.length && nt == tables.terms.length && nh == tables.thms.length do
    throw (IO.userError "incomplete declaration stream")
  IO.println s!"MMB triangle accepted {ns} sorts, {nt} term declarations, {nh} assertions"
