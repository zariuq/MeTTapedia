module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeSession
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeSession

/-! Weak correspondence at completed LCF calls. Preparing a child, citing
operands and resuming its parent change control state. Only issuing a theorem
changes the shared store. The equivalence permits arbitrary pending frames. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeSession
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
open HOLNativeInference (Primitive Instruction Frame FlatOp)

def frameRun (s : Session v) (commands : List HOLNativeInference.Command) :=
  commands.foldlM (fun t c => t.frame c) s

private theorem cited (s : Session v) (f : Frame) (rest : List Frame) (ps : List Id) :
    frameRun (s.withFrames (f::rest)) (ps.map .cite) =
      if ps.all (fun i => i < s.store.proofs.size) then
        some (s.withFrames ({f with revParents := ps.reverse ++ f.revParents} :: rest)) else none := by
  induction ps generalizing f with
  | nil => simp [frameRun]
  | cons p ps ih =>
    change ((s.withFrames (f::rest)).frame (.cite p)).bind (fun t => frameRun t (ps.map .cite)) = _
    have first : (s.withFrames (f::rest)).frame (.cite p) =
        if p < s.store.proofs.size then some (s.withFrames ({f with revParents := p::f.revParents}::rest)) else none := by
      change ((guard (p < s.machine.store.proofs.size) : Option Unit).bind _) = _
      by_cases good : p < s.machine.store.proofs.size <;> simp [Session.store,Session.withFrames,guard,good]
    rw [first]
    by_cases inside : p < s.store.proofs.size
    · simp [inside,ih,List.reverse_cons,List.append_assoc]
    · simp [inside]

private theorem view_inside (s : HOLNativeInference.State) (ids : List Id) (ps : List HOLNativeInference.Parts)
    (ok : ids.mapM (HOLNativeInference.view s) = some ps) : ids.all (fun i => i < s.proofs.size) := by
  induction ids generalizing ps with
  | nil => rfl
  | cons i ids ih =>
    obtain ⟨p,h,qs,more,_⟩ := (by simpa [List.mapM_cons,Option.bind_eq_some_iff] using ok)
    obtain ⟨r,row,_⟩ := Option.bind_eq_some_iff.mp h
    simp [ih qs more,(Array.getElem?_eq_some_iff.mp row).1]

def returned (fs : List Frame) (newId : Id) :=
  match fs with
  | [] => []
  | f :: rest => {f with revParents := newId :: f.revParents} :: rest

theorem completed_frame (s : Session v) (i : Instruction) :
    frameRun s (HOLNativeInference.frameBlock i) =
      (s.issue i).map (fun out => out.withFrames (returned s.frames s.store.proofs.size)) := by
  obtain ⟨op,parents,origin⟩ := i
  simp only [HOLNativeInference.frameBlock,frameRun,List.foldlM_cons,Session.frame,Session.exec,bind,Option.bind_some,List.foldlM_append]
  change ((frameRun (s.withFrames (⟨op,[],origin⟩::s.frames)) (parents.map .cite)).bind _) = _
  rw [cited]
  by_cases all : parents.all (fun i => i < s.store.proofs.size) = true
  · simp only [all,ite_true,List.append_nil,Option.bind_some,List.foldlM_nil]
    change (do
      let out ← (s.withFrames (⟨op,parents.reverse,origin⟩::s.frames)).issue ⟨op,parents.reverse.reverse,origin⟩
      some (out.withFrames (returned s.frames s.store.proofs.size))).bind some = _
    rw [List.reverse_reverse,issue_withFrames]
    cases s.issue ⟨op,parents,origin⟩ <;> rfl
  · have no : HOLNativePreservation.prepare s.machine v.grants ⟨op,parents,origin⟩ = none := by
      cases h : HOLNativePreservation.prepare s.machine v.grants ⟨op,parents,origin⟩ with
      | none => rfl
      | some tx => exact False.elim (all (view_inside s.store parents tx.parents tx.found))
    simp [all,Session.issue,no]

/-- Equality of full outcomes, including refusal. The result can feed any of
the three presentations in the same session. -/
theorem observation_triangle (s : Session v) (keys : Array Primitive) (i : FlatOp) (op : Primitive)
    (key : keys[i.key]? = some op) :
    (s.flat keys i).map Session.store = (s.dag ⟨op,i.parents,i.origin⟩).map Session.store ∧
    (frameRun s (HOLNativeInference.frameBlock ⟨op,i.parents,i.origin⟩)).map Session.store =
      (s.dag ⟨op,i.parents,i.origin⟩).map Session.store := by
  constructor
  · exact congrArg (Option.map Session.store) (flat_dag s keys i op key)
  · rw [completed_frame]; change _ = (s.issue _).map Session.store
    cases s.issue ⟨op,i.parents,i.origin⟩ <;> rfl

/-- A tactic chooses a presentation afresh for each completed request. -/
inductive View where | dag | flat | frames deriving DecidableEq

def invoke (v : View) (s : Session world) (cmd : Instruction) : Option (Session world) :=
  match v with
  | .dag => s.dag cmd
  | .flat => s.flat #[cmd.rule] ⟨0,cmd.parents,cmd.origin⟩
  | .frames => frameRun s (HOLNativeInference.frameBlock cmd)

private theorem invoke_over (v : View) (s : Session world) (fs : List Frame) (cmd : Instruction) :
    invoke v (s.withFrames fs) cmd =
      (s.issue cmd).map (fun out => out.withFrames
        (if v = .frames then returned fs s.store.proofs.size else fs)) := by
  cases v with
  | dag => exact issue_withFrames ..
  | flat =>
    obtain ⟨op,parents,origin⟩ := cmd
    exact issue_withFrames s fs ⟨op,parents,origin⟩
  | frames =>
    rw [invoke,completed_frame,issue_withFrames]
    cases s.issue cmd <;> rfl

/-- Refusal of a completed transaction keeps the old public session and is
observable as an empty result. Each successful result is the actual new
occurrence address. Clients may continue after refusal. -/
def observeCalls (s : Session w) : List (View × Instruction) → List (Option Id) × HOLNativeInference.State
  | [] => ([],s.store)
  | (v,c)::cs =>
    match invoke v s c with
    | none => let rest := observeCalls s cs; (none :: rest.1,rest.2)
    | some out => let rest := observeCalls out cs; (some s.store.proofs.size :: rest.1,rest.2)

private theorem schedule (s : Session w) (fs : List Frame) (calls : List (View × Instruction)) :
    observeCalls (s.withFrames fs) calls =
      observeCalls s (calls.map (fun entry => (View.dag,entry.2))) := by
  induction calls generalizing s fs with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨v,i⟩ := entry
    simp only [observeCalls,List.map_cons,invoke_over]
    change _ = (match s.issue i with
      | none => let out := observeCalls s (rest.map fun (e : View × Instruction) => (View.dag,e.2)); (none::out.1,out.2)
      | some next => let out := observeCalls next (rest.map fun (e : View × Instruction) => (View.dag,e.2));
                     (some s.store.proofs.size::out.1,out.2))
    cases step : s.issue i with
    | none => simp only [Option.map_none]; rw [ih]
    | some next => simp only [Option.map_some]; rw [ih]; rfl

/-- Any interleaving agrees with a DAG-only client on every returned handle,
every refusal, and the complete final store, from any pending frame stack. -/
theorem interleaving (s : Session w) (calls : List (View × Instruction)) :
    observeCalls s calls = observeCalls s (calls.map fun e => (View.dag,e.2)) := by
  simpa [Session.withFrames] using schedule s s.frames calls

#print axioms interleaving
#print axioms completed_frame
#print axioms observation_triangle
end Mettapedia.Logic.TierZero.Adequacy.HOLNativeSession
