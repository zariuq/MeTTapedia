module

public import Mettapedia.GSLT.Compilation.EvaluationStoredQueryRows

/-! # One addressed firing with an ordered list of persistent reads

Every selected occurrence must exist at entry with the value required by
the rule. The same read can occur more than once. Only the single taken
port is replaced; no read removes or publishes another occurrence.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredQuery
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)

def literal (inputs : List Tree) (old value : Tree) : Clause Unit :=
  {core := ⟨(),⟨[old],inputs,[],[],[value]⟩,[]⟩,outputs := [.atTake 0]}

def code (inputs : List Tree) (old value : Tree) : Rules Unit := {clauses := {literal inputs old value}}

@[simp] theorem one_read (input old value : Tree) : code [input] old value = ScopedTransferFiring.code input old value := rfl

variable {O : Type} [DecidableEq O]
def slot (x : O × Tree) : Slot O := .site (x.1,[])

def prepareAt {I : Type} (address : I → Address O) (payload : I → Tree) (inputs : List I) (dst : Address O) (old value : Tree) :
    Interchange.Prepared ground (code (inputs.map payload) old value) O () where
  clause := literal (inputs.map payload) old value
  captures := []
  edits := [.put dst value]
  event := ⟨(literal (inputs.map payload) old value).core,⟨⟨(literal (inputs.map payload) old value,[]),rfl⟩,rfl⟩,PUnit.unit,(),⟨[.site dst],inputs.map (fun x => .site (address x)),[.output dst]⟩,[]⟩
  member := rfl
  specialized := rfl
  literals := by simp
  placement := by simp [literal,placed]
  plan := by simp [literal,Firing.opened,RuleInstance.map,ClosedValues.ground,writes?,takeWrite,makeWrite]

def prepare (inputs : List (O × Tree)) (dst : Address O) (old value : Tree) :=
  prepareAt (fun x : O × Tree => (x.1,[])) Prod.snd inputs dst old value

private theorem read_equations {I : Type} (address : I → Address O) (payload : I → Tree)
    (reads : List I) (st : Store O) (m : RulePositions.Policy) (k : EquationStore Tree)
    (observed : ∀ x ∈ reads, RulePositions.probe m (st.label (address x).1) (address x).2 = some (payload x)) :
    (reads.map payload).zipWith (fun t o => (t,(RuleDomains.entered m () k st).label o))
      (reads.map fun x => Slot.site (address x)) = reads.map (fun x => (payload x,payload x)) := by
  induction reads with
  | nil => rfl
  | cons x xs ih =>
    have actual : (RuleDomains.entered m () k st).label (.site (address x)) = payload x := by
      change (RulePositions.probe m (st.label (address x).1) (address x).2).getD _ = _
      rw [observed x List.mem_cons_self]; rfl
    simp [actual,ih (fun y mem => observed y (List.mem_cons_of_mem _ mem))]

theorem readyAt {I : Type} (address : I → Address O) (payload : I → Tree) (reads : List I) (st : Store O) (m : RulePositions.Policy) (dst : Address O) (old value : Tree)
    (k : EquationStore Tree) (consistent : ground.Models (a := ()) (b := ()) () k)
    (target : dst.1 ∈ st.live) (original : RulePositions.probe m (st.label dst.1) dst.2 = some old)
    (live : ∀ x ∈ reads, (address x).1 ∈ st.live)
    (observed : ∀ x ∈ reads, RulePositions.probe m (st.label (address x).1) (address x).2 = some (payload x))
    (distinct : ∀ x ∈ reads, address x ≠ dst) :
    Interchange.Ready ground m k st (prepareAt address payload reads dst old value) ∧
      (prepareAt address payload reads dst old value).event.information ground (RuleDomains.entered m () k st) =
        k ++ [(old,old)] ++ reads.map (fun x => (payload x,payload x)) := by
  let f := (prepareAt address payload reads dst old value).event
  let entry := Interchange.state () k st
  let before := expose m entry
  have sm (x : I) (mem : x ∈ reads) : Slot.site (address x) ∈ before.present ∧ Slot.site (address x) ≠ .site dst := by
    refine ⟨(site_iff m entry (address x).1 (address x).2).mpr ⟨live x mem,by simp [entry,Interchange.state,observed x mem]⟩,?_⟩
    exact fun eq => distinct x mem (Slot.site.inj eq)
  have tm : Slot.site dst ∈ before.present := (site_iff m entry dst.1 dst.2).mpr ⟨target,by simp [entry,Interchange.state,original]⟩
  have om : Slot.output dst ∉ before.present := output_not_present m entry _
  have valid : RootCommit.validate before.present f.selection = true := by
    simp only [RootCommit.validate,prepareAt,f,List.all_cons,List.all_nil,Bool.and_true,decide_eq_true tm,
      decide_eq_true om,List.all_map,Function.comp_def,Bool.true_and,List.all_eq_true,decide_eq_true_eq,List.mem_singleton]
    exact sm
  have ov : before.label (.site dst) = old := by
    change (RulePositions.probe m (st.label dst.1) dst.2).getD (.leaf []) = _; simp [original]
  have info : f.information ground before = k ++ [(old,old)] ++ reads.map (fun x => (payload x,payload x)) := by
    have recorded := read_equations address payload reads st m k observed
    change k.map (fun p => (p.1,p.2)) ++ [(old,before.label (.site dst))] ++
      (((reads.map payload).map id).zipWith (fun t o => (t,(RuleDomains.entered m () k st).label o)) (reads.map fun x => Slot.site (address x))) ++ [] = _
    rw [List.map_id,recorded,ov]; simp
  refine ⟨⟨⟨by simp [prepareAt,literal],.nil⟩,?_⟩,info⟩
  apply (admits_iff (X := ground) (s := before) f).mpr
  refine ⟨fun _ _ _ => ⟨(),fun _ _ => rfl,fun _ _ => rfl⟩,?_,(RootCommit.validate_iff ..).mp valid,?_,?_,?_⟩
  · simp [f,prepareAt,literal]
  · rw [info]
    refine ⟨(),(),?_⟩
    intro e mem
    rcases List.mem_append.mp mem with prior | more
    · rcases List.mem_append.mp prior with earlier | one
      · exact consistent e earlier
      · obtain rfl := List.mem_singleton.mp one; rfl
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp more; rfl
  · intro test member; cases member
  · intro test member; cases member

theorem ready (reads : List (O × Tree)) (st : Store O) (m : RulePositions.Policy) (dst : Address O) (old value : Tree)
    (k : EquationStore Tree) (consistent : ground.Models (a := ()) (b := ()) () k)
    (target : dst.1 ∈ st.live) (original : RulePositions.probe m (st.label dst.1) dst.2 = some old)
    (live : ∀ x ∈ reads, liveRead st x = true) (distinct : ∀ x ∈ reads, (x.1,[]) ≠ dst) :
    Interchange.Ready ground m k st (prepare reads dst old value) :=
  (readyAt (fun x : O × Tree => (x.1,[])) Prod.snd reads st m dst old value k consistent target original
    (fun x mem => ((liveRead_iff ..).mp (live x mem)).1)
    (fun x mem => by simpa [RulePositions.probe] using ((liveRead_iff ..).mp (live x mem)).2) distinct).1

theorem publish (reads : List (O × Tree)) (st : Store O) (m : RulePositions.Policy) (dst : Address O)
    (old value out : Tree) (k : EquationStore Tree) (consistent : ground.Models (a := ()) (b := ()) () k)
    (target : dst.1 ∈ st.live) (original : RulePositions.probe m (st.label dst.1) dst.2 = some old)
    (active : ∀ x ∈ reads, liveRead st x = true) (distinct : ∀ x ∈ reads, (x.1,[]) ≠ dst)
    (edit : Edit (st.label dst.1) dst.2 value out) (can : Write O → Bool) (authority : can (.put dst value) = true) :
    let residual := prepare reads dst old value
    Interchange.Ready ground m k st residual ∧
      Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts m (code (reads.map Prod.snd) old value)) ground
        (Interchange.state () k st)
        (Interchange.state () (k ++ Interchange.contribution ground m st residual.event) {st with label := Function.update st.label dst.1 out}) can := by
  have admitted := ready reads st m dst old value k consistent target original active distinct
  exact ⟨admitted,Interchange.fires_of_ready ground _ _ _ _ _ _ admitted (.cons authority (.put target edit) .nil)⟩

#print axioms publish
end Mettapedia.GSLT.Compilation.EvaluationStoredQuery
