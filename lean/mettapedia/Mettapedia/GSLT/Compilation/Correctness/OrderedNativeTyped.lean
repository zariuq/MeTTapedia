module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedNativePrograms
public import Mettapedia.GSLT.Compilation.Correctness.TypedProofSupport

/-!
# Exact typed readback of an ordered image

The native comparison fixes the entire proof before searching the
formation choices. Each accepted choice carries the source judgment
at the interpreted sorts. The same choice, including the formation
of every sibling, survives a change of free context that preserves
the finite support of both typed traces.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open ReplacementInterpretations (Assignment Carries)
open TypedOccurrences (Support)
open RuleObservations (positions)
open Structural (Event)

mutual
theorem positions_map (f : Plan) : ∀ w, positions (f.proof w) = (positions w).map f.site
  | .rule .. => by simp only [Plan.proof,positions,List.map_cons,sequence_map]
  | .base .. => rfl
  | .premiseStep d .. => positions_map f d
  | .forAll ds => sequence_map f ds

theorem sequence_map (f : Plan) : ∀ ws,
    RuleObservations.sequence (f.proofs ws) = (RuleObservations.sequence ws).map f.site
  | [] => rfl
  | w :: ws => by
    simp only [Plan.proofs,RuleObservations.sequence,List.map_append,positions_map,sequence_map]
end

namespace Typed

open ReplacementInterpretations.Readback (receive receive_iff images image annotated self)
open Control.OperatorTemplates (term)

def interpretation (m : Roots.Interpretation) (rename : String → String) : Image :=
  ⟨Plan.templates m.images m.index,rename⟩

abbrev tree (m : Roots.Interpretation) := (Plan.templates m.images m.index).proof

variable (m : Roots.Interpretation)

private theorem assignments {bs cs : Bindings} (valid : Assignment [] bs cs) :
    Assignment m.images bs (Expansion.values (term m.images) bs) :=
  ⟨valid.unique,List.Perm.refl _⟩

mutual
theorem transmitted {w d : Witness} (ok : Carries [] id w d) :
    Carries m.images m.index w (tree m w) := by
  cases ok with
  | base h => exact .base (assignments m h)
  | step y prior outputs result =>
    exact .step y (transmitted prior) (assignments m outputs) (assignments m result)
  | rule i init children => exact .rule i (assignments m init) (forest children)
  | all children => exact .all (forest children)
termination_by sizeOf w

theorem forest {ws ds : List Witness} (ok : List.Forall₂ (Carries [] id) ws ds) :
    List.Forall₂ (Carries m.images m.index) ws ((Plan.templates m.images m.index).proofs ws) := by
  cases ok with
  | nil => exact .nil
  | cons h t => exact .cons (transmitted h) (forest t)
termination_by sizeOf ws
end

variable {m} {A B C : Stage} {v : View} {rename : String → String}
  {p : A.Visit} {q : B.Visit}

def rootOf (p : A.Visit) : Call := ⟨0,p.before,p.proof,p.after⟩

theorem received (h : Related v (interpretation m rename) A B (rootOf p)) :
    receive m.images m.index B.definition B.provider p.before p.proof p.after =
      some (tree m p.proof) := by
  have move := transmitted m (self _ (stepValid_equational_of_presentation ⊥ p.proof h.sound.1))
  exact (receive_iff ..).mpr ⟨move,h.sound.2⟩

def Carried (v : View) (m : Roots.Interpretation) (rename : String → String)
    (p : A.Visit) (q : B.Visit) :=
  Related v (interpretation m rename) A B (rootOf p) ∧ m.carries p q

def choices (v : View) (m : Roots.Interpretation) (rename : String → String)
    (B : Stage) (p : A.Visit) (n : Nat) : List B.Visit :=
  if accepts v (interpretation m rename) A.provider A.definition B.provider B.definition (rootOf p)
  then images B m.images m.index p (m.question p.question) n
  else []

theorem sound {n : Nat} (hit : q ∈ choices v m rename B p n) :
    Carried v m rename p q := by
  unfold choices at hit
  split at hit
  · rename_i yes
    exact ⟨accepts_iff.mp yes,image _ _ _ _ _ hit⟩
  · contradiction

theorem eventual (h : Carried v m rename p q) :
    ∃ k, ∀ n ≥ k, q ∈ choices v m rename B p n := by
  obtain ⟨k,ready⟩ := annotated _ _ _ _ _ h.2
  exact ⟨k,fun n le => by rw [choices,ite_eq_left (accepts_iff.mpr h.1)]; exact ready n le⟩

theorem complete :
    (∃ n, q ∈ choices v m rename B p n) ↔ Carried v m rename p q := by
  constructor
  · rintro ⟨n,h⟩
    exact sound h
  · intro h
    obtain ⟨k,ready⟩ := eventual h
    exact ⟨k,ready k le_rfl⟩

theorem Carried.proof (h : Carried v m rename p q) :
    q.proof = tree m p.proof := by
  obtain ⟨_,valid,transport,_,before,after⟩ := h.2
  obtain ⟨trace,_⟩ := valid
  have step : StepValid B.provider B.definition q.before q.proof q.after := trace.valid (fun _ => rfl)
  rw [before,after] at step
  exact Option.some.inj (((receive_iff ..).mpr ⟨transport,step⟩).symm.trans (received h.1))

theorem Carried.positions (h : Carried v m rename p q) :
    RuleObservations.positions q.proof = (RuleObservations.positions p.proof).map m.index := by
  rw [h.proof]
  exact positions_map _ _

theorem Carried.emitted (h : Carried v m rename p q) :
    Event.program A p.event ∧ Event.program B q.event ∧
      q.event = ((interpretation m rename).plan.send (rootOf p)).event := by
  have same : q.event = ((interpretation m rename).plan.send (rootOf p)).event := by
    obtain ⟨_,_,_,_,before,after⟩ := h.2
    unfold Stage.Visit.event
    rw [before,after,h.proof]
    rfl
  rw [same]
  exact ⟨(programs h.1).1,(programs h.1).2,rfl⟩

theorem Carried.support (h : Carried v m rename p q) :
    ∃ keys, ∀ G, Support.Retains p.question.free G keys →
      Carried v m rename (p.under G) (q.under (G.map m.types)) := by
  obtain ⟨source,target,proof,question,first,last⟩ := h.2
  obtain ⟨xs,left⟩ := p.supported source
  obtain ⟨ys,right⟩ := q.supported target
  refine ⟨xs ++ ys,fun G holds => ⟨h.1,left G holds.left,right _ ?_,proof,?_,first,last⟩⟩
  · intro x seen t lookup
    rw [question] at lookup
    change (p.question.free x).map _ = some t at lookup
    obtain ⟨a,atX,rfl⟩ := Option.map_eq_some_iff.mp lookup
    change (G x).map _ = _
    rw [holds.right x seen a atX]
    rfl
  · change {q.question with free := G.map m.types} = _
    rw [question]
    rfl

theorem interpretation_comp (m n : Roots.Interpretation) (first next : String → String) :
    interpretation (m.comp n) (next ∘ first) =
      (interpretation m first).comp (interpretation n next) := by
  have eq : term (Control.OperatorTemplates.compose m.images n.images) =
      term n.images ∘ term m.images :=
    funext (Control.OperatorTemplates.applied m.images n.images)
  unfold interpretation Image.comp Plan.templates Plan.comp Roots.Interpretation.comp
  congr 2

theorem Carried.compose {n : Roots.Interpretation} {other : String → String} {r : C.Visit}
    (left : Carried v m rename p q) (right : Carried v n other q r) :
    Carried v (m.comp n) (other ∘ rename) p r := by
  refine ⟨?_,left.2.comp right.2⟩
  rw [interpretation_comp]
  apply left.1.compose
  have mid : rootOf q = (interpretation m rename).plan.send (rootOf p) := by
    obtain ⟨_,_,_,_,before,after⟩ := left.2
    unfold rootOf
    rw [before,after,left.proof]
    rfl
  rw [← mid]
  exact right.1

theorem routed {n : Roots.Interpretation} {other : String → String} {r : C.Visit}
    {i j : Nat} (left : q ∈ choices v m rename B p i)
    (right : r ∈ choices v n other C q j) :
    ∃ k, ∀ h ≥ k, r ∈ choices v (m.comp n) (other ∘ rename) C p h :=
  eventual ((sound left).compose (sound right))

theorem ident (v : View) (p : A.Visit) (valid : p.observed) :
    Carried v .identity id p p := by
  have eq : interpretation .identity id = Image.identity := by
    have same : term [] = id := funext Control.OperatorTemplates.unit
    unfold interpretation Image.identity Plan.templates Plan.identity Roots.Interpretation.identity
    congr 2
  refine ⟨?_,Roots.Interpretation.ident valid⟩
  rw [eq]
  obtain ⟨trace,_⟩ := valid
  exact Linked.identity (trace.valid (fun _ => rfl))

#print axioms ident
#print axioms routed
#print axioms complete
#print axioms Carried.positions
#print axioms Carried.emitted
#print axioms Carried.support

end Typed
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native
