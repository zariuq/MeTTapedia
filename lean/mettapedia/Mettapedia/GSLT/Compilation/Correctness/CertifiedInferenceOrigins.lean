module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceImages

/-!
# Relating proof traces to the selected source declarations

Hypothesis positions refer to the current telescope, not to the
outer request. An authored site in the same trace refers to its
original owner, with a formation at the corresponding ordinal of
the installed signature. Equal labels do not enter either lookup.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference

open Mettapedia.TypeTheory.TelescopeJudgment (Var)
open Mettapedia.TypeTheory.JudgmentDerivation (interpret)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (slots)
open ModuleGrammar

namespace Family

theorem var_location {α : Type} {hs : List α} {x : α} (pos : Var hs x) :
    hs[pos.idx]? = some x := by
  induction pos with
  | here => rfl
  | there _ ih => exact ih

theorem var_project {α β : Type} {hs : List α} {x : α} (fn : α → β) (pos : Var hs x) :
    (hs.map fn)[pos.idx]? = some (fn x) := by
  rw [List.getElem?_map,var_location pos,Option.map_some]

variable (f : Family)

def Accounted (v : Visit) : Prop :=
  match v.position with
  | .inl i => v.arity = 0 ∧ v.hypotheses[i]? = some v.conclusion
  | .inr i => ∃ r, f.rules[i]? = some r ∧ v.arity = (slots r).length

theorem accounted {q : f.system.Judgment} (d : Mettapedia.TypeTheory.JudgmentDerivation.Derivation f.system q) :
    ∀ v : Visit, List.Mem v (interpret f.visits d) → f.Accounted v := by
  induction d with
  | @node q r sub ih =>
    intro v h
    rw [Mettapedia.TypeTheory.JudgmentDerivation.interpret_node] at h
    simp only [visits] at h
    rcases List.mem_cons.mp h with rfl | child
    · cases r with
      | inl index =>
        change 0 = 0 ∧ (q.hyps.map f.row)[index.idx]? = some (f.row q.concl)
        exact ⟨rfl,var_project f.row index⟩
      | inr instanceAt =>
        let i := instanceAt.1
        exact ⟨f.rules.get i, List.getElem?_eq_getElem i.isLt,rfl⟩
    · obtain ⟨xs,inTree,mem⟩ := List.mem_flatten.mp child
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inTree
      exact ih _ v mem

theorem visits_ok {p : Receipt} {r : Reading} (h : f.inspect p = some r)
    {v : Visit} (member : v ∈ r.visits) : f.Accounted v := by
  obtain ⟨_,d,_,_,_,seen⟩ := (f.inspect_iff ..).mp h
  rw [← seen] at member
  exact f.accounted d _ member

theorem local_slot {p : Receipt} {r : Reading} (h : f.inspect p = some r)
    {v : Visit} (member : v ∈ r.visits) {i : Nat} (atPosition : v.position = .inl i) :
    v.hypotheses[i]? = some v.conclusion := by
  have yes := f.visits_ok h member
  rw [Accounted,atPosition] at yes
  exact yes.2

end Family

theorem source_site {input : Files String} {q : Request}
    (a : ModuleAt input q) {g : Gate} {p : Receipt} {r : Reading}
    (read : (family a.family g).inspect p = some r)
    {v : Visit} (member : v ∈ r.visits) {i : Nat} (atPosition : v.position = .inr i) :
    ∃ (origin : Proofs.Location) (k : FamilyFormation.Site a.signature),
      a.family.origins[i]? = some origin ∧ k.position.val = i ∧
      (a.signature.rules.get k.position).body.label = origin.inference.name ∧
      (a.family.inferences.map Proofs.signature)[i]? =
        some (Proofs.signature origin.inference) := by
  have present := (family a.family g).visits_ok read member
  rw [Family.Accounted,atPosition] at present
  obtain ⟨rule,found,_⟩ := present
  have bound : i < a.family.inferences.length := (List.getElem?_eq_some_iff.mp found).choose
  have size := congrArg List.length (Proofs.labels a.family)
  simp only [List.length_map] at size
  let j : Fin a.family.origins.length := ⟨i,bound.trans_eq size⟩
  obtain ⟨k,same,label,points⟩ := a.inference j
  exact ⟨a.family.origins.get j,k,List.getElem?_eq_getElem j.isLt,same,label,points⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference
