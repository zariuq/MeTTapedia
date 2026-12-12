module

public import Mettapedia.Languages.MeTTa.PeTTa.ValuePatternMatching

/-! # A concrete common call for two stored value-pattern heads
Unify independent copies of their argument patterns, then ask whether
the most general answer admits a proper value reading. A successful
reading is an actual argument vector for both original source matchers.
Failure excludes every finite value vector, not just a bounded test set. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.PeTTa.ValuePatternLanguage
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Logic.LP (unifyTotal unifyTotalStructural Unifies)
open SpaceSemantics

def Both (ps qs vs : List Atom) : Prop :=
  (∃ left, matchValue.matchValues [] ps vs=some left) ∧ (∃ right, matchValue.matchValues [] qs vs=some right)

def overlap (ps qs : List Atom) : Option (List Atom) := do
  let l := patterns false ps
  let r := patterns true qs
  let d ← unifyTotalStructural [(l,r)]
  let .expression vs ← read (d.applyTerm l) | none
  return vs

private theorem solution {l r : T} {d : Env} (ok : unifyTotal [(l,r)]=some d) :
    d.applyTerm l=d.applyTerm r :=
  Mettapedia.Logic.LP.unifyTotal_sound _ _ ok _ (List.mem_singleton_self _)

theorem overlap_sound {ps qs vs} (ok : overlap ps qs=some vs) : Both ps qs vs := by
  simp only [overlap,Mettapedia.Logic.LP.unifyTotalStructural_eq_unifyTotal] at ok
  obtain ⟨d,hu,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,hv,finish⟩ := Option.bind_eq_some_iff.mp rest
  cases v with
  | var _ | symbol _ | grounded _ => cases finish
  | expression xs =>
    cases finish
    have empty (side : Bool) : Reads d side [] := by intro n a h; cases h
    obtain ⟨_,b,eq,hit,_⟩ := images_matched [] ps (.expression vs) false d (empty _) hv
    have hr := solution hu ▸ hv
    obtain ⟨_,c,eq',hit',_⟩ := images_matched [] qs (.expression vs) true d (empty _) hr
    cases eq; cases eq'
    exact ⟨⟨b,matchValues_complete hit⟩,⟨c,matchValues_complete hit'⟩⟩

private def close (left right : Subst) : Env := fun (side,n) =>
  value (((if side then right else left).lookup n).getD (.expression []))

theorem overlap_complete {ps qs vs} (both : Both ps qs vs) : ∃ sample, overlap ps qs=some sample := by
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := both
  let d := close b c
  have lf : Quotes d false b := fun n a h => by simp [d,close,h]
  have rt : Quotes d true c := fun n a h => by simp [d,close,h]
  have left := matched_images (matchValues_sound hb) false d lf
  have right := matched_images (matchValues_sound hc) true d rt
  let pair := (patterns false ps,patterns true qs)
  have unif : Unifies d [pair] := by
    intro eq mem; obtain rfl := List.mem_singleton.mp mem; exact left.trans right.symm
  obtain ⟨solver,accepted⟩ := Mettapedia.Logic.LP.unifyTotal_complete ⟨d,unif⟩
  obtain ⟨k,components⟩ := Mettapedia.Logic.LP.unifyTotal_mgu [pair] solver accepted d unif
  have factor : d=Mettapedia.Logic.LP.Subst.comp k solver := funext components
  have reading : read (k.applyTerm (solver.applyTerm pair.1))=some (.expression vs) := by
    rw [← Mettapedia.Logic.LP.Subst.applyTerm_comp,← factor]; exact left ▸ read_values vs
  obtain ⟨v,got,kind⟩ := read_general k _ _ reading
  have list_ := kind trivial
  cases v with
  | expression xs =>
    have reduced : read (solver.applyTerm (patterns false ps))=some (.expression xs) := got
    change unifyTotal [(patterns false ps,patterns true qs)]=some solver at accepted
    exact ⟨xs,by simp [overlap,Mettapedia.Logic.LP.unifyTotalStructural_eq_unifyTotal,accepted,reduced]⟩
  | var _ | symbol _ | grounded _ => contradiction

theorem overlap_iff (ps qs : List Atom) :
    (overlap ps qs).isSome=true ↔ ∃ vs, Both ps qs vs := by
  constructor
  · intro yes; obtain ⟨vs,h⟩ := Option.isSome_iff_exists.mp yes; exact ⟨vs,overlap_sound h⟩
  · rintro ⟨vs,h⟩; obtain ⟨v,yes⟩ := overlap_complete h; simp [yes]

end Mettapedia.Languages.MeTTa.PeTTa.ValuePatternLanguage

