module

public import Mettapedia.Languages.Lean.Spec.NestedVisits
public import Mettapedia.Languages.Lean.Spec.NestedSoundness

/-!
# Replaying the exact generated expansion

The witness records the whole queue discovery, loading every
requested copy and realizing every row with the header environment
and field oracles chosen by the specification. It suffices to
reconstruct the same expansion, including its order. It does not
replace the separate typing and equation checks.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

variable {E : Env} {src : InductDecl} {fuel : Nat} {ext : Bool}
    {safety : Lean.DefinitionSafety} {eqL : List Equation} {pg : ProjGuardPolicy}
    {p : Expansion} {eqs : Equation → Prop} {prior : List InductDecl}

structure Realized (E : Env) (fuel : Nat) (src : InductDecl)
    (ext : Bool) (safety : Lean.DefinitionSafety) (eqL : List Equation)
    (pg : ProjGuardPolicy) (p : Expansion) : Prop where
  source : SourceOK src
  rows : ∃ (rs : List Request) (ds : List Loaded) (ts : List InductiveType),
    Discovery E src fuel rs ∧
    List.Forall₂ (fun r d => load E src r = .ok d) rs ds ∧
    List.Forall₂ (fun r t =>
      readRow E src rs ((inputs src ds).map Row.name)
        (fieldSorts E fuel src ext safety eqL pg ds)
        (fieldWhnf E fuel src ext safety eqL pg ds) (decide (safety = .unsafe)) fuel r = .ok t)
      (inputs src ds) ts ∧ p = ⟨⟨src.uvars,src.params,ts⟩,ds.map Loaded.copy⟩

theorem expand_exact :
    expand E fuel src ext safety eqL pg = .ok p ↔ Realized E fuel src ext safety eqL pg p := by
  constructor
  · intro ok
    rw [expand] at ok
    split at ok
    · obtain ⟨rs,beginning,more⟩ := bind_ok.mp ok
      obtain ⟨ds,read,tail⟩ := bind_ok.mp more
      obtain ⟨ts,written,done⟩ := bind_ok.mp tail
      cases pure_ok.mp done
      exact ⟨by assumption,rs,ds,ts,gather_exact.mp beginning,mapM_ok.mp read,mapM_ok.mp written,rfl⟩
    · contradiction
  · rintro ⟨source,rs,ds,ts,path,read,written,rfl⟩
    rw [expand,ite_eq_left source]
    refine bind_ok.mpr ⟨rs,gather_exact.mpr path,?_⟩
    refine bind_ok.mpr ⟨ds,mapM_ok.mpr read,?_⟩
    exact bind_ok.mpr ⟨ts,mapM_ok.mpr written,pure_ok.mpr rfl⟩

theorem Realized.certify
    (trace : Realized E fuel src ext .safe eqL pg p)
    (known : ∀ q ∈ eqL, eqs q)
    (typed : checkExpansion E eqL prior p fuel ext pg = .ok ()) :
    Checked ext pg E eqs fuel src p :=
  check_sound known (check_iff.mpr ⟨expand_exact.mpr trace,typed⟩)

theorem Checked.capacity (checked : Checked ext pg E eqs fuel src p) :
    p.copies.length ≤ fuel := by
  obtain ⟨_,_,ok⟩ := checked.generated
  exact expansion_capacity ok

theorem copies_above_limit (many : fuel < p.copies.length) :
    ¬ Checked ext pg E eqs fuel src p :=
  fun proof => Nat.not_lt_of_ge proof.capacity many

end Mettapedia.Languages.Lean.Spec.Nested
