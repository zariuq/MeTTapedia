module

public import Mettapedia.GSLT.Compilation.Correctness.RuleImageConditions
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralLaws
import all Init.Prelude
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
import all Mettapedia.GSLT.Compilation.Correctness.DependentConditions

/-!
# Reopening the names of a premise

A proof in a fresh context may use both structural inequalities and
freshness. On the dependent object syntax, an assignment preserves all
such tests exactly when it is an injective renaming. This concerns the
structural tests themselves. Formation at the actual type is separate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

variable {n m k : Nat}

namespace Openings

theorem on_names (ρ : Ren n m) (t : Term n) :
    subst (fun i => Tm.var (ρ i)) t = rename ρ t := by
  rw [← subst_ids (rename ρ t), subst_rename]
  rfl

theorem faithful {ρ : Ren n m} (inj : Function.Injective ρ) :
    Function.Injective (fun t : Term n => rename ρ t) := by
  classical
  let back : Assignment m n := fun j =>
    if h : ∃ i, ρ i = j then .var h.choose else .const .anonymous
  have undo (i : Fin n) : back (ρ i) = .var i := by
    have witness : ∃ k, ρ k = ρ i := ⟨i,rfl⟩
    simp only [back, dite_eq_left witness, inj witness.choose_spec]
  have cancel (t : Term n) : subst back (rename ρ t) = t := by
    rw [subst_rename, subst_ext (tau := ids) undo, subst_ids]
  exact Function.LeftInverse.injective (f := fun t : Term n => rename ρ t)
    (g := subst back) cancel

theorem absent_rename {ρ : Ren n m} (inj : Function.Injective ρ)
    (i : Fin n) (t : Term n) : absent (ρ i) (rename ρ t) = absent i t := by
  simp only [absent, rename_comp, inj.eq_iff]

/-- Every passed test survives. Even preservation in this direction
alone forces the images of the openings to be distinct variables. -/
theorem preserves_iff {ds : Signature} (Γ : Context n) (Δ : Context m)
    (hs : List (Call ds n)) (ks : List (Call ds m)) (σ : Assignment n m) :
    (∀ g : Goal ds n, separated ⟨n,Γ,hs,g⟩ →
      separated ⟨m,Δ,ks,g.atSub σ⟩) ↔
      ∃ ρ : Ren n m, Function.Injective ρ ∧ ∀ i, σ i = .var (ρ i) := by
  constructor
  · intro keeps
    -- An opening is distinct from every constant, a literal name included.
    -- A freshness test excludes the remaining terms.
    have names (i : Fin n) : ∃ j, σ i = .var j := by
      have fresh := keeps (.absent ⟨.const `Point,.var i⟩ ⟨.const `Point,.const `A⟩) (by
        change absent i (.const `A) = true
        rw [absent_iff]
        simp [Tm.freeVariables])
      simp only [Goal.atSub, Endpoint.atSub, subst] at fresh
      cases eq : σ i with
      | var j => exact ⟨j, rfl⟩
      | const a =>
          have distinct := keeps (.apart (.const `Point) (.var i) (.const a))
            ((separated_iff ..).mpr (fun same => nomatch same))
          exact ((separated_iff ..).mp distinct (by simp only [subst, eq])).elim
      | _ => simp [eq, separated] at fresh
    choose ρ named using names
    refine ⟨ρ, ?_, named⟩
    intro i j eq
    by_contra ne
    have h := keeps (.apart (.const `Point) (.var i) (.var j))
      ((separated_iff ..).mpr (fun same => ne (Tm.var.inj same)))
    exact (separated_iff ..).mp h (by simp [named,eq])
  · rintro ⟨ρ,inj,named⟩
    rw [show σ = fun i => Tm.var (ρ i) from funext named]
    intro g h
    cases g with
    | apart a x y =>
        apply (separated_iff ..).mpr
        rw [on_names,on_names]
        exact fun eq => (separated_iff ..).mp h (faithful inj eq)
    | absent name value =>
        obtain ⟨type,x⟩ := name
        cases x with
        | var i =>
            simp only [separated] at h
            simp only [Goal.atSub, Endpoint.atSub, separated, on_names, rename, absent_rename inj]
            exact h
        | const a =>
            cases a with
            | str scope name =>
                cases scope with
                | anonymous =>
                    simpa only [Goal.atSub, Endpoint.atSub, separated, on_names, rename,
                      words_rename] using h
                | _ => simp [separated] at h
            | _ => simp [separated] at h
        | _ => simp [separated] at h
    | _ => contradiction

/-- With the caller held fixed, the only available images of local
openings are distinct local openings of the receiving premise. The
two contexts can have different numbers of new names. -/
theorem local_iff {ds : Signature} (Γ : Context (n + k)) (Δ : Context (m + k))
    (hs : List (Call ds (n + k))) (ks : List (Call ds (m + k)))
    (σ : Assignment (n + k) (m + k))
    (fixed : ∀ i, σ (Fin.natAdd n i) = .var (Fin.natAdd m i)) :
    (∀ g : Goal ds (n + k), separated ⟨n+k,Γ,hs,g⟩ →
      separated ⟨m+k,Δ,ks,g.atSub σ⟩) ↔
    ∃ ρ : Ren n m, Function.Injective ρ ∧
      ∀ i, σ (i.castAdd k) = .var ((ρ i).castAdd k) := by
  rw [preserves_iff]
  constructor
  · rintro ⟨f,inj,acts⟩
    have old (j : Fin k) : f (Fin.natAdd n j) = Fin.natAdd m j :=
      Tm.var.inj ((acts _).symm.trans (fixed j))
    have opens (i : Fin n) : ∃ j : Fin m, f (i.castAdd k) = j.castAdd k := by
      have disjoint (j : Fin k) : f (i.castAdd k) ≠ Fin.natAdd m j := by
        rw [← old j]
        intro eq
        have bad : i.val = n + j.val := congrArg Fin.val (inj eq)
        omega
      generalize f (i.castAdd k) = x at *
      revert disjoint
      refine Fin.addCases ?_ ?_ x
      · exact fun j _ => ⟨j,rfl⟩
      · exact fun j outside => (outside j rfl).elim
    choose ρ image using opens
    refine ⟨ρ,?_,fun i => (acts _).trans (congrArg Tm.var (image i))⟩
    intro i j eq
    have := inj ((image i).trans ((congrArg (Fin.castAdd k) eq).trans (image j).symm))
    exact Fin.ext (congrArg (@Fin.val (n+k)) this)
  · rintro ⟨ρ,inj,opens⟩
    let f : Ren (n + k) (m + k) :=
      Fin.addCases (fun i => (ρ i).castAdd k) (Fin.natAdd m)
    refine ⟨f,?_,?_⟩
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro x j
        refine Fin.addCases ?_ ?_ j
        · intro y
          simp only [f,Fin.addCases_left]
          intro h
          have e : ρ x = ρ y := Fin.ext (congrArg (@Fin.val (m+k)) h)
          rw [inj e]
        · intro y
          simp only [f,Fin.addCases_left,Fin.addCases_right, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
          omega
      · intro x j
        refine Fin.addCases ?_ ?_ j
        · intro y
          simp only [f,Fin.addCases_left,Fin.addCases_right, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
          omega
        · intro y
          simp only [f,Fin.addCases_right, Fin.ext_iff, Fin.val_natAdd, Nat.add_right_inj]
          exact id
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simpa only [f, Fin.addCases_left] using opens j
      · intro j
        simpa only [f, Fin.addCases_right] using fixed j

/-- Reopenings compose without consulting any future rule table. -/
theorem compose {ds : Signature} {Γ : Context n} {Δ : Context m} {Ξ : Context k}
    {hs : List (Call ds n)} {ks : List (Call ds m)} {ls : List (Call ds k)}
    {σ : Assignment n m} {τ : Assignment m k}
    (first : ∀ g : Goal ds n, separated ⟨n,Γ,hs,g⟩ → separated ⟨m,Δ,ks,g.atSub σ⟩)
    (second : ∀ g : Goal ds m, separated ⟨m,Δ,ks,g⟩ → separated ⟨k,Ξ,ls,g.atSub τ⟩) :
    ∀ g : Goal ds n, separated ⟨n,Γ,hs,g⟩ →
      separated ⟨k,Ξ,ls,g.atSub (fun i => subst τ (σ i))⟩ := by
  obtain ⟨f,fi,fe⟩ := (preserves_iff Γ Δ hs ks σ).mp first
  obtain ⟨g,gi,ge⟩ := (preserves_iff Δ Ξ ks ls τ).mp second
  exact (preserves_iff Γ Ξ hs ls _).mpr ⟨g ∘ f,gi.comp fi,fun i => by rw [fe,subst_var,ge]; rfl⟩

open RuleImage in
/-- In the compiled Point example a local name differs from A. At A
itself all formation obligations still hold, but no proof survives. -/
theorem new_name_and_constant :
    let localPoint : Context 1 := .snoc .nil (.const `Point)
    (∃ h log, accept (theory true)
      ⟨1,localPoint,[],.judgment (rel (.var 0) (.const `A))⟩ h log) ∧
    Valid obj (applyAt (readRule true) .nil [] (pair A A)).obligations.checks ∧
    ¬ Derives (theory true) ⟨0,.nil,[],.judgment (rel A A)⟩ := by
  intro Γ
  refine ⟨(accepted_iff ..).mpr ⟨?_,fun _ h => by cases h⟩,diagonal.2.2.2⟩
  have issued : (propose obj 4
    (applyAt (readRule true) Γ [] (pair (.var 0) (.const `A))).obligations.checks).isSome :=
      by decide +kernel
  obtain ⟨_,proof⟩ := Option.isSome_iff_exists.mp issued
  exact proposed _ _ _ proof

#print axioms faithful
#print axioms absent_rename
#print axioms preserves_iff
#print axioms local_iff
#print axioms compose
#print axioms new_name_and_constant

end Openings

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
