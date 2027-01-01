module

public import Mettapedia.Languages.Lean.Spec.NestedChecks

/-!
# Finality of checks on an expanded block

With the checked candidate fixed, extra fuel cannot turn a successful
replay into a refusal or a refusal into success. Only exhaustion leaves
the answer open.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

open Block
open Check (Res)

theorem each_le {α : Type} {test test' : α → Res Unit} (more : ∀ x, (test x).Le (test' x)) :
    ∀ xs, (each test xs).Le (each test' xs)
  | [] => .refl _
  | x :: xs => Res.bind_le (more x) fun _ => each_le more xs

variable {base base' later later' : SortOracle}

theorem applicationClaims_le (mono : later.Le later') (present : InductDecl → Bool)
    (prior : List InductDecl) (d : InductDecl) (t : InductiveType) :
    (applicationClaims present prior later d t).Le (applicationClaims present prior later' d t) := by
  unfold applicationClaims
  split
  · exact .refl _
  · split
    · exact Res.map_le (telClaims_le mono _ _ _)
    · exact .refl _

theorem constructorClaims_le {marked : Bool} {later later' : FieldOracle} (mono : later.Le later') (d : InductDecl) (i : Nat)
    (c : Constructor) : (constructorClaims later d i c marked).Le (constructorClaims later' d i c marked) := by
  unfold constructorClaims
  split
  · exact ctorClaims_le mono d i c
  · split
    · exact Res.map_le (Res.zipWith_le (fieldsClaims_le mono _ _ _) (.refl _))
    · exact .refl _

theorem stagedClaims_le {marked : Bool} {later later' : FieldOracle} (initial : base.Le base') (added : later.Le later')
    (present : InductDecl → Bool) (prior : List InductDecl) (d : InductDecl) :
    (stagedClaims present prior base later d marked).Le (stagedClaims present prior base' later' d marked) := by
  unfold stagedClaims
  split
  · exact Res.zipWith_le
      (Res.zipWith_le (telClaims_le initial _ _ _) (allClaims_le (typeClaims_le initial d) _))
      (Res.zipWith_le (allClaims_le (applicationClaims_le added.1 present prior d) _)
        (allClaims_le (fun dc : Nat × Constructor => constructorClaims_le added d dc.1 dc.2) _))
  · exact .refl _

variable {E : Env} {eqL : List Equation} {prior : List InductDecl} {p : Expansion}
  {fuel more : Nat} {ext : Bool} {pg : ProjGuardPolicy}

theorem checkStaged_le (fuel k : Nat) (d : InductDecl) :
    (checkStaged ext pg E eqL prior fuel d).Le (checkStaged ext pg E eqL prior (fuel+k) d) :=
  Res.bind_le (stagedClaims_le (Check.sortOf_le fuel k) (Check.fieldOracle_le fuel k) _ _ _)
    fun (cs,ts) => Res.bind_le (each_le (fun _ => Check.checkRes_le fuel k _ _ _ _) cs)
      fun _ => each_le (fun _ => Check.checkRes_le fuel k _ _ _ _) ts

theorem checkOutput_le (fuel k : Nat) (d : InductDecl) :
    (checkOutput ext pg E eqL fuel d).Le (checkOutput ext pg E eqL (fuel+k) d) := by
  have sort (U : Nat) (A : Expr) :
      (Check.sortRes ext pg (published E d) eqL [] U .safe fuel A).Le
        (Check.sortRes ext pg (published E d) eqL [] U .safe (fuel+k) A) :=
    Check.sortOf_le fuel k U [] A
  exact Res.bind_le (each_le (fun ci : ConstInfo => Res.bind_le (.refl _) fun _ =>
    Res.map_le (sort ci.uvars ci.type)) _) fun _ =>
      each_le (fun df : Equation => Res.bind_le (.refl _) fun _ =>
        Res.bind_le (sort df.uvars df.type) fun _ =>
          Res.bind_le (Check.checkRes_le fuel k _ _ _ _) fun _ =>
            Check.checkRes_le fuel k _ _ _ _) _

theorem checkExpansion_mono (le : fuel ≤ more) :
    (checkExpansion E eqL prior p fuel ext pg).Le (checkExpansion E eqL prior p more ext pg) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  exact Res.bind_le (.refl _) fun _ =>
    Res.bind_le (.refl _) fun _ =>
      Res.bind_le (Check.verdict_mono le) fun _ =>
        Res.bind_le (checkStaged_le fuel k _) fun _ => checkOutput_le fuel k _

theorem replay_unique {x y : Res Unit}
    (hx : Res.Final (fun k => checkExpansion E eqL prior p k ext pg) x)
    (hy : Res.Final (fun k => checkExpansion E eqL prior p k ext pg) y) : x = y :=
  Res.Final.unique (fun h => checkExpansion_mono h) hx hy

#print axioms checkExpansion_mono
#print axioms replay_unique

end Mettapedia.Languages.Lean.Spec.Nested
