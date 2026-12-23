module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralConversionSearchComparison
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.ConstantRenaming

/-!
# Structural comparison under a change of declared names

Without extra root computations, the intrinsic reductions commute with
a change of constant names at each depth. Successful comparisons are
preserved even if two distinct names become equal.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
namespace StructuralConversionSearch

open StructuralConversionCode

variable {Head : Type} [DecidableEq Head] {Root : Nat → Type}
    (read : {n : Nat} → Root n → Option (Tm Head n × Tm Head n))
    (ρ : DeclName → DeclName)

private theorem step_image {n : Nat} (x : Tm Head n) :
    stepTarget read (fun _ => none) (x.mapConst ρ) =
      (stepTarget read (fun _ => none) x).map (Tm.mapConst ρ) := by
  cases x with
  | app f a => cases f <;> simp [stepTarget,rootTarget,Tm.mapConst]
  | fst x | snd x => cases x <;> rfl
  | _ => rfl

theorem projection_image (k : Nat) :
    (∀ {n : Nat} (x : Tm Head n),
      termProjection read (fun _ => none) k (x.mapConst ρ) =
        (termProjection read (fun _ => none) k x).mapConst ρ) ∧
    (∀ {n : Nat} (x : Tm Head n),
      finishProjection read (fun _ => none) k (x.mapConst ρ) =
        (finishProjection read (fun _ => none) k x).mapConst ρ) := by
  induction k with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    constructor
    · intro n x
      cases x <;> simp only [Tm.mapConst,termProjection,ih.1]
      all_goals rw [← ih.2]; rfl
    · intro n x
      rw [finishProjection,finishProjection,step_image]
      cases stepTarget read (fun _ => none) x with
      | none => rfl
      | some v => exact ih.1 v

variable (R : Head → Head → Prop) [DecidableRel R]

/-- Comparison tests a relation at every head. A failed test in any
argument cannot be hidden by a surrounding congruence. -/
private def available {n : Nat} : Code Head Root n → Prop
  | .refl _ => True
  | .single s => (s.decode R read).isSome
  | .symm p => available p
  | .trans p q => available p ∧ available q

private theorem available_of_decode {n : Nat} (c : Code Head Root n)
    (ok : (c.decode R read).isSome) : available read R c := by
  induction c with
  | single s => exact ok
  | refl _ => exact .intro
  | symm p ih =>
    apply ih
    simpa [Code.decode,reverseEndpoints] using ok
  | trans p q hp hq =>
    simp only [Code.decode] at ok
    cases l : p.decode R read <;> cases r : q.decode R read <;>
      first | exact ⟨hp (by rw [l];rfl),hq (by rw [r];rfl)⟩
            | simp [l,r,joinEndpoints] at ok

omit [DecidableEq Head] in
private theorem inside {n m : Nat} (wrap : Tm Head n → Tm Head m)
    (act : StepCode Head Root n → StepCode Head Root m)
    (same : ∀ s, (act s).decode R read = mapEndpoints wrap (s.decode R read))
    (p : Code Head Root n) :
    available read R (Code.mapContext wrap act p) ↔ available read R p := by
  induction p <;> simp_all only [Code.mapContext,available,mapEndpoints,Option.isSome_map]

omit [DecidableEq Head] in
private theorem argument {n m : Nat} {wrap : Tm Head n → Tm Head m}
    {act : StepCode Head Root n → StepCode Head Root m} {p : Code Head Root n}
    (seen : available read R (Code.mapContext wrap act p))
    (same : ∀ s, (act s).decode R read = mapEndpoints wrap (s.decode R read)) :
    available read R p := (inside read R wrap act same p).mp seen

private theorem matching {n : Nat} (x y : Tm Head n) {p : Code Head Root n}
    (found : compareShape x y = some p) (ok : available read R p) :
    ∃ q, compareShape (x.mapConst ρ) (y.mapConst ρ) = some q ∧
      Code.check R read q (x.mapConst ρ) (y.mapConst ρ) := by
  induction x, y using compareShape.induct with
  | case1 | case3 => simp [Tm.mapConst,compareShape,Code.check_refl]
  | case2 _ _ _ apart | case4 _ _ _ apart => simp [compareShape,apart] at found
  | case5 n a b =>
    simp only [compareShape,Option.some.injEq] at found
    subst p
    have test : R a b := by
      simpa [available,StepCode.decode] using ok
    simp [compareShape,Tm.mapConst,Code.check,Code.decode,StepCode.decode,test]
  | case6 n a x b y ih ik | case7 n a x b y ih ik
  | case9 n a x b y ih ik | case10 n a x b y ih ik =>
    simp only [compareShape,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at found
    obtain ⟨c,left,d,right,rfl⟩ := found
    simp only [Code.congPi,Code.congSigma,Code.congApp,Code.congPair,available] at ok
    obtain ⟨l,hl,first⟩ := ih left (argument read R ok.1 (fun _ => rfl))
    obtain ⟨r,hr,second⟩ := ik right (argument read R ok.2 (fun _ => rfl))
    simp only [Tm.mapConst,compareShape,hl,hr,bind,pure,Option.bind_some]
    refine ⟨_,rfl,?_⟩
    first
    | exact Code.check_congPi _ _ first second
    | exact Code.check_congSigma _ _ first second
    | exact Code.check_congApp _ _ first second
    | exact Code.check_congPair _ _ first second
  | case8 n a b ih | case11 n a b ih | case12 n a b ih | case13 n a b ih =>
    simp only [compareShape,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at found
    obtain ⟨c,left,rfl⟩ := found
    simp only [Code.congLam,Code.congFst,Code.congSnd,Code.congRefl] at ok
    obtain ⟨l,hl,first⟩ := ih left (argument read R ok (fun _ => rfl))
    simp only [Tm.mapConst,compareShape,hl,bind,pure,Option.bind_some]
    refine ⟨_,rfl,?_⟩
    first
    | exact Code.check_congLam _ _ first
    | exact Code.check_congFst _ _ first
    | exact Code.check_congSnd _ _ first
    | exact Code.check_congRefl _ _ first
  | case14 n a x z b y w ih ik ij =>
    simp only [compareShape,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at found
    obtain ⟨c,left,d,right,e,tail,rfl⟩ := found
    simp only [Code.congId,available] at ok
    obtain ⟨l,hl,first⟩ := ih left (argument read R ok.1 (fun _ => rfl))
    obtain ⟨r,hr,second⟩ := ik right (argument read R ok.2.1 (fun _ => rfl))
    obtain ⟨s,hs,last⟩ := ij tail (argument read R ok.2.2 (fun _ => rfl))
    simp only [Tm.mapConst,compareShape,hl,hr,hs,bind,pure,Option.bind_some]
    exact ⟨_,rfl,Code.check_congId _ _ first second last⟩
  | case15 => rw [compareShape] at found <;> first | contradiction | assumption

variable {root : RootComputation Head} (decoder : RootDecoder root)

theorem compare_image {n : Nat} (k : Nat) (x y : Tm Head n)
    (ok : (compare decoder (fun _ => none) (headEq := R) k x y).isSome) :
    (compare decoder (fun _ => none) (headEq := R) k
      (x.mapConst ρ) (y.mapConst ρ)).isSome := by
  rw [compare_eq_projected_middle_check] at ok ⊢
  simp only [Option.isSome_iff_exists,bind,Option.bind_eq_some_iff,
    (projection_image decoder.decode ρ k).1] at ok ⊢
  obtain ⟨_,p,hp,valid⟩ := ok
  split at valid
  · rename_i good
    have parsed := of_decide_eq_true good
    obtain ⟨q,hq,accepted⟩ := matching decoder.decode ρ R _ _ hp
      (available_of_decode decoder.decode R p (by rw [parsed];rfl))
    rw [exists_comm]
    refine ⟨q,?_⟩
    simp only [accepted,↓reduceIte]
    exact ⟨_,hq,rfl⟩
  · contradiction

#print axioms projection_image
#print axioms compare_image
end StructuralConversionSearch
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
