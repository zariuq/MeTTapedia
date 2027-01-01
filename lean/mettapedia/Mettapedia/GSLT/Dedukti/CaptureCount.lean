module

public import Mettapedia.GSLT.Dedukti.CaptureControls
public import Mettapedia.Machines.ComparisonCount

/-!
# Minimum binary comparisons for a repeated Dedukti variable

Consider a fixed arity and fixed information about which occurrences
supply their own domains. A strategy may ask for agreement of two
occurrences and branch on the answer. It must decide existence of
one common value. The linear comparison plan is optimal in this
model, even if all the compared terms have the same type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.Captures.Count

open Mettapedia.GSLT.LanguageDef LF LFProfile
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.Machines.ComparisonStrength Binary
open Example ConfluenceExamples DomainControls
open Controls (P Q)

variable {θ : Theory} {I : Type} {k : Nat}

def tag : Bool → Term
  | false => P
  | true => Q

def candidate (k : Nat) (flag bit : Bool) : Site :=
  ⟨close (List.replicate k P) (tag bit),flag⟩

def signatureAt (k : Nat) := product (List.replicate k P) (.srt .type)

theorem typed (k : Nat) (flag bit : Bool) (Γ : Ctx) :
    LambdaPiModulo withoutRule Γ (candidate k flag bit).value (signatureAt k) ∧
    LambdaPiModulo withoutRule Γ (signatureAt k) (.srt .kind) := by
  induction k generalizing Γ with
  | zero =>
    cases bit <;> exact ⟨.con rfl,.sort rfl⟩
  | succ k ih =>
    have dom : LambdaPiModulo withoutRule Γ P (.srt .type) := .con rfl
    have rule : (⟨.type, .kind, .kind⟩ : ProductRule) ∈ standardLF.products := by decide
    obtain ⟨term,wf⟩ := ih (P :: Γ)
    simp only [candidate, signatureAt, close, product, List.replicate_succ,List.foldr_cons]
    exact ⟨.lam dom wf rule term,.pi dom wf rule⟩

theorem tag_iff (a b : Bool) : Conv withoutRule (tag a) (tag b) ↔ a = b := by
  have ne : ¬ Conv withoutRule P Q :=
    not_conv_of_normal_of_orthogonal withoutRule_orthogonal
      (normal_of_normalTest withoutRuleCover _ (by decide))
      (normal_of_normalTest withoutRuleCover _ (by decide)) (by decide)
  constructor
  · intro same
    cases a <;> cases b
    · rfl
    · exact (ne same).elim
    · exact (ne (.symm _ _ same)).elim
    · rfl
  · rintro rfl; exact .refl _

theorem after_application (k : Nat) (u v a b : Bool) :
    ConvApplied withoutRule k (candidate k u a).value (candidate k v b).value ↔ a = b := by
  have observation := bodies (ds := List.replicate k P) (es := List.replicate k P)
    (f := tag a) (g := tag b) withoutRule_orthogonal.closedBodies rfl
  rw [List.length_replicate] at observation
  exact observation.trans (tag_iff a b)

theorem one_bit (k : Nat) (u v a b : Bool) :
    checks withoutRule k (candidate k u a) (candidate k v b) ↔ a = b := by
  unfold checks
  split
  · exact ⟨fun same => (after_application k u v a b).mp
      (at_arity withoutRule_orthogonal.closedBodies same k), by rintro rfl; exact .refl _⟩
  · exact after_application k u v a b

def Common (θ : Theory) (k : Nat) (input : I → Site) :=
  ∃ f, ∀ i, supplies θ k f (input i)

theorem constant_iff (k : Nat) (flags bits : I → Bool) (root : I) :
    Common withoutRule k (fun i => candidate k (flags i) (bits i)) ↔ constant bits := by
  constructor
  · rintro ⟨v,all⟩ i j
    have equal := at_one_slot ((all i).applied withoutRule_orthogonal.closedBodies)
      ((all j).applied withoutRule_orthogonal.closedBodies)
    exact (after_application k _ _ _ _).mp equal
  · intro fixed
    refine ⟨(candidate k true (bits root)).value, ?_⟩
    intro i
    change supplies _ _ _ (candidate k (flags i) (bits i))
    rw [fixed i root]
    exact at_arity withoutRule_orthogonal.closedBodies (.refl _) _

/-- Only binary comparisons are charged. The strategy is never
given the hidden input bits. -/
noncomputable def ask (θ : Theory) (k : Nat) (input : I → Site) (i j : I) : Bool := by
  classical
  exact decide (checks θ k (input i) (input j))

theorem lower [Fintype I] (root : I) (k : Nat) (flags : I → Bool) (program : Strategy I)
    (correct : ∀ bits : I → Bool, let row := fun i => candidate k (flags i) (bits i)
      program.run (ask withoutRule k row) = true ↔ Common withoutRule k row) :
    Fintype.card I ≤ program.positive.length + 1 := by
  apply Strategy.necessary root
  intro bits
  have observe : ask withoutRule k (fun i => candidate k (flags i) (bits i)) = reply bits := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    simp [ask,reply,one_bit]
  rw [← observe]
  exact Iff.trans (correct bits) (constant_iff k flags bits root)

/-- The order and the independent-site flags are public. The strategy
does not inspect a captured term to decide which representative to keep. -/
def linearPlan (flags : I → Bool) : I → List I → Strategy I
  | _, [] => .finish true
  | i, j :: rest =>
    let next := if flags j && !flags i then j else i
    .compare i j (linearPlan flags next rest) (.finish false)

theorem cost (flags : I → Bool) (start : I) (rest : List I) :
    (linearPlan flags start rest).positive.length = rest.length := by
  induction rest generalizing start with
  | nil => rfl
  | cons j rest ih => rw [linearPlan,Strategy.positive,List.length_cons,ih,List.length_cons]

theorem follows_scan (closed : θ.ClosedBodies) (flags : I → Bool)
    (input : I → Site) (given : ∀ i, (input i).independent = flags i) (start : I) (rest : List I) :
    (linearPlan flags start rest).run (ask θ k input) = true ↔
      scan (tests k closed) Site.independent promote (input start) (rest.map input) := by
  induction rest generalizing start with
  | nil => simp [linearPlan,Strategy.run,scan]
  | cons j rest ih =>
    have next : keep promote (input start) (input j) =
        input (if flags j && !flags start then j else start) := by
      simp only [keep,promote,given]
      split <;> rfl
    have answer : ask θ k input start j = true ↔
        compatible (tests k closed) Site.independent (input start) (input j) := by
      rw [← pair]
      simp [ask]
    rw [linearPlan,Strategy.run,List.map_cons,scan,next]
    cases hit : ask θ k input start j
    · simp [← answer,hit,Strategy.run]
    · simp only [ite_true,(answer.mp hit),true_and]
      exact ih _

theorem correct (closed : θ.ClosedBodies) (flags : I → Bool)
    (input : I → Site) (given : ∀ i, (input i).independent = flags i)
    (start : I) (rest : List I) (complete : ∀ i, i ∈ start :: rest) :
    (linearPlan flags start rest).run (ask θ k input) = true ↔ Common θ k input := by
  rw [follows_scan closed flags input given,← linear,one_function closed,← List.map_cons]
  simp only [Common,List.forall_mem_map]
  exact exists_congr fun _ =>
    ⟨fun all i => all i (complete i),fun all i _ => all i⟩

/-- For every order enumerating the positions once, no adaptive
binary comparison strategy valid on the two typed alternatives can
improve the all-equal branch. -/
theorem optimal [Fintype I] (start : I) (rest : List I)
    (complete : ∀ i, i ∈ start :: rest) (distinct : (start :: rest).Nodup)
    (k : Nat) (flags : I → Bool) (program : Strategy I)
    (valid : ∀ bits : I → Bool, let row := fun i => candidate k (flags i) (bits i)
      program.run (ask withoutRule k row) = true ↔ Common withoutRule k row) :
    (linearPlan flags start rest).positive.length ≤ program.positive.length := by
  classical
  have size : (start :: rest).toFinset = Finset.univ := by
    ext i
    exact ⟨fun _ => Finset.mem_univ _,fun _ => List.mem_toFinset.mpr (complete i)⟩
  have count := congrArg Finset.card size
  rw [List.toFinset_card_of_nodup distinct,List.length_cons,Finset.card_univ] at count
  rw [cost]
  exact Nat.le_of_succ_le_succ (count.le.trans (lower start k flags program valid))

end Mettapedia.GSLT.Dedukti.Captures.Count
