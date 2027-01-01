module

public import Mettapedia.GSLT.Compilation.BottomUp.Transport
public import Mettapedia.GSLT.Compilation.AnswerSearch.SmallPeTTaSharedProgram
public import Mettapedia.GSLT.Compilation.AnswerSearch.Observations

/-!
# Branch selection after shared-condition analysis

We start with the actual eleven-inference SmallPeTTa. A bag theorem
licenses sharing the two guard premises. A different, structural argument
then licenses direct calls, replacing return binders throughout the selected
region. Arbitrary permutations of the vocabulary are allowed, including
renaming the truth token. The result remains related to the actual PeTTa
equation semantics, with no hypothesis about an execution transcript.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.ControlSelection

open AnswerSearch AnswerSearch.SmallPeTTa AnswerSearch.SmallPeTTa.Sharing
open Mettapedia.Languages.MeTTa.PeTTa.CompletedEquations (World)
open AnswerSearch.PeTTaExecution (ReturnsBag)

variable {W : Type}

/-- Native control takes the role of truth from the renaming. All
other values select the second branch in this dialect. -/
def body (name : Term ≃ W) (swap : Bool) : Term → Code W W
  | .yes => .quote (name .yes)
  | .no => .quote (name .no)
  | .red => .quote (name .red)
  | .blue => .quote (name .blue)
  | .cond c a b =>
    .letE (.call (name c)) fun v =>
      if name.symm v = .yes then .call (name (if swap then b else a))
      else .call (name (if swap then a else b))
  | .either a b => .superpose (.call (name a)) (.call (name b))
  | .none => .empty
  | .loop => .call (name .loop)
  | .quote a => .quote (name a)
  | .eval a => .letE (.call (name a)) .call

def selected (name : Term ≃ W) (swap : Bool) : Equations W W :=
  fun i => body name swap (name.symm i)

private theorem ask_direct (e : Term ≃ W) (q : Term) (d : PortUse.Need) :
    Matches (fun x y _ => e x = y) d
      (Transport.recode e (AnswerSearch.translate (ask q))) (.call (e q)) := by
  simp only [ask,AnswerSearch.translate,Transport.recode,Encoding.code,Transport.vocabulary,e.apply_symm_apply]
  exact .returnLeft (.ask rfl)

/-- The only recursive obligations are edges at the appropriate input.
In particular, no test of extensional equality of two functions occurs. -/
def check (e : Term ≃ W) (swap : Bool) :
    Slice (Transport.recode e ∘ compile (sharedValue swap)) (selected e swap) where
  ports x y _ := e x = y
  close x y n h := by
    subst y
    simp only [selected,e.symm_apply_apply,Function.comp_apply,compile]
    cases x with
    | yes | no | red | blue | quote => exact .quote
    | none => exact .empty
    | loop => exact ask_direct e .loop n
    | either a b => exact .alternatives (ask_direct e a n) (ask_direct e b n)
    | eval a =>
      refine .bind (.ask rfl) (fun v => ?_)
      have move := ask_direct e (e.symm v) n
      rw [e.apply_symm_apply] at move
      exact move
    | cond c a b =>
      simp only [sharedValue,valueWhen,together,AnswerSearch.translate,Transport.recode,Encoding.code,Transport.vocabulary,body]
      refine .bind (.ask rfl) (fun v => ?_)
      by_cases yes : e.symm v = .yes
      · simp only [yes, ↓reduceIte]; exact ask_direct e _ n
      · simp only [yes, ↓reduceIte]; exact ask_direct e _ n

theorem selected_iff (e : Term ≃ W) (swap : Bool) (x : Term) (b : Multiset Term) :
    (selected e swap).Returns .written (e x) (b.map e) ↔ (value swap).Ends .written x b :=
  (Transport.selected e (check e swap) (q := x) rfl .written b).trans (share_iff swap x b).symm

theorem ordinary_iff (e : Term ≃ W) (swap : Bool) (x : Term) (b : Multiset Term)
    (w z : World) :
    ReturnsBag layout (program swap) x w b z ↔
      (selected e swap).Returns .written (e x) (b.map e) ∧ w = z := by
  rw [bag_iff, selected_iff]

/-- The selected control retains exactly the old number of derivations,
including repeated choices with equal payloads. -/
theorem counts (e : Term ≃ W) (swap : Bool) (x : Term) {b : Multiset Term}
    (h : (selected e swap).Returns .written (e x) (b.map e)) (a : Term) :
    let proofs := {t // Derives (value swap) (value swap x) a t}
    Finite proofs ∧ b.count a = Nat.card proofs :=
  count_derivations (positive swap) ((compile_iff ..).mpr ((selected_iff ..).mp h)) a

namespace Controls

open Stream

def rename : Term ≃ Term := Equiv.swap .yes .blue

theorem exchange (swap : Bool) :
    (selected rename swap).runs .written (rename (.cond .yes .red .blue))
      (.done [rename (if swap then .blue else .red)]) := by
  cases swap <;> exact (end_iff ..).mpr ⟨3,rfl⟩

theorem wrong_arm :
    ¬ (selected rename true).Returns .written (rename (.cond .yes .red .blue)) {rename .red} := by
  rintro ⟨xs,h,k⟩
  rw [unique_end _ _ h (exchange true)] at k
  exact (by decide : (↑[rename .blue] : Multiset Term) ≠ {rename .red}) k

/-- A bag theorem for sharing guards cannot be promoted to equality of
first observations. The condition emits a non-true answer first. -/
theorem sharing_can_change_first :
    let q := SharedProgram.mixed
    let original := compile (value false)
    let fused := selected (Equiv.refl Term) false
    original.runs .written q (.done [.red,.blue]) ∧
    fused.runs .written q (.done [.blue,.red]) ∧
    ¬ Search.FirstUse (original.runs .written q) (fused.runs .written q) := by
  intro q original fused
  have a : original.runs .written q (.done [.red,.blue]) := (end_iff ..).mpr ⟨5,rfl⟩
  have b : fused.runs .written q (.done [.blue,.red]) := (end_iff ..).mpr ⟨5,rfl⟩
  refine ⟨a,b,fun h => ?_⟩
  have bad := (first_when_done _ _ b).mp (h [.red] ⟨_,a,rfl⟩)
  cases bad

end Controls

end Mettapedia.GSLT.Compilation.BottomUp.ControlSelection
