module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedCallReceipts

/-! One checked opening suffices even when its fresh name is local to the
child. The scope certificate for this theory follows by renaming that name. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.FreshReceiptControls

open TCalcSpec (Term)
open TCalcSpec.Theory (ScopedPrem ScopedInst SPremDerivable nameSwap nameSwap_involutive)
open ScopedCalls (Judgment Context Rule)
open ScopedCallReceipts

mutual

private def swapTerm (a b : Nat) : Term → Term
  | .name x => .name (nameSwap a b x)
  | .lam body => .lam (swapTerm a b body)
  | .app f fields => .app f (swapTerms a b fields)
  | t => t

private def swapTerms (a b : Nat) : List Term → List Term
  | [] => []
  | x :: xs => swapTerm a b x :: swapTerms a b xs

end

private def swap (a b : Nat) (j : Judgment) : Judgment :=
  (j.1, swapTerm a b j.2.1, swapTerm a b j.2.2)

def localJudgment (x : Nat) : Judgment := (1, .name x, .name x)

def branch (x : Nat) : ScopedPrem Nat Judgment :=
  .withAssump 7 (localJudgment x) (.req (localJudgment x))

def unit : Term := .app "unit" []
def rule : Rule := ⟨[.all branch], (2, unit, unit)⟩
def unused (_ : Nat) : ScopedPrem Nat Judgment := .req (3, unit, unit)
def vacuous : Rule := ⟨[.all unused], (4, unit, unit)⟩
def leaf : Rule := ⟨[], (3, unit, unit)⟩

def plan : Plan
  | 0, _, _ => some ⟨rule, [], []⟩
  | 1, _, _ => some ⟨vacuous, [], []⟩
  | 2, _, _ => some ⟨leaf, [], []⟩
  | _ , _, _ => none

private theorem swap_open (a b : Nat) : rule.swap swap a b = rule := by
  simp only [rule, ScopedInst.swap, List.map_cons, List.map_nil, ScopedPrem.swap]
  congr
  funext x
  simp [branch, localJudgment, ScopedPrem.swap, swap, swapTerm, nameSwap_involutive]

private theorem swaps (a b : Nat) : ∀ r, rules plan r → rules plan (r.swap swap a b) := by
  intro r approved
  obtain ⟨index, q, v, production, loaded, rfl⟩ := approved
  match index with
  | 0 =>
      cases loaded
      change rules plan (rule.swap swap a b)
      rw [swap_open]
      exact ⟨0, q, v, ⟨rule, [], []⟩, rfl, rfl⟩
  | 1 =>
      cases loaded
      exact ⟨1, q, v, ⟨vacuous, [], []⟩, rfl, rfl⟩
  | 2 =>
      cases loaded
      exact ⟨2, q, v, ⟨leaf, [], []⟩, rfl, rfl⟩
  | _ + 3 => cases loaded

/-- The fixture opens its binder at an empty root context. The source
    clause supplies the swap law for its particular bound body. -/
private theorem emptyScopeLicence (Γ : Context) (p : Nat → ScopedPrem Nat Judgment)
    (inside : ∀ x, OpeningLicence (rules plan) (fun Γ _ _ => Γ.isEmpty) [] (p x))
    (permuted : ∀ a b, (p a).swap swap a b = p b) :
    OpeningLicence (rules plan) (fun Γ _ _ => Γ.isEmpty) Γ (.all p) := by
  intro name empty
  have contextEmpty : Γ = [] := by simpa using empty
  subst Γ
  exact ⟨inside name, SPremDerivable.all_of_fresh swaps (F := [])
    (fun x _ => ⟨rfl, permuted name x⟩)⟩

def certifiedOpenings : FreshChecks plan where
  allowed := fun Γ _ _ => Γ.isEmpty
  licensed := by
    intro index request _ _ loaded p inRule
    match index with
    | 0 =>
        cases loaded
        change p ∈ [ScopedPrem.all branch] at inRule
        simp only [List.mem_singleton] at inRule
        subst p
        exact emptyScopeLicence _ branch (fun _ => True.intro) (fun a b => by
          simp [branch, localJudgment, ScopedPrem.swap, swap, swapTerm, nameSwap])
    | 1 =>
        cases loaded
        change p ∈ [ScopedPrem.all unused] at inRule
        simp only [List.mem_singleton] at inRule
        subst p
        exact emptyScopeLicence _ unused (fun _ => True.intro) (fun _ _ => rfl)
    | 2 => cases loaded; cases inRule
    | _ + 3 => cases loaded

def checkReport (report : Report) : Bool :=
  checkWith plan certifiedOpenings.allowed report

private def witness (name : Nat) (openings : List Nat) : Report :=
  ⟨([], 2, unit),
    [⟨.inl 7, [(7, localJudgment name)], localJudgment name, [], [], [], []⟩,
     ⟨.inr 0, [], (2, unit, unit), [1], [], [], openings⟩], [2]⟩

example : checkReport (witness 13 [13]) = true := rfl

example : checkReport (witness 13 []) = false := rfl

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.FreshReceiptControls
