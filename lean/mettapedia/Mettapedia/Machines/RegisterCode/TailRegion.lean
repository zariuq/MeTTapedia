module

public import Mettapedia.Machines.RegisterCodeRefinement

/-!
# Reusing an activation across tail calls

The input is the structured register code of the ordinary equation
lowering. A branch or a binding may contain work before a tail call.
Control can transfer directly to the next equation if no call on any
admitted path needs a return address. The transfer captures all actual
arguments before the next head writes any register.

Each operation delegates to the existing register executor. The new
observations are a transfer with its live frame, and the number of
instructions visited, counting the branch and only the arm taken.
One visit is an abstract instruction, whose primitive or matcher may
itself have a nonconstant cost.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RegisterCode.TailRegion

variable {V L O P H : Type}

abbrev Body (L O P H : Type) := List (Instr L O P H)

mutual
def direct : Instr L O P H → Bool
  | .call .. => false
  | .ite _ y n | .iteOp _ _ y n => ready y && ready n
  | _ => true

def ready : Body L O P H → Bool
  | [] => true
  | i :: rest => direct i && ready rest
end

inductive Exit (V H : Type) where
  | ordinary (result : Outcome V)
  | transfer (head : H) (actuals : List V) (frame : Regs V)

abbrev Run (V H : Type) := Option (Exit V H) × Nat

def charge (run : Run V H) : Run V H := (run.1, run.2 + 1)

def follow (run : Run V H) (k : Regs V → Run V H) : Run V H :=
  match run.1 with
  | some (.ordinary (.next r)) => let t := k r; (t.1,run.2+t.2)
  | _ => run

def branch (condition : Option Bool) (yes no : Regs V → Run V H) (r : Regs V) : Run V H :=
  match condition with
  | some true => charge (yes r)
  | some false => charge (no r)
  | none => (none,1)

variable (S : Sem V L O P H)

mutual
def issue : Instr L O P H → Regs V → Run V H
  | .tailCall h args, r => ((readAll S r args).map (fun vs => .transfer h vs r),1)
  | .ite a y n, r =>
      branch ((read S r a).bind S.truth) (walk y) (walk n) r
  | .iteOp o args y n, r =>
      branch (((readAll S r args).bind (S.op o)).bind S.truth) (walk y) (walk n) r
  | i, r => ((step S (fun _ _ => none) i r).map .ordinary,1)

def walk : Body L O P H → Regs V → Run V H
  | [], r => (some (.ordinary (.next r)),0)
  | i :: rest, r => follow (issue i r) (walk rest)
end

variable (ans : H → List V → Option V)

/-- A transfer is observed at a call boundary by answering the callee. -/
def resolve : Option (Exit V H) → Option (Outcome V)
  | none => none
  | some (.ordinary r) => some r
  | some (.transfer h vs _) => (ans h vs).map .ret

theorem resolve_follow (run : Run V H) (k : Regs V → Run V H) :
    resolve ans (follow run k).1 =
      andThen (resolve ans run.1) (fun r => resolve ans (k r).1) := by
  obtain ⟨_|o,n⟩ := run
  · rfl
  cases o with
  | ordinary o => cases o <;> rfl
  | transfer h vs r => simp only [follow,resolve]; cases ans h vs <;> rfl

mutual
theorem issue_eq : ∀ i : Instr L O P H, direct i = true → ∀ r,
    resolve ans (issue S i r).1 = step S ans i r
  | .tailCall h args, _, r => by
    rw [issue,step]; cases readAll S r args <;> rfl
  | .ite a y n, ok, r => by
    simp only [direct,Bool.and_eq_true] at ok
    rw [issue,step]
    cases read S r a with
    | none => rfl
    | some v =>
      cases c : S.truth v with
      | none => simp [c,branch,resolve]
      | some b =>
        cases b
        · simpa only [Option.bind_some,c,branch,charge,Bool.false_eq_true,↓reduceIte]
            using walk_eq n ok.2 r
        · simpa only [Option.bind_some,c,branch,charge,↓reduceIte] using walk_eq y ok.1 r
  | .iteOp o args y n, ok, r => by
    simp only [direct,Bool.and_eq_true] at ok
    rw [issue,step]
    cases readAll S r args with
    | none => rfl
    | some vs =>
      simp only [Option.bind_some]
      cases S.op o vs with
      | none => rfl
      | some v =>
        cases c : S.truth v with
        | none => simp [c,branch,resolve]
        | some b =>
          cases b
          · simpa only [Option.bind_some,c,branch,charge,Bool.false_eq_true,↓reduceIte]
              using walk_eq n ok.2 r
          · simpa only [Option.bind_some,c,branch,charge,↓reduceIte] using walk_eq y ok.1 r
  | .call .., bad, _ => by cases bad
  | .move .., _, r | .op .., _, r | .opRet .., _, r | .bind .., _, r | .ret .., _, r => by
    rw [issue] <;> try solve | intros; contradiction
    generalize h : step S (fun _ _ => none) _ r = x
    cases x <;> exact h.symm

theorem walk_eq : ∀ body : Body L O P H, ready body = true → ∀ r,
    resolve ans (walk S body r).1 = exec S ans body r
  | [], _, _ => rfl
  | i::rest, ok, r => by
    simp only [ready,Bool.and_eq_true] at ok
    rw [walk,resolve_follow,issue_eq i ok.1,exec]
    exact congrArg (andThen _) (funext (walk_eq rest ok.2))
end

/-! The sum over consecutive instructions is conservative if the first
instruction can already return. Branches cost the maximum of their two
arms, regardless of how many paths the tree contains. -/
mutual
def spanOf : Instr L O P H → Nat
  | .ite _ y n | .iteOp _ _ y n => max (span y) (span n) + 1
  | _ => 1

def span : Body L O P H → Nat
  | [] => 0
  | i::rest => spanOf i + span rest
end

private theorem branch_le {test : Option Bool} {y n : Regs V → Run V H} {r : Regs V}
    {a b : Nat} (left : (y r).2 ≤ a) (right : (n r).2 ≤ b) :
    (branch test y n r).2 ≤ max a b + 1 := by
  cases test with
  | none => exact Nat.le_add_left _ _
  | some t => cases t <;> simp only [branch,charge] <;> omega

private theorem follow_le {x : Run V H} {f : Regs V → Run V H} {a b : Nat}
    (hi : x.2 ≤ a) (tail : ∀ r, (f r).2 ≤ b) :
    (follow x f).2 ≤ a + b := by
  unfold follow
  split
  · exact Nat.add_le_add hi (tail _)
  · exact hi.trans (Nat.le_add_right _ _)

mutual
theorem issue_le : ∀ (i : Instr L O P H) (r : Regs V), (issue S i r).2 ≤ spanOf i
  | .ite _ y n, r | .iteOp _ _ y n, r => by
    rw [issue,spanOf]
    exact branch_le (walk_le y r) (walk_le n r)
  | .call .., _ | .tailCall .., _ | .bind .., _ | .op .., _ | .opRet .., _
  | .move .., _ | .ret .., _ => by
    rw [issue,spanOf] <;> (intros; contradiction)

theorem walk_le : ∀ (body : Body L O P H) (r : Regs V), (walk S body r).2 ≤ span body
  | [], _ => le_rfl
  | i :: rest, r => by
    rw [walk,span]
    exact follow_le (issue_le i r) (walk_le rest)
end

end Mettapedia.Machines.RegisterCode.TailRegion
