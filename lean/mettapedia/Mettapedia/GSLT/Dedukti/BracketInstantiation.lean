module

public import Mettapedia.GSLT.Dedukti.BracketConditions

/-!
# From a successful guarded match to an instance of a declared equation

Only the ordinary variables consume positions in the final assignment.
At each guarded position the actual argument can differ from the
prescribed one. It need only be convertible to it after the earlier
arguments have been supplied. Subsequent brackets can depend on both
kinds of arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.BracketInstantiation

open Mettapedia.GSLT.LanguageDef LF BracketConditions

variable {θ : Theory} {σ τ ρ : Nat → Term} {xs : List Term}
  {R : RuleForm} {r : Match}

theorem under (closed : θ.ClosedBodies) (eq : ∀ i, Conv θ (σ i) (τ i)) :
    ∀ i, Conv θ (underBinder σ i) (underBinder τ i)
  | 0 => .refl _
  | i + 1 => Conv.lift closed (eq i) 1 0

/-- Conversion of assignments acts through all the binders of a term. -/
theorem pointwise (closed : θ.ClosedBodies) (eq : ∀ i, Conv θ (σ i) (τ i))
    (p : Term) : Conv θ (inst σ p) (inst τ p) := by
  induction p generalizing σ τ with
  | srt | con => exact .refl _
  | var i => simpa only [inst_var] using eq i
  | app _ _ f x => exact Conv.app (f eq) (x eq)
  | pi _ _ A B =>
    rw [inst_pi,inst_pi]
    exact Conv.pi (A eq) (B (under closed eq))
  | lam _ _ A b =>
    rw [inst_lam,inst_lam]
    exact Conv.lam (A eq) (b (under closed eq))

/-- The assignments for the actual variables, in binder order.
The length and order of the supplied list are checked by collect. -/
def bind : RuleForm → List Term → (Nat → Term) → Nat → Term
  | .variable rest, a :: tail, σ => bind rest tail (consAssignment a σ)
  | .guarded _ rest, _ :: tail, σ => bind rest tail σ
  | _,_,σ => σ

theorem pair (closed : θ.ClosedBodies) (matched : collect R σ xs = some r)
    (checks : r.permits θ) (agrees : ∀ i, Conv θ (σ i) (inst τ (ρ i))) :
    Conv θ r.left (inst (bind R xs τ) (R.ruleWith ρ).lhs) ∧
    Conv θ r.right (inst (bind R xs τ) (R.ruleWith ρ).rhs) := by
  induction R generalizing σ ρ τ xs r with
  | arrow l u =>
    cases xs with
    | cons => cases matched
    | nil =>
      simp only [collect,Option.some.injEq] at matched
      subst r
      simp only [RuleForm.ruleWith,bind,inst_inst]
      exact ⟨pointwise closed agrees l,pointwise closed agrees u⟩
  | «variable» R ih =>
    cases xs with
    | nil => cases matched
    | cons a xs =>
      refine ih (σ := consAssignment a σ) (τ := consAssignment a τ)
        (ρ := underBinder ρ) (xs := xs) matched checks ?_
      intro i
      have rewrite := congrFun (RuleForm.underBinder_eq (consAssignment a τ) ρ) i
      rw [rewrite]
      cases i with
      | zero => exact .refl _
      | succ i => exact agrees i
  | guarded p R ih =>
    cases xs with
    | nil => cases matched
    | cons a xs =>
      rw [collect,Option.map_eq_some_iff] at matched
      obtain ⟨next,ok,rfl⟩ := matched
      obtain ⟨here,rest⟩ := next.before_iff.mp checks
      refine ih (σ := consAssignment a σ) (τ := τ)
        (r := next) (ρ := consAssignment (inst ρ p) ρ) ok rest ?_
      intro i
      cases i with
      | zero =>
        change Conv θ a (inst τ (inst ρ p))
        rw [inst_inst]
        exact .trans _ _ _ here (pointwise closed agrees p)
      | succ i => exact agrees i

/-- The two matched sides need not themselves be a single root step. -/
theorem fires (closed : θ.ClosedBodies) (given : θ.rule R.toRule)
    (matched : collect R σ xs = some r) (checks : r.permits θ) :
    Conv θ r.left r.right := by
  obtain ⟨left,right⟩ := pair (τ := σ) (ρ := Term.var) closed matched checks
    (fun i => Conv.of_eq (inst_var σ i).symm)
  exact .trans _ _ _ left (.trans _ _ _ (Conv.rule given (bind R xs σ)) (.symm _ _ right))


/-- A prefix can be supplied before the remaining variables are known.
A bracket is checked in the assignment at that position, including
earlier brackets. -/
inductive Supplied (θ : Theory) :
    RuleForm → (Nat → Term) → List Term → RuleForm → (Nat → Term) → Prop where
  | start {R : RuleForm} {σ : Nat → Term} : Supplied θ R σ [] R σ
  | argument {R Q : RuleForm} {σ τ : Nat → Term} {xs : List Term} {a : Term} : Supplied θ R (consAssignment a σ) xs Q τ →
      Supplied θ (.variable R) σ (a :: xs) Q τ
  | bracket {R Q : RuleForm} {σ τ : Nat → Term} {xs : List Term} {a p : Term} : Conv θ a (inst σ p) →
      Supplied θ R (consAssignment a σ) xs Q τ →
      Supplied θ (.guarded p R) σ (a :: xs) Q τ

def Finished (θ : Theory) (R : RuleForm) (σ : Nat → Term)
    (xs : List Term) (s t : Term) : Prop :=
  ∃ r, collect R σ xs = some r ∧ r.permits θ ∧ r.left = s ∧ r.right = t

variable {Q U : RuleForm} {ys : List Term} {s t : Term}

theorem Supplied.append (left : Supplied θ R σ xs Q τ)
    (right : Supplied θ Q τ ys U ρ) : Supplied θ R σ (xs ++ ys) U ρ := by
  induction left with
  | start => exact right
  | argument _ ih => exact .argument (ih right)
  | bracket eq _ ih => exact .bracket eq (ih right)

theorem Supplied.remaining (given : Supplied θ R σ xs Q τ) :
    width R = xs.length + width Q := by
  induction given with
  | start => simp
  | argument _ ih | bracket _ _ ih => simp only [width,List.length_cons]; omega

theorem Supplied.resume (given : Supplied θ R σ xs Q τ) :
    Finished θ R σ (xs ++ ys) s t ↔ Finished θ Q τ ys s t := by
  induction given with
  | start => rfl
  | argument _ ih => exact ih
  | bracket eq _ ih =>
    refine Iff.trans ?_ ih
    simp only [Finished,List.cons_append,collect,Option.map_eq_some_iff]
    constructor
    · rintro ⟨_,⟨r,ok,rfl⟩,permits,h,k⟩
      exact ⟨r,ok,(r.before_iff.mp permits).2,h,k⟩
    · rintro ⟨r,ok,permits,h,k⟩
      exact ⟨_,⟨r,ok,rfl⟩,r.before_iff.mpr ⟨eq,permits⟩,h,k⟩

theorem split (done : Finished θ R σ (xs ++ ys) s t) :
    ∃ Q τ, Supplied θ R σ xs Q τ ∧ Finished θ Q τ ys s t := by
  induction xs generalizing R σ with
  | nil => exact ⟨_,_,.start,done⟩
  | cons a xs ih =>
    cases R with
    | arrow => obtain ⟨_,h,_⟩ := done; cases h
    | «variable» Q =>
      obtain ⟨_,_,pre,last⟩ := ih (R := Q) (σ := consAssignment a σ) done
      exact ⟨_,_,.argument pre,last⟩
    | guarded p Q =>
      obtain ⟨r,found,permitted,h,k⟩ := done
      rw [List.cons_append,collect,Option.map_eq_some_iff] at found
      obtain ⟨m,hit,rfl⟩ := found
      obtain ⟨guard,rest⟩ := m.before_iff.mp permitted
      obtain ⟨_,_,pre,last⟩ := ih (R := Q) (σ := consAssignment a σ) ⟨m,hit,rest,h,k⟩
      exact ⟨_,_,.bracket guard pre,last⟩

/-- A missing early equality cannot be supplied by a later choice. -/
theorem incompatible {p a : Term} (bad : ¬ Conv θ a (inst σ p)) :
    ¬ Finished θ (.guarded p R) σ (a :: xs) s t := by
  rintro ⟨r,hit,permits,_⟩
  rw [collect,Option.map_eq_some_iff] at hit
  obtain ⟨m,_,rfl⟩ := hit
  exact bad (m.before_iff.mp permits).1

theorem dependent {a b d : Term} :
    let R := RuleForm.variable (.guarded (.var 0)
      (.guarded (.app (.con "G") (.var 0)) (.arrow (.var 0) (.var 2))))
    Finished θ R Term.var [a,b,d] d a ↔ Conv θ b a ∧ Conv θ d (.app (.con "G") b) := by
  simp [Finished,collect,consAssignment,Match.before,Match.permits]
  constructor
  · intro h
    exact ⟨h _ _ (.inl ⟨rfl,rfl⟩),h _ _ (.inr ⟨rfl,rfl⟩)⟩
  · rintro ⟨left,right⟩ _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact left
    · exact right

end Mettapedia.GSLT.Dedukti.BracketInstantiation
