module

public import Mettapedia.Machines.BinderDemand

/-!
# Limited preparation of a substitution

The height limit counts constructors on an active path, independently
of the number of binders on any edge. A held subtree takes no rebuild
operation. The operation count here is before sharing equal subplans.

The unbounded binding-tree substitution remains available on failure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Plans

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

variable {H : Type}

mutual
  def operations : Plan H → Nat
    | .keep _ => 0
    | .argument _ _ => 1
    | .rebuild _ ps => fieldOps ps + 1
  def fieldOps : Parts H → Nat
    | .nil => 0
    | .cons _ p ps => operations p + fieldOps ps
end

mutual
  def height : Plan H → Nat
    | .keep _ | .argument _ _ => 0
    | .rebuild _ ps => fieldHeight ps + 1
  def fieldHeight : Parts H → Nat
    | .nil => 0
    | .cons _ p ps => max (height p) (fieldHeight ps)
end

mutual
  theorem active (depth : Nat) : ∀ t : Term H,
      operations (prepare depth t) ≤ Images.count t
    | .idx _ => by rw [prepare,Images.count]; split <;> simp [operations]
    | .node _ fs => by
      rw [prepare,Images.count]
      split
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (active_fields depth fs)
  theorem active_fields (depth : Nat) : ∀ fs : Fields H,
      fieldOps (prepareFields depth fs) ≤ Images.countFields fs
    | .nil => le_rfl
    | .cons n body rest =>
      Nat.add_le_add (active (depth+n) body) (active_fields depth rest)
end

/- Descend only while there is space. The support test is made
before consuming a level of the path budget. -/
mutual
  def limited (fuel d : Nat) : Term H → Option (Plan H)
    | .idx i => some (if i < d then .keep (.idx i) else .argument (i-d) d)
    | .node h fs =>
      if Term.Fields.supportedAt d fs then some (.keep (.node h fs)) else
      match fuel with
      | 0 => none
      | n+1 => (limitedFields n d fs).map (.rebuild h)
  def limitedFields (fuel d : Nat) : Fields H → Option (Parts H)
    | .nil => some .nil
    | .cons n body rest => do
      let p ← limited fuel (d+n) body
      let ps ← limitedFields fuel d rest
      return .cons n p ps
end

mutual
  theorem limit_eq (fuel d : Nat) : ∀ t : Term H,
      limited fuel d t =
        if height (prepare d t) ≤ fuel then some (prepare d t) else none
    | .idx i => by rw [limited,prepare]; split <;> simp [height]
    | .node h fs => by
      simp only [limited.eq_def,prepare]
      split
      · simp [height]
      · cases fuel with
        | zero => simp [height]
        | succ n => simp [limit_fields n d fs,height]
  theorem limit_fields (fuel d : Nat) : ∀ fs : Fields H,
      limitedFields fuel d fs =
        if fieldHeight (prepareFields d fs) ≤ fuel then some (prepareFields d fs) else none
    | .nil => by simp [limitedFields,prepareFields,fieldHeight]
    | .cons n t more => by
      simp only [limitedFields,prepareFields,fieldHeight,max_le_iff,
        limit_eq fuel (d+n) t,limit_fields fuel d more]
      split <;> split <;> simp_all
end

def admit (words stack d : Nat) (t : Term H) : Option (Plan H) := do
  let p ← limited stack d t
  if operations p ≤ words then some p else none

theorem admit_iff (words stack d : Nat) (t : Term H) (p : Plan H) :
    admit words stack d t = some p ↔
      p = prepare d t ∧ height p ≤ stack ∧ operations p ≤ words := by
  simp only [admit,limit_eq,Option.bind_eq_bind,Option.bind_eq_some_iff]
  split
  · next ok =>
    simp only [Option.some.injEq, exists_eq_left']
    by_cases enough : operations (prepare d t) ≤ words
    · simp [enough,eq_comm]; rintro rfl; exact ⟨ok,enough⟩
    · simp only [ite_eq_right enough,reduceCtorEq,false_iff]
      rintro ⟨rfl,_,small⟩
      exact enough small
  · next fail =>
    simp only [reduceCtorEq,false_and,exists_false,false_iff]
    rintro ⟨rfl,small,_⟩
    exact fail small

def choose (words stack d : Nat) (args : List (Term H)) (t : Term H) :=
  match admit words stack d t with
  | none => fill args d t
  | some p => (ReadOnlyQuery.run (slots args) (query args.length p)).answer

theorem choose_eq (words stack d : Nat) (args : List (Term H)) (t : Term H) :
    choose words stack d args t = fill args d t := by
  rw [choose]
  split
  · rfl
  · next p hit =>
    rw [((admit_iff _ _ _ _ _).mp hit).1,from_body]

namespace Controls

/-- An annotation in its own scope and a body under two binders. -/
def chain : Nat → Term Unit
  | 0 => .idx 0
  | n+1 => .node () (.cons 0 (chain n) (.cons 2 (.idx 1) .nil))

theorem chain_open (n : Nat) : Term.supportedAt 0 (chain n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chain,Term.supportedAt,Term.Fields.supportedAt,ih]

theorem chain_extent (n : Nat) :
    operations (prepare 0 (chain n)) = n + 1 ∧ height (prepare 0 (chain n)) = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp [chain,prepare,prepareFields,Term.Fields.supportedAt,chain_open,operations,
      fieldOps,height,fieldHeight,ih]

theorem boundary (n words stack : Nat) :
    admit words stack 0 (chain n) = some (prepare 0 (chain n)) ↔ n ≤ stack ∧ n+1 ≤ words := by
  rw [admit_iff,(chain_extent n).1,(chain_extent n).2]
  simp

end Controls
end Mettapedia.Machines.Delayed.BindingTrees.Plans
