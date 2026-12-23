module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyHeader

/-!
# Shared parameters of an indexed declaration

A type may be followed by a family over it. A slot identifies its
declaration position, not any other parameter of the same kind.
Header reassembly retains the original domain at each binder.
-/
@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource

variable {p n k m : ℕ}

inductive Block : ℕ → ℕ → Type
  | endAt {n : ℕ} : Block n 0
  | bind {n k : ℕ} (a : Term n) (rest : Block (n+1) k) : Block n (k+1)

def Block.wrap : {n k : ℕ} → Block n k → Term (k+n) → Term n
  | n,0,.endAt,t => move (Nat.zero_add n) t
  | n,k+1,.bind a r,t => .pi a (r.wrap (move (shift k n) t))

def separate : (k : ℕ) → {n : ℕ} → Term n → Option (Block n k × Term (k+n))
  | 0,n,t => some ⟨.endAt,move (Nat.zero_add n).symm t⟩
  | k+1,n,.pi a t => do
    let r ← separate k t
    return (.bind a r.1,move (shift k n).symm r.2)
  | _+1,_,_ => none

theorem separate_wrap (b : Block n k) (t : Term (k+n)) :
    separate k (b.wrap t) = some (b,t) := by
  induction b with
  | endAt => simp [Block.wrap,separate,back]
  | bind _ _ ih => simp [Block.wrap,separate,ih,back]

theorem written_block {b : Block n k × Term (k+n)} {x : Term n}
    (ok : separate k x = some b) : b.1.wrap b.2 = x := by
  induction k generalizing n with
  | zero => rw [separate] at ok; cases ok; simp [Block.wrap,back]
  | succ k ih =>
    cases x <;> try contradiction
    rw [separate] at ok
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨r,h,rfl⟩ := ok
    simp [Block.wrap,back,ih h]

/-- A unary type family can depend only on a previously declared
ordinary parameter. Positions in the table are in declaration order. -/
abbrev Roles (p : ℕ) := Fin p → Option (Fin p)

def Roles.context (r : Roles p) : Context p p := fun i =>
  match r i.rev with
  | none => .parameter i.rev
  | some j => .family i.rev j

def Roles.Valid (r : Roles p) : Prop :=
  ∀ i j, r i = some j → j.val < i.val ∧ r j = none

def param (i : Fin p) : Term i.val → Option (Option (Fin p))
  | .head 0 => some none
  | .pi (.var j) (.head 0) =>
    let k : Fin p := ⟨j.rev.val,Nat.lt_trans j.rev.isLt i.isLt⟩
    some (some k)
  | _ => none

def Block.lookup : {n k : ℕ} → Block n k → (i : Fin k) → Term (n + i.val)
  | _,_,.endAt,i => nomatch i
  | _,_,.bind a _,⟨0,_⟩ => a
  | n,_,.bind _ r,⟨j+1,h⟩ => move (Nat.succ_add n j) (r.lookup ⟨j,Nat.lt_of_succ_lt_succ h⟩)

def Block.read (h : Block 0 p) (i : Fin p) :=
  param i (move (Nat.zero_add i.val) (h.lookup i))

def Block.roles (h : Block 0 p) : Option (Roles p) :=
  if ok : ∀ i, (h.read i).isSome then
    let r : Roles p := fun i => (h.read i).get (ok i)
    if ∀ i j, r i = some j → j.val < i.val ∧ r j = none then some r else none
  else none

theorem Block.read_iff {h : Block 0 p} {r : Roles p} :
    h.roles = some r ↔ Roles.Valid r ∧ ∀ i, h.read i = some (r i) := by
  unfold Block.roles
  split
  · rename_i ok
    dsimp only
    split
    · rename_i good
      constructor
      · intro same
        cases same
        exact ⟨good,fun i => (Option.some_get _).symm⟩
      · rintro ⟨_,read⟩
        exact congrArg some (funext fun i => Option.some.inj
          ((Option.some_get (ok i)).trans (read i)))
    · rename_i invalid
      refine iff_of_false (by simp) ?_
      rintro ⟨valid,read⟩
      have agree (i) := Option.some.inj ((Option.some_get (ok i)).trans (read i))
      exact invalid fun i j h => by rw [agree] at h; rw [agree]; exact valid i j h
  · rename_i bad
    exact iff_of_false (by simp) fun h => bad fun i => by rw [h.2]; rfl

structure Header (p : ℕ) where
  block : Block 0 p
  roles : Roles p
  result : Telescope roles.context

def Header.level (h : Header p) := h.result.level

def Header.axes (h : Header p) := h.result.axes

def Header.raw (h : Header p) : Term 0 :=
  h.block.wrap h.result.raw

def readKind (p : ℕ) (s : Term 0) : Option (Header p) := do
  let pair ← separate p s
  let roles ← pair.1.roles
  let result ← telescope roles.context pair.2
  return ⟨pair.1,roles,result⟩

theorem written_kind {s : Term 0} {h : Header p} :
    readKind p s = some h ↔ h.block.roles = some h.roles ∧ h.raw = s := by
  constructor
  · intro ok
    simp only [readKind,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨t,parsed,_,hr,level,hlevel,rfl⟩ := ok
    exact ⟨hr,by simp only [Header.raw,telescope_sound hlevel,written_block parsed]⟩
  · rintro ⟨roles,rfl⟩
    simp [readKind,Header.raw,separate_wrap,roles,telescope_exact]

def Permitted (h : Header p) (r : Row h.axes h.roles.context) : Prop :=
  r.storesCode = true → 0 < h.level

def readRow (family : DeclName) (h : Header p) (x : Term 0) :
    Option (Row h.axes h.roles.context) := do
  let pair ← separate p x
  let r ← row family h.axes h.roles.context pair.2
  if (r.storesCode = true → 0 < h.level) ∧ h.block.wrap pair.2 = x then some r else none

theorem written {family : DeclName} {s : Term 0} {h : Header p} {r : Row h.axes h.roles.context}
    (ok : readRow family h s = some r) :
    Permitted h r ∧ h.block.wrap (r.raw family) = s := by
  obtain ⟨_,_,u⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,found,ok⟩ := Option.bind_eq_some_iff.mp u
  split at ok
  · rename_i good
    cases ok
    rw [written_row found]
    exact good
  · contradiction

theorem written_roundtrip {family : DeclName}
    {h : Header p} {r : Row h.axes h.roles.context} {x : Term 0}
    (fresh : r.fresh family = true) (allowed : Permitted h r) (original : h.block.wrap (r.raw family) = x) :
    readRow family h x = some r := by
  subst x
  unfold Permitted at allowed
  simp [readRow,separate_wrap,read_row family r fresh]
  exact fun h => Nat.ne_of_gt (allowed h)

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource
