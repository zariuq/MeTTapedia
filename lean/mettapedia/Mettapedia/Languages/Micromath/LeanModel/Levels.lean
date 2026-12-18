module

public import Mettapedia.Languages.Micromath.LeanModel.Rules
public import Mettapedia.Languages.MM0.LeanLogic.Universe

/-!
# Level facts, one law instance per rule of the level calculus

A level denotes a natural number of the set library. `LeanLogic.Universe.prove`
decides the equivalence of two levels by cases: each parameter is zero or the
successor of its residual (the union of its members), every `imax` is resolved
in each case, and the two resulting max/successor expressions are compared by
the order rules in both directions. `eqProof` follows the same recursion and
proves `⟦a⟧ = ⟦b⟧` under a guard that makes the parameters natural numbers, one
level law per rule: the case split (`lvl-fork`), the branch rules (the
successor, max and imax laws, with the positivity and vanishing facts that
decide each `imax`), and the order rules (`lvl-le-*`), joined by antisymmetry.
`leProof` proves `⟦a⟧ ⊆ ⟦b⟧` with one direction of the order. Both follow the
producer's search, so they succeed wherever it does; a failed search is
inconclusive and the caller declines.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Micromath.LeanModel

open Terms Term Templates Lean4Lean

/-! ## Level terms -/

section Terms
variable (V : Vocab)

/-- `a` is not zero. -/
abbrev nonzeroT (a : Term) : Term := notT V (equ V a (falsity V))

/-- The term of a level over the terms of the parameters; a parameter out of
range reads as zero. -/
def lvlT (ps : List Term) : VLevel → Term
  | .zero => falsity V
  | .succ l => succT V (lvlT ps l)
  | .max a b => joinT V (lvlT ps a) (lvlT ps b)
  | .imax a b => imaxT V (lvlT ps a) (lvlT ps b)
  | .param i => ps.getD i (falsity V)

/-- The term of a branch result: a parameter reads as its residual, the union
of its members. -/
def lvlR (ps : List Term) : VLevel → Term
  | .zero => falsity V
  | .succ l => succT V (lvlR ps l)
  | .max a b => joinT V (lvlR ps a) (lvlR ps b)
  | .imax a b => imaxT V (lvlR ps a) (lvlR ps b)
  | .param i => predT V (ps.getD i (falsity V))

end Terms

/-- Structural equality of levels. -/
def levelEq : VLevel → VLevel → Bool
  | .zero, .zero => true
  | .succ a, .succ b => levelEq a b
  | .max a b, .max c d => levelEq a c && levelEq b d
  | .imax a b, .imax c d => levelEq a c && levelEq b d
  | .param i, .param j => i == j
  | _, _ => false

theorem levelEq_eq : {a b : VLevel} → levelEq a b = true → a = b
  | .zero, .zero, _ => rfl
  | .succ a, .succ b, h => by simp only [levelEq] at h; rw [levelEq_eq h]
  | .max a b, .max c d, h => by
    simp only [levelEq, Bool.and_eq_true] at h; rw [levelEq_eq h.1, levelEq_eq h.2]
  | .imax a b, .imax c d, h => by
    simp only [levelEq, Bool.and_eq_true] at h; rw [levelEq_eq h.1, levelEq_eq h.2]
  | .param i, .param j, h => by simp only [levelEq, beq_iff_eq] at h; rw [h]
  | .zero, .succ _, h | .zero, .max _ _, h | .zero, .imax _ _, h | .zero, .param _, h => by simp [levelEq] at h
  | .succ _, .zero, h | .succ _, .max _ _, h | .succ _, .imax _ _, h | .succ _, .param _, h => by simp [levelEq] at h
  | .max _ _, .zero, h | .max _ _, .succ _, h | .max _ _, .imax _ _, h | .max _ _, .param _, h => by simp [levelEq] at h
  | .imax _ _, .zero, h | .imax _ _, .succ _, h | .imax _ _, .max _ _, h | .imax _ _, .param _, h => by
    simp [levelEq] at h
  | .param _, .zero, h | .param _, .succ _, h | .param _, .max _ _, h | .param _, .imax _ _, h => by simp [levelEq] at h

/-- A translated level is the total translation. -/
theorem trLevel_some (V : Vocab) (ps : List Term) :
    (l : VLevel) → {t : Term} → trLevel V ps l = some t → t = lvlT V ps l
  | .zero, _, h => by simp [trLevel] at h; exact h.symm
  | .succ l, _, h => by
    cases e : trLevel V ps l with
    | none => simp [trLevel, e] at h
    | some u => simp [trLevel, e] at h; subst h; simp [lvlT, trLevel_some V ps l e]
  | .max a b, _, h => by
    cases ea : trLevel V ps a with
    | none => simp [trLevel, ea] at h
    | some u =>
      cases eb : trLevel V ps b with
      | none => simp [trLevel, ea, eb] at h
      | some w => simp [trLevel, ea, eb] at h; subst h; simp [lvlT, trLevel_some V ps a ea, trLevel_some V ps b eb]
  | .imax a b, _, h => by
    cases ea : trLevel V ps a with
    | none => simp [trLevel, ea] at h
    | some u =>
      cases eb : trLevel V ps b with
      | none => simp [trLevel, ea, eb] at h
      | some w => simp [trLevel, ea, eb] at h; subst h; simp [lvlT, trLevel_some V ps a ea, trLevel_some V ps b eb]
  | .param i, _, h => by
    simp only [trLevel] at h
    simp [lvlT, List.getD, h]

/-- A well-formed level translates. -/
theorem trLevel_of_wf (V : Vocab) (ps : List Term) : (l : VLevel) → l.WF ps.length → trLevel V ps l = some (lvlT V ps l)
  | .zero, _ => rfl
  | .succ l, h => by simp [trLevel, lvlT, trLevel_of_wf V ps l h]
  | .max a b, h => by
    simp only [VLevel.WF] at h; simp [trLevel, lvlT, trLevel_of_wf V ps a h.1, trLevel_of_wf V ps b h.2]
  | .imax a b, h => by
    simp only [VLevel.WF] at h; simp [trLevel, lvlT, trLevel_of_wf V ps a h.1, trLevel_of_wf V ps b h.2]
  | .param i, h => by
    simp only [VLevel.WF] at h; simp [trLevel, lvlT, List.getD, List.getElem?_eq_getElem h]

namespace Library

variable {base : Facts} (L : Library base) (Lv : LevelLaws base L.K)

/-! ## One instance per law -/

section Instances

/-- A guard gives itself. -/
def impReflAt (g : Term) : L.Truth (imp L.K.V g g) := L.K.truthAt Lv.impRefl (Args.ofList 1 [g])

/-- The first part of a conjunction of guards. -/
def andHeadAt (h g : Term) : L.Truth (imp L.K.V (conj L.K.V h g) h) := L.K.truthAt Lv.andHead (Args.ofList 2 [h, g])

/-- A consequence of a guard is a consequence of a stronger guard. -/
def weakenAt {g φ : Term} (h : Term) (p : L.Truth (imp L.K.V g φ)) : L.Truth (imp L.K.V (conj L.K.V h g) φ) :=
  L.mp (L.K.truthAt L.weakenGuard (Args.ofList 3 [h, g, φ])) p

def natZeroAt (g : Term) : L.Truth (imp L.K.V g (natT L.K.V (falsity L.K.V))) :=
  L.K.truthAt Lv.natZero (Args.ofList 1 [g])

def natSuccAt {g a : Term} (h : L.Truth (imp L.K.V g (natT L.K.V a))) :
    L.Truth (imp L.K.V g (natT L.K.V (succT L.K.V a))) :=
  L.mp (L.K.truthAt Lv.natSucc (Args.ofList 2 [g, a])) h

def natJoinAt {g a b : Term} (ha : L.Truth (imp L.K.V g (natT L.K.V a))) (hb : L.Truth (imp L.K.V g (natT L.K.V b))) :
    L.Truth (imp L.K.V g (natT L.K.V (joinT L.K.V a b))) :=
  L.mp (L.mp (L.K.truthAt Lv.natJoin (Args.ofList 3 [g, a, b])) ha) hb

def natImaxAt {g a b : Term} (ha : L.Truth (imp L.K.V g (natT L.K.V a))) (hb : L.Truth (imp L.K.V g (natT L.K.V b))) :
    L.Truth (imp L.K.V g (natT L.K.V (imaxT L.K.V a b))) :=
  L.mp (L.mp (L.K.truthAt Lv.natImax (Args.ofList 3 [g, a, b])) ha) hb

def natPredAt {g a : Term} (h : L.Truth (imp L.K.V g (natT L.K.V a))) :
    L.Truth (imp L.K.V g (natT L.K.V (predT L.K.V a))) :=
  L.mp (L.K.truthAt Lv.natPred (Args.ofList 2 [g, a])) h

/-- A level is zero or the successor of its residual: a goal holds if it holds
in both cases. -/
def forkAt {g a p : Term} (hn : L.Truth (imp L.K.V g (natT L.K.V a)))
    (h0 : L.Truth (imp L.K.V (conj L.K.V (equ L.K.V a (falsity L.K.V)) g) p))
    (h1 : L.Truth (imp L.K.V (conj L.K.V (equ L.K.V a (succT L.K.V (predT L.K.V a))) g) p)) :
    L.Truth (imp L.K.V g p) :=
  L.mp (L.mp (L.mp (L.K.truthAt Lv.fork (Args.ofList 3 [g, a, p])) hn) h0) h1

def succNeAt (g a : Term) : L.Truth (imp L.K.V g (nonzeroT L.K.V (succT L.K.V a))) :=
  L.K.truthAt Lv.succNe (Args.ofList 2 [g, a])

def joinNeLAt {g a : Term} (b : Term) (h : L.Truth (imp L.K.V g (nonzeroT L.K.V a))) :
    L.Truth (imp L.K.V g (nonzeroT L.K.V (joinT L.K.V a b))) :=
  L.mp (L.K.truthAt Lv.joinNeL (Args.ofList 3 [g, a, b])) h

def joinNeRAt {g b : Term} (a : Term) (h : L.Truth (imp L.K.V g (nonzeroT L.K.V b))) :
    L.Truth (imp L.K.V g (nonzeroT L.K.V (joinT L.K.V a b))) :=
  L.mp (L.K.truthAt Lv.joinNeR (Args.ofList 3 [g, a, b])) h

def joinZeroAt {g a b : Term} (ha : L.Truth (readE L.K.V g a (falsity L.K.V))) (hb : L.Truth (readE L.K.V g b (falsity L.K.V))) :
    L.Truth (readE L.K.V g (joinT L.K.V a b) (falsity L.K.V)) :=
  L.mp (L.mp (L.K.truthAt Lv.joinZero (Args.ofList 3 [g, a, b])) ha) hb

def succJoinAt {g a b : Term} (ha : L.Truth (imp L.K.V g (natT L.K.V a))) (hb : L.Truth (imp L.K.V g (natT L.K.V b))) :
    L.Truth (readE L.K.V g (succT L.K.V (joinT L.K.V a b)) (joinT L.K.V (succT L.K.V a) (succT L.K.V b))) :=
  L.mp (L.mp (L.K.truthAt Lv.succJoin (Args.ofList 3 [g, a, b])) ha) hb

def imaxZeroAt {g b : Term} (a : Term) (h : L.Truth (readE L.K.V g b (falsity L.K.V))) :
    L.Truth (readE L.K.V g (imaxT L.K.V a b) (falsity L.K.V)) :=
  L.mp (L.K.truthAt Lv.imaxZero (Args.ofList 3 [g, a, b])) h

def imaxPosAt {g b : Term} (a : Term) (h : L.Truth (imp L.K.V g (nonzeroT L.K.V b))) :
    L.Truth (readE L.K.V g (imaxT L.K.V a b) (joinT L.K.V a b)) :=
  L.mp (L.K.truthAt Lv.imaxPos (Args.ofList 3 [g, a, b])) h

def leBaseAt (g a : Term) : L.Truth (imp L.K.V g (subsetT L.K.V (falsity L.K.V) a)) :=
  L.K.truthAt Lv.leBase (Args.ofList 2 [g, a])

def leReflAt (g a : Term) : L.Truth (imp L.K.V g (subsetT L.K.V a a)) :=
  L.K.truthAt Lv.leRefl (Args.ofList 2 [g, a])

def leSuccAt {g a b : Term} (ha : L.Truth (imp L.K.V g (natT L.K.V a))) (hb : L.Truth (imp L.K.V g (natT L.K.V b)))
    (h : L.Truth (imp L.K.V g (subsetT L.K.V a b))) :
    L.Truth (imp L.K.V g (subsetT L.K.V (succT L.K.V a) (succT L.K.V b))) :=
  L.mp (L.mp (L.mp (L.K.truthAt Lv.leSucc (Args.ofList 3 [g, a, b])) ha) hb) h

def leRaiseAt {g a b : Term} (h : L.Truth (imp L.K.V g (subsetT L.K.V a b))) :
    L.Truth (imp L.K.V g (subsetT L.K.V a (succT L.K.V b))) :=
  L.mp (L.K.truthAt Lv.leRaise (Args.ofList 3 [g, a, b])) h

def leJoinAt {g a b c : Term} (h1 : L.Truth (imp L.K.V g (subsetT L.K.V a c)))
    (h2 : L.Truth (imp L.K.V g (subsetT L.K.V b c))) : L.Truth (imp L.K.V g (subsetT L.K.V (joinT L.K.V a b) c)) :=
  L.mp (L.mp (L.K.truthAt Lv.leJoin (Args.ofList 4 [g, a, b, c])) h1) h2

def leLeftAt {g a b : Term} (c : Term) (h : L.Truth (imp L.K.V g (subsetT L.K.V a b))) :
    L.Truth (imp L.K.V g (subsetT L.K.V a (joinT L.K.V b c))) :=
  L.mp (L.K.truthAt Lv.leLeft (Args.ofList 4 [g, a, b, c])) h

def leRightAt {g a c : Term} (b : Term) (h : L.Truth (imp L.K.V g (subsetT L.K.V a c))) :
    L.Truth (imp L.K.V g (subsetT L.K.V a (joinT L.K.V b c))) :=
  L.mp (L.K.truthAt Lv.leRight (Args.ofList 4 [g, a, b, c])) h

def antisymAt {g a b : Term} (h1 : L.Truth (imp L.K.V g (subsetT L.K.V a b)))
    (h2 : L.Truth (imp L.K.V g (subsetT L.K.V b a))) : L.Truth (readE L.K.V g a b) :=
  L.mp (L.mp (L.K.truthAt Lv.antisym (Args.ofList 3 [g, a, b])) h1) h2

def leMemAt {g a b : Term} (ha : L.Truth (imp L.K.V g (natT L.K.V a))) (hb : L.Truth (imp L.K.V g (natT L.K.V b)))
    (h : L.Truth (imp L.K.V g (subsetT L.K.V (succT L.K.V a) b))) : L.Truth (imp L.K.V g (mem L.K.V a b)) :=
  L.mp (L.mp (L.mp (L.K.truthAt Lv.leMem (Args.ofList 3 [g, a, b])) ha) hb) h

def leRewriteAt {g a a' b b' : Term} (e1 : L.Truth (readE L.K.V g a a')) (e2 : L.Truth (readE L.K.V g b b'))
    (h : L.Truth (imp L.K.V g (subsetT L.K.V a b))) : L.Truth (imp L.K.V g (subsetT L.K.V a' b')) :=
  L.mp (L.mp (L.mp (L.K.truthAt Lv.leRewrite (Args.ofList 5 [g, a, a', b, b'])) e1) e2) h

def congSuccAt {g a b : Term} (e : L.Truth (readE L.K.V g a b)) : L.Truth (readE L.K.V g (succT L.K.V a) (succT L.K.V b)) :=
  L.mp (L.K.truthAt Lv.congSucc (Args.ofList 3 [g, a, b])) e

def congJoinAt {g a a' b b' : Term} (ea : L.Truth (readE L.K.V g a a')) (eb : L.Truth (readE L.K.V g b b')) :
    L.Truth (readE L.K.V g (joinT L.K.V a b) (joinT L.K.V a' b')) :=
  L.mp (L.mp (L.K.truthAt Lv.congJoin (Args.ofList 5 [g, a, a', b, b'])) ea) eb

def congImaxAt {g a a' b b' : Term} (ea : L.Truth (readE L.K.V g a a')) (eb : L.Truth (readE L.K.V g b b')) :
    L.Truth (readE L.K.V g (imaxT L.K.V a b) (imaxT L.K.V a' b')) :=
  L.mp (L.mp (L.K.truthAt Lv.congImax (Args.ofList 5 [g, a, a', b, b'])) ea) eb

end Instances

/-! ## The level calculus -/

section Calculus

variable (ps : List Term)

/-- What a branch knows about parameter `i`: it is natural, and, once the
case split has decided it, zero or the successor of its residual. -/
structure ParamFacts (g : Term) (i : Nat) where
  nat : L.Truth (imp L.K.V g (natT L.K.V (ps.getD i (falsity L.K.V))))
  decided : Option ((on : Bool) × L.Truth (readE L.K.V g (ps.getD i (falsity L.K.V))
    (if on then succT L.K.V (predT L.K.V (ps.getD i (falsity L.K.V))) else falsity L.K.V)))

/-- The facts of every parameter under a stronger guard. -/
def ParamFacts.weaken {g : Term} {i : Nat} (h : Term) (f : ParamFacts L ps g i) : ParamFacts L ps (conj L.K.V h g) i :=
  ⟨L.weakenAt h f.nat, f.decided.map fun ⟨on, e⟩ => ⟨on, L.weakenAt h e⟩⟩

/-- The sign of a residual term: positive, or zero. -/
abbrev Sign (g t : Term) : Type :=
  L.Truth (imp L.K.V g (nonzeroT L.K.V t)) ⊕ L.Truth (readE L.K.V g t (falsity L.K.V))

/-- A branch of a level (`Universe.branch`): the imax-free result, the equation
from the level's term to the result's residual term, and the result's sign. -/
structure Branch (g : Term) (a : VLevel) where
  x : VLevel
  eq : L.Truth (readE L.K.V g (lvlT L.K.V ps a) (lvlR L.K.V ps x))
  sign : L.Sign g (lvlR L.K.V ps x)

variable {ps}

/-- A residual is natural. -/
def natR (g : Term) (facts : (i : Nat) → Option (ParamFacts L ps g i)) :
    (x : VLevel) → Option (L.Truth (imp L.K.V g (natT L.K.V (lvlR L.K.V ps x))))
  | .zero => some (L.natZeroAt Lv g)
  | .succ x => (natR g facts x).map (L.natSuccAt Lv)
  | .max a b => do return L.natJoinAt Lv (← natR g facts a) (← natR g facts b)
  | .imax a b => do return L.natImaxAt Lv (← natR g facts a) (← natR g facts b)
  | .param i => (facts i).map fun f => L.natPredAt Lv f.nat

/-- A level is natural. -/
def natL (g : Term) (facts : (i : Nat) → Option (ParamFacts L ps g i)) :
    (x : VLevel) → Option (L.Truth (imp L.K.V g (natT L.K.V (lvlT L.K.V ps x))))
  | .zero => some (L.natZeroAt Lv g)
  | .succ x => (natL g facts x).map (L.natSuccAt Lv)
  | .max a b => do return L.natJoinAt Lv (← natL g facts a) (← natL g facts b)
  | .imax a b => do return L.natImaxAt Lv (← natL g facts a) (← natL g facts b)
  | .param i => (facts i).map (·.nat)

/-- The sign of a max (`Universe.combine`). -/
def combineSign {g x y : Term} : L.Sign g x → L.Sign g y → L.Sign g (joinT L.K.V x y)
  | .inl px, _ => .inl (L.joinNeLAt Lv y px)
  | .inr _, .inl py => .inl (L.joinNeRAt Lv x py)
  | .inr vx, .inr vy => .inr (L.joinZeroAt Lv vx vy)

/-- `succ ⟦x⟧ = ⟦raiseLevel x⟧`, which is positive (`Universe.raiseProof`). -/
def raise (g : Term) (facts : (i : Nat) → Option (ParamFacts L ps g i)) :
    (x : VLevel) → Option (L.Truth (readE L.K.V g (succT L.K.V (lvlR L.K.V ps x))
      (lvlR L.K.V ps (Mettapedia.Languages.MM0.LeanLogic.Universe.raiseLevel x))) ×
      L.Truth (imp L.K.V g (nonzeroT L.K.V (lvlR L.K.V ps (Mettapedia.Languages.MM0.LeanLogic.Universe.raiseLevel x)))))
  | .max p q => do
    let (ep, sp) ← raise g facts p
    let (eq, _) ← raise g facts q
    let np ← L.natR Lv g facts p
    let nq ← L.natR Lv g facts q
    return (L.transEq (L.succJoinAt Lv np nq) (L.congJoinAt Lv ep eq), L.joinNeLAt Lv _ sp)
  | .zero => some (L.reflE g _, L.succNeAt Lv g _)
  | .succ _ => some (L.reflE g _, L.succNeAt Lv g _)
  | .imax _ _ => some (L.reflE g _, L.succNeAt Lv g _)
  | .param _ => some (L.reflE g _, L.succNeAt Lv g _)

def branch (g : Term) (facts : (i : Nat) → Option (ParamFacts L ps g i)) :
    (a : VLevel) → Option (Branch L ps g a)
  | .zero => some ⟨.zero, L.reflE g _, .inr (L.reflE g _)⟩
  | .param i => do
    let f ← facts i
    let ⟨on, e⟩ ← f.decided
    match on, e with
    | true, e => return ⟨.succ (.param i), e, .inl (L.succNeAt Lv g _)⟩
    | false, e => return ⟨.zero, e, .inr (L.reflE g _)⟩
  | .succ a => do
    let r ← branch g facts a
    let (e, s) ← L.raise Lv g facts r.x
    return ⟨Mettapedia.Languages.MM0.LeanLogic.Universe.raiseLevel r.x, L.transEq (L.congSuccAt Lv r.eq) e, .inl s⟩
  | .max a b => do
    let x ← branch g facts a
    let y ← branch g facts b
    return ⟨.max x.x y.x, L.congJoinAt Lv x.eq y.eq, L.combineSign Lv x.sign y.sign⟩
  | .imax a b => do
    let x ← branch g facts a
    let y ← branch g facts b
    match y.sign with
    | .inl py =>
      return ⟨.max x.x y.x, L.transEq (L.congImaxAt Lv x.eq y.eq) (L.imaxPosAt Lv _ py),
        L.combineSign Lv x.sign (.inl py)⟩
    | .inr vy =>
      return ⟨.zero, L.imaxZeroAt Lv _ (L.transEq y.eq vy), .inr (L.reflE g _)⟩

/-- The order of two imax-free results (`Universe.order`, with the same search). -/
def order (g : Term) (facts : (i : Nat) → Option (ParamFacts L ps g i)) :
    Nat → (x y : VLevel) → Option (L.Truth (imp L.K.V g (subsetT L.K.V (lvlR L.K.V ps x) (lvlR L.K.V ps y))))
  | 0, _, _ => none
  | _+1, .zero, _ => some (L.leBaseAt Lv g _)
  | _+1, .param i, .param j => if h : i = j then some (h ▸ L.leReflAt Lv g _) else none
  | n+1, .max a b, c => do return L.leJoinAt Lv (← order g facts n a c) (← order g facts n b c)
  | n+1, a, .max b c =>
    ((order g facts n a b).map (L.leLeftAt Lv _)) <|> ((order g facts n a c).map (L.leRightAt Lv _))
  | n+1, .succ a, .succ b => do
    let h ← order g facts n a b
    return L.leSuccAt Lv (← L.natR Lv g facts a) (← L.natR Lv g facts b) h
  | n+1, a, .succ b => (order g facts n a b).map (L.leRaiseAt Lv)
  | _, _, _ => none

/-- The weight that bounds the order search (`Universe.split`). -/
abbrev steps (x y : VLevel) : Nat :=
  2 * (Mettapedia.Languages.MM0.LeanLogic.Universe.weight x + Mettapedia.Languages.MM0.LeanLogic.Universe.weight y)

/-- The goal of a comparison: an equation, or the order. -/
inductive Goal where
  | eq | le

/-- The formula that a comparison proves under its guard. -/
abbrev Goal.formula (V : Vocab) (ps : List Term) (a b : VLevel) : Goal → Term
  | .eq => equ V (lvlT V ps a) (lvlT V ps b)
  | .le => subsetT V (lvlT V ps a) (lvlT V ps b)

/-- A leaf of the case split: both sides branch, then the order decides. -/
def leaf : (goal : Goal) → (g : Term) → ((i : Nat) → Option (ParamFacts L ps g i)) → (a b : VLevel) →
    Option (L.Truth (imp L.K.V g (goal.formula L.K.V ps a b)))
  | .eq, g, facts, a, b => do
    let x ← L.branch Lv g facts a
    let y ← L.branch Lv g facts b
    let xy ← L.order Lv g facts (steps x.x y.x) x.x y.x
    let yx ← L.order Lv g facts (steps x.x y.x) y.x x.x
    return L.transEq (L.transEq x.eq (L.antisymAt Lv xy yx)) (L.symmEq y.eq)
  | .le, g, facts, a, b => do
    let x ← L.branch Lv g facts a
    let y ← L.branch Lv g facts b
    let xy ← L.order Lv g facts (steps x.x y.x) x.x y.x
    return L.leRewriteAt Lv (L.symmEq x.eq) (L.symmEq y.eq) xy

/-- The case split on parameters `k-1, …, 0` (`Universe.split`). -/
def split (goal : Goal) (a b : VLevel) : (k : Nat) → (g : Term) → ((i : Nat) → Option (ParamFacts L ps g i)) →
    Option (L.Truth (imp L.K.V g (goal.formula L.K.V ps a b)))
  | 0, g, facts => L.leaf Lv goal g facts a b
  | k+1, g, facts => do
    let fk ← facts k
    let t := ps.getD k (falsity L.K.V)
    let h0 := equ L.K.V t (falsity L.K.V)
    let h1 := equ L.K.V t (succT L.K.V (predT L.K.V t))
    let at0 : ParamFacts L ps (conj L.K.V h0 g) k := ⟨L.weakenAt h0 fk.nat, some ⟨false, L.andHeadAt Lv h0 g⟩⟩
    let at1 : ParamFacts L ps (conj L.K.V h1 g) k := ⟨L.weakenAt h1 fk.nat, some ⟨true, L.andHeadAt Lv h1 g⟩⟩
    let decide0 : (i : Nat) → Option (ParamFacts L ps (conj L.K.V h0 g) i) := fun i =>
      if h : i = k then some (h ▸ at0) else (facts i).map (ParamFacts.weaken L ps h0)
    let decide1 : (i : Nat) → Option (ParamFacts L ps (conj L.K.V h1 g) i) := fun i =>
      if h : i = k then some (h ▸ at1) else (facts i).map (ParamFacts.weaken L ps h1)
    let p0 ← split goal a b k (conj L.K.V h0 g) decide0
    let p1 ← split goal a b k (conj L.K.V h1 g) decide1
    return L.forkAt Lv fk.nat p0 p1

/-- The naturality of the parameters, before any case is decided. -/
def undecided (g : Term) (nat : (i : Nat) → Option (L.Truth (imp L.K.V g (natT L.K.V (ps.getD i (falsity L.K.V)))))) :
    (i : Nat) → Option (ParamFacts L ps g i) :=
  fun i => (nat i).map fun n => ⟨n, none⟩

/-- `⟦a⟧ = ⟦b⟧` under `g`, given the naturality of the first `n` parameters
(`Universe.prove n a b`). -/
def eqProof (n : Nat) (g : Term) (nat : (i : Nat) → Option (L.Truth (imp L.K.V g (natT L.K.V (ps.getD i (falsity L.K.V))))))
    (a b : VLevel) : Option (L.Truth (readE L.K.V g (lvlT L.K.V ps a) (lvlT L.K.V ps b))) :=
  if h : levelEq a b = true then some (levelEq_eq h ▸ L.reflE g _) else L.split Lv .eq a b n g (L.undecided g nat)

/-- `⟦a⟧ ⊆ ⟦b⟧` under `g`: the same split, with one direction of the order. -/
def leProof (n : Nat) (g : Term) (nat : (i : Nat) → Option (L.Truth (imp L.K.V g (natT L.K.V (ps.getD i (falsity L.K.V))))))
    (a b : VLevel) : Option (L.Truth (imp L.K.V g (subsetT L.K.V (lvlT L.K.V ps a) (lvlT L.K.V ps b)))) :=
  if h : levelEq a b = true then some (levelEq_eq h ▸ L.leReflAt Lv g _) else L.split Lv .le a b n g (L.undecided g nat)

end Calculus

end Library

end Mettapedia.Languages.Micromath.LeanModel
