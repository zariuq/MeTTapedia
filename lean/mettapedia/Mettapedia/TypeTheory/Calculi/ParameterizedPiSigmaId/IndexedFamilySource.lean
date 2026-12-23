module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyPaths
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursion

/-!
# Reading indexed constructor domains and indices from scoped terms

The fragment has small type parameters, natural and parameter-based
indices and strictly positive fields under products and dependent
pairs. A local is observed at its own declared sort. No recursive child
supplies an index for another child. This is stronger than absence
of the family constant in the later index expression.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource

open Paths

abbrev Term := Tm ℕ

inductive Slot (p : ℕ) where
  | parameter (j : Fin p)
  | family (j input : Fin p)
  | element (j : Fin p)
  | sequence (j : Fin p)
  | small
  | number
  | other
  | pair (left right : Slot p)
  deriving DecidableEq

abbrev Context (p n : ℕ) := Fin n → Slot p

variable {p n m : ℕ} {Γ : Context p n}

def start (p : ℕ) : Context p p := fun i => .parameter i.rev

def push (Γ : Context p n) (k : Slot p) : Context p (n+1) :=
  fun i => Fin.cases k Γ i

/-- Only fields known to be natural numbers can be observed by the
index language. A pair exposes the corresponding slots recursively:
a number followed by a recursive child exposes just its first field. -/
def Slot.Info : Slot p → Type
  | .number => ℕ
  | .pair a b => a.Info × b.Info
  | .parameter _ | .family _ _ | .other | .element _ | .sequence _ | .small => PUnit

def Env (Γ : Context p n) := ∀ i, (Γ i).Info

def initial (p : ℕ) : Env (start p) := fun _ => PUnit.unit

def extend (e : Env Γ) {k : Slot p} (x : k.Info) : Env (push Γ k) :=
  fun i => Fin.cases (motive := fun j => (push Γ k j).Info) x (fun j => e j) i

inductive Access (Γ : Context p n) : Slot p → Type
  | localAt (i : Fin n) : Access Γ (Γ i)
  | left {a b : Slot p} (parent : Access Γ (.pair a b)) : Access Γ a
  | right {a b : Slot p} (parent : Access Γ (.pair a b)) : Access Γ b

def Access.raw : {s : Slot p} → Access Γ s → Term n
  | _,.localAt i => .var i
  | _,.left a => .fst a.raw
  | _,.right a => .snd a.raw

def Access.atEnv (e : Env Γ) : {s : Slot p} → Access Γ s → s.Info
  | _,.localAt i => e i
  | _,.left a => (a.atEnv e).1
  | _,.right a => (a.atEnv e).2

def access (Γ : Context p n) : Term n → Option (Σ s, Access Γ s)
  | .var i => some ⟨_,.localAt i⟩
  | .fst t => do
    let ⟨.pair _ _,a⟩ ← access Γ t | none
    return ⟨_,.left a⟩
  | .snd t => do
    let ⟨.pair _ _,a⟩ ← access Γ t | none
    return ⟨_,.right a⟩
  | _ => none

theorem read_access {s : Slot p} (a : Access Γ s) : access Γ a.raw = some ⟨s,a⟩ := by
  induction a <;> simp_all [Access.raw,access]

theorem written_access {t : Term n} {a : Σ s, Access Γ s}
    (ok : access Γ t = some a) : a.2.raw = t := by
  induction t with
  | var i => cases ok; rfl
  | fst _ ih | snd _ ih =>
    rw [access] at ok
    obtain ⟨⟨j,b⟩,found,finish⟩ := Option.bind_eq_some_iff.mp ok
    cases j <;> try contradiction
    cases finish
    simp [Access.raw,show b.raw = _ from ih found]
  | _ => contradiction

inductive Index (Γ : Context p n)
  | zero
  | succ (i : Index Γ)
  | localNat (a : Access Γ .number)
  | compute (f : ProductRecursion.Unary) (x : Index Γ)

def Index.raw : Index Γ → Term n
  | .zero => .const `zero
  | .succ i => .app (.const `succ) i.raw
  | .localNat a => a.raw
  | .compute f x => .app (ProductRecursion.functionAt f n) x.raw

def Index.atEnv (e : Env Γ) : Index Γ → ℕ
  | .zero => 0
  | .succ i => i.atEnv e + 1
  | .localNat a => a.atEnv e
  | .compute f x => ProductRecursion.apply f (x.atEnv e)

def localIndex (Γ : Context p n) (t : Term n) : Option (Index Γ) := do
  let ⟨.number,a⟩ ← access Γ t | none
  return .localNat a

def index (Γ : Context p n) : Term n → Option (Index Γ)
  | .const `zero => some .zero
  | .app (.const `succ) t => return .succ (← index Γ t)
  | .app f x => do return .compute (← ProductRecursion.read f) (← index Γ x)
  | t => localIndex Γ t

theorem read_index (i : Index Γ) : index Γ i.raw = some i := by
  induction i with
  | zero => rfl
  | succ k ih => simp [Index.raw,index,ih]
  | compute f x ih =>
    have read := (ProductRecursion.read_iff (n := n) (e := f)).mpr rfl
    change (ProductRecursion.read (ProductRecursion.functionAt f n) >>= fun g =>
      (index Γ x.raw >>= fun v => some (Index.compute g v))) = some (.compute f x)
    rw [read,ih]
    rfl
  | localNat a =>
    have h : index Γ a.raw = localIndex Γ a.raw := by
      have step {s : Slot p} (b : Access Γ s) : index Γ b.raw = localIndex Γ b.raw := by
        cases b <;> rfl
      exact step a
    simp [Index.raw,h,localIndex,read_access]

theorem written_index {t : Term n} {i : Index Γ} (ok : index Γ t = some i) :
    i.raw = t := by
  unfold index at ok
  split at ok
  · cases ok; rfl
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨j,h,rfl⟩ := ok
    rw [Index.raw,written_index h]
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨f,hf,x,hx,rfl⟩ := ok
    rw [Index.raw,ProductRecursion.read_iff.mp hf,written_index hx]
  · obtain ⟨⟨j,a⟩,found,finish⟩ := Option.bind_eq_some_iff.mp ok
    cases j <;> try contradiction
    cases finish
    exact written_access found
termination_by sizeOf t
decreasing_by all_goals subst_vars; simp_wf; omega

/-- A change of context that preserves the roles of the referenced
variables can introduce further fields, but cannot exchange a type
parameter for a field or change its identity. -/
structure Renaming (Γ : Context p n) (Δ : Context p m) where
  map : Fin n → Fin m
  respects : ∀ i, Δ (map i) = Γ i

variable {Δ : Context p m}

def Access.rename (r : Renaming Γ Δ) : {s : Slot p} → Access Γ s → Access Δ s
  | _,.localAt i => (r.respects i) ▸ Access.localAt (Γ := Δ) (r.map i)
  | _,.left a => .left (a.rename r)
  | _,.right a => .right (a.rename r)

def Renaming.pull (r : Renaming Γ Δ) (e : Env Δ) : Env Γ :=
  fun i => (r.respects i) ▸ e (r.map i)

theorem Access.rename_at (r : Renaming Γ Δ) (e : Env Δ) {s : Slot p} (a : Access Γ s) :
    (a.rename r).atEnv e = a.atEnv (r.pull e) := by
  induction a with
  | localAt i =>
    have move {s t : Slot p} (h : s = t) (u : Access Δ s) :
        (h ▸ u : Access Δ t).atEnv e = (h ▸ u.atEnv e) := by cases h; rfl
    exact move (r.respects i) (.localAt (r.map i))
  | left _ ih | right _ ih => simp [Access.rename,Access.atEnv,ih]

theorem Access.rename_raw (r : Renaming Γ Δ) {s : Slot p} (a : Access Γ s) :
    (a.rename r).raw = Presentation.rename r.map a.raw := by
  induction a with
  | localAt i =>
    have move {s t : Slot p} (h : s = t) (u : Access Δ s) :
        (h ▸ u : Access Δ t).raw = u.raw := by cases h; rfl
    exact move (r.respects i) (.localAt (r.map i))
  | left _ ih | right _ ih => simp [Access.rename,Access.raw,ih,Presentation.rename]

def Index.rename (r : Renaming Γ Δ) : Index Γ → Index Δ
  | .zero => .zero
  | .succ i => .succ (i.rename r)
  | .localNat a => .localNat (a.rename r)
  | .compute f x => .compute f (x.rename r)

theorem Index.read_rename (r : Renaming Γ Δ) (e : Env Δ) (i : Index Γ) :
    (i.rename r).atEnv e = i.atEnv (r.pull e) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ ih
  | localNat a => exact a.rename_at r e
  | compute f _ ih => exact congrArg (ProductRecursion.apply f) ih

theorem Index.write_rename (r : Renaming Γ Δ) (i : Index Γ) :
    (i.rename r).raw = Presentation.rename r.map i.raw := by
  induction i <;> simp_all [Index.rename,Index.raw,Presentation.rename,Access.rename_raw,ProductRecursion.functionAt]

inductive Domain (Γ : Context p n) where
  | nat
  | bit
  | parameter (i : Fin n) (j : Fin p) (ok : Γ i = .parameter j)

  | sequence (i : Fin n) (j : Fin p) (ok : Γ i = .parameter j)
  | codes
  | decoded (i : Fin n) (ok : Γ i = .small)
  | fibre (i x : Fin n) (j arg : Fin p)
      (family : Γ i = .family j arg) (element : Γ x = .element arg)

def Domain.slot : Domain Γ → Slot p
  | .nat => .number
  | .codes => .small
  | .parameter _ j _ => .element j
  | .sequence _ j _ => .sequence j
  | _ => .other

def Domain.raw : Domain Γ → Term n
  | .nat => .const `Nat
  | .bit => .const `Bool
  | .parameter i _ _ => .var i
  | .sequence i _ _ => .app (.const `List) (.var i)
  | .codes => .head 0
  | .decoded i _ => .var i
  | .fibre i x _ _ _ _ => .app (.var i) (.var x)

def domain (Γ : Context p n) : Term n → Option (Domain Γ)
  | .const `Nat => some .nat
  | .const `Bool => some .bit
  | .head 0 => some .codes
  | .var i =>
    match h : Γ i with
    | .parameter j => some (.parameter i j h)
    | .small => some (.decoded i h)
    | _ => none
  | .app (.const `List) (.var i) =>
    match h : Γ i with
    | .parameter j => some (.sequence i j h)
    | _ => none
  | .app (.var i) (.var x) =>
    match h : Γ i with
    | .family j arg =>
      if e : Γ x = .element arg then some (.fibre i x j arg h e) else none
    | _ => none
  | _ => none

theorem read_domain (d : Domain Γ) : domain Γ d.raw = some d := by
  cases d with
  | nat | bit | codes => rfl
  | parameter i j h | sequence i j h | decoded i h =>
    rw [Domain.raw,domain]
    split <;> grind
  | fibre i x j arg f e =>
    rw [Domain.raw,domain]
    split
    · split <;> grind
    · grind

theorem written_domain {t : Term n} {d : Domain Γ} (ok : domain Γ t = some d) :
    d.raw = t := by
  unfold domain at ok
  split at ok
  · cases ok; rfl
  · cases ok; rfl
  · cases ok; rfl
  · split at ok <;> first | contradiction | cases ok; rfl
  · split at ok <;> first | contradiction | cases ok; rfl
  · split at ok
    · split at ok
      · cases ok; rfl
      · contradiction
    · contradiction
  · contradiction

/-- The order here is declaration order, not innermost first. -/
def parameters (Γ : Context p n) : List (Term n) :=
  (List.finRange n).reverse.filterMap fun i =>
    match Γ i with
    | .parameter _ | .family _ _ => some (.var i)
    | _ => none

theorem parameters_start (p : ℕ) :
    parameters (start p) = (List.finRange p).reverse.map Tm.var := by
  simp [parameters,start]

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource
