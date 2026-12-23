module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyCoordinates

/-!
# Constructor telescopes over a parameter context

Reading a field recovers both its ordinary data and the indices of
its recursive positions. A telescope retains the output indices in
the context of all its fields. The syntax of every accepted input
can be read back, including every variable under every binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource

open Paths

variable {p n : ℕ} {axes : List (Axis p)} {Γ : Context p n} {u : Slot p}

inductive Argument {p : ℕ} (axes : List (Axis p)) : {n : ℕ} → Context p n → Slot p → Type
  | plain {n : ℕ} {Γ : Context p n} (a : Domain Γ) : Argument axes Γ a.slot
  | recursive {n : ℕ} {Γ : Context p n} (t : Target Γ axes) : Argument axes Γ .other
  | each {n : ℕ} {Γ : Context p n} (a : Domain Γ) {u : Slot p} (b : Argument axes (push Γ a.slot) u) :
      Argument axes Γ .other
  | pair {n : ℕ} {Γ : Context p n} {u w : Slot p} (a : Argument axes Γ u) (b : Argument axes (push Γ u) w) :
      Argument axes Γ (.pair u w)

inductive Row {p : ℕ} (axes : List (Axis p)) : {n : ℕ} → Context p n → Type
  | endAt {n : ℕ} {Γ : Context p n} (t : Target Γ axes) : Row axes Γ
  | bind {n : ℕ} {Γ : Context p n} {u : Slot p} (a : Argument axes Γ u) (b : Row axes (push Γ u)) : Row axes Γ

def Argument.shape : {n : ℕ} → {Γ : Context p n} → {u : Slot p} → Argument axes Γ u → Shape
  | _,_,_,.plain _ => .data
  | _,_,_,.recursive _ => .child
  | _,_,_,.each _ b => b.shape.pointwise
  | _,_,_,.pair a b => a.shape.join b.shape

def Argument.raw (family : DeclName) : {n : ℕ} → {Γ : Context p n} → {u : Slot p} →
    Argument axes Γ u → Term n
  | _,_,_,.plain a => a.raw
  | _,_,_,.recursive t => t.raw family
  | _,_,_,.each a b => .pi a.raw (b.raw family)
  | _,_,_,.pair a b => .sigma (a.raw family) (b.raw family)

def Row.raw (family : DeclName) : {n : ℕ} → {Γ : Context p n} → Row axes Γ → Term n
  | _,_,.endAt t => t.raw family
  | _,_,.bind a b => .pi (a.raw family) (b.raw family)

def Row.shapes : {n : ℕ} → {Γ : Context p n} → Row axes Γ → List Shape
  | _,_,.endAt _ => []
  | _,_,.bind a b => a.shape :: b.shapes

def leaf (family : DeclName) (axes : List (Axis p)) (Γ : Context p n) (t : Term n) :
    Option (Σ u, Argument axes Γ u) := do
  match target family axes Γ t with
  | some dst => return ⟨_,.recursive dst⟩
  | none => return ⟨_,.plain (← domain Γ t)⟩

def argument (family : DeclName) (axes : List (Axis p)) :
    {n : ℕ} → (Γ : Context p n) → Term n → Option (Σ u, Argument axes Γ u)
  | _,Γ,.pi a b => do
    let d ← domain Γ a
    let r ← argument family axes (push Γ d.slot) b
    return ⟨_,.each d r.2⟩
  | _,Γ,.sigma a b => do
    let l ← argument family axes Γ a
    let r ← argument family axes (push Γ l.1) b
    return ⟨_,.pair l.2 r.2⟩
  | _,Γ,t => leaf family axes Γ t

def row (family : DeclName) (axes : List (Axis p)) :
    {n : ℕ} → (Γ : Context p n) → Term n → Option (Row axes Γ)
  | _,Γ,.pi a b => do
    let l ← argument family axes Γ a
    return .bind l.2 (← row family axes (push Γ l.1) b)
  | _,Γ,t => return .endAt (← target family axes Γ t)

variable {family : DeclName} {t : Term n}

theorem written_leaf {a : Σ u, Argument axes Γ u}
    (ok : leaf family axes Γ t = some a) : a.2.raw family = t := by
  unfold leaf at ok
  split at ok
  · rename_i dst found
    cases ok
    exact written_target family found
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨d,h,rfl⟩ := ok
    exact written_domain h

theorem written_argument {a : Σ u, Argument axes Γ u}
    (ok : argument family axes Γ t = some a) : a.2.raw family = t := by
  induction t with
  | pi d t _ body =>
    rw [argument] at ok
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨x,hx,y,hy,rfl⟩ := ok
    exact congrArg₂ Tm.pi (written_domain hx) (body hy)
  | sigma d t left right =>
    rw [argument] at ok
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨x,hx,y,hy,rfl⟩ := ok
    exact congrArg₂ Tm.sigma (left hx) (right hy)
  | _ => exact written_leaf ok

theorem written_row {r : Row axes Γ} (ok : row family axes Γ t = some r) :
    r.raw family = t := by
  induction t with
  | pi d t _ more =>
    rw [row] at ok
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨x,hx,y,hy,rfl⟩ := ok
    exact congrArg₂ Tm.pi (written_argument hx) (more hy)
  | _ =>
    rw [row] at ok <;> try simp
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨x,hx,rfl⟩ := ok
    exact written_target family hx

theorem read_recursive (family : DeclName) (t : Target Γ axes) :
    argument family axes Γ (t.raw family) = some ⟨_,Argument.recursive t⟩ := by
  have found := read_target family t
  have shape : argument family axes Γ (t.raw family) = leaf family axes Γ (t.raw family) := by
    cases e : t.raw family <;> try rfl
    all_goals rw [e] at found; contradiction
  rw [shape,leaf,found]; rfl

theorem read_end (family : DeclName) (t : Target Γ axes) :
    row family axes Γ (t.raw family) = some (.endAt t) := by
  have found := read_target family t
  have shape : row family axes Γ (t.raw family) =
      (do return .endAt (← target family axes Γ (t.raw family))) := by
    cases e : t.raw family <;> try rfl
    rw [e] at found; contradiction
  rw [shape,found]; rfl

/-- An imported ordinary domain must not use the name currently
being defined. A recursive field with that head is intentional. -/
def Argument.fresh (family : DeclName) : {n : ℕ} → {Γ : Context p n} → {s : Slot p} →
    Argument axes Γ s → Bool
  | _,_,_,.plain d => absent family d.raw
  | _,_,_,.recursive _ => true
  | _,_,_,.each d xs => absent family d.raw && xs.fresh family
  | _,_,_,.pair a b => a.fresh family && b.fresh family

def Row.fresh (family : DeclName) : {n : ℕ} → {Γ : Context p n} → Row axes Γ → Bool
  | _,_,.endAt _ => true
  | _,_,.bind a b => a.fresh family && b.fresh family

theorem read_plain (family : DeclName) (axes : List (Axis p)) (d : Domain Γ)
    (fresh : absent family d.raw = true) :
    argument family axes Γ d.raw = some ⟨_,Argument.plain d⟩ := by
  have shape : argument family axes Γ d.raw = leaf family axes Γ d.raw := by cases d <;> rfl
  have free : target family axes Γ d.raw = none := by
    cases d <;> simp_all [Domain.raw,target,spine,absent,ne_comm]
  rw [shape,leaf,free]
  simp [read_domain]

theorem read_argument (family : DeclName) (a : Argument axes Γ u)
    (fresh : a.fresh family = true) :
    argument family axes Γ (a.raw family) = some ⟨u,a⟩ := by
  induction a with
  | plain d => exact read_plain family axes d fresh
  | recursive t => exact read_recursive family t
  | each a b ih =>
    rw [Argument.raw,argument,read_domain]
    simp [ih (Bool.and_eq_true_iff.mp fresh).2]
  | pair a b ha hb =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp fresh
    rw [Argument.raw,argument,ha l]
    simp [hb r]

theorem read_row (family : DeclName) (r : Row axes Γ) (fresh : r.fresh family = true) :
    row family axes Γ (r.raw family) = some r := by
  induction r with
  | endAt t => exact read_end _ _
  | bind a b ih =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp fresh
    rw [Row.raw,row,read_argument family a l]
    simp [ih r]

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource
