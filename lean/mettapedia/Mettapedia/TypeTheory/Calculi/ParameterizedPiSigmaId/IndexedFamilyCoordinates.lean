module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilySource

/-!
# Typed index spines

A coordinate can range over natural numbers, one of the parameters
or a list over that parameter. A sequence uses the constructors of
the chosen list basis. Its parameter slot is read again at every
constructor; agreement of the ambient carriers does not justify
interchanging parameter names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource

open Paths

inductive Axis (p : ℕ) where
  | number
  | item (j : Fin p)
  | sequence (j : Fin p)
  deriving DecidableEq

variable {p n m : ℕ} {Γ : Context p n} {j : Fin p}

/-- Checked access at an expected role, including projections. -/
def requireAt (Γ : Context p n) (s : Slot p) (x : Term n) : Option (Access Γ s) := do
  let ⟨k,a⟩ ← access Γ x
  if e : k = s then return (e ▸ a) else none

theorem readAt {s : Slot p} (a : Access Γ s) : requireAt Γ s a.raw = some a := by
  simp [requireAt,read_access]

theorem writtenAt {s : Slot p} {a : Access Γ s} {x : Term n} (h : requireAt Γ s x = some a) :
    a.raw = x := by
  obtain ⟨⟨k,c⟩,found,e⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at e
  split at e
  · subst k
    cases e
    exact written_access found
  · contradiction

inductive Sequence (Γ : Context p n) (j : Fin p) where
  | variableAt (a : Access Γ (.sequence j))
  | nil (type : Access Γ (.parameter j))
  | cons (type : Access Γ (.parameter j)) (a : Access Γ (.element j)) (xs : Sequence Γ j)

def Sequence.raw : Sequence Γ j → Term n
  | .variableAt a => a.raw
  | .nil type => .app (.const `nil) type.raw
  | .cons type a xs => .app (.app (.app (.const `cons) type.raw) a.raw) xs.raw

def sequence (Γ : Context p n) (j : Fin p) : Term n → Option (Sequence Γ j)
  | .app (.const `nil) q => do return .nil (← requireAt Γ (.parameter j) q)
  | .app (.app (.app (.const `cons) q) a) xs => do
    return .cons (← requireAt Γ (.parameter j) q) (← requireAt Γ (.element j) a) (← sequence Γ j xs)
  | v => (requireAt Γ (.sequence j) v).map Sequence.variableAt

theorem read_sequence (xs : Sequence Γ j) : sequence Γ j xs.raw = some xs := by
  induction xs with
  | variableAt a =>
    have shape {s} (z : Access Γ s) : sequence Γ j z.raw =
        (requireAt Γ (.sequence j) z.raw).map Sequence.variableAt := by cases z <;> rfl
    simp [Sequence.raw,shape,readAt]
  | nil => simp [Sequence.raw,sequence,readAt]
  | cons _ _ _ ih => simp [Sequence.raw,sequence,readAt,ih]

theorem written_sequence {xs : Sequence Γ j} {t : Term n}
    (h : sequence Γ j t = some xs) : xs.raw = t := by
  unfold sequence at h
  split at h
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨a,key,rfl⟩ := h
    rw [Sequence.raw,writtenAt key]
  · simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨q,hq,a,ha,tail,ok,rfl⟩ := h
    rw [Sequence.raw,writtenAt hq,writtenAt ha,written_sequence ok]
  · obtain ⟨a,key,rfl⟩ := Option.map_eq_some_iff.mp h
    exact writtenAt key
termination_by sizeOf t
decreasing_by subst_vars; simp_wf; omega

def Coordinate (Γ : Context p n) : Axis p → Type
  | .number => Index Γ
  | .item j => Access Γ (.element j)
  | .sequence j => Sequence Γ j

def write : (a : Axis p) → Coordinate Γ a → Term n
  | .number,v => Index.raw v
  | .item _,v => Access.raw v
  | .sequence _,v => Sequence.raw v

def coordinate (Γ : Context p n) : (a : Axis p) → Term n → Option (Coordinate Γ a)
  | .number => index Γ
  | .item j => requireAt Γ (.element j)
  | .sequence j => sequence Γ j

theorem read_coordinate (a : Axis p) (x : Coordinate Γ a) :
    coordinate Γ a (write (Γ := Γ) a x) = some x := by
  cases a
  · exact read_index _
  · exact readAt _
  · exact read_sequence _

theorem written_coordinate {a : Axis p} {v : Coordinate Γ a} {t : Term n}
    (h : coordinate Γ a t = some v) : write (Γ := Γ) a v = t := by
  cases a
  · exact written_index h
  · exact writtenAt h
  · exact written_sequence h

inductive Target (Γ : Context p n) : List (Axis p) → Type
  | done : Target Γ []
  | next {a as} (x : Coordinate Γ a) (rest : Target Γ as) : Target Γ (a::as)

variable {as : List (Axis p)}

def Target.terms : {as : List (Axis p)} → Target Γ as → List (Term n)
  | _,.done => []
  | a::_,.next x xs => write (Γ := Γ) a x :: xs.terms

def coordinates (Γ : Context p n) : (as : List (Axis p)) → List (Term n) → Option (Target Γ as)
  | [],[] => some .done
  | a::bs,x::xs => do return .next (← coordinate Γ a x) (← coordinates Γ bs xs)
  | _,_ => none

theorem read_all (a : Target Γ as) : coordinates Γ as a.terms = some a := by
  induction a with
  | done => rfl
  | next x xs ih => simp [Target.terms,coordinates,read_coordinate,ih]

theorem written_all {xs : List (Term n)} {a : Target Γ as}
    (h : coordinates Γ as xs = some a) : a.terms = xs := by
  induction as generalizing xs with
  | nil => cases xs <;> try contradiction
           cases h; rfl
  | cons b bs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [coordinates,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
      obtain ⟨i,hi,rest,hr,rfl⟩ := h
      exact congrArg₂ List.cons (written_coordinate hi) (ih hr)

def Target.raw (family : DeclName) (t : Target Γ as) : Term n :=
  applyArgs (.const family) (parameters Γ ++ t.terms)

def target (family : DeclName) (as : List (Axis p)) (Γ : Context p n) (t : Term n) :
    Option (Target Γ as) := do
  let args ← spine family t []
  let r ← coordinates Γ as (args.drop (parameters Γ).length)
  if r.raw family = t then some r else none

theorem read_target (family : DeclName) (r : Target Γ as) :
    target family as Γ (r.raw family) = some r := by
  simp [target,Target.raw,spine_apply,spine,read_all]

theorem written_target (family : DeclName) {t : Term n} {r : Target Γ as}
    (ok : target family as Γ t = some r) : r.raw family = t := by
  obtain ⟨_,_,u⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,_,h⟩ := Option.bind_eq_some_iff.mp u
  split at h
  · cases h; assumption
  · contradiction

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource
