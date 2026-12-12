module

/-!
# Answers of a search with fuel

A search answers a task with a result, a refusal or the end of its fuel (`Check.Res`). A refusal
lets the search try its next alternative; the end of the fuel ends the search, as the kernel's
checkers stop at their recursion bound. `Res.Le x y` says that `y` answers as `x` does unless `x`
is the end of the fuel. The combinators keep it (`Res.bind_le`, `Res.orElse_le`,
`Res.bindElse_le`, `Res.findSome_le`), so a computation built from them answers with more fuel as
it does with less, unless it ends with the fuel (`Res.Le.eq`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Check

/-- An answer of the checker's search: a result, a refusal, or the end of the fuel. -/
inductive Res (α : Type) where
  | ok (a : α)
  | no
  | out
  deriving Inhabited

namespace Res

variable {α β : Type}

/-- The answer of `f` at the result; a refusal or the end of the fuel stays. -/
def bind : Res α → (α → Res β) → Res β
  | ok a, f => f a
  | no, _ => no
  | out, _ => out

def map (f : α → β) (r : Res α) : Res β :=
  r.bind fun a => ok (f a)

/-- The first answer, or, at a refusal, the second; the end of the fuel stays. -/
def orElse : Res α → (Unit → Res α) → Res α
  | no, f => f ()
  | r, _ => r

/-- `f` at the result; at a refusal, the alternative `g`; the end of the fuel stays. -/
def bindElse : Res α → (α → Res β) → (Unit → Res β) → Res β
  | ok a, f, _ => f a
  | no, _, g => g ()
  | out, _, _ => out

/-- The first result of `f` along a list, past its refusals. -/
def findSome (f : α → Res β) : List α → Res β
  | [] => no
  | a :: as => (f a).orElse fun _ => findSome f as

def ofOption : Option α → Res α
  | some a => ok a
  | none => no

def toOption : Res α → Option α
  | ok a => some a
  | _ => none

/-- A decision as an answer. -/
def guard (b : Bool) : Res Unit :=
  if b then ok () else no

def isOk : Res α → Bool
  | ok _ => true
  | _ => false

/-- A refusal, the fuel not having ended. -/
def isNo : Res α → Bool
  | no => true
  | _ => false

/-- A refusal, if the answer is one; otherwise the end of the fuel. -/
def outOrNo {γ : Type} : Res α → Res γ
  | no => no
  | _ => out

/-- `f` of both results; a refusal, if either answer is one; otherwise the end of the fuel. Both
answers are read, so a refusal is the answer wherever it is. -/
def zipWith {γ : Type} (f : α → β → γ) : Res α → Res β → Res γ
  | ok a, y => y.map (f a)
  | no, _ => no
  | out, y => y.outOrNo

theorem bind_eq_ok {x : Res α} {f : α → Res β} {b : β} (h : x.bind f = ok b) :
    ∃ a, x = ok a ∧ f a = ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | no => cases h
  | out => cases h

theorem map_eq_ok {x : Res α} {f : α → β} {b : β} (h : x.map f = ok b) :
    ∃ a, x = ok a ∧ f a = b := by
  cases x with
  | ok a => exact ⟨a, rfl, ok.inj h⟩
  | no => cases h
  | out => cases h

theorem orElse_eq_ok {x : Res α} {f : Unit → Res α} {a : α} (h : x.orElse f = ok a) :
    x = ok a ∨ f () = ok a := by
  cases x with
  | ok b => exact .inl h
  | no => exact .inr h
  | out => cases h

theorem bindElse_eq_ok {x : Res α} {f : α → Res β} {g : Unit → Res β} {b : β}
    (h : x.bindElse f g = ok b) : (∃ a, x = ok a ∧ f a = ok b) ∨ (x = no ∧ g () = ok b) := by
  cases x with
  | ok a => exact .inl ⟨a, rfl, h⟩
  | no => exact .inr ⟨rfl, h⟩
  | out => cases h

theorem findSome_eq_ok {f : α → Res β} {b : β} :
    ∀ {l : List α}, findSome f l = ok b → ∃ a ∈ l, f a = ok b
  | [], h => by cases h
  | a :: as, h => by
    rcases orElse_eq_ok h with h | h
    · exact ⟨a, List.mem_cons_self .., h⟩
    · obtain ⟨a', ha', h'⟩ := findSome_eq_ok h
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem zipWith_eq_ok {γ : Type} {f : α → β → γ} {x : Res α} {y : Res β} {c : γ}
    (h : zipWith f x y = ok c) : ∃ a b, x = ok a ∧ y = ok b ∧ f a b = c := by
  cases x with
  | ok a =>
    obtain ⟨b, hb, rfl⟩ := map_eq_ok h
    exact ⟨a, b, rfl, hb, rfl⟩
  | no => cases h
  | out => cases y <;> cases h

theorem ofOption_eq_ok {o : Option α} {a : α} (h : ofOption o = ok a) : o = some a := by
  cases o with
  | some b => exact congrArg some (ok.inj h)
  | none => cases h

theorem toOption_eq_some {x : Res α} {a : α} (h : x.toOption = some a) : x = ok a := by
  cases x with
  | ok b => exact congrArg ok (Option.some.inj h)
  | no => cases h
  | out => cases h

theorem guard_eq_ok {b : Bool} {u : Unit} (h : guard b = ok u) : b = true := by
  cases b
  · cases h
  · rfl

theorem isOk_eq_true {x : Res α} (h : x.isOk = true) : ∃ a, x = ok a := by
  cases x with
  | ok a => exact ⟨a, rfl⟩
  | no => cases h
  | out => cases h

theorem isNo_eq_true {x : Res α} (h : x.isNo = true) : x = no := by
  cases x with
  | ok _ => cases h
  | no => rfl
  | out => cases h

theorem toOption_eq_none {x : Res α} (h : x = no ∨ x = out) : x.toOption = none := by
  rcases h with rfl | rfl <;> rfl

/-- `y` answers as `x` does, unless `x` is the end of the fuel. -/
def Le (x y : Res α) : Prop := x = out ∨ x = y

theorem Le.refl (x : Res α) : Le x x := .inr rfl

theorem out_le (y : Res α) : Le out y := .inl rfl

theorem Le.trans {x y z : Res α} (h₁ : Le x y) (h₂ : Le y z) : Le x z := by
  rcases h₁ with rfl | rfl
  · exact .inl rfl
  · exact h₂

theorem bind_le {x x' : Res α} {f f' : α → Res β} (hx : Le x x') (hf : ∀ a, Le (f a) (f' a)) :
    Le (x.bind f) (x'.bind f') := by
  rcases hx with rfl | rfl
  · exact .inl rfl
  · cases x with
    | ok a => exact hf a
    | no => exact .refl _
    | out => exact .inl rfl

theorem map_le {x x' : Res α} {f : α → β} (hx : Le x x') : Le (x.map f) (x'.map f) :=
  bind_le hx fun _ => .refl _

theorem orElse_le {x x' : Res α} {f f' : Unit → Res α} (hx : Le x x') (hf : Le (f ()) (f' ())) :
    Le (x.orElse f) (x'.orElse f') := by
  rcases hx with rfl | rfl
  · exact .inl rfl
  · cases x with
    | ok a => exact .refl _
    | no => exact hf
    | out => exact .inl rfl

theorem bindElse_le {x x' : Res α} {f f' : α → Res β} {g g' : Unit → Res β} (hx : Le x x')
    (hf : ∀ a, Le (f a) (f' a)) (hg : Le (g ()) (g' ())) :
    Le (x.bindElse f g) (x'.bindElse f' g') := by
  rcases hx with rfl | rfl
  · exact .inl rfl
  · cases x with
    | ok a => exact hf a
    | no => exact hg
    | out => exact .inl rfl

theorem findSome_le {f f' : α → Res β} (hf : ∀ a, Le (f a) (f' a)) :
    ∀ l, Le (findSome f l) (findSome f' l)
  | [] => .refl _
  | a :: as => orElse_le (hf a) (findSome_le hf as)

theorem outOrNo_le {γ : Type} {y y' : Res β} (hy : Le y y') :
    Le (y.outOrNo : Res γ) y'.outOrNo := by
  rcases hy with rfl | rfl
  · exact .inl rfl
  · exact .refl _

theorem zipWith_le {γ : Type} {f : α → β → γ} {x x' : Res α} {y y' : Res β} (hx : Le x x')
    (hy : Le y y') : Le (zipWith f x y) (zipWith f x' y') := by
  rcases hx with rfl | rfl
  · rcases hy with rfl | rfl
    · exact .inl rfl
    · cases y with
      | no => cases x' <;> exact .refl _
      | ok _ | out => exact .inl rfl
  · cases x with
    | ok a => exact map_le hy
    | no => exact .refl _
    | out => exact outOrNo_le hy

/-- A result or a refusal is kept by everything that answers at least as much. -/
theorem Le.eq {x y : Res α} (h : Le x y) (hx : x ≠ out) : y = x := by
  rcases h with h | h
  · exact absurd h hx
  · exact h.symm

end Res

end Mettapedia.Languages.Lean.Spec.Check
