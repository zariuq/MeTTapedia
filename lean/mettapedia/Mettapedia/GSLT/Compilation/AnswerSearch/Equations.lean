module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Reports

/-!
# From moded inferences to equations

A question contains every supplied port, including the lexical context.
A reply contains the output tuple. The continuation of a premise is a
function of that tuple, so later patterns can use earlier replies.
A failed match contributes no derivation. A repeated rule is a second
occurrence even if it has exactly the same head and body.

The source has premises on named judgments. The target has first-class
producers, lexical let, superposition and the two delimited controls.
Negation is lowered to a test on a completed collection. Members of
a collection are occurrences and its payload has no observable order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch

universe u v
variable {Q : Type u} {V : Type v}

inductive Clause (Q : Type u) (V : Type v) where
  | fail
  | give (value : V)
  | alt (left right : Clause Q V)
  | use (q : Q) (thenDo : V → Clause Q V)
  | absent (q : Q) (thenDo : Clause Q V)
  | one (q : Q) (thenDo : V → Clause Q V)
  | collect (q : Q) (thenDo : Multiset V → Clause Q V)

abbrev Definition (Q : Type u) (V : Type v) := Q → Clause Q V

namespace Clause

/-- Absence has a positive justification, namely a completed empty
answer list. A cut before completion cannot succeed as absence. -/
def negative (p next : Search V) : Search V := fun r =>
  (p (.done []) ∧ next r) ∨
  (∃ x xs, p (.done (x :: xs)) ∧ r = .done []) ∨
  ((∃ xs, p (.more xs)) ∧ r = .more [])

def read (o : Order) (ρ : Replies Q V) : Clause Q V → Search V
  | fail => Search.start (Search.exactList [])
  | give x => Search.start (Search.exactList [x])
  | alt a b => Search.choice o (read o ρ a) (read o ρ b)
  | use q k => Search.bind (Search.start (ρ q)) fun x => read o ρ (k x)
  | absent q b => negative (Search.start (ρ q)) (read o ρ b)
  | one q k => Search.bind (Search.once (Search.start (ρ q))) fun x => read o ρ (k x)
  | collect q k => Search.gather (Search.start (ρ q)) fun xs => read o ρ (k xs)

end Clause

namespace Definition

def step (D : Definition Q V) (o : Order) (ρ : Replies Q V) : Replies Q V :=
  fun q => (D q).read o ρ

/-- Finite derivations of complete bags. The same definition may have
several possible bags, or none. -/
def Ends (D : Definition Q V) (o : Order) (q : Q) (b : Multiset V) : Prop :=
  Search.ends (Reported (step D o) q) b

end Definition

/-- The higher-order equation language. A let consumes successive
replies. Collapse binds a single bag after exhausting its producer.
There is no primitive for negative premises. -/
inductive Code (Q : Type u) (V : Type v) where
  | empty
  | quote (x : V)
  | call (q : Q)
  | superpose (a b : Code Q V)
  | letE (producer : Code Q V) (body : V → Code Q V)
  | once (producer : Code Q V)
  | collapse (producer : Code Q V) (body : Multiset V → Code Q V)

abbrev Equations (Q : Type u) (V : Type v) := Q → Code Q V

namespace Code

def eval (o : Order) (ρ : Replies Q V) : Code Q V → Search V
  | empty => Search.start (Search.exactList [])
  | quote x => Search.start (Search.exactList [x])
  | call q => Search.start (ρ q)
  | superpose a b => Search.choice o (eval o ρ a) (eval o ρ b)
  | letE a k => Search.bind (eval o ρ a) fun x => eval o ρ (k x)
  | once a => Search.once (eval o ρ a)
  | collapse a k => Search.gather (eval o ρ a) fun xs => eval o ρ (k xs)

theorem stoppable (o : Order) (ρ : Replies Q V) (e : Code Q V) :
    eval o ρ e (.more []) := by
  induction e with
  | empty | quote | call => exact Or.inl rfl
  | superpose _ _ left _ => exact Or.inl (Or.inl left)
  | letE _ _ ih _ => exact ⟨_,ih,rfl⟩
  | once _ ih => exact ⟨_,ih,rfl⟩
  | collapse _ _ ih _ => exact Or.inr ⟨⟨_,ih⟩,rfl⟩

theorem eval_mono (o : Order) (e : Code Q V) {ρ σ : Replies Q V} (h : ρ ≤ σ) :
    eval o ρ e ≤ eval o σ e := by
  induction e with
  | empty | quote => exact le_rfl
  | call q => exact fun r => Or.imp id (h q r)
  | superpose _ _ left right => exact Search.choice_mono left right
  | letE _ _ ih next => exact Search.bind_mono ih next
  | once _ ih => exact Search.once_mono ih
  | collapse _ _ ih next => exact Search.gather_mono ih next

end Code

namespace Equations

def step (P : Equations Q V) (o : Order) (ρ : Replies Q V) : Replies Q V :=
  fun q => (P q).eval o ρ

def runs (P : Equations Q V) (o : Order) := Reported (step P o)

def Returns (P : Equations Q V) (o : Order) (q : Q) (b : Multiset V) : Prop :=
  Search.ends (runs P o q) b

theorem step_mono (P : Equations Q V) (o : Order) : Monotone (step P o) :=
  fun _ _ h q => Code.eval_mono o (P q) h

theorem unfold_at (P : Equations Q V) (o : Order) (q : Q) :
    runs P o q = (P q).eval o (runs P o) := by
  funext r
  apply propext
  rw [runs, Reported.open_iff (step_mono P o)]
  exact ⟨by rintro (rfl | h); exact Code.stoppable _ _ _; exact h, Or.inr⟩

end Equations

def translate : Clause Q V → Code Q V
  | .fail => .empty
  | .give x => .quote x
  | .alt a b => .superpose (translate a) (translate b)
  | .use q k => .letE (.call q) fun x => translate (k x)
  | .absent q b => .collapse (.call q) fun xs => if xs.card = 0 then translate b else .empty
  | .one q k => .letE (.once (.call q)) fun x => translate (k x)
  | .collect q k => .collapse (.call q) fun xs => translate (k xs)

def compile (D : Definition Q V) : Equations Q V := fun q => translate (D q)

theorem negative_iff (p b : Search V) (waiting : p (.more [])) :
    Search.gather p (fun xs => if xs.card = 0 then b else Search.start (Search.exactList [])) =
      Clause.negative p b := by
  funext r
  apply propext
  constructor
  · rintro (⟨xs,h,k⟩ | h)
    · cases xs with
      | nil => exact Or.inl ⟨h,by simpa using k⟩
      | cons x xs =>
        simp only [Multiset.coe_card, List.length_cons, Nat.succ_ne_zero, ↓reduceIte] at k
        rcases k with rfl | e
        · exact Or.inr (Or.inr ⟨⟨_,waiting⟩,rfl⟩)
        · exact Or.inr (Or.inl ⟨x,xs,h,e⟩)
    · exact Or.inr (Or.inr h)
  · rintro (⟨h,k⟩ | ⟨x,xs,h,rfl⟩ | h)
    · exact Or.inl ⟨[],h,by simpa using k⟩
    · refine Or.inl ⟨x::xs,h,?_⟩
      simp [Search.start, Search.exactList]
    · exact Or.inr h

/-- The local compiler law is open in all the answers supplied to a
premise. In particular it applies unchanged beneath a fresh binder or
an additional hypothesis. -/
theorem translate_correct (o : Order) (ρ : Replies Q V) (c : Clause Q V) :
    (translate c).eval o ρ = c.read o ρ := by
  induction c with
  | fail | give => rfl
  | alt _ _ ha hb => simp only [translate, Code.eval, Clause.read, ha, hb]
  | use _ _ h | one _ _ h | collect _ _ h =>
    simp only [translate, Code.eval, Clause.read, h]
  | absent q b ih =>
    simp only [translate, Code.eval, Clause.read]
    rw [← ih, ← negative_iff _ _ (Or.inl rfl)]
    congr 1
    funext xs
    split <;> rfl

theorem compile_open (D : Definition Q V) (o : Order) :
    Equations.step (compile D) o = Definition.step D o :=
  funext fun ρ => funext fun q => translate_correct o ρ (D q)

/-- Agreement includes unfinished observations, so it remains valid
when this search is called inside a first-answer premise. -/
theorem compile_reports (D : Definition Q V) (o : Order) :
    Equations.runs (compile D) o = Reported (Definition.step D o) :=
  congrArg Reported (compile_open D o)

theorem compile_iff (D : Definition Q V) (o : Order) (q : Q) (b : Multiset V) :
    Equations.Returns (compile D) o q b ↔ Definition.Ends D o q b := by
  rw [Equations.Returns, Definition.Ends, compile_reports]

theorem Definition.unfold_at (D : Definition Q V) (o : Order) (q : Q) :
    Reported (Definition.step D o) q = (D q).read o (Reported (Definition.step D o)) := by
  rw [← compile_reports, ← translate_correct]
  exact Equations.unfold_at (compile D) o q

end Mettapedia.GSLT.Compilation.AnswerSearch
