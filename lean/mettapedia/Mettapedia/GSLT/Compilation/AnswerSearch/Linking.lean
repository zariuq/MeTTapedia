module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Equations

/-!
# Unfolding, linking and replacing equation modules

Unfolding substitutes a producer for a call. It does not duplicate that
producer at the occurrences of its bound result. The selection can vary
with both caller and callee, even on a recursive edge. The leastness
argument uses an intersection of two environments for the reverse
direction; having the same fixed point alone would not prove it least.

A replacement can be justified locally in every environment, or at the
exports of a closed library. The second test allows different private
judgments, different implementations and a recursive client. Both tests
retain the finite beginnings observed by a caller using first success.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch

universe u v w z
variable {Q : Type u} {V : Type v} {R : Type w} {L : Type z}

namespace Code

/-- Only calls are substituted. The value given to each continuation
still comes from its own producer. -/
def subst (f : Q → Code R V) : Code Q V → Code R V
  | empty => empty
  | quote x => quote x
  | call q => f q
  | superpose a b => superpose (subst f a) (subst f b)
  | letE a k => letE (subst f a) fun x => subst f (k x)
  | once a => once (subst f a)
  | collapse a k => collapse (subst f a) fun b => subst f (k b)

theorem eval_subst (o : Order) (ρ : Replies R V) (f : Q → Code R V) (e : Code Q V) :
    eval o ρ (subst f e) = eval o (fun q => eval o ρ (f q)) e := by
  induction e with
  | empty | quote => rfl
  | call q =>
    funext r
    apply propext
    exact ⟨Or.inr, by rintro (rfl | h); exact stoppable _ _ _; exact h⟩
  | superpose _ _ a b => simp only [subst,eval,a,b]
  | letE _ _ a k | collapse _ _ a k => simp only [subst,eval,a,k]
  | once _ a => simp only [subst,eval,a]

theorem rename_eval (o : Order) (ρ : Replies R V) (f : Q → R) (e : Code Q V) :
    eval o ρ (subst (fun q => call (f q)) e) = eval o (ρ ∘ f) e := by
  induction e with
  | empty | quote | call => rfl
  | superpose _ _ a b => simp only [subst,eval,a,b]
  | letE _ _ a k | collapse _ _ a k => simp only [subst,eval,a,k]
  | once _ a => simp only [subst,eval,a]

end Code

namespace Equations

variable (P : Equations Q V) (o : Order)

theorem fixed : step P o (runs P o) = runs P o :=
  funext fun q => (unfold_at P o q).symm

theorem least {ρ : Replies Q V} (base : ∀ q, ρ q (.more []))
    (h : step P o ρ ≤ ρ) : runs P o ≤ ρ :=
  Reported.least base fun _ le => (step_mono P o le).trans h

/-- Every equation locally preserves its open behavior. No restriction
on whether the module calls back into itself is needed. -/
theorem replace_open {P' : Equations Q V}
    (law : ∀ q ρ, (P q).eval o ρ = (P' q).eval o ρ) :
    runs P o = runs P' o := by
  have eq : step P o = step P' o := funext fun ρ => funext fun q => law q ρ
  exact congrArg Reported eq

def inlineCall (choose : Q → Bool) (q : Q) : Code Q V :=
  if choose q then P q else .call q

def inlineProgram (choose : Q → Q → Bool) : Equations Q V :=
  fun q => (P q).subst (inlineCall P (choose q))

theorem eval_inlineCall (choose : Q → Bool) (q : Q) :
    Code.eval o (runs P o) (inlineCall P choose q) = runs P o q := by
  unfold inlineCall
  split
  · exact (unfold_at P o q).symm
  · funext r
    apply propext
    exact ⟨by rintro (rfl | h); exact Reported.stop q; exact h,Or.inr⟩

/-- Inline calls at any selected edges. The transformed program can
cycle through entirely different internal calls. -/
theorem inline_correct (choose : Q → Q → Bool) :
    runs (inlineProgram P choose) o = runs P o := by
  let G := inlineProgram P choose
  apply le_antisymm
  · refine least G o (ρ := runs P o) (fun q => .stop q) ?_
    intro q r h
    change Code.eval o (runs P o) ((P q).subst _) r at h
    rw [Code.eval_subst] at h
    simp only [eval_inlineCall] at h
    rwa [unfold_at P o q]
  · let ρ := runs G o
    let both : Replies Q V := fun q r => ρ q r ∧ step P o ρ q r
    have le : both ≤ ρ := fun _ _ h => h.1
    have le' (q : Q) : both ≤ fun i => Code.eval o ρ (inlineCall P (choose q) i) := by
      intro i r h
      unfold inlineCall
      split
      · exact h.2
      · exact Or.inr h.1
    refine le_trans (least P o (ρ := both)
      (fun q => ⟨.stop q,Code.stoppable _ _ _⟩) ?_) le
    intro q r h
    refine ⟨?_, step_mono P o le q r h⟩
    change runs G o q r
    rw [unfold_at G o q]
    change Code.eval o ρ ((P q).subst _) r
    rw [Code.eval_subst]
    exact Code.eval_mono o (P q) (le' q) r h

/-- A client can name only the exports selected by its import map.
Its own recursive calls are left alone. -/
def link (expose : R → Q) (client : L → Code (R ⊕ L) V) : Equations (Q ⊕ L) V
  | .inl q => (P q).subst (fun x => .call (.inl x))
  | .inr c => (client c).subst (fun x => .call (Sum.map expose id x))

theorem library_runs (expose : R → Q) (client : L → Code (R ⊕ L) V) (q : Q) :
    runs (link P expose client) o (.inl q) = runs P o q := by
  let G := link P expose client
  let ρ : Replies (Q ⊕ L) V := Sum.elim (runs P o) (fun _ _ => True)
  have incl : runs G o ≤ ρ := by
    refine least G o ?_ ?_
    · rintro (x | c)
      · exact .stop x
      · exact True.intro
    · rintro (x | c) r h
      · change Code.eval o ρ ((P x).subst _) r at h
        rw [Code.rename_eval] at h
        change runs P o x r
        rwa [unfold_at P o x]
      · exact True.intro
  have rev : runs P o ≤ runs G o ∘ Sum.inl := by
    refine least P o (fun x => .stop _) ?_
    intro x r h
    change runs G o (.inl x) r
    rw [unfold_at G o (.inl x)]
    change Code.eval o (runs G o) ((P x).subst _) r
    rwa [Code.rename_eval]
  exact le_antisymm (incl (.inl q)) (rev q)

def clientStep (exports : Replies R V) (client : L → Code (R ⊕ L) V) (order : Order)
    (ρ : Replies L V) : Replies L V :=
  fun c => Code.eval order (Sum.elim exports ρ) (client c)

/-- A sealed implementation may instead be supplied by an answer
interface. The two recursive systems have exactly the same observations. -/
theorem link_iff (expose : R → Q) (client : L → Code (R ⊕ L) V) (c : L) :
    runs (link P expose client) o (.inr c) =
      Reported (clientStep (runs P o ∘ expose) client o) c := by
  let G := link P expose client
  let F := clientStep (runs P o ∘ expose) client o
  let ρ := Sum.elim (runs P o) (Reported F)
  have incl : runs G o ≤ ρ := by
    refine least G o ?_ ?_
    · rintro (x | y) <;> exact .stop _
    · rintro (x | y) r h
      · change Code.eval o ρ ((P x).subst _) r at h
        rw [Code.rename_eval] at h
        change runs P o x r
        rwa [unfold_at P o x]
      · change Code.eval o ρ ((client y).subst _) r at h
        rw [Code.rename_eval] at h
        have eq : ρ ∘ Sum.map expose id = Sum.elim (runs P o ∘ expose) (Reported F) := by
          funext i; cases i <;> rfl
        rw [eq] at h
        exact Reported.step (ρ := Reported F) (fun _ _ a => a) h
  have rev : Reported F ≤ runs G o ∘ Sum.inr := by
    refine Reported.least (fun _ => .stop _) ?_
    intro σ small y r h
    change runs G o (.inr y) r
    rw [unfold_at G o (.inr y)]
    change Code.eval o (runs G o) ((client y).subst _) r
    rw [Code.rename_eval]
    have le : Sum.elim (runs P o ∘ expose) σ ≤ runs G o ∘ Sum.map expose id := by
      rintro (q | j) t ht
      · change runs (link P expose client) o (.inl (expose q)) t
        rwa [library_runs]
      · exact small _ _ ht
    exact Code.eval_mono o (client y) le r h
  exact le_antisymm (incl (.inr c)) (rev c)

/-- Equality of the public interface suffices even if the private
question types are different. -/
theorem replace_library {Q' : Type*} (P' : Equations Q' V) (a : R → Q) (b : R → Q')
    (same : ∀ r, runs P o (a r) = runs P' o (b r))
    (client : L → Code (R ⊕ L) V) (c : L) :
    runs (link P a client) o (.inr c) = runs (link P' b client) o (.inr c) := by
  rw [link_iff, link_iff]
  have equal : runs P o ∘ a = runs P' o ∘ b := funext same
  rw [equal]

end Equations

/-- Unfolding commutes with the observation of a completed answer bag. -/
theorem inline_iff (D : Definition Q V) (o : Order) (choose : Q → Q → Bool)
    (q : Q) (b : Multiset V) :
    Equations.Returns (Equations.inlineProgram (compile D) choose) o q b ↔
      Definition.Ends D o q b := by
  rw [Equations.Returns, Equations.inline_correct]
  exact compile_iff D o q b

end Mettapedia.GSLT.Compilation.AnswerSearch
