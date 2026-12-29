module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingAdequacy

/-!
# Extensions on disjoint inputs

A fresh rule head is insufficient to protect old answers. A request
whose own clauses stay the same can call the new rule, including via
a helper. A sufficient local test is to check closure of the protected
requests and the open meaning at each of those requests. The two
implementations can use different representations of requests.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch

universe u v w
variable {Q : Type u} {V : Type v} {R : Type w}

namespace Equations

/-- A relation between requests may restrict the exported interface,
rename private judgments or relate two representations of a context. -/
def Simulates (P : Equations Q V) (P' : Equations R V) (o : Order) (rel : Q → R → Prop) :=
  ∀ (ρ : Replies Q V) (σ : Replies R V), (∀ x y, rel x y → ρ x ≤ σ y) →
    ∀ x y, rel x y → (P x).eval o ρ ≤ (P' y).eval o σ

/-- Match finite observations by induction on the calls actually made.
This also covers clients calling back into a library, and conversely. -/
theorem Simulates.reports {P : Equations Q V} {P' : Equations R V} {o : Order}
    {rel : Q → R → Prop} (localStep : Simulates P P' o rel) {x y} (h : rel x y) :
    P.runs o x ≤ P'.runs o y := by
  let Good : Replies Q V := fun q r => ∀ z, rel q z → P'.runs o z r
  have all : P.runs o ≤ Good := by
    refine Reported.least (fun _ _ _ => .stop _) ?_
    intro ρ below q r run z qr
    rw [unfold_at P' o z]
    exact localStep ρ (P'.runs o) (fun x y h _ e => below x _ e y h) q z qr r run
  exact fun r g => all x r g y h

theorem related {P : Equations Q V} {P' : Equations R V} {o : Order}
    {rel : Q → R → Prop} (forth : Simulates P P' o rel)
    (back : Simulates P' P o (fun y x => rel x y)) {x y} (h : rel x y) :
    P.runs o x = P'.runs o y :=
  le_antisymm (forth.reports h) (back.reports (x := y) (y := x) h)

end Equations

namespace Code

/-- A structural sufficient test. All continuation arms are checked,
including arms under first success and bag observation. -/
def Within (S : Q → Prop) : Code Q V → Prop
  | .empty | .quote _ => True
  | .call q => S q
  | .superpose l r => Within S l ∧ Within S r
  | .letE a k => Within S a ∧ ∀ x, Within S (k x)
  | .once a => Within S a
  | .collapse a k => Within S a ∧ ∀ b, Within S (k b)

theorem Within.mono {S : Q → Prop} {e : Code Q V} (h : Within S e) (o : Order)
    {ρ σ : Replies Q V} (sub : ∀ q, S q → ρ q ≤ σ q) :
    e.eval o ρ ≤ e.eval o σ := by
  induction e with
  | empty | quote => exact le_rfl
  | call q => exact fun _ => Or.imp id (sub q h _)
  | superpose _ _ left right => exact Search.choice_mono (left h.1) (right h.2)
  | letE _ _ producer body => exact Search.bind_mono (producer h.1) (fun x => body x (h.2 x))
  | once _ producer => exact Search.once_mono (producer h)
  | collapse _ _ producer body =>
    exact Search.gather_mono (producer h.1) (fun b => body b (h.2 b))

end Code

/-- Only the original program must pass the syntactic closure test.
A specialization or an extension need only preserve the open meaning
where the test applies. Outside the region its behavior is unrestricted. -/
theorem Equations.replace_within (P P' : Equations Q V) (o : Order) (S : Q → Prop)
    (closed : ∀ x, S x → (P x).Within S)
    (law : ∀ x, S x → ∀ ρ, (P x).eval o ρ = (P' x).eval o ρ)
    (q : Q) (inside : S q) : P.runs o q = P'.runs o q := by
  refine Equations.related (rel := fun x y => x = y ∧ S x) ?_ ?_ ⟨rfl,inside⟩
  · rintro ρ σ sub x _ ⟨rfl,hx⟩
    rw [← law x hx]
    exact (closed _ hx).mono o fun i hi => sub i i ⟨rfl,hi⟩
  · rintro ρ σ sub x y ⟨eq,hy⟩
    subst x
    rw [← law y hy]
    exact (closed _ hy).mono o fun i hi => sub i i ⟨rfl,hi⟩

namespace Regions

open Mettapedia.GSLT.Compilation.AnswerSearch.Stream

inductive Key where
  | old | helper | extra | stable
  deriving DecidableEq

open Key

def page (add : Bool) : Definition Key Bool
  | old => .use helper .give
  | helper => .use extra .give
  | extra => if add then .give true else .fail
  | stable => .give false

/-- Even the intermediary has unchanged clauses. It is the nested
request to the disjoint extension that changes an existing answer. -/
theorem indirect :
    (∀ x, x ≠ extra → page true x = page false x) ∧
    (page false).Ends .written old 0 ∧ (page true).Ends .written old {true} ∧
    ¬ (page true).Ends .written old 0 := by
  refine ⟨by intro x ne; cases x <;> first | rfl | exact False.elim (ne rfl),
    (compiled_iff ..).mpr ⟨[],3,rfl,rfl⟩, (compiled_iff ..).mpr ⟨[true],3,rfl,rfl⟩,?_⟩
  intro wrong
  obtain ⟨xs,completed,e⟩ := (compile_iff ..).mpr wrong
  rw [unique_end _ _ completed ((end_iff ..).mpr ⟨3,rfl⟩ :
    (compile (page true)).runs .written old (.done [true]))] at e
  simp at e

theorem unaffected (P : Equations Key Bool) (o : Order)
    (same : P stable = .quote false) :
    (compile (page false)).runs o stable = P.runs o stable := by
  refine Equations.replace_within _ _ _ (· = stable) ?_ ?_ _ rfl
  · rintro x rfl
    exact True.intro
  · rintro x rfl ρ
    rw [same]
    rfl

end Regions

end Mettapedia.GSLT.Compilation.AnswerSearch
