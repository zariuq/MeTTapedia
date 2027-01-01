module

public import Mettapedia.GSLT.LanguageDef.RestOccurrenceTyping
public import Mettapedia.OSLF.MeTTaIL.GeneralTypedSites

/-!
# Conditions on the typed occurrences of a schema

A slot is either a term variable or the remainder of a collection.
The latter has a structural collection type even if the collection
itself has a named carrier. A condition on slots can use the whole
binder telescope, the position and the distinction between those
two uses. Descent uses the typing of the existing one-hole context.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.TypedSlots

open Mettapedia.OSLF.MeTTaIL Syntax DerivedContexts
open GeneralTypedSites (contextAddress)
open WellSorted

abbrev Test := String → List ℕ → List TypeExpr → TypeExpr → Option CollType → Prop

inductive Slot (δ : FreeTypeContext) :
    Pattern → TypeExpr → String → List ℕ → TypeExpr → Option CollType → Prop where
  | term {x t} (lookup : δ x = some t) : Slot δ (.fvar x) t x [] t none
  | tail {x t k xs s} (lookup : δ x = some (.collection k t)) :
      Slot δ (.collection k xs (some x)) s x [xs.length] (.collection k t) (some k)

variable {l : LanguageDef.Source} {δ : FreeTypeContext} {need : Test}
  {path : List ℕ} {Γ Δ : List TypeExpr} {s t : TypeExpr} {p q : Pattern}

def Covers (l : LanguageDef.Source) (δ : FreeTypeContext) (need : Test)
    (path : List ℕ) (Γ : List TypeExpr) (p : Pattern) (s : TypeExpr) : Prop :=
  ∀ {q} (c : OneHoleContext) {Δ u x offset t k}, p = c.fill q →
    TypedAt l δ q c Γ s Δ u → Slot δ q u x offset t k →
      need x (path ++ contextAddress c ++ offset) Δ t k

namespace Covers

theorem map {other : Test} (h : Covers l δ need path Γ p s)
    (f : ∀ x pos locals sort kind, need x pos locals sort kind → other x pos locals sort kind) :
    Covers l δ other path Γ p s := by
  intro q c Δ u x offset t k e loc slot
  exact f _ _ _ _ _ (h c e loc slot)

theorem term {x} (h : Covers l δ need path Γ (.fvar x) t) (lookup : δ x = some t) :
    need x path Γ t none := by
  simpa only [contextAddress, List.append_nil] using
    h .hole rfl (.here (.fvar lookup)) (.term lookup)

theorem tail {x k xs} (h : Covers l δ need path Γ (.collection k xs (some x)) s)
    (typed : HasType l δ Γ (.collection k xs (some x)) s)
    (lookup : δ x = some (.collection k t)) :
    need x (path ++ [xs.length]) Γ (.collection k t) (some k) := by
  simpa only [contextAddress, List.append_nil] using
    h .hole rfl (.here typed) (.tail lookup)

theorem child (h : Covers l δ need path Γ p s) (i : ℕ)
    (place : ∀ {a} (c : OneHoleContext) {Θ u}, q = c.fill a → TypedAt l δ a c Δ t Θ u →
      ∃ b, p = b.fill a ∧ TypedAt l δ a b Γ s Θ u ∧ contextAddress b = i :: contextAddress c) :
    Covers l δ need (path ++ [i]) Δ q t := by
  intro a c Θ u x offset v k eq loc slot
  obtain ⟨b,fill,outer,address⟩ := place c eq loc
  simpa only [address, List.append_assoc, List.cons_append, List.nil_append] using h b fill outer slot

theorem binder {n} (h : Covers l δ need path Γ (.lambda n p) (.arrow s t)) :
    Covers l δ need (path ++ [0]) (s :: Γ) p t := by
  apply h.child
  rintro a c Θ u rfl loc
  exact ⟨.lambda n c,rfl,.lambda loc,rfl⟩

theorem binders {n ns} (h : Covers l δ need path Γ (.multiLambda n ns p) (.arrow (.multiBinder s) t)) :
    Covers l δ need (path ++ [0]) (List.replicate n s ++ Γ) p t := by
  apply h.child
  rintro a c Θ u rfl loc
  exact ⟨.multiLambda n ns c,rfl,.multiLambda loc,rfl⟩

theorem body (h : Covers l δ need path Γ (.subst p q) t) (arg : HasType l δ Γ q s) :
    Covers l δ need (path ++ [0]) (s :: Γ) p t := by
  apply h.child
  rintro a c Θ u rfl loc
  exact ⟨.substBody c q,rfl,.substBody arg loc,rfl⟩

theorem replacement (h : Covers l δ need path Γ (.subst p q) t) (b : HasType l δ (s :: Γ) p t) :
    Covers l δ need (path ++ [1]) Γ q s := by
  apply h.child
  rintro a c Θ u rfl loc
  exact ⟨.substReplacement p c,rfl,.substReplacement b loc,rfl⟩

end Covers

/-- A position in a list of constructor fields and the corresponding
position in the signature must advance together. -/
def Fields (l : LanguageDef.Source) (δ : FreeTypeContext) (need : Test) (path : List ℕ)
    (Γ : List TypeExpr) (i : ℕ) (xs : List Pattern) (ps : List TermParam) : Prop :=
  ∀ (before : List Pattern) {x after} (left : List TermParam) {a right s},
    xs = before ++ x :: after → ps = left ++ a :: right →
    left.length = before.length → parameterType? a = some s →
    Covers l δ need (path ++ [i + before.length]) Γ x s

def Members (l : LanguageDef.Source) (δ : FreeTypeContext) (need : Test) (path : List ℕ)
    (Γ : List TypeExpr) (i : ℕ) (xs : List Pattern) (s : TypeExpr) : Prop :=
  ∀ (before : List Pattern) {x after}, xs = before ++ x :: after →
    Covers l δ need (path ++ [i + before.length]) Γ x s

variable {xs : List Pattern} {a : TermParam} {ps : List TermParam} {i : ℕ}

theorem Fields.head (h : Fields l δ need path Γ i (p :: xs) (a :: ps)) (eq : parameterType? a = some t) :
    Covers l δ need (path ++ [i]) Γ p t := h [] [] rfl rfl rfl eq

theorem Fields.tail (h : Fields l δ need path Γ i (p :: xs) (a :: ps)) :
    Fields l δ need path Γ (i+1) xs ps := by
  rintro before x after left b right s rfl rfl len ty
  rw [show i + 1 + before.length = i + (p :: before).length by rw [List.length_cons]; omega]
  exact h (p :: before) (a :: left) rfl rfl (congrArg Nat.succ len) ty

theorem Members.head (h : Members l δ need path Γ i (p :: xs) s) :
    Covers l δ need (path ++ [i]) Γ p s := h [] rfl

theorem Members.tail (h : Members l δ need path Γ i (p :: xs) s) :
    Members l δ need path Γ (i+1) xs s := by
  rintro before x after rfl
  rw [show i + 1 + before.length = i + (p :: before).length by rw [List.length_cons]; omega]
  exact h (p :: before) rfl

variable {r : GrammarRule} {k : CollType} {tail : Option String}

theorem Covers.fields (h : Covers l δ need path Γ (.apply r.label xs) (.base r.category))
    (rule : r ∈ l.terms) (usual : ¬ UsesBareCollection r)
    (args : ArgumentsHaveTypes l δ Γ xs r.params) :
    Fields l δ need path Γ 0 xs r.params := by
  rintro before x after left a right s rfl row len ty
  rw [Nat.zero_add]
  apply h.child
  rintro z c Θ u rfl loc
  exact ⟨.apply r.label before c after,rfl,.application rule usual args row len ty loc,rfl⟩

theorem Covers.members (h : Covers l δ need path Γ (.collection k xs tail) (.collection k t))
    (all : ElementsHaveType l δ Γ xs t) : Members l δ need path Γ 0 xs t := by
  rintro before x after rfl
  rw [Nat.zero_add]
  apply h.child
  rintro z c Θ u rfl loc
  exact ⟨.collection k before c after tail,rfl,.collection all loc,rfl⟩

theorem Covers.named {name} (h : Covers l δ need path Γ (.collection k xs tail) (.base r.category))
    (rule : r ∈ l.terms) (carrier : r.bareParams = [.simple name (.collection k t)])
    (all : ElementsHaveType l δ Γ xs t) : Members l δ need path Γ 0 xs t := by
  rintro before x after rfl
  rw [Nat.zero_add]
  apply h.child
  rintro z c Θ u rfl loc
  exact ⟨.collection k before c after tail,rfl,.collectionConstructor rule carrier all loc,rfl⟩

end Mettapedia.GSLT.LanguageDef.TypedSlots
