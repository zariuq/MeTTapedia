module

public import Mettapedia.GSLT.Control.AddressedFrames
public import Mettapedia.OSLF.MeTTaIL.CanonicalBags

/-!
# Coherence of the framed step with the collection laws

The order in which a bag or a set lists its members is presentation, and so are a set's
repetitions. A framed step reads a presentation: an element frame selects an occurrence by its
position, a cut selects members by codes. This file proves that the step does not depend on the
presentation, in the sense of rewriting modulo axioms.

* **Permutations** (`PermStep`, `PermSame`): the members of one bag or set permuted, in any
  context. They are the axioms. A step commutes with them: if `p` steps to `q` at an address and
  `p'` permutes `p`, then `p'` steps, at the address transported along the permutation, to a
  permutation of `q` (`framedAt_permStep`, `framedAt_permSame`). The element index moves with the
  permutation, a cut's codes are permuted with the members, and the part is permuted.
* **Repetitions in a set** are not an axiom of the step but a normal form: a step consumes the
  occurrence it selects, so `{A, A, B}`, which presents the same set as `{A, B}`, keeps an `A`
  where `{A, B}` keeps none. The canonical form (`CanonicalBags.canon`) removes them, as a runtime
  that deduplicates sets does. On presentations whose sets repeat no member (`Reduced`), the
  canonical form is a permutation (`permSame_canon`), so a step from any such presentation and a
  step from its canonical form match each other (`canon_simulates`, `simulates_canon`). Modulo
  the set laws, keeping a member beside its contractum is replacing one of two copies
  (`keep_as_element`).
* **What the theorem asks of a root contraction**: that a permuted redex contracts to a
  permutation of the contractum (`RootCoherent`), that it reads no names, and that it keeps local
  closure (`KeepsClosed`). A rule with no repeated metavariable is coherent as written; a rule that
  repeats one is coherent when the repetitions are compared up to permutation, as a rule applied
  modulo the laws is (`RootModulo`, `rootModulo_coherent`). The frames must read only shapes
  (`FrameSet.ShapeOnly`), as the frames a language declares do (`declared_shapeOnly`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (openBVar closeFVar freeVars lc_at lc_at_list)
open Mettapedia.OSLF.MeTTaIL.CollectionLaws (Laws splice)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (Unordered BagStep Same canon)
open Mettapedia.GSLT.LanguageDef.Pattern (renameFVars)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames closeNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Selector Address Take partOf restOf Cut Segment partOf_map restOf_map)

/-! ## Permutations -/

/-- **One permutation**: the members of one bag or set listed in another order, in any context. -/
inductive PermStep : Pattern → Pattern → Prop where
  | permute {kind : CollType} {elements permuted : List Pattern} {rest : Option String} :
      Unordered kind = true → elements.Perm permuted →
      PermStep (.collection kind elements rest) (.collection kind permuted rest)
  | apply {label : String} {args : List Pattern} {i : Nat} {x y : Pattern} :
      args[i]? = some x → PermStep x y → PermStep (.apply label args) (.apply label (args.set i y))
  | lambda {binder : Option String} {body changed : Pattern} :
      PermStep body changed → PermStep (.lambda binder body) (.lambda binder changed)
  | multiLambda {arity : Nat} {binders : List String} {body changed : Pattern} :
      PermStep body changed → PermStep (.multiLambda arity binders body) (.multiLambda arity binders changed)
  | substBody {body changed replacement : Pattern} :
      PermStep body changed → PermStep (.subst body replacement) (.subst changed replacement)
  | substReplacement {body replacement changed : Pattern} :
      PermStep replacement changed → PermStep (.subst body replacement) (.subst body changed)
  | element {kind : CollType} {elements : List Pattern} {rest : Option String} {i : Nat} {x y : Pattern} :
      elements[i]? = some x → PermStep x y →
      PermStep (.collection kind elements rest) (.collection kind (elements.set i y) rest)

/-- **Presentations of one term up to permutation.** -/
abbrev PermSame : Pattern → Pattern → Prop := Relation.EqvGen PermStep

theorem lt_of_getElem? {α : Type} {l : List α} {i : Nat} {x : α} (at' : l[i]? = some x) : i < l.length :=
  (List.getElem?_eq_some_iff.mp at').1

theorem getElem_of_getElem? {α : Type} {l : List α} {i : Nat} {x : α} (at' : l[i]? = some x) :
    l[i]'(lt_of_getElem? at') = x :=
  (List.getElem?_eq_some_iff.mp at').2

theorem set_getElem?_self {α : Type} {l : List α} {i : Nat} {x : α} (at' : l[i]? = some x) :
    l.set i x = l := by
  apply List.ext_getElem?
  intro j
  by_cases same : j = i
  · subst same
    rw [List.getElem?_set_self (lt_of_getElem? at'), at']
  · rw [List.getElem?_set_ne (Ne.symm same)]

theorem set_set_self {α : Type} (l : List α) (i : Nat) (x y : α) : (l.set i x).set i y = l.set i y := by
  simp

/-- **A permutation is undone by a permutation.** -/
theorem PermStep.symm {a b : Pattern} (step : PermStep a b) : PermStep b a := by
  induction step with
  | permute unordered permutation => exact .permute unordered permutation.symm
  | @apply label args i x y at' _ ih =>
      have within : i < args.length := lt_of_getElem? at'
      have back := PermStep.apply (label := label) (args := args.set i y) (i := i)
        (by rw [List.getElem?_set_self within]) ih
      rwa [set_set_self, set_getElem?_self at'] at back
  | lambda _ ih => exact .lambda ih
  | multiLambda _ ih => exact .multiLambda ih
  | substBody _ ih => exact .substBody ih
  | substReplacement _ ih => exact .substReplacement ih
  | @element kind elements rest i x y at' _ ih =>
      have within : i < elements.length := lt_of_getElem? at'
      have back := PermStep.element (kind := kind) (elements := elements.set i y) (rest := rest) (i := i)
        (by rw [List.getElem?_set_self within]) ih
      rwa [set_set_self, set_getElem?_self at'] at back

theorem set_split {α : Type} {l : List α} {i : Nat} {x : α} (at' : l[i]? = some x) (y : α) :
    l = l.take i ++ x :: l.drop (i + 1) ∧ l.set i y = l.take i ++ y :: l.drop (i + 1) := by
  have within : i < l.length := lt_of_getElem? at'
  constructor
  · conv_lhs => rw [← List.take_append_drop i l]
    rw [List.drop_eq_getElem_cons within, getElem_of_getElem? at']
  · rw [List.set_eq_take_append_cons_drop]
    simp [within]

/-- **A permutation is a step of the collection laws.** -/
theorem PermStep.toBagStep {a b : Pattern} (step : PermStep a b) : BagStep a b := by
  induction step with
  | permute unordered permutation => exact .permute unordered permutation
  | @apply label args i x y at' _ ih =>
      obtain ⟨before, after⟩ := set_split at' y
      have step := BagStep.apply (label := label) (before := args.take i) (after := args.drop (i + 1)) ih
      rwa [← before, ← after] at step
  | lambda _ ih => exact .lambda ih
  | multiLambda _ ih => exact .multiLambda ih
  | substBody _ ih => exact .substBody ih
  | substReplacement _ ih => exact .substReplacement ih
  | @element kind elements rest i x y at' _ ih =>
      obtain ⟨before, after⟩ := set_split at' y
      have step := BagStep.element (kind := kind) (rest := rest) (before := elements.take i)
        (after := elements.drop (i + 1)) ih
      rwa [← before, ← after] at step

/-- Presentations alike up to permutation present one term. -/
theorem PermSame.toSame {a b : Pattern} (same : PermSame a b) : Same a b := by
  rw [Mettapedia.OSLF.MeTTaIL.CanonicalBags.same_iff]
  induction same with
  | rel _ _ step => exact .rel _ _ step.toBagStep
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ first second => exact .trans _ _ _ first second

theorem reverse_chain {a b : Pattern} (chain : Relation.ReflTransGen PermStep a b) :
    Relation.ReflTransGen PermStep b a := by
  induction chain with
  | refl => exact .refl
  | tail _ step back => exact .head step.symm back

/-- Along permutations, one step at a time. -/
theorem PermSame.chain {a b : Pattern} (same : PermSame a b) : Relation.ReflTransGen PermStep a b := by
  induction same with
  | rel _ _ step => exact .single step
  | refl => exact .refl
  | symm _ _ _ ih => exact reverse_chain ih
  | trans _ _ _ _ _ first second => exact first.trans second

/-! ### Congruence -/

theorem PermSame.of_step {a b : Pattern} (step : PermStep a b) : PermSame a b := .rel _ _ step

theorem PermSame.lift {f : Pattern → Pattern} (lifts : ∀ {a b}, PermStep a b → PermStep (f a) (f b))
    {a b : Pattern} (same : PermSame a b) : PermSame (f a) (f b) := by
  induction same with
  | rel _ _ step => exact .rel _ _ (lifts step)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ first second => exact .trans _ _ _ first second

theorem PermSame.apply_set {label : String} {args : List Pattern} {i : Nat} (within : i < args.length)
    {x y : Pattern} (same : PermSame x y) :
    PermSame (.apply label (args.set i x)) (.apply label (args.set i y)) :=
  PermSame.lift (f := fun z => .apply label (args.set i z)) (fun {a b} step => by
    have := PermStep.apply (label := label) (args := args.set i a) (i := i)
      (by rw [List.getElem?_set_self within]) step
    rwa [set_set_self] at this) same

theorem PermSame.element_set {kind : CollType} {elements : List Pattern} {rest : Option String} {i : Nat}
    (within : i < elements.length) {x y : Pattern} (same : PermSame x y) :
    PermSame (.collection kind (elements.set i x) rest) (.collection kind (elements.set i y) rest) :=
  PermSame.lift (f := fun z => .collection kind (elements.set i z) rest) (fun {a b} step => by
    have := PermStep.element (kind := kind) (elements := elements.set i a) (rest := rest) (i := i)
      (by rw [List.getElem?_set_self within]) step
    rwa [set_set_self] at this) same

theorem PermSame.withBody {b body : Pattern} {n : Nat} (binder : binderOf b = some (n, body)) {x y : Pattern}
    (same : PermSame x y) : PermSame (withBody b x) (withBody b y) := by
  rcases binderOf_eq_some binder with ⟨h, rfl, rfl⟩ | ⟨names, rfl⟩
  · exact PermSame.lift (f := fun z => .lambda h z) (fun step => .lambda step) same
  · exact PermSame.lift (f := fun z => .multiLambda n names z) (fun step => .multiLambda step) same

/-! ### Opening and closing -/

theorem PermStep.opening {a b : Pattern} (step : PermStep a b) :
    ∀ (k : Nat) (u : Pattern), PermStep (openBVar k u a) (openBVar k u b) := by
  induction step with
  | permute unordered permutation =>
      intro k u
      simp only [openBVar]
      exact .permute unordered (permutation.map _)
  | @apply label args i x y at' _ ih =>
      intro k u
      simp only [openBVar]
      rw [List.map_set]
      exact .apply (by rw [List.getElem?_map, at']; rfl) (ih k u)
  | lambda _ ih => intro k u; simp only [openBVar]; exact .lambda (ih _ _)
  | multiLambda _ ih => intro k u; simp only [openBVar]; exact .multiLambda (ih _ _)
  | substBody _ ih => intro k u; simp only [openBVar]; exact .substBody (ih _ _)
  | substReplacement _ ih => intro k u; simp only [openBVar]; exact .substReplacement (ih _ _)
  | @element kind elements rest i x y at' _ ih =>
      intro k u
      simp only [openBVar]
      rw [List.map_set]
      exact .element (by rw [List.getElem?_map, at']; rfl) (ih k u)

theorem PermStep.closing {a b : Pattern} (step : PermStep a b) :
    ∀ (k : Nat) (x : String), PermStep (closeFVar k x a) (closeFVar k x b) := by
  induction step with
  | permute unordered permutation =>
      intro k x
      simp only [closeFVar]
      exact .permute unordered (permutation.map _)
  | @apply label args i x' y at' _ ih =>
      intro k x
      simp only [closeFVar]
      rw [List.map_set]
      exact .apply (by rw [List.getElem?_map, at']; rfl) (ih k x)
  | lambda _ ih => intro k x; simp only [closeFVar]; exact .lambda (ih _ _)
  | multiLambda _ ih => intro k x; simp only [closeFVar]; exact .multiLambda (ih _ _)
  | substBody _ ih => intro k x; simp only [closeFVar]; exact .substBody (ih _ _)
  | substReplacement _ ih => intro k x; simp only [closeFVar]; exact .substReplacement (ih _ _)
  | @element kind elements rest i x' y at' _ ih =>
      intro k x
      simp only [closeFVar]
      rw [List.map_set]
      exact .element (by rw [List.getElem?_map, at']; rfl) (ih k x)

theorem PermStep.openingNames {a b : Pattern} (step : PermStep a b) :
    ∀ (xs : List String) (d : Nat), PermStep (openNames d xs a) (openNames d xs b)
  | [], _ => step
  | x :: xs, d => by
      simp only [Mettapedia.GSLT.LanguageDef.NamedFreeContext.openNames]
      exact (PermStep.openingNames step xs (d + 1)).opening d (.fvar x)

theorem PermStep.closingNames {a b : Pattern} (step : PermStep a b) :
    ∀ (xs : List String) (d : Nat), PermStep (closeNames d xs a) (closeNames d xs b)
  | [], _ => step
  | x :: xs, d => by
      simp only [Mettapedia.GSLT.LanguageDef.NamedFreeContext.closeNames]
      exact PermStep.closingNames (step.closing d x) xs (d + 1)

/-! ### Local closure -/

theorem lc_at_list_iff (k : Nat) : ∀ l : List Pattern, lc_at_list k l = true ↔ ∀ p ∈ l, lc_at k p = true
  | [] => by simp [lc_at_list]
  | p :: ps => by simp [lc_at_list, lc_at_list_iff k ps]

theorem lc_at_list_set {k : Nat} {l : List Pattern} (closed : lc_at_list k l = true) (i : Nat) {y : Pattern}
    (closedY : lc_at k y = true) : lc_at_list k (l.set i y) = true := by
  rw [lc_at_list_iff] at closed ⊢
  intro p member
  rcases List.mem_or_eq_of_mem_set member with member | rfl
  · exact closed p member
  · exact closedY

/-- **A permutation keeps local closure.** -/
theorem PermStep.lc_at_eq {a b : Pattern} (step : PermStep a b) : ∀ k : Nat, lc_at k a = lc_at k b := by
  induction step with
  | permute _ permutation =>
      intro k
      simp only [lc_at]
      apply Bool.eq_iff_iff.mpr
      rw [lc_at_list_iff, lc_at_list_iff]
      exact ⟨fun h p member => h p (permutation.mem_iff.mpr member),
        fun h p member => h p (permutation.mem_iff.mp member)⟩
  | @apply label args i x y at' _ ih =>
      intro k
      simp only [lc_at]
      apply Bool.eq_iff_iff.mpr
      have within : i < args.length := lt_of_getElem? at'
      rw [lc_at_list_iff, lc_at_list_iff]
      constructor
      · intro h p member
        rcases List.mem_or_eq_of_mem_set member with member | rfl
        · exact h p member
        · rw [← ih k]; exact h x (List.mem_of_getElem? at')
      · intro h p member
        obtain ⟨j, jWithin, rfl⟩ := List.getElem_of_mem member
        by_cases same : j = i
        · subst same
          have got : args[j] = x := by
            have := List.getElem?_eq_getElem jWithin
            rw [at'] at this
            exact (Option.some.inj this).symm
          rw [got, ih k]
          exact h y (List.mem_iff_getElem?.mpr ⟨j, List.getElem?_set_self within⟩)
        · have := h args[j] (List.mem_iff_getElem?.mpr ⟨j, by
            rw [List.getElem?_set_ne (Ne.symm same), List.getElem?_eq_getElem jWithin]⟩)
          exact this
  | lambda _ ih => intro k; simp only [lc_at]; exact ih _
  | multiLambda _ ih => intro k; simp only [lc_at]; exact ih _
  | substBody _ ih => intro k; simp only [lc_at]; rw [ih]
  | substReplacement _ ih => intro k; simp only [lc_at]; rw [ih]
  | @element kind elements rest i x y at' _ ih =>
      intro k
      simp only [lc_at]
      apply Bool.eq_iff_iff.mpr
      have within : i < elements.length := lt_of_getElem? at'
      rw [lc_at_list_iff, lc_at_list_iff]
      constructor
      · intro h p member
        rcases List.mem_or_eq_of_mem_set member with member | rfl
        · exact h p member
        · rw [← ih k]; exact h x (List.mem_of_getElem? at')
      · intro h p member
        obtain ⟨j, jWithin, rfl⟩ := List.getElem_of_mem member
        by_cases same : j = i
        · subst same
          have got : elements[j] = x := by
            have := List.getElem?_eq_getElem jWithin
            rw [at'] at this
            exact (Option.some.inj this).symm
          rw [got, ih k]
          exact h y (List.mem_iff_getElem?.mpr ⟨j, List.getElem?_set_self within⟩)
        · exact h elements[j] (List.mem_iff_getElem?.mpr ⟨j, by
            rw [List.getElem?_set_ne (Ne.symm same), List.getElem?_eq_getElem jWithin]⟩)

/-! ## Lists along a permutation -/

section Lists

variable {α β : Type}

/-- **An occurrence moves with the permutation**: replacing it gives permuted lists. -/
theorem perm_set {l₁ l₂ : List α} (perm : l₁.Perm l₂) {i : Nat} {x : α} (at' : l₁[i]? = some x) (y : α) :
    ∃ j, l₂[j]? = some x ∧ (l₁.set i y).Perm (l₂.set j y) := by
  obtain ⟨j, at₂⟩ := List.mem_iff_getElem?.mp (perm.mem_iff.mp (List.mem_of_getElem? at'))
  refine ⟨j, at₂, ?_⟩
  obtain ⟨split₁, set₁⟩ := set_split at' y
  obtain ⟨split₂, set₂⟩ := set_split at₂ y
  rw [set₁, set₂]
  have middle : (l₁.take i ++ l₁.drop (i + 1)).Perm (l₂.take j ++ l₂.drop (j + 1)) := by
    have whole := perm
    rw [split₁, split₂] at whole
    exact (List.perm_middle.symm.trans (whole.trans List.perm_middle)).cons_inv
  exact List.perm_middle.trans ((middle.cons y).trans List.perm_middle.symm)

/-- **A list beside the members moves with them**: codes, one per member, are permuted along. -/
theorem perm_zip {l₁ l₂ : List β} (perm : l₁.Perm l₂) :
    ∀ {c₁ : List α}, c₁.length = l₁.length → ∃ c₂ : List α, c₂.length = l₂.length ∧ (c₁.zip l₁).Perm (c₂.zip l₂) := by
  induction perm with
  | nil =>
      intro c₁ length
      exact ⟨[], rfl, by rw [List.length_eq_zero_iff.mp length]⟩
  | cons x _ ih =>
      intro c₁ length
      match c₁, length with
      | c :: cs, length =>
          obtain ⟨cs₂, length₂, perm₂⟩ := ih (by simpa using length)
          exact ⟨c :: cs₂, by simp [length₂], by simpa using perm₂.cons (c, x)⟩
  | swap x y l =>
      intro c₁ length
      match c₁, length with
      | c :: d :: cs, _ =>
          refine ⟨d :: c :: cs, by simp_all, ?_⟩
          simp only [List.zip_cons_cons]
          exact List.Perm.swap _ _ _
  | trans _ _ ih₁ ih₂ =>
      intro c₁ length
      obtain ⟨c₂, length₂, perm₂⟩ := ih₁ length
      obtain ⟨c₃, length₃, perm₃⟩ := ih₂ length₂
      exact ⟨c₃, length₃, perm₂.trans perm₃⟩

theorem partOf_eq_zip : ∀ (codes : List Take) (l : List α),
    partOf codes l = ((codes.zip l).filter (fun pair => pair.1 != .stay)).map (·.2)
  | k :: ks, x :: xs => by
      by_cases stay : k = .stay <;> simp [partOf, stay, partOf_eq_zip ks xs]
  | [], _ => by simp [partOf]
  | _ :: _, [] => by simp [partOf]

theorem restOf_eq_zip : ∀ (codes : List Take) (l : List α),
    restOf codes l = ((codes.zip l).filter (fun pair => pair.1 != .consume)).map (·.2)
  | k :: ks, x :: xs => by
      by_cases consume : k = .consume <;> simp [restOf, consume, restOf_eq_zip ks xs]
  | [], _ => by simp [restOf]
  | _ :: _, [] => by simp [restOf]

theorem partOf_perm {c₁ c₂ : List Take} {l₁ l₂ : List α} (perm : (c₁.zip l₁).Perm (c₂.zip l₂)) :
    (partOf c₁ l₁).Perm (partOf c₂ l₂) := by
  rw [partOf_eq_zip, partOf_eq_zip]
  exact (perm.filter _).map _

theorem restOf_perm {c₁ c₂ : List Take} {l₁ l₂ : List α} (perm : (c₁.zip l₁).Perm (c₂.zip l₂)) :
    (restOf c₁ l₁).Perm (restOf c₂ l₂) := by
  rw [restOf_eq_zip, restOf_eq_zip]
  exact (perm.filter _).map _

theorem codes_perm {c₁ c₂ : List Take} {l₁ l₂ : List α} (length₁ : c₁.length = l₁.length)
    (length₂ : c₂.length = l₂.length) (perm : (c₁.zip l₁).Perm (c₂.zip l₂)) : c₁.Perm c₂ := by
  have := perm.map Prod.fst
  rwa [List.map_fst_zip (by omega), List.map_fst_zip (by omega)] at this

/-- **A cut stays a cut when its codes are permuted.** -/
theorem cut_perm {set : Bool} {c₁ c₂ : List Take} {n : Nat} (cut : Cut set c₁ n) (perm : c₁.Perm c₂)
    (length : c₂.length = n) : Cut set c₂ n :=
  ⟨length, fun k member => cut.retain k (perm.mem_iff.mpr member),
    by obtain ⟨k, member, kept⟩ := cut.stays; exact ⟨k, perm.mem_iff.mp member, kept⟩,
    by rw [← perm.count_eq, ← perm.count_eq]; exact cut.notOccurrence⟩

/-! ### Replacing one member -/

theorem partOf_set_stay : ∀ (codes : List Take) (l : List α) (j : Nat) (e : α), codes[j]? = some .stay →
    partOf codes (l.set j e) = partOf codes l
  | k :: ks, x :: xs, 0, e, code => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at code
      subst code
      simp [partOf]
  | k :: ks, x :: xs, j + 1, e, code => by
      simp only [List.getElem?_cons_succ] at code
      by_cases stay : k = .stay <;> simp [partOf, stay, partOf_set_stay ks xs j e code]
  | [], _, _, _, code => by simp at code
  | _ :: _, [], _, _, _ => by simp [partOf]

theorem partOf_set_taken : ∀ (codes : List Take) (l : List α) (j : Nat) (c : Take) (x e : α),
    codes[j]? = some c → c ≠ .stay → l[j]? = some x →
    ∃ k, (partOf codes l)[k]? = some x ∧ partOf codes (l.set j e) = (partOf codes l).set k e
  | k :: ks, y :: ys, 0, c, x, e, code, taken, at' => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at code at'
      subst code at'
      exact ⟨0, by simp [partOf, taken], by simp [partOf, taken]⟩
  | k :: ks, y :: ys, j + 1, c, x, e, code, taken, at' => by
      simp only [List.getElem?_cons_succ] at code at'
      obtain ⟨k', got, replaced⟩ := partOf_set_taken ks ys j c x e code taken at'
      by_cases stay : k = .stay
      · exact ⟨k', by simp [partOf, stay, got], by simp [partOf, stay, replaced]⟩
      · exact ⟨k' + 1, by simp [partOf, stay, got], by simp [partOf, stay, replaced]⟩
  | [], _, _, _, _, _, code, _, _ => by simp at code
  | _ :: _, [], _, _, _, _, _, _, at' => by simp at at'

theorem restOf_set_consume : ∀ (codes : List Take) (l : List α) (j : Nat) (e : α), codes[j]? = some .consume →
    restOf codes (l.set j e) = restOf codes l
  | k :: ks, x :: xs, 0, e, code => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at code
      subst code
      simp [restOf]
  | k :: ks, x :: xs, j + 1, e, code => by
      simp only [List.getElem?_cons_succ] at code
      by_cases consume : k = .consume <;> simp [restOf, consume, restOf_set_consume ks xs j e code]
  | [], _, _, _, code => by simp at code
  | _ :: _, [], _, _, _ => by simp [restOf]

theorem restOf_set_kept : ∀ (codes : List Take) (l : List α) (j : Nat) (c : Take) (x e : α),
    codes[j]? = some c → c ≠ .consume → l[j]? = some x →
    ∃ k, (restOf codes l)[k]? = some x ∧ restOf codes (l.set j e) = (restOf codes l).set k e
  | k :: ks, y :: ys, 0, c, x, e, code, kept, at' => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at code at'
      subst code at'
      exact ⟨0, by simp [restOf, kept], by simp [restOf, kept]⟩
  | k :: ks, y :: ys, j + 1, c, x, e, code, kept, at' => by
      simp only [List.getElem?_cons_succ] at code at'
      obtain ⟨k', got, replaced⟩ := restOf_set_kept ks ys j c x e code kept at'
      by_cases consume : k = .consume
      · exact ⟨k', by simp [restOf, consume, got], by simp [restOf, consume, replaced]⟩
      · exact ⟨k' + 1, by simp [restOf, consume, got], by simp [restOf, consume, replaced]⟩
  | [], _, _, _, _, _, code, _, _ => by simp at code
  | _ :: _, [], _, _, _, _, _, _, at' => by simp at at'

end Lists

/-! ## A part and a merged contractum, along a permutation -/

/-- **Permuted parts give permutation-equal parts.** -/
theorem packPart_perm {ct : CollType} (unordered : Unordered ct = true) (unit : Option String) :
    ∀ {l l' : List Pattern}, l.Perm l' → PermSame (packPart ct unit l) (packPart ct unit l')
  | [], l', perm => by rw [List.Perm.nil_eq perm]; exact .refl _
  | [x], l', perm => by rw [List.perm_singleton.mp perm.symm]; exact .refl _
  | x :: y :: more, l', perm => by
      match l', perm.length_eq with
      | a :: b :: more', _ => exact PermSame.of_step (.permute unordered perm)

/-- **A part with one member permuted is permutation-equal to the part.** -/
theorem packPart_set {ct : CollType} (unit : Option String) :
    ∀ {l : List Pattern} {k : Nat} {e e' : Pattern}, l[k]? = some e → PermStep e e' →
      PermSame (packPart ct unit l) (packPart ct unit (l.set k e'))
  | [x], 0, e, e', at', step => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at at'
      subst at'
      exact PermSame.of_step step
  | [_], k + 1, _, _, at', _ => by simp at at'
  | x :: y :: more, k, e, e', at', step => by
      have within := lt_of_getElem? at'
      have long : 2 ≤ ((x :: y :: more).set k e').length := by simp
      match h : (x :: y :: more).set k e', long with
      | a :: b :: more', _ =>
          have : packPart ct unit (a :: b :: more') = .collection ct (a :: b :: more') none := rfl
          rw [this, ← h]
          exact PermSame.of_step (.element at' step)
  | [], _, _, _, at', _ => by simp at at'

/-- A contractum that is no part of the carrier merges as one member, and stays so along a
permutation. -/
theorem splice_single {law : Laws} {y y' : Pattern} (step : PermStep y y') (single : splice law y = [y]) :
    splice law y' = [y'] := by
  cases step with
  | permute unordered perm =>
      rename_i kind elements permuted rest
      cases rest with
      | none =>
          by_cases same : kind = law.kind
          · simp only [splice, same, ↓reduceIte] at single
            exfalso
            have size := congrArg sizeOf single
            simp at size
            omega
          · simp [splice, same]
      | some r => simp [splice]
  | @apply label args i x z at' _ =>
      have within := lt_of_getElem? at'
      match args, within with
      | a :: as, _ =>
          match h : (a :: as).set i z with
          | [] => simp at h
          | b :: bs => simp [splice]
  | lambda => simp [splice]
  | multiLambda => simp [splice]
  | substBody => simp [splice]
  | substReplacement => simp [splice]
  | @element kind elements rest i x z at' _ =>
      cases rest with
      | none =>
          by_cases same : kind = law.kind
          · simp only [splice, same, ↓reduceIte] at single
            exfalso
            have size := congrArg sizeOf single
            simp at size
            omega
          · simp [splice, same]
      | some r => simp [splice]

theorem collection_set_middle {kind : CollType} {pre post l : List Pattern} {rest : Option String} {i : Nat}
    {e e' : Pattern} (at' : l[i]? = some e) (step : PermStep e e') :
    PermStep (.collection kind (pre ++ l ++ post) rest) (.collection kind (pre ++ l.set i e' ++ post) rest) := by
  have within := lt_of_getElem? at'
  have got : (pre ++ l ++ post)[pre.length + i]? = some e := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left within, at']
  have := PermStep.element (kind := kind) (rest := rest) got step
  rw [List.append_assoc, List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left,
    List.set_append_left _ _ within] at this
  simpa only [List.append_assoc] using this

/-- **Merging permutation-equal contracta gives permutation-equal carriers.** -/
theorem splice_permStep {law : Laws} {y y' : Pattern} (step : PermStep y y') (pre post : List Pattern)
    (rest : Option String) :
    PermSame (.collection law.kind (pre ++ splice law y ++ post) rest)
      (.collection law.kind (pre ++ splice law y' ++ post) rest) := by
  by_cases single : splice law y = [y]
  · rw [single, splice_single step single]
    exact PermSame.of_step (collection_set_middle (l := [y]) (i := 0) rfl step)
  · cases step with
    | permute unordered perm =>
        rename_i kind elements permuted r
        cases r with
        | some _ => simp [splice] at single
        | none =>
            by_cases same : kind = law.kind
            · subst same
              simp only [splice, ↓reduceIte]
              exact PermSame.of_step (.permute unordered ((perm.append_left pre).append_right post))
            · simp [splice, same] at single
    | @element kind elements r i x z at' inner =>
        cases r with
        | some _ => simp [splice] at single
        | none =>
            by_cases same : kind = law.kind
            · subst same
              simp only [splice, ↓reduceIte]
              exact PermSame.of_step (collection_set_middle at' inner)
            · simp [splice, same] at single
    | @apply label args i x z at' _ =>
        have within := lt_of_getElem? at'
        match args, within with
        | a :: as, _ => simp [splice] at single
    | lambda => simp [splice] at single
    | multiLambda => simp [splice] at single
    | substBody => simp [splice] at single
    | substReplacement => simp [splice] at single

theorem splice_permSame {law : Laws} {y y' : Pattern} (same : PermSame y y') (pre post : List Pattern)
    (rest : Option String) :
    PermSame (.collection law.kind (pre ++ splice law y ++ post) rest)
      (.collection law.kind (pre ++ splice law y' ++ post) rest) := by
  have chain := same.chain
  clear same
  induction chain with
  | refl => exact .refl _
  | tail _ step ih => exact .trans _ _ _ ih (splice_permStep step pre post rest)

/-! ## Local closure along a step -/

theorem lc_at_of_openBVar_fvar (x : String) (t : Pattern) :
    ∀ k : Nat, lc_at k (openBVar k (.fvar x) t) = true → lc_at (k + 1) t = true := by
  induction t using Pattern.inductionOn with
  | hbvar n =>
      intro k closed
      simp only [openBVar] at closed
      by_cases same : n = k
      · subst same; simp [lc_at]
      · simp only [beq_iff_eq, same, ↓reduceIte, lc_at, decide_eq_true_eq] at closed
        simp only [lc_at, decide_eq_true_eq]
        omega
  | hfvar _ => intro k _; simp [lc_at]
  | happly c args ih =>
      intro k closed
      simp only [openBVar, lc_at] at closed ⊢
      rw [lc_at_list_iff] at closed ⊢
      intro a member
      exact ih a member k (closed _ (List.mem_map.mpr ⟨a, member, rfl⟩))
  | hlambda nm body ih =>
      intro k closed
      simp only [openBVar, lc_at] at closed ⊢
      exact ih (k + 1) closed
  | hmultiLambda n nms body ih =>
      intro k closed
      simp only [openBVar, lc_at] at closed ⊢
      have := ih (k + n) closed
      rwa [Nat.add_right_comm] at this
  | hsubst body repl ihb ihr =>
      intro k closed
      simp only [openBVar, lc_at, Bool.and_eq_true] at closed ⊢
      exact ⟨ihb (k + 1) closed.1, ihr k closed.2⟩
  | hcollection ct elems rest ih =>
      intro k closed
      simp only [openBVar, lc_at] at closed ⊢
      rw [lc_at_list_iff] at closed ⊢
      intro a member
      exact ih a member k (closed _ (List.mem_map.mpr ⟨a, member, rfl⟩))

/-- A body that opens to a locally closed term binds all its dangling variables. -/
theorem lc_at_of_openNames : ∀ (xs : List String) (d : Nat) (t : Pattern),
    lc_at d (openNames d xs t) = true → lc_at (d + xs.length) t = true
  | [], d, t, closed => by simpa [Mettapedia.GSLT.LanguageDef.NamedFreeContext.openNames] using closed
  | x :: xs, d, t, closed => by
      simp only [Mettapedia.GSLT.LanguageDef.NamedFreeContext.openNames] at closed
      have := lc_at_of_openNames xs (d + 1) t (lc_at_of_openBVar_fvar x _ d closed)
      simpa [Nat.add_assoc, Nat.add_comm 1] using this

/-- Opening a body at as many names as it binds gives a locally closed term. -/
theorem lc_at_openNames : ∀ (xs : List String) (d : Nat) (t : Pattern),
    lc_at (d + xs.length) t = true → lc_at d (openNames d xs t) = true
  | [], d, t, closed => by simpa [Mettapedia.GSLT.LanguageDef.NamedFreeContext.openNames] using closed
  | x :: xs, d, t, closed => by
      simp only [Mettapedia.GSLT.LanguageDef.NamedFreeContext.openNames]
      have inner := lc_at_openNames xs (d + 1) t (by simpa [Nat.add_assoc, Nat.add_comm 1] using closed)
      exact Mettapedia.OSLF.MeTTaIL.Substitution.lc_at_openBVar_result inner (by simp [lc_at])

theorem lc_at_binder {k : Nat} {b body : Pattern} {n : Nat} (binder : binderOf b = some (n, body)) :
    lc_at k b = lc_at (k + n) body := by
  rcases binderOf_eq_some binder with ⟨h, rfl, rfl⟩ | ⟨names, rfl⟩ <;> simp [lc_at]

theorem lc_at_withBody {k : Nat} {b body : Pattern} {n : Nat} (binder : binderOf b = some (n, body))
    (body' : Pattern) : lc_at k (withBody b body') = lc_at (k + n) body' := by
  rcases binderOf_eq_some binder with ⟨h, rfl, rfl⟩ | ⟨names, rfl⟩ <;> simp [lc_at]

theorem mem_of_mem_partOf {α : Type} {z : α} : ∀ {codes : List Take} {l : List α}, z ∈ partOf codes l → z ∈ l
  | k :: ks, x :: xs, member => by
      by_cases stay : k = .stay
      · simp only [partOf, stay, ↓reduceIte] at member
        exact List.mem_cons_of_mem _ (mem_of_mem_partOf member)
      · simp only [partOf, stay, ↓reduceIte, List.mem_cons] at member
        rcases member with rfl | member
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (mem_of_mem_partOf member)
  | [], _, member => by simp [partOf] at member
  | _ :: _, [], member => by simp [partOf] at member

theorem mem_of_mem_restOf {α : Type} {z : α} : ∀ {codes : List Take} {l : List α}, z ∈ restOf codes l → z ∈ l
  | k :: ks, x :: xs, member => by
      by_cases consume : k = .consume
      · simp only [restOf, consume, ↓reduceIte] at member
        exact List.mem_cons_of_mem _ (mem_of_mem_restOf member)
      · simp only [restOf, consume, ↓reduceIte, List.mem_cons] at member
        rcases member with rfl | member
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (mem_of_mem_restOf member)
  | [], _, member => by simp [restOf] at member
  | _ :: _, [], member => by simp [restOf] at member

theorem lc_at_packPart {k : Nat} (ct : CollType) (unit : Option String) :
    ∀ {l : List Pattern}, (∀ x ∈ l, lc_at k x = true) → lc_at k (packPart ct unit l) = true
  | [], _ => by cases unit <;> simp [packPart, lc_at, lc_at_list]
  | [x], closed => closed x (List.mem_singleton_self x)
  | x :: y :: more, closed => by
      simp only [packPart, lc_at]
      exact (lc_at_list_iff k _).mpr closed

theorem lc_at_splice {k : Nat} (law : Laws) {y : Pattern} (closed : lc_at k y = true) :
    ∀ z ∈ splice law y, lc_at k z = true := by
  intro z member
  cases y with
  | collection ct ys rest =>
      cases rest with
      | none =>
          by_cases same : ct = law.kind
          · simp only [splice, same, ↓reduceIte] at member
            simp only [lc_at] at closed
            exact (lc_at_list_iff k ys).mp closed z member
          · simp only [splice, same, ↓reduceIte, List.mem_singleton] at member
            subst member; exact closed
      | some _ => simp only [splice, List.mem_singleton] at member; subst member; exact closed
  | apply label args =>
      cases args with
      | nil =>
          by_cases unit : law.unit = some label
          · simp [splice, unit] at member
          · simp only [splice, unit, ↓reduceIte, List.mem_singleton] at member; subst member; exact closed
      | cons a as => simp only [splice, List.mem_singleton] at member; subst member; exact closed
  | _ => simp only [splice, List.mem_singleton] at member; subst member; exact closed

/-- **A root contraction that keeps local closure.** -/
def KeepsClosed (root : Pattern → Pattern → Prop) : Prop :=
  ∀ {r u : Pattern}, lc_at 0 r = true → root r u → lc_at 0 u = true

/-- **A framed step keeps local closure** when its root contraction does. -/
theorem framedAt_lc {F : FrameSet} {root : Pattern → Pattern → Prop} (keeps : KeepsClosed root)
    {p q : Pattern} {a : Address} (step : FramedAt F root p a q) : lc_at 0 p = true → lc_at 0 q = true := by
  induction step with
  | root contracts => exact fun closed => keeps closed contracts
  | @argument c args i x y p frame at' _ ih =>
      intro closed
      simp only [lc_at] at closed ⊢
      exact lc_at_list_set closed i (ih ((lc_at_list_iff 0 args).mp closed x (List.mem_of_getElem? at')))
  | @port c args i b n body body' p opened avoid frame at' binder _ ih =>
      intro closed
      simp only [lc_at] at closed ⊢
      have closedB := (lc_at_list_iff 0 args).mp closed b (List.mem_of_getElem? at')
      rw [lc_at_binder binder] at closedB
      obtain ⟨xs, length, nodup, fresh⟩ := exists_fresh_names n avoid
      have inner := ih xs length nodup fresh (lc_at_openNames xs 0 body (by rw [length]; exact closedB))
      have closedBody := lc_at_of_openNames xs 0 body' inner
      rw [length] at closedBody
      exact lc_at_list_set closed i (by rw [lc_at_withBody binder]; exact closedBody)
  | @consume ct elems rest i x y p frame at' _ ih =>
      intro closed
      simp only [lc_at] at closed ⊢
      exact lc_at_list_set closed i (ih ((lc_at_list_iff 0 elems).mp closed x (List.mem_of_getElem? at')))
  | @keep elems rest i x y p frame at' _ ih =>
      intro closed
      simp only [lc_at, lc_at_list, Bool.and_eq_true] at closed ⊢
      exact ⟨ih ((lc_at_list_iff 0 elems).mp closed x (List.mem_of_getElem? at')), closed⟩
  | @group ct elems rest unit codes y frame unordered cut contracts =>
      intro closed
      simp only [lc_at] at closed ⊢
      have members := (lc_at_list_iff 0 elems).mp closed
      have closedY := keeps (lc_at_packPart ct unit fun z member => members z (mem_of_mem_partOf member))
        contracts
      rw [lc_at_list_iff]
      intro z member
      rcases List.mem_append.mp member with member | member
      · exact lc_at_splice _ closedY z member
      · exact members z (mem_of_mem_restOf member)
  | @segment elems rest unit start len y frame segment contracts =>
      intro closed
      simp only [lc_at] at closed ⊢
      have members := (lc_at_list_iff 0 elems).mp closed
      have closedY := keeps (lc_at_packPart .vec unit fun z member =>
        members z (List.mem_of_mem_drop (List.mem_of_mem_take member))) contracts
      rw [lc_at_list_iff]
      intro z member
      simp only [List.mem_append] at member
      rcases member with (member | member) | member
      · exact members z (List.mem_of_mem_take member)
      · exact lc_at_splice _ closedY z member
      · exact members z (List.mem_of_mem_drop member)

/-! ## The step commutes with a permutation -/

/-- **Frames that read only the shape**: an argument's or a port's guard reads the constructor, the
number of arguments and the position; an element's or a cut's guard reads the collection's type, its
rest variable and its number of members, never which member. -/
structure FrameSet.ShapeOnly (F : FrameSet) : Prop where
  argument : ∀ c args args' i, args.length = args'.length → F.argument () c args i = F.argument () c args' i
  port : ∀ c args args' i, args.length = args'.length → F.port () c args i = F.port () c args' i
  element : ∀ ct elems elems' rest i j, elems.length = elems'.length →
    F.element () ct elems rest i = F.element () ct elems' rest j
  group : ∀ ct elems elems' rest, elems.length = elems'.length →
    F.group () ct elems rest = F.group () ct elems' rest

/-- **The frames a language declares read only the shape.** -/
theorem declared_shapeOnly (lang : LanguageDef.Source) : (FrameSet.declared lang).ShapeOnly :=
  ⟨fun _ _ _ _ same => by simp [FrameSet.declared, same], fun _ _ _ _ same => by simp [FrameSet.declared, same],
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem arguments_shapeOnly : FrameSet.arguments.ShapeOnly :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- **A root contraction coherent with permutations**: a permuted redex contracts to a
permutation of the contractum. -/
def RootCoherent (root : Pattern → Pattern → Prop) : Prop :=
  ∀ {r r' u : Pattern}, PermStep r r' → root r u → ∃ u', root r' u' ∧ PermSame u u'

theorem RootCoherent.same {root : Pattern → Pattern → Prop} (coherent : RootCoherent root) {r r' u : Pattern}
    (same : PermSame r r') (rooted : root r u) : ∃ u', root r' u' ∧ PermSame u u' := by
  have chain := same.chain
  clear same
  induction chain with
  | refl => exact ⟨u, rooted, .refl _⟩
  | tail _ step ih =>
      obtain ⟨v, rootedV, sameV⟩ := ih
      obtain ⟨w, rootedW, sameW⟩ := coherent step rootedV
      exact ⟨w, rootedW, .trans _ _ _ sameV sameW⟩

/-- A permutation of a binder permutes its body. -/
theorem binder_permStep {b b₂ body : Pattern} {n : Nat} (binder : binderOf b = some (n, body))
    (step : PermStep b b₂) :
    ∃ body₂, PermStep body body₂ ∧ b₂ = withBody b body₂ ∧ binderOf b₂ = some (n, body₂) := by
  rcases binderOf_eq_some binder with ⟨h, rfl, rfl⟩ | ⟨names, rfl⟩
  · cases step with
    | lambda inner => exact ⟨_, inner, rfl, rfl⟩
  · cases step with
    | multiLambda inner => exact ⟨_, inner, rfl, rfl⟩

theorem withBody_withBody {b body : Pattern} {n : Nat} (binder : binderOf b = some (n, body)) (x y : Pattern) :
    withBody (withBody b x) y = withBody b y := by
  rcases binderOf_eq_some binder with ⟨h, rfl, rfl⟩ | ⟨names, rfl⟩ <;> rfl

theorem not_mem_freeVars_closeNames : ∀ (xs : List String) (d : Nat) (t : Pattern) (name : String),
    name ∈ xs → name ∉ freeVars (closeNames d xs t)
  | [], _, _, _, member => by simp at member
  | x :: xs, d, t, name, member => by
      simp only [Mettapedia.GSLT.LanguageDef.NamedFreeContext.closeNames]
      rcases List.mem_cons.mp member with rfl | member
      · intro inside
        have := mem_freeVars_closeNames xs (d + 1) _ name inside
        exact ((Mettapedia.OSLF.MeTTaIL.Substitution.freeVars_closeFVar_iff t d name name).mp this).1 rfl
      · exact not_mem_freeVars_closeNames xs (d + 1) _ name member
where
  mem_freeVars_closeNames : ∀ (xs : List String) (d : Nat) (t : Pattern) (name : String),
      name ∈ freeVars (closeNames d xs t) → name ∈ freeVars t
    | [], _, _, _, inside => inside
    | x :: xs, d, t, name, inside => by
        simp only [Mettapedia.GSLT.LanguageDef.NamedFreeContext.closeNames] at inside
        exact ((Mettapedia.OSLF.MeTTaIL.Substitution.freeVars_closeFVar_iff t d x name).mp
          (mem_freeVars_closeNames xs (d + 1) _ name inside)).2

theorem getElem?_of_lt {α : Type} {l : List α} {i : Nat} (within : i < l.length) : ∃ x, l[i]? = some x :=
  ⟨l[i], List.getElem?_eq_getElem within⟩

/-- **A framed step commutes with one permutation.** If `p` steps to `q` at an address and `p'`
permutes `p`, then `p'` steps, at the address transported along the permutation, to a permutation
of `q`: an element's index moves with its member, a cut's codes move with the members, and a
contraction at a permuted redex is matched by the root's coherence. The frames read only shapes,
the root contraction and the frames read no names, and the root keeps local closure, so that a
step under a binder is carried from one list of fresh names to every other. -/
theorem framedAt_permStep {F : FrameSet} {root : Pattern → Pattern → Prop}
    (shape : F.ShapeOnly) (frames : F.Equivariant) (generic : Equivariant root)
    (coherent : RootCoherent root) (keeps : KeepsClosed root)
    {p q : Pattern} {a : Address} (step : FramedAt F root p a q) :
    ∀ {p' : Pattern}, lc_at 0 p = true → PermStep p p' →
      ∃ a' q', FramedAt F root p' a' q' ∧ PermSame q q' := by
  induction step with
  | root contracts =>
      intro p' _ perm
      obtain ⟨u', rooted, same⟩ := coherent perm contracts
      exact ⟨[], u', .root rooted, same⟩
  | @argument c args i x y p frame at' inner ih =>
      intro p' closed perm
      have within := lt_of_getElem? at'
      cases perm with
      | @apply _ _ j x' x₂ at₂ permInner =>
          have frame' : F.argument () c (args.set j x₂) i = some () := by
            rw [← shape.argument c args _ i (List.length_set ..).symm]; exact frame
          by_cases same : j = i
          · subst same
            obtain rfl : x = x' := Option.some.inj (at'.symm.trans at₂)
            simp only [lc_at] at closed
            obtain ⟨a', y', moved, sameY⟩ :=
              ih ((lc_at_list_iff 0 args).mp closed x (List.mem_of_getElem? at')) permInner
            refine ⟨.argument j :: a', _, .argument frame' (List.getElem?_set_self within) moved, ?_⟩
            rw [set_set_self]
            exact PermSame.apply_set within sameY
          · refine ⟨.argument i :: p, _, .argument frame' (by rw [List.getElem?_set_ne same]; exact at')
              inner, ?_⟩
            rw [List.set_comm _ _ same]
            exact PermSame.of_step (.apply (by rw [List.getElem?_set_ne (Ne.symm same)]; exact at₂) permInner)
  | @port c args i b n body body' p opened avoid frame at' binder inner ih =>
      intro p' closed perm
      have within := lt_of_getElem? at'
      cases perm with
      | @apply _ _ j b' b₂ at₂ permInner =>
          have frame' : F.port () c (args.set j b₂) i = some opened := by
            rw [← shape.port c args _ i (List.length_set ..).symm]; exact frame
          by_cases same : j = i
          · obtain rfl : i = j := same.symm
            obtain rfl : b = b' := Option.some.inj (at'.symm.trans at₂)
            obtain ⟨body₂, permBody, rfl, binder₂⟩ := binder_permStep binder permInner
            simp only [lc_at] at closed
            have closedB := (lc_at_list_iff 0 args).mp closed b (List.mem_of_getElem? at')
            rw [lc_at_binder binder, Nat.zero_add] at closedB
            obtain ⟨xs₀, length₀, nodup₀, fresh₀⟩ :=
              exists_fresh_names n (avoid ++ freeVars body ++ freeVars body' ++ freeVars body₂)
            have fresh₀' : ∀ x ∈ xs₀, x ∉ avoid ∧ x ∉ freeVars body ∧ x ∉ freeVars body' ∧ x ∉ freeVars body₂ :=
              fun x member => by
                have := fresh₀ x member
                simp only [List.mem_append, not_or] at this
                exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
            have closedOpen : lc_at 0 (openNames 0 xs₀ body) = true :=
              lc_at_openNames xs₀ 0 body (by rw [length₀, Nat.zero_add]; exact closedB)
            obtain ⟨a₀, q₀, moved₀, same₀⟩ :=
              ih xs₀ length₀ nodup₀ (fun x member => (fresh₀' x member).1) closedOpen
                (permBody.openingNames xs₀ 0)
            have closedQ₀ : lc_at 0 q₀ = true :=
              framedAt_lc keeps moved₀ (by rw [← (permBody.openingNames xs₀ 0).lc_at_eq 0]; exact closedOpen)
            have roundTrip : openNames 0 xs₀ (closeNames 0 xs₀ q₀) = q₀ :=
              Mettapedia.GSLT.LanguageDef.NamedFreeContext.openNames_closeNames 0 xs₀ q₀ closedQ₀
            have closedAway : ∀ x ∈ xs₀, x ∉ freeVars (closeNames 0 xs₀ q₀) :=
              fun x member => not_mem_freeVars_closeNames xs₀ 0 q₀ x member
            refine ⟨.port i :: a₀, .apply c ((args.set i (withBody b body₂)).set i
                (withBody (withBody b body₂) (closeNames 0 xs₀ q₀))),
              .port (xs₀ ++ avoid ++ freeVars body₂ ++ freeVars (closeNames 0 xs₀ q₀)) frame'
                (List.getElem?_set_self within) binder₂ (fun xs length nodup fresh => ?_), ?_⟩
            · have away : ∀ x ∈ xs, x ∉ xs₀ ∧ x ∉ freeVars body₂ ∧ x ∉ freeVars (closeNames 0 xs₀ q₀) :=
                fun x member => by
                  have := fresh x member
                  simp only [List.mem_append, not_or] at this
                  exact ⟨this.1.1.1, this.1.2, this.2⟩
              have moved : FramedAt F root (openNames 0 ([] ++ xs₀) body₂) a₀
                  (openNames 0 ([] ++ xs₀) (closeNames 0 xs₀ q₀)) := by
                simpa only [List.nil_append, roundTrip] using moved₀
              have := framedAt_rename_opened frames generic [] xs₀ xs (length₀.trans length.symm) nodup₀ nodup
                (fun x member₀ member => (away x member).1 member₀) (fun _ member => by simp at member)
                (fun x member => by
                  rcases List.mem_append.mp member with member | member
                  · exact ⟨(fresh₀' x member).2.2.2, closedAway x member⟩
                  · exact ⟨(away x member).2.1, (away x member).2.2⟩)
                moved
              simpa only [List.nil_append] using this
            · rw [set_set_self, withBody_withBody binder]
              apply PermSame.apply_set within
              apply PermSame.withBody binder
              have closing := PermSame.lift (f := closeNames 0 xs₀) (fun step => step.closingNames xs₀ 0) same₀
              rwa [Mettapedia.GSLT.LanguageDef.NamedFreeContext.closeNames_openNames 0 xs₀ body' nodup₀
                (fun x member => (fresh₀' x member).2.2.1)] at closing
          · refine ⟨.port i :: p, _, .port avoid frame' (by rw [List.getElem?_set_ne same]; exact at')
              binder inner, ?_⟩
            rw [List.set_comm _ _ same]
            exact PermSame.of_step (.apply (by rw [List.getElem?_set_ne (Ne.symm same)]; exact at₂) permInner)
  | @consume ct elems rest i x y p frame at' inner ih =>
      intro p' closed perm
      have within := lt_of_getElem? at'
      cases perm with
      | permute unordered permutation =>
          rename_i permuted
          obtain ⟨j, at₂, permSet⟩ := perm_set permutation at' y
          refine ⟨.consume j :: p, _, .consume ?_ at₂ inner, PermSame.of_step (.permute unordered permSet)⟩
          rw [← shape.element ct elems permuted rest i j permutation.length_eq]; exact frame
      | @element _ _ _ j x' x₂ at₂ permInner =>
          have frame' : F.element () ct (elems.set j x₂) rest i = some () := by
            rw [← shape.element ct elems _ rest i i (List.length_set ..).symm]; exact frame
          by_cases same : j = i
          · subst same
            obtain rfl : x = x' := Option.some.inj (at'.symm.trans at₂)
            simp only [lc_at] at closed
            obtain ⟨a', y', moved, sameY⟩ :=
              ih ((lc_at_list_iff 0 elems).mp closed x (List.mem_of_getElem? at')) permInner
            refine ⟨.consume j :: a', _, .consume frame' (List.getElem?_set_self within) moved, ?_⟩
            rw [set_set_self]
            exact PermSame.element_set within sameY
          · refine ⟨.consume i :: p, _, .consume frame' (by rw [List.getElem?_set_ne same]; exact at')
              inner, ?_⟩
            rw [List.set_comm _ _ same]
            exact PermSame.of_step (.element (by rw [List.getElem?_set_ne (Ne.symm same)]; exact at₂) permInner)
  | @keep elems rest i x y p frame at' inner ih =>
      intro p' closed perm
      have within := lt_of_getElem? at'
      cases perm with
      | permute unordered permutation =>
          rename_i permuted
          obtain ⟨j, at₂, -⟩ := perm_set permutation at' y
          refine ⟨.keep j :: p, _, .keep ?_ at₂ inner, PermSame.of_step (.permute unordered (permutation.cons y))⟩
          rw [← shape.element .hashSet elems permuted rest i j permutation.length_eq]; exact frame
      | @element _ _ _ j x' x₂ at₂ permInner =>
          have frame' : F.element () .hashSet (elems.set j x₂) rest i = some () := by
            rw [← shape.element .hashSet elems _ rest i i (List.length_set ..).symm]; exact frame
          by_cases same : j = i
          · subst same
            obtain rfl : x = x' := Option.some.inj (at'.symm.trans at₂)
            simp only [lc_at] at closed
            obtain ⟨a', y', moved, sameY⟩ :=
              ih ((lc_at_list_iff 0 elems).mp closed x (List.mem_of_getElem? at')) permInner
            refine ⟨.keep j :: a', _, .keep frame' (List.getElem?_set_self within) moved, ?_⟩
            have head := PermSame.element_set (kind := .hashSet) (elements := y :: elems) (rest := rest)
              (i := 0) (by simp) sameY
            have tail := PermStep.element (kind := .hashSet) (elements := y' :: elems) (rest := rest)
              (i := j + 1) (by simpa using at') permInner
            simp only [List.set_cons_zero, List.set_cons_succ] at head tail
            exact .trans _ _ _ head (PermSame.of_step tail)
          · refine ⟨.keep i :: p, _, .keep frame' (by rw [List.getElem?_set_ne same]; exact at') inner, ?_⟩
            have := PermStep.element (kind := .hashSet) (elements := y :: elems) (rest := rest) (i := j + 1)
              (by simpa using at₂) permInner
            simpa only [List.set_cons_succ] using PermSame.of_step this
  | @group ct elems rest unit codes y frame unordered cut contracts =>
      intro p' closed perm
      cases perm with
      | permute unorderedCt permutation =>
          rename_i permuted
          obtain ⟨codes', length', zipPerm⟩ := perm_zip permutation cut.length
          have cut' : Cut (ct == .hashSet) codes' permuted.length := by
            rw [← permutation.length_eq]
            exact cut_perm cut (codes_perm cut.length length' zipPerm) (length'.trans permutation.length_eq.symm)
          obtain ⟨y', rooted', sameY⟩ :=
            RootCoherent.same coherent (packPart_perm unorderedCt unit (partOf_perm zipPerm)) contracts
          refine ⟨[.group codes'], _, .group (by rw [← shape.group ct elems permuted rest permutation.length_eq]; exact frame)
            unordered cut' rooted', ?_⟩
          refine .trans _ (.collection ct (splice ⟨ct, unit⟩ y ++ restOf codes' permuted) rest) _
            (PermSame.of_step (.permute unorderedCt ((restOf_perm zipPerm).append_left _))) ?_
          simpa only [List.nil_append] using splice_permSame (law := ⟨ct, unit⟩) sameY [] (restOf codes' permuted) rest
      | @element _ _ _ j e e₂ at₂ permInner =>
          have frame' : F.group () ct (elems.set j e₂) rest = some (unit, ()) := by
            rw [← shape.group ct elems _ rest (List.length_set ..).symm]; exact frame
          have cut' : Cut (ct == .hashSet) codes (elems.set j e₂).length := by
            rw [List.length_set]; exact cut
          obtain ⟨c, codeAt⟩ := getElem?_of_lt (by rw [cut.length]; exact lt_of_getElem? at₂ : j < codes.length)
          cases c with
          | stay =>
              rw [← partOf_set_stay codes elems j e₂ codeAt] at contracts
              obtain ⟨k, atK, replaced⟩ := restOf_set_kept codes elems j .stay e e₂ codeAt (by decide) at₂
              refine ⟨[.group codes], _, .group frame' unordered cut' contracts, ?_⟩
              rw [replaced]
              have moved := collection_set_middle (kind := ct) (pre := splice ⟨ct, unit⟩ y) (post := [])
                (rest := rest) atK permInner
              simp only [List.append_nil] at moved
              exact PermSame.of_step moved
          | consume =>
              obtain ⟨k, atK, replaced⟩ := partOf_set_taken codes elems j .consume e e₂ codeAt (by decide) at₂
              obtain ⟨y', rooted', sameY⟩ := RootCoherent.same coherent
                (packPart_set unit atK permInner) contracts
              rw [← replaced] at rooted'
              refine ⟨[.group codes], _, .group frame' unordered cut' rooted', ?_⟩
              rw [restOf_set_consume codes elems j e₂ codeAt]
              simpa only [List.nil_append] using splice_permSame (law := ⟨ct, unit⟩) sameY [] (restOf codes elems) rest
          | retain =>
              obtain ⟨k, atK, replaced⟩ := partOf_set_taken codes elems j .retain e e₂ codeAt (by decide) at₂
              obtain ⟨k', atK', replaced'⟩ := restOf_set_kept codes elems j .retain e e₂ codeAt (by decide) at₂
              obtain ⟨y', rooted', sameY⟩ := RootCoherent.same coherent
                (packPart_set unit atK permInner) contracts
              rw [← replaced] at rooted'
              refine ⟨[.group codes], _, .group frame' unordered cut' rooted', ?_⟩
              rw [replaced']
              refine .trans _ (.collection ct (splice ⟨ct, unit⟩ y' ++ restOf codes elems) rest) _ ?_ ?_
              · simpa only [List.nil_append] using splice_permSame (law := ⟨ct, unit⟩) sameY [] (restOf codes elems) rest
              · have moved := collection_set_middle (kind := ct) (pre := splice ⟨ct, unit⟩ y') (post := [])
                  (rest := rest) atK' permInner
                simp only [List.append_nil] at moved
                exact PermSame.of_step moved
  | @segment elems rest unit start len y frame segment contracts =>
      intro p' closed perm
      cases perm with
      | permute unordered _ => simp [Unordered] at unordered
      | @element _ _ _ j e e₂ at₂ permInner =>
          have within := lt_of_getElem? at₂
          have frame' : F.group () .vec (elems.set j e₂) rest = some (unit, ()) := by
            rw [← shape.group .vec elems _ rest (List.length_set ..).symm]; exact frame
          have segment' : Segment start len (elems.set j e₂).length := by
            rw [List.length_set]; exact segment
          rcases Nat.lt_or_ge j start with before | after
          · have middle : ((elems.set j e₂).drop start).take len = (elems.drop start).take len := by
              rw [List.drop_set]; simp only [before, ↓reduceIte]
            rw [← middle] at contracts
            refine ⟨[.segment start len], _, .segment frame' segment' contracts, ?_⟩
            rw [List.take_set, List.drop_set]
            simp only [show j < start + len by omega, ↓reduceIte]
            have atTake : (elems.take start)[j]? = some e := by
              rw [List.getElem?_take]; simp only [before, ↓reduceIte]; exact at₂
            have moved := collection_set_middle (kind := .vec) (pre := [])
              (post := splice ⟨.vec, unit⟩ y ++ elems.drop (start + len)) (rest := rest) atTake permInner
            simp only [List.append_assoc, List.nil_append] at moved ⊢
            exact PermSame.of_step moved
          · rcases Nat.lt_or_ge j (start + len) with inside | beyond
            · have atPart : ((elems.drop start).take len)[j - start]? = some e := by
                rw [List.getElem?_take]
                simp only [show j - start < len by omega, ↓reduceIte]
                rw [List.getElem?_drop, Nat.add_sub_cancel' after]; exact at₂
              obtain ⟨y', rooted', sameY⟩ := RootCoherent.same coherent (packPart_set unit atPart permInner) contracts
              have middle : ((elems.set j e₂).drop start).take len = ((elems.drop start).take len).set (j - start) e₂ := by
                rw [List.drop_set]
                simp only [show ¬ j < start by omega, ↓reduceIte]
                rw [List.take_set]
              rw [← middle] at rooted'
              refine ⟨[.segment start len], _, .segment frame' segment' rooted', ?_⟩
              have keepsTake : (elems.set j e₂).take start = elems.take start := by
                rw [List.take_set]
                exact List.set_eq_of_length_le (by rw [List.length_take]; omega)
              rw [keepsTake, List.drop_set]
              simp only [inside, ↓reduceIte]
              simpa only [List.append_assoc] using splice_permSame (law := ⟨.vec, unit⟩) sameY (elems.take start)
                (elems.drop (start + len)) rest
            · have middle : ((elems.set j e₂).drop start).take len = (elems.drop start).take len := by
                rw [List.drop_set]
                simp only [show ¬ j < start by omega, ↓reduceIte]
                rw [List.take_set]
                exact List.set_eq_of_length_le (by rw [List.length_take]; omega)
              rw [← middle] at contracts
              refine ⟨[.segment start len], _, .segment frame' segment' contracts, ?_⟩
              have keepsTake : (elems.set j e₂).take start = elems.take start := by
                rw [List.take_set]
                exact List.set_eq_of_length_le (by rw [List.length_take]; omega)
              rw [keepsTake, List.drop_set]
              simp only [show ¬ j < start + len by omega, ↓reduceIte]
              have atDrop : (elems.drop (start + len))[j - (start + len)]? = some e := by
                rw [List.getElem?_drop, Nat.add_sub_cancel' beyond]; exact at₂
              have moved := collection_set_middle (kind := .vec) (pre := elems.take start ++ splice ⟨.vec, unit⟩ y)
                (post := []) (rest := rest) atDrop permInner
              simp only [List.append_nil] at moved
              exact PermSame.of_step moved

/-- **Strong coherence with permutations**: a framed step from one presentation is matched,
along any chain of permutations, by a framed step from the other, to a permutation of its result. -/
theorem framedAt_permSame {F : FrameSet} {root : Pattern → Pattern → Prop}
    (shape : F.ShapeOnly) (frames : F.Equivariant) (generic : Equivariant root)
    (coherent : RootCoherent root) (keeps : KeepsClosed root)
    {p p' : Pattern} (same : PermSame p p') (closed : lc_at 0 p = true) {q : Pattern} {a : Address}
    (step : FramedAt F root p a q) : ∃ a' q', FramedAt F root p' a' q' ∧ PermSame q q' := by
  have chain := same.chain
  clear same
  induction chain with
  | refl => exact ⟨a, q, step, .refl _⟩
  | @tail middle last chainTo perm ih =>
      obtain ⟨a₁, q₁, step₁, same₁⟩ := ih
      have closedMiddle : lc_at 0 middle = true := by
        have : ∀ {x y : Pattern}, Relation.ReflTransGen PermStep x y → lc_at 0 x = lc_at 0 y := fun chain => by
          induction chain with
          | refl => rfl
          | tail _ step ih => exact ih.trans (step.lc_at_eq 0)
        rw [← this chainTo]; exact closed
      obtain ⟨a₂, q₂, step₂, same₂⟩ := framedAt_permStep shape frames generic coherent keeps step₁ closedMiddle perm
      exact ⟨a₂, q₂, step₂, .trans _ _ _ same₁ same₂⟩

/-- **The framed step is coherent with permutations**: a step from one presentation is matched from
any permutation of it, to a permutation of its result. -/
theorem framed_permSame {F : FrameSet} {root : Pattern → Pattern → Prop}
    (shape : F.ShapeOnly) (frames : F.Equivariant) (generic : Equivariant root)
    (coherent : RootCoherent root) (keeps : KeepsClosed root)
    {p p' q : Pattern} (same : PermSame p p') (closed : lc_at 0 p = true) (step : Framed F root p q) :
    ∃ q', Framed F root p' q' ∧ PermSame q q' := by
  obtain ⟨a, at'⟩ := (framed_iff_framedAt frames generic).mp step
  obtain ⟨_, q', at'', sameQ⟩ := framedAt_permSame shape frames generic coherent keeps same closed at'
  exact ⟨q', framed_of_framedAt at'', sameQ⟩

/-! ## Repetitions in a set, and the canonical form -/

/-- **A presentation whose sets repeat no member**, up to permutation inside the members. -/
inductive Reduced : Pattern → Prop where
  | bvar (index : Nat) : Reduced (.bvar index)
  | fvar (name : String) : Reduced (.fvar name)
  | apply {label : String} {args : List Pattern} : (∀ a ∈ args, Reduced a) → Reduced (.apply label args)
  | lambda {binder : Option String} {body : Pattern} : Reduced body → Reduced (.lambda binder body)
  | multiLambda {arity : Nat} {binders : List String} {body : Pattern} :
      Reduced body → Reduced (.multiLambda arity binders body)
  | subst {body replacement : Pattern} : Reduced body → Reduced replacement → Reduced (.subst body replacement)
  | collection {kind : CollType} {elems : List Pattern} {rest : Option String} :
      (∀ e ∈ elems, Reduced e) → (kind = .hashSet → (elems.map canon).Nodup) →
      Reduced (.collection kind elems rest)

theorem set_middle {α : Type} (pre rest : List α) (x z : α) : (pre ++ x :: rest).set pre.length z = pre ++ z :: rest := by
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]

theorem permSame_apply_map {label : String} {f : Pattern → Pattern} :
    ∀ (pre args : List Pattern), (∀ a ∈ args, PermSame a (f a)) →
      PermSame (.apply label (pre ++ args)) (.apply label (pre ++ args.map f))
  | _, [], _ => by simp only [List.map_nil]; exact .refl _
  | pre, a :: as, each => by
      have first := PermSame.apply_set (label := label) (args := pre ++ a :: as) (i := pre.length)
        (by simp) (each a (List.mem_cons_self ..))
      rw [set_middle, set_middle] at first
      have restSame := permSame_apply_map (label := label) (pre ++ [f a]) as
        fun b member => each b (List.mem_cons_of_mem _ member)
      simp only [List.append_assoc, List.singleton_append] at restSame
      rw [List.map_cons]
      exact .trans _ _ _ first restSame

theorem permSame_collection_map {kind : CollType} {rest : Option String} {f : Pattern → Pattern} :
    ∀ (pre elems : List Pattern), (∀ e ∈ elems, PermSame e (f e)) →
      PermSame (.collection kind (pre ++ elems) rest) (.collection kind (pre ++ elems.map f) rest)
  | _, [], _ => by simp only [List.map_nil]; exact .refl _
  | pre, e :: es, each => by
      have first := PermSame.element_set (kind := kind) (rest := rest) (elements := pre ++ e :: es)
        (i := pre.length) (by simp) (each e (List.mem_cons_self ..))
      rw [set_middle, set_middle] at first
      have restSame := permSame_collection_map (kind := kind) (rest := rest) (pre ++ [f e]) es
        fun b member => each b (List.mem_cons_of_mem _ member)
      simp only [List.append_assoc, List.singleton_append] at restSame
      rw [List.map_cons]
      exact .trans _ _ _ first restSame

/-- **On a presentation whose sets repeat no member, the canonical form is a permutation.** -/
theorem permSame_canon {p : Pattern} (reduced : Reduced p) : PermSame p (canon p) := by
  induction reduced with
  | bvar index => rw [canon]; exact .refl _
  | fvar name => rw [canon]; exact .refl _
  | @apply label args _ ih =>
      rw [Mettapedia.OSLF.MeTTaIL.CanonicalBags.canon_apply]
      simpa only [List.nil_append] using permSame_apply_map (label := label) [] args ih
  | lambda _ ih =>
      rw [canon]
      exact PermSame.lift (f := fun z => .lambda _ z) (fun step => .lambda step) ih
  | multiLambda _ ih =>
      rw [canon]
      exact PermSame.lift (f := fun z => .multiLambda _ _ z) (fun step => .multiLambda step) ih
  | subst _ _ ihb ihr =>
      rw [canon]
      exact .trans _ _ _ (PermSame.lift (f := fun z => .subst z _) (fun step => .substBody step) ihb)
        (PermSame.lift (f := fun z => .subst _ z) (fun step => .substReplacement step) ihr)
  | @collection kind elems rest _ nodup ih =>
      rw [Mettapedia.OSLF.MeTTaIL.CanonicalBags.canon_collection]
      have members : PermSame (.collection kind elems rest) (.collection kind (elems.map canon) rest) := by
        simpa only [List.nil_append] using permSame_collection_map (kind := kind) (rest := rest) [] elems ih
      refine .trans _ _ _ members ?_
      cases kind with
      | vec => exact .refl _
      | hashBag =>
          exact PermSame.of_step (.permute rfl (Mettapedia.OSLF.MeTTaIL.PatternLexOrder.sortLex_perm _).symm)
      | hashSet =>
          have sorted := Mettapedia.OSLF.MeTTaIL.PatternLexOrder.sortLex_perm (elems.map canon)
          show PermSame _ (.collection .hashSet ((Mettapedia.OSLF.MeTTaIL.PatternLexOrder.sortLex (elems.map canon)).dedup) rest)
          rw [List.dedup_eq_self.mpr (sorted.nodup_iff.mpr (nodup rfl))]
          exact PermSame.of_step (.permute rfl sorted.symm)

/-- **The canonical form simulates every presentation whose sets repeat no member**: a framed step
from it is matched by a framed step from its canonical form, to a term with the same canonical
form. A runtime that keeps states in canonical form explores every step of every such
presentation. -/
theorem canon_simulates {F : FrameSet} {root : Pattern → Pattern → Prop}
    (shape : F.ShapeOnly) (frames : F.Equivariant) (generic : Equivariant root)
    (coherent : RootCoherent root) (keeps : KeepsClosed root)
    {p q : Pattern} (reduced : Reduced p) (closed : lc_at 0 p = true) {a : Address}
    (step : FramedAt F root p a q) : ∃ a' q', FramedAt F root (canon p) a' q' ∧ Same q q' := by
  obtain ⟨a', q', step', same⟩ :=
    framedAt_permSame shape frames generic coherent keeps (permSame_canon reduced) closed step
  exact ⟨a', q', step', same.toSame⟩

/-- **Every such presentation simulates its canonical form**: the canonical form takes no step that
the presentation cannot match. -/
theorem simulates_canon {F : FrameSet} {root : Pattern → Pattern → Prop}
    (shape : F.ShapeOnly) (frames : F.Equivariant) (generic : Equivariant root)
    (coherent : RootCoherent root) (keeps : KeepsClosed root)
    {p q : Pattern} (reduced : Reduced p) (closed : lc_at 0 p = true) {a : Address}
    (step : FramedAt F root (canon p) a q) : ∃ a' q', FramedAt F root p a' q' ∧ Same q q' := by
  have same := permSame_canon reduced
  have closedCanon : lc_at 0 (canon p) = true := by
    have chain := same.chain
    have : ∀ {x y : Pattern}, Relation.ReflTransGen PermStep x y → lc_at 0 x = lc_at 0 y := fun chain => by
      induction chain with
      | refl => rfl
      | tail _ step ih => exact ih.trans (step.lc_at_eq 0)
    rw [← this chain]; exact closed
  obtain ⟨a', q', step', same'⟩ :=
    framedAt_permSame shape frames generic coherent keeps (.symm _ _ same) closedCanon step
  exact ⟨a', q', step', same'.toSame⟩

/-- **Keeping a set member is replacing one of two copies.** A set presents the same set with a
member listed once more (`Same`), and keeping the member beside its contractum replaces that copy:
modulo the set laws, a kept element is an element congruence. -/
theorem keep_as_element {elems : List Pattern} {rest : Option String} {i : Nat} {x : Pattern}
    (at' : elems[i]? = some x) (y : Pattern) :
    Same (.collection .hashSet elems rest) (.collection .hashSet (x :: elems) rest) ∧
      (x :: elems)[0]? = some x ∧ (x :: elems).set 0 y = y :: elems :=
  ⟨Mettapedia.OSLF.MeTTaIL.CanonicalBags.same_of_bagStep (.members fun a => by
      simp only [List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | member)
        · exact List.mem_of_getElem? at'
        · exact member),
    rfl, rfl⟩

/-! ## Root contractions coherent with permutations -/

theorem permSame_apply_forall₂ {label : String} :
    ∀ (pre : List Pattern) {l l' : List Pattern}, List.Forall₂ PermSame l l' →
      PermSame (.apply label (pre ++ l)) (.apply label (pre ++ l'))
  | _, [], [], .nil => .refl _
  | pre, x :: xs, y :: ys, .cons head tail => by
      have first := PermSame.apply_set (label := label) (args := pre ++ x :: xs) (i := pre.length) (by simp) head
      rw [set_middle, set_middle] at first
      have restSame := permSame_apply_forall₂ (label := label) (pre ++ [y]) tail
      simp only [List.append_assoc, List.singleton_append] at restSame
      exact .trans _ _ _ first restSame

theorem permSame_collection_forall₂ {kind : CollType} {rest : Option String} :
    ∀ (pre : List Pattern) {l l' : List Pattern}, List.Forall₂ PermSame l l' →
      PermSame (.collection kind (pre ++ l) rest) (.collection kind (pre ++ l') rest)
  | _, [], [], .nil => .refl _
  | pre, x :: xs, y :: ys, .cons head tail => by
      have first := PermSame.element_set (kind := kind) (rest := rest) (elements := pre ++ x :: xs) (i := pre.length)
        (by simp) head
      rw [set_middle, set_middle] at first
      have restSame := permSame_collection_forall₂ (kind := kind) (rest := rest) (pre ++ [y]) tail
      simp only [List.append_assoc, List.singleton_append] at restSame
      exact .trans _ _ _ first restSame

theorem forall₂_map_of {f g : Pattern → Pattern} {R : Pattern → Pattern → Prop} :
    ∀ {l : List Pattern}, (∀ x ∈ l, R (f x) (g x)) → List.Forall₂ R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: _, each => .cons (each x (List.mem_cons_self ..)) (forall₂_map_of fun y member =>
      each y (List.mem_cons_of_mem _ member))

/-- **Substituting permutation-equal values gives permutation-equal terms.** -/
theorem permSame_openBVar_replacement {u u' : Pattern} (same : PermSame u u') :
    ∀ (t : Pattern) (k : Nat), PermSame (openBVar k u t) (openBVar k u' t) := by
  intro t
  induction t using Pattern.inductionOn with
  | hbvar n =>
      intro k
      simp only [openBVar]
      split
      · exact same
      · exact .refl _
  | hfvar x => intro k; simp only [openBVar]; exact .refl _
  | happly c args ih =>
      intro k
      simp only [openBVar]
      simpa only [List.nil_append] using permSame_apply_forall₂ (label := c) [] (forall₂_map_of fun a member => ih a member k)
  | hlambda nm body ih =>
      intro k
      simp only [openBVar]
      exact PermSame.lift (f := fun z => .lambda nm z) (fun step => .lambda step) (ih (k + 1))
  | hmultiLambda n nms body ih =>
      intro k
      simp only [openBVar]
      exact PermSame.lift (f := fun z => .multiLambda n nms z) (fun step => .multiLambda step) (ih (k + n))
  | hsubst body repl ihb ihr =>
      intro k
      simp only [openBVar]
      exact .trans _ _ _ (PermSame.lift (f := fun z => .subst z _) (fun step => .substBody step) (ihb (k + 1)))
        (PermSame.lift (f := fun z => .subst _ z) (fun step => .substReplacement step) (ihr k))
  | hcollection ct elems rest ih =>
      intro k
      simp only [openBVar]
      simpa only [List.nil_append] using permSame_collection_forall₂ (kind := ct) (rest := rest) []
        (forall₂_map_of fun a member => ih a member k)

theorem PermStep.renaming {a b : Pattern} (step : PermStep a b) (σ : String → String) :
    PermStep (renameFVars σ a) (renameFVars σ b) := by
  induction step with
  | permute unordered permutation =>
      simp only [renameFVars]
      exact .permute unordered (permutation.map _)
  | @apply label args i x y at' _ ih =>
      simp only [renameFVars]
      rw [List.map_set]
      exact .apply (by rw [List.getElem?_map, at']; rfl) ih
  | lambda _ ih => simp only [renameFVars]; exact .lambda ih
  | multiLambda _ ih => simp only [renameFVars]; exact .multiLambda ih
  | substBody _ ih => simp only [renameFVars]; exact .substBody ih
  | substReplacement _ ih => simp only [renameFVars]; exact .substReplacement ih
  | @element kind elements rest i x y at' _ ih =>
      simp only [renameFVars]
      rw [List.map_set]
      exact .element (by rw [List.getElem?_map, at']; rfl) ih

theorem PermSame.lc_at_eq {a b : Pattern} (same : PermSame a b) (k : Nat) : lc_at k a = lc_at k b := by
  have chain := same.chain
  clear same
  induction chain with
  | refl => rfl
  | tail _ step ih => exact ih.trans (step.lc_at_eq k)

/-- **A root rule modulo permutation**: a term contracts when it presents an instance of the left
side up to permutation, to the instance of the right side. This is a rule applied modulo the
collection laws, as a matcher that compares repeated metavariables up to permutation applies it. -/
def RootModulo {W : Type} (lhs rhs : W → Pattern) (t u : Pattern) : Prop :=
  ∃ w, PermSame t (lhs w) ∧ u = rhs w

/-- **A rule applied modulo permutation is coherent.** -/
theorem rootModulo_coherent {W : Type} (lhs rhs : W → Pattern) : RootCoherent (RootModulo lhs rhs) :=
  fun {_ _ _} step ⟨w, same, contractum⟩ =>
    ⟨rhs w, ⟨w, .trans _ _ _ (.symm _ _ (PermSame.of_step step)) same, rfl⟩, by rw [contractum]; exact .refl _⟩

theorem rootModulo_keepsClosed {W : Type} {lhs rhs : W → Pattern}
    (closes : ∀ w, lc_at 0 (lhs w) = true → lc_at 0 (rhs w) = true) : KeepsClosed (RootModulo lhs rhs) :=
  fun {_ _} closed ⟨w, same, contractum⟩ => by
    rw [contractum]
    exact closes w (by rw [← same.lc_at_eq 0]; exact closed)

theorem rootModulo_equivariant {W : Type} {lhs rhs : W → Pattern}
    (renames : ∀ a b w, ∃ w', lhs w' = renameFVars (swapName a b) (lhs w) ∧ rhs w' = renameFVars (swapName a b) (rhs w)) :
    Equivariant (RootModulo lhs rhs) :=
  fun a b _ _ ⟨w, same, contractum⟩ => by
    obtain ⟨w', left, right⟩ := renames a b w
    refine ⟨w', ?_, by rw [contractum, right]⟩
    rw [left]
    exact PermSame.lift (f := renameFVars (swapName a b)) (fun step => step.renaming _) same

/-! ## Bag matching reads no order -/

theorem perm_eraseIdx {α : Type} {l₁ l₂ : List α} (perm : l₁.Perm l₂) {i : Nat} {x : α} (at' : l₁[i]? = some x) :
    ∃ j, l₂[j]? = some x ∧ (l₁.eraseIdx i).Perm (l₂.eraseIdx j) := by
  obtain ⟨j, at₂⟩ := List.mem_iff_getElem?.mp (perm.mem_iff.mp (List.mem_of_getElem? at'))
  refine ⟨j, at₂, ?_⟩
  obtain ⟨split₁, -⟩ := set_split at' x
  obtain ⟨split₂, -⟩ := set_split at₂ x
  rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ]
  have whole := perm
  rw [split₁, split₂] at whole
  exact (List.perm_middle.symm.trans (whole.trans List.perm_middle)).cons_inv

/-- **Bag matching reads no order**: patterns matched against the members of a bag, with no rest,
match the members listed in any other order, with the same bindings. -/
theorem matchBagRel_perm : ∀ (ps : List Pattern) {ct : CollType} {telems : List Pattern}
    {bs : Mettapedia.OSLF.MeTTaIL.Match.Bindings},
    Mettapedia.OSLF.MeTTaIL.MatchSpec.MatchBagRel ps none ct telems bs → ∀ {telems' : List Pattern},
      telems.Perm telems' → Mettapedia.OSLF.MeTTaIL.MatchSpec.MatchBagRel ps none ct telems' bs
  | [], _, _, _, matched, _, perm => by
      cases matched
      rw [← List.Perm.nil_eq perm]
      exact .nilNoRest
  | _ :: ps, _, telems, _, matched, _, perm => by
      cases matched with
      | cons i hi head tail merge =>
          obtain ⟨j, atJ, permRest⟩ := perm_eraseIdx perm (List.getElem?_eq_getElem hi)
          have same : _ = telems[i] := getElem_of_getElem? atJ
          exact .cons j (lt_of_getElem? atJ) (by rw [same]; exact head) (matchBagRel_perm ps tail permRest) merge

/-- **A left side that is a bag with no rest matches every order of the bag's members**, with the
same bindings: a rule read by `MatchSpec.MatchRel` is coherent with the permutations of its redex's
members. -/
theorem matchRel_bag_perm {ct : CollType} (unordered : Unordered ct = true) {ps telems telems' : List Pattern}
    {r : Option String} {bs : Mettapedia.OSLF.MeTTaIL.Match.Bindings}
    (matched : Mettapedia.OSLF.MeTTaIL.MatchSpec.MatchRel (.collection ct ps none) (.collection ct telems r) bs)
    (perm : telems.Perm telems') :
    Mettapedia.OSLF.MeTTaIL.MatchSpec.MatchRel (.collection ct ps none) (.collection ct telems' r) bs := by
  cases matched with
  | collection notVec bag => exact .collection notVec (matchBagRel_perm _ bag perm)
  | vector => simp [Unordered] at unordered

/-! ## Axiom audit -/

#print axioms PermStep.toBagStep
#print axioms framedAt_lc
#print axioms framedAt_permStep
#print axioms framedAt_permSame
#print axioms framed_permSame
#print axioms permSame_canon
#print axioms canon_simulates
#print axioms simulates_canon
#print axioms permSame_openBVar_replacement
#print axioms rootModulo_coherent
#print axioms keep_as_element
#print axioms matchRel_bag_perm

end Mettapedia.GSLT.Control
