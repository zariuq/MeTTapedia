module

public import Mettapedia.GSLT.LanguageDef.CompatibleLayers
public import Mettapedia.GSLT.LanguageDef.ExtensionComposition
public import Mettapedia.GSLT.LanguageDef.NamedPresentation
public import Mettapedia.GSLT.LanguageDef.PriorityOrder.Reading

/-!
# The order of operators as a layer over a core language

A core language has constructors and rules. How tightly the constructors bind when they are written
as operators is not part of it: a declaration of the order stands beside the core and names its
constructors.

* A document of lines elaborates if every operator in it is a constructor of the core and all lines
  together give an order (`elaborate_eq_some_iff`). Documents compose by concatenation, and `layer`
  is the resulting `CompositionalLayer`.
* The union of two declarations is defined exactly if the lines of both give an order
  (`union_eq_none_iff`). It is associative with the empty declaration as its unit, and it is
  commutative and idempotent as an order (`taker_union_comm`, `taker_union_self`). It only adds to
  both orders, so every text that one of them can read keeps its reading (`taker_union`,
  `read_union`).
* Binder names and the order of the operators are independent decorations of a core. `presentation`
  pairs them.
* A core with two constructors does not determine an order. Two declarations over it can read
  `a p b q c` in the two possible ways (`reading_not_determined`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.PriorityOrder

open Mettapedia.GSLT.Core.NonFactorization
open Mettapedia.GSLT.LanguageDef.Extension
open Mettapedia.GSLT.LanguageDef.ExtensionComposition (CompositionalLayer)
open Mettapedia.OSLF.MeTTaIL (CoreLanguageDef)
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)

/-- Lines that order constructors of a language. -/
structure Admitted (l : LanguageDef.Source) (d : Declaration String) : Prop where
  known : ∀ line ∈ d, ∀ g ∈ line, ∀ x ∈ g.members, x ∈ l.terms.map (·.label)
  consistent : Consistent d

instance (l : LanguageDef.Source) (d : Declaration String) : Decidable (Admitted l d) :=
  decidable_of_iff ((∀ line ∈ d, ∀ g ∈ line, ∀ x ∈ g.members, x ∈ l.terms.map (·.label)) ∧ Consistent d)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

variable {l : LanguageDef.Source} {c : CoreLanguageDef}

theorem Admitted.anti {d e : Declaration String} (sub : d ⊆ e) (h : Admitted l e) : Admitted l d :=
  ⟨fun line hl => h.known line (sub hl), h.consistent.anti sub⟩

theorem admitted_nil : Admitted l [] :=
  ⟨fun _ h => absurd h List.not_mem_nil, consistent_nil⟩

/-- Two admitted declarations can only fail to fit together because their lines contradict each
other. -/
theorem admitted_append {d e : Declaration String} (hd : Admitted l d) (he : Admitted l e) :
    Admitted l (d ++ e) ↔ Consistent (d ++ e) :=
  ⟨Admitted.consistent, fun ok => ⟨List.forall_mem_append.mpr ⟨hd.known, he.known⟩, ok⟩⟩

/-- A declaration of the order of operators over a language. -/
abbrev Over (l : LanguageDef.Source) := {d : Declaration String // Admitted l d}

def over? (l : LanguageDef.Source) (d : Declaration String) : Option (Over l) :=
  if h : Admitted l d then some ⟨d, h⟩ else none

theorem over_eq_some_iff {d : Declaration String} {o : Over l} : over? l d = some o ↔ o.1 = d := by
  unfold over?
  split
  · rw [Option.some.injEq, Subtype.ext_iff, eq_comm]
  · rename_i refused
    exact ⟨fun h => (by cases h), fun h => absurd (h ▸ o.2) refused⟩

theorem over_eq_none_iff {d : Declaration String} : over? l d = none ↔ ¬ Admitted l d := by
  unfold over?
  split <;> simp [*]

private theorem over_append (d e : Declaration String) :
    over? l (d ++ e) = (over? l d).bind fun x => (over? l e).bind fun y => over? l (x.1 ++ y.1) := by
  by_cases hd : Admitted l d
  · by_cases he : Admitted l e
    · simp [over?, hd, he]
    · have whole : ¬ Admitted l (d ++ e) := fun h => he (h.anti (List.subset_append_right _ _))
      simp [over?, hd, he, whole]
  · have whole : ¬ Admitted l (d ++ e) := fun h => hd (h.anti (List.subset_append_left _ _))
    simp [over?, hd, whole]

/-! ## The layer -/

/-- The order of the operators over a core language. The payload of a document is its declaration,
read as a whole. -/
def layer : CompositionalLayer CoreLanguageDef where
  Fiber c := Over c.language
  system c :=
    { authoring := ExactDeclarationCodec.documentCompositional (Line String)
      elaboration :=
        { elaborate := fun source => over? c.language (DeclarationDocument.values source)
          equation := fun same => congrArg (over? c.language) same
          rewrite := fun impossible => impossible.elim
          quote := fun d => .bundle (d.1.map .declaration)
          elaborate_quote := fun d => by
            rw [DeclarationDocument.values_bundle_map, over_eq_some_iff] }
      emptyPayload := ⟨[], admitted_nil⟩
      merge := fun x y => over? c.language (x.1 ++ y.1)
      elaborate_empty := by
        simp only [ExactDeclarationCodec.documentCompositional, DeclarationDocument.values,
          DeclarationDocument.valuesList, over_eq_some_iff]
      elaborate_append := fun first second => by
        change DeclarationDocument (Line String) at first second
        simp only [ExactDeclarationCodec.documentCompositional, DeclarationDocument.values,
          DeclarationDocument.valuesList, List.append_nil]
        exact over_append _ _ }

/-- **A document elaborates to a declaration exactly if this declaration consists of its lines.** The
declaration then orders constructors of the core only, and has no contradiction. -/
theorem elaborate_eq_some_iff {source : DeclarationDocument (Line String)} {d : Over c.language} :
    layer.elaborate c source = some d ↔ d.1 = source.values :=
  over_eq_some_iff

theorem elaborate_eq_none_iff {source : DeclarationDocument (Line String)} :
    layer.elaborate c source = none ↔ ¬ Admitted c.language source.values :=
  over_eq_none_iff

/-! ## The union of two declarations -/

section Union

variable {d e u : Over c.language} {p q : String} {t : Taker}

theorem union_eq_some_iff : (layer.monoid c).op d e = some u ↔ u.1 = d.1 ++ e.1 := over_eq_some_iff

/-- **Two declarations have a union exactly if their lines do not contradict each other.** -/
theorem union_eq_none_iff : (layer.monoid c).op d e = none ↔ ¬ Consistent (d.1 ++ e.1) :=
  over_eq_none_iff.trans (not_congr (admitted_append d.2 e.2))

/-- **The union only adds to both orders.** -/
theorem taker_union (ok : (layer.monoid c).op d e = some u)
    (h : taker d.1 p q = some t ∨ taker e.1 p q = some t) : taker u.1 p q = some t := by
  have lines := union_eq_some_iff.mp ok
  exact h.elim
    (taker_mono (lines ▸ List.subset_append_left _ _) u.2.consistent)
    (taker_mono (lines ▸ List.subset_append_right _ _) u.2.consistent)

/-- **A text which one of the declarations can read has the same reading under the union.** -/
theorem read_union {β : Type*} {ts : List (Token String β)} {v : Expr String β}
    (ok : (layer.monoid c).op d e = some u)
    (h : read (taker d.1) ts = some v ∨ read (taker e.1) ts = some v) : read (taker u.1) ts = some v :=
  h.elim (read_mono fun _ _ _ h => taker_union ok (.inl h)) (read_mono fun _ _ _ h => taker_union ok (.inr h))

/-- Both unions of two declarations give the same order. -/
theorem taker_union_comm :
    ((layer.monoid c).op d e).map (fun u => taker u.1) = ((layer.monoid c).op e d).map (fun u => taker u.1) := by
  have same : ∀ line, line ∈ d.1 ++ e.1 ↔ line ∈ e.1 ++ d.1 := fun _ => by
    simp only [List.mem_append, or_comm]
  cases left : (layer.monoid c).op d e with
  | none =>
    rw [union_eq_none_iff.mpr ((consistent_congr same).not.mp (union_eq_none_iff.mp left))]
  | some u =>
    cases right : (layer.monoid c).op e d with
    | none =>
      have refused := (consistent_congr same).not.mpr (union_eq_none_iff.mp right)
      exact absurd (union_eq_some_iff.mp left ▸ u.2.consistent) refused
    | some v =>
      simp only [Option.map_some, union_eq_some_iff.mp left, union_eq_some_iff.mp right,
        taker_congr same]

/-- A declaration united with itself gives the same order. -/
theorem taker_union_self : ((layer.monoid c).op d d).map (fun u => taker u.1) = some (taker d.1) := by
  have same : ∀ line, line ∈ d.1 ++ d.1 ↔ line ∈ d.1 := fun _ => by
    simp only [List.mem_append, or_self]
  cases ok : (layer.monoid c).op d d with
  | none => exact absurd ((consistent_congr same).mpr d.2.consistent) (union_eq_none_iff.mp ok)
  | some u => simp only [Option.map_some, union_eq_some_iff.mp ok, taker_congr same]

end Union

/-! ## Together with the names of the binders -/

/-- A named presentation of a core together with an order of its operators. -/
def presentation : CoGSLTLayer CoreLanguageDef :=
  CoGSLTLayer.compatible NamedPresentation.authoring layer.toCoGSLTLayer fun _ _ _ => True

/-- The names of the binders and the order of the operators do not restrict each other. -/
def presentationEquiv (c : CoreLanguageDef) :
    presentation.Fiber c ≃ NamedPresentation.Source c × Over c.language :=
  Equiv.subtypeUnivEquiv fun _ => trivial

/-- **The two parts of a source are read independently of each other**, both over the same core. -/
theorem presentation_iff {names : (NamedPresentation.authoring.sourceGSLT c).Term}
    {lines : DeclarationDocument (Line String)} {p : presentation.Fiber c} :
    presentation.elaborate c (names, lines) = some p ↔
      NamedPresentation.authoring.elaborate c names = some p.1.1 ∧ p.1.2.1 = lines.values :=
  (CoGSLTLayer.compatible_iff NamedPresentation.authoring layer.toCoGSLTLayer (fun _ _ _ => True)
    c names lines p).trans (and_congr Iff.rfl elaborate_eq_some_iff)

/-- An order does not touch the core: the named part of every source reads as the core over which the
source stands. -/
theorem presentation_core (p : presentation.Fiber c) :
    (NamedPresentation.read p.1.1.authored).map NamedPresentation.toCore = .ok c :=
  NamedPresentation.source_reading p.1.1

/-! ## The core does not determine the order -/

section Opposite

variable {p q : String}

private theorem pair_tighter (different : p ≠ q) {x y : String}
    (h : Tighter [[⟨none, [p]⟩, ⟨none, [q]⟩]] x y) : x = p ∧ y = q := by
  refine tighter_least (R := fun x y => x = p ∧ y = q) ?_ ?_ ?_ ?_ h
  · rintro a b e ⟨-, rfl⟩ ⟨same, -⟩
    exact absurd same.symm different
  · intro a b before
    have := mem_before.mpr before
    simpa [lineBefore] using this
  · rintro a b e ⟨l, hl, g, hg, ha, hb⟩ ⟨rfl, rfl⟩
    simp only [List.mem_singleton] at hl
    subst hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp_all
  · rintro a b e ⟨rfl, rfl⟩ ⟨l, hl, g, hg, ha, hb⟩
    simp only [List.mem_singleton] at hl
    subst hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp_all

/-- The declaration that `p` is tighter than `q`. -/
def above (known : p ∈ c.language.terms.map (·.label)) (known' : q ∈ c.language.terms.map (·.label))
    (different : p ≠ q) : Over c.language :=
  ⟨[[⟨none, [p]⟩, ⟨none, [q]⟩]],
    by
      simp only [forall_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp]
      exact ⟨known, known'⟩,
    fun x cycle => by
      obtain ⟨rfl, same⟩ := pair_tighter different cycle
      exact different same,
    fun x both => by
      obtain ⟨_, _, l, hl, g, hg, side, _⟩ := both.1
      simp only [List.mem_singleton] at hl
      subst hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> cases side⟩

theorem taker_above (known : p ∈ c.language.terms.map (·.label))
    (known' : q ∈ c.language.terms.map (·.label)) (different : p ≠ q) :
    taker (above known known' different).1 p q = some .first ∧
      taker (above known known' different).1 q p = some .second :=
  taker_swap (above known known' different).2.consistent
    (Before.tighter ⟨_, List.mem_singleton_self _, _, _, .refl _, by simp, by simp⟩)

/-- Two declarations over one core that read the text `a p b q c` differently. -/
def oppositeOrders (known : p ∈ c.language.terms.map (·.label))
    (known' : q ∈ c.language.terms.map (·.label)) (different : p ≠ q) {β : Type*} (x y z : β) :
    NonTrivialFiber layer.toCoGSLTLayer.toExtensionLayer.erase (fun attached =>
      read (taker attached.2.1) [.atom x, .bin p, .atom y, .bin q, .atom z]) where
  left := ⟨c, above known known' different⟩
  right := ⟨c, above known' known different.symm⟩
  sameShadow := rfl
  differentValue := by
    rw [read_between, read_between, (taker_above known known' different).1,
      (taker_above known' known different.symm).2]
    exact fun same => by cases same

/-- **How a text with two operators is grouped is no function of the core language**, whenever the core
has two constructors that can stand in it. -/
theorem reading_not_determined (known : p ∈ c.language.terms.map (·.label))
    (known' : q ∈ c.language.terms.map (·.label)) (different : p ≠ q) {β : Type*} (x y z : β) :
    ¬ Factors layer.toCoGSLTLayer.toExtensionLayer.erase (fun attached =>
      read (taker attached.2.1) [.atom x, .bin p, .atom y, .bin q, .atom z]) :=
  (oppositeOrders known known' different x y z).not_factors

end Opposite

end Mettapedia.GSLT.LanguageDef.PriorityOrder
