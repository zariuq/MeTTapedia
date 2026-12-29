module

public import Mettapedia.GSLT.LanguageDef.ConstructorLaws.Definitions

/-!
# Quotation and activation in constructor patterns

Both cancellations satisfy the overlap condition. They hold at any
position, including under a binding constructor. On canonical terms a
pattern with one variable just below either constructor has one answer,
obtained by applying its inverse.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Quotation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (mergeBindings)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.OSLF.MeTTaIL.PatternTreeSize (nodes listNodes)
open Mettapedia.GSLT.LanguageDef.ConstructorLaws

def quoted (p : Pattern) := Pattern.apply "@" [p]
def dropped (n : Pattern) := Pattern.apply "*" [n]

/-- The two cancellations are independent of the collection discipline. -/
def laws (kind : CollType) (unit : Option String) : Laws :=
  ⟨⟨kind,unit⟩,[("@","*"),("*","@")]⟩

variable (kind : CollType) (unit : Option String)

theorem apart : (laws kind unit).Apart := by
  intro a ha b hb
  simp only [laws, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem quote_drop (c : OneHoleContext) (n : Pattern) :
    (laws kind unit).canonical (c.fill (quoted (dropped n))) =
      (laws kind unit).canonical (c.fill n) := by
  have one : Use (laws kind unit) (quoted (dropped n)) n :=
    .here (.cancel (by simp [laws]))
  exact (one.fill c).canonical_eq (apart kind unit)

theorem drop_quote (c : OneHoleContext) (p : Pattern) :
    (laws kind unit).canonical (c.fill (dropped (quoted p))) =
      (laws kind unit).canonical (c.fill p) := by
  have one : Use (laws kind unit) (dropped (quoted p)) p :=
    .here (.cancel (by simp [laws]))
  exact (one.fill c).canonical_eq (apart kind unit)

/-- Transfer the constructor to the other side of a match, for an
arbitrary argument, also when the surface spelling already cancels. -/
theorem match_iff (p n : Pattern) :
    (laws kind unit).canonical (quoted p) = (laws kind unit).canonical n ↔
      (laws kind unit).canonical p = (laws kind unit).canonical (dropped n) := by
  constructor
  · intro h
    have same : (laws kind unit).canonical (dropped (quoted p)) =
        (laws kind unit).canonical (dropped n) := by
      unfold dropped
      rw [canonical_apply, canonical_apply, List.map_singleton, List.map_singleton, h]
    exact (drop_quote kind unit .hole p).symm.trans same
  · intro h
    have same : (laws kind unit).canonical (quoted p) =
        (laws kind unit).canonical (quoted (dropped n)) := by
      unfold quoted
      rw [canonical_apply, canonical_apply, List.map_singleton, List.map_singleton, h]
    exact same.trans (quote_drop kind unit .hole n)

/-- The matcher tries either the written head or the inverse image.
A unary written head makes these possibilities exclusive. -/
theorem inverse {l : Laws} {q d : String} (different : q ≠ d)
    (pair : l.cancels = [(q,d),(d,q)] ∨ l.cancels = [(d,q),(q,d)])
    (x : String) (term : Pattern) :
    l.matchModulo (.apply q [.fvar x]) term = [[(x,l.cancel d [term])]] := by
  have one (p : Pattern) : l.matchAll [.fvar x] [p] = [[(x,p)]] := by
    simp [Laws.matchAll, Laws.matchModulo, mergeBindings]
  have partners (a : String) : (d,a) ∈ l.cancels ↔ a = q := by
    rcases pair with h | h <;> simp [h, Ne.symm different]
  have fallback : (l.cancels.flatMap fun p =>
      if p.1 = q ∧ l.cancel p.2 [term] = .apply p.2 [term] then
        l.matchAll [.fvar x] [.apply p.2 [term]] else []) =
      if l.cancel d [term] = .apply d [term] then [[(x,.apply d [term])]] else [] := by
    rcases pair with h | h <;> simp [h, Ne.symm different, one]
  simp only [Laws.matchModulo, fallback]
  by_cases head : ∃ p, term = .apply q [p]
  · obtain ⟨p, rfl⟩ := head
    have reduce : l.cancel d [.apply q [p]] = p := by simp [Laws.cancel, partners]
    have smaller : p ≠ .apply d [.apply q [p]] := by
      intro h
      have size := congrArg nodes h
      simp only [nodes, listNodes] at size
      omega
    simp [reduce, smaller, one]
  · have keep : l.cancel d [term] = .apply d [term] := by
      rcases cancel_cases (laws := l) d [term] with ⟨inner,p,shape,found,_⟩ | keep
      · obtain rfl := (partners inner).mp found
        exact absurd ⟨p, (List.cons.inj shape).1⟩ head
      · exact keep
    simp only [keep, ↓reduceIte]
    cases term <;> try rfl
    rename_i label args
    by_cases same : label = q
    · subst label
      cases args with
      | nil => simp [Laws.matchAll]
      | cons p rest =>
        cases rest with
        | nil => exact absurd ⟨p,rfl⟩ head
        | cons a tail => simp [Laws.matchAll, Laws.matchModulo]
    · simp [same]

theorem match_quoted (x : String) (n : Pattern) :
    (laws kind unit).matchModulo (quoted (.fvar x)) ((laws kind unit).canonical n) =
      [[(x,(laws kind unit).canonical (dropped n))]] := by
  unfold dropped
  rw [canonical_apply, List.map_singleton]
  exact inverse (by decide : ("@" : String) ≠ "*") (.inl rfl) x _

theorem match_dropped (x : String) (p : Pattern) :
    (laws kind unit).matchModulo (dropped (.fvar x)) ((laws kind unit).canonical p) =
      [[(x,(laws kind unit).canonical (quoted p))]] := by
  unfold quoted
  rw [canonical_apply, List.map_singleton]
  exact inverse (by decide : ("*" : String) ≠ "@") (.inr rfl) x _

/-- Failure to satisfy the partner condition matters. At a critical
overlap the two reductions can leave different constructors. -/
theorem bad_overlap :
    let bad : Laws := ⟨⟨kind, unit⟩,[("@","*"),("*","K")]⟩
    let x := Pattern.fvar "x"
    let source := quoted (dropped (.apply "K" [x]))
    ¬ bad.Apart ∧ Use bad source (.apply "K" [x]) ∧ Use bad source (quoted x) ∧
      bad.canonical (.apply "K" [x]) ≠ bad.canonical (quoted x) := by
  intro bad x source
  refine ⟨fun h => ?_, .here (.cancel (by simp [bad])),
    .argument "@" [] [] (.here (.cancel (by simp [bad]))), ?_⟩
  · exact (by decide : ("K" : String) ≠ "@")
      (h ("@","*") (by simp [bad]) ("*","K") (by simp [bad]) rfl)
  · simp [quoted, x, Laws.canonical, Laws.canonicalList, Laws.cancel]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Quotation
