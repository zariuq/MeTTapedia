module

public import Mettapedia.GSLT.LanguageDef.FormationFibred.AuthoredLanguages

/-!
# Sorted declarations, and the sorts along an address

The engine fires a rule at an address: an unsorted framed step over the frames a language declares
(`GSLT.Control.Framed`, and its addressed form `GSLT.Control.FramedAt`). For such a step on a formed
term to be a sorted step, the declaration must be sorted (`declaredSortedCheck`):
* every declared argument congruence is at a simple parameter of a base type;
* every declared port has a base codomain;
* every bare collection has a base element type;
* every declared cut is on a carrier whose members have the carrier's own sort, with a unit that is a
  nullary constructor there.

Then every sort reached from a base sort is a base sort. The root of a firing may be any relation
that keeps formation and whose contractions are laws; the authored steps at every sort where the
source is formed (`sortedRoot`) are one.

The sort at the end of an address can be read from the start sort and the declared heads alone
(`typeAt`). The holes of an address over a set of frames (`HoleAt`) are formed at one type, in the
context the ports extend, at every fresh choice of names. Over the searched frames, that type is the
one read (`typeAt_of_holeAt`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred.Authored

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.Control (SortedFrameSet SortedFramed FrameSet Framed FramedAt
  framed_of_framedAt binderOf exists_fresh_names)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (extend openNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address Selector Take)
open Mettapedia.Logic.Relation.Fibred

/-! ## A sorted declaration -/

/-- Whether a type is a base sort. -/
def isBase : TypeExpr → Bool
  | .base _ => true
  | _ => false

/-- Whether a parameter is simple, at a base sort. -/
def isSimpleBase : Option TermParam → Bool
  | some (.simple _ (.base _)) => true
  | _ => false

/-- Whether a unit names a nullary constructor of a category. -/
def unitOfCategory (language : LanguageDef.Source) (category : String) : Option String → Bool
  | none => true
  | some label => (language.terms.find? (·.label == label)).any fun rule =>
      rule.params.isEmpty && rule.category == category

/-- **A sorted declaration**, decided. Declared argument congruences are at simple parameters of base
types, declared ports have base codomains, bare collections have base element types, and declared
cuts are on carriers whose members have the carrier's own sort, with a unit formed there. -/
def declaredSortedCheck (language : LanguageDef.Source) : Bool :=
  (language.terms.all fun rule =>
    ((List.range rule.params.length).all fun i =>
      (!(language.rewrites.any (FrameSet.argumentRule · rule.label rule.params.length i)) ||
          isSimpleBase rule.params[i]?) &&
        (!(language.rewrites.any (FrameSet.portRule · rule.label rule.params.length i)) ||
          (rule.params[i]?.bind binderSorts).any fun sorts => isBase sorts.2)) &&
      ([CollType.hashBag, .hashSet, .vec].all fun ct => (bareElement? ct rule).all isBase)) &&
  ([CollType.hashBag, .hashSet, .vec].all fun ct =>
    match FrameSet.cutUnit language ct with
    | none => true
    | some unit => language.terms.all fun rule =>
        match bareElement? ct rule with
        | none => true
        | some element => element == .base rule.category && unitOfCategory language rule.category unit)

/-- A sort is a base sort. -/
def BaseSort (s : Index) : Prop := ∃ category, s.2 = .base category

theorem collType_mem (ct : CollType) : ct ∈ [CollType.hashBag, .hashSet, .vec] := by
  cases ct <;> simp

section

variable {language : LanguageDef.Source} (check : declaredSortedCheck language = true)
include check

theorem check_positions {rule : GrammarRule} (member : rule ∈ language.terms) {i : Nat}
    (inside : i < rule.params.length) :
    ((!(language.rewrites.any (FrameSet.argumentRule · rule.label rule.params.length i)) ||
        isSimpleBase rule.params[i]?) &&
      (!(language.rewrites.any (FrameSet.portRule · rule.label rule.params.length i)) ||
        (rule.params[i]?.bind binderSorts).any fun sorts => isBase sorts.2)) = true := by
  simp only [declaredSortedCheck, Bool.and_eq_true, List.all_eq_true] at check
  rw [Bool.and_eq_true]
  exact (check.1 rule member).1 i (List.mem_range.mpr inside)

theorem check_elements {rule : GrammarRule} (member : rule ∈ language.terms) (ct : CollType) :
    (bareElement? ct rule).all isBase = true := by
  simp only [declaredSortedCheck, Bool.and_eq_true, List.all_eq_true] at check
  exact (check.1 rule member).2 ct (collType_mem ct)

theorem check_cuts {ct : CollType} {unit : Option String}
    (found : FrameSet.cutUnit language ct = some unit) {rule : GrammarRule}
    (member : rule ∈ language.terms) {element : TypeExpr} (bare : bareElement? ct rule = some element) :
    element = .base rule.category ∧ unitOfCategory language rule.category unit = true := by
  simp only [declaredSortedCheck, Bool.and_eq_true, List.all_eq_true] at check
  have cuts := check.2 ct (collType_mem ct)
  simp only [found] at cuts
  have this := List.all_eq_true.mp cuts rule member
  simp only [bare, Bool.and_eq_true, beq_iff_eq] at this
  exact this

end

theorem arguments_length {language : LanguageDef.Source} {free : FreeTypeContext} {bound : List TypeExpr} :
    ∀ {args : List Pattern} {params : List TermParam},
      ArgumentsHaveTypes language free bound args params → args.length = params.length := by
  intro args
  induction args with
  | nil =>
      intro params typed
      cases typed
      rfl
  | cons _ _ ih =>
      intro params typed
      cases typed with
      | cons _ _ _ rest => simp [ih rest]

/-- The constructor a label names, found by the frame guards. -/
theorem find_label {language : LanguageDef.Source} (label : LabelDeterministic language)
    {rule : GrammarRule} (member : rule ∈ language.terms) :
    language.terms.find? (·.label == rule.label) = some rule := by
  obtain ⟨found, located⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := (·.label == rule.label))).mpr ⟨rule, member, beq_self_eq_true _⟩)
  rw [located]
  have same := List.find?_some located
  simp only [beq_iff_eq] at same
  rw [label (List.mem_of_find?_eq_some located) member same]

theorem unitFormedAt_of_category {language : LanguageDef.Source} {s : Index} {category : String}
    {unit : Option String} (sort : s.2 = .base category)
    (ok : unitOfCategory language category unit = true) : unitFormedAt language s unit = true := by
  cases unit with
  | none => rfl
  | some label =>
      cases found : language.terms.find? (·.label == label) with
      | none => simp [unitOfCategory, found] at ok
      | some rule =>
          simp only [unitOfCategory, found, Option.any_some, Bool.and_eq_true, beq_iff_eq] at ok
          simp [unitFormedAt, found, sort, ok.1, ok.2]

/-! ## The searched carrier, and the authored root -/

/-- The constructor the element guard finds at a base sort, when a bare collection there types it. -/
theorem element_found {language : LanguageDef.Source} {s : Index} {ct : CollType} {rule : GrammarRule} {element : TypeExpr}
    (member : rule ∈ language.terms) (bare : bareElement? ct rule = some element)
    (sort : s.2 = .base rule.category) :
    ∃ found element', language.terms.find? (fun rule' => rule'.category == rule.category &&
        (bareElement? ct rule').isSome) = some found ∧ found ∈ language.terms ∧
      found.category = rule.category ∧ bareElement? ct found = some element' ∧
      elementSort language s ct = some (s.1, element') := by
  obtain ⟨found, located⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome (p := fun rule' => rule'.category == rule.category &&
      (bareElement? ct rule').isSome) |>.mpr ⟨rule, member, by simp [bare]⟩)
  have chosen := List.find?_some located
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at chosen
  obtain ⟨sameCategory, element', bare'⟩ := chosen
  exact ⟨found, element', located, List.mem_of_find?_eq_some located, sameCategory, bare',
    by simp [elementSort, sort, located, bare']⟩

/-- The authored steps at every sort where the source is formed. -/
def sortedRoot (base : BasePremiseEvaluator) (language : LanguageDef.Source) (r r' : Pattern) : Prop :=
  ∀ s : Index, Formed language s r → SortedStep base language s.1 [] s.2 r r'


/-! ## Sorted addresses

The sort at the end of an address is read from the start sort and the declared heads along it
(`typeAt`). A port's body is read unopened: the guards read types alone, and opening changes no head
(`typeAt_openNames`). So the type read does not depend on the names a port is opened at. The holes
of an address over a set of frames (`HoleAt`) are formed at one type, in the context the ports
extend, at every fresh choice of names. Over the searched frames the read type is theirs
(`typeAt_of_holeAt`). -/

theorem argumentSort_context (language : LanguageDef.Source) (s : Index) (c : String) (i : Nat)
    (free : FreeTypeContext) :
    argumentSort language (free, s.2) c i = (argumentSort language s c i).map fun s' => (free, s'.2) := by
  unfold argumentSort
  cases language.terms.find? (·.label == c) with
  | none => rfl
  | some rule =>
      by_cases category : s.2 = .base rule.category
      · simp only [category, ite_true]
        cases rule.params[i]? with
        | none => rfl
        | some parameter => cases parameter <;> rfl
      · simp only [category, ite_false]
        rfl

theorem elementSort_context (language : LanguageDef.Source) (s : Index) (ct : CollType)
    (free : FreeTypeContext) :
    elementSort language (free, s.2) ct = (elementSort language s ct).map fun s' => (free, s'.2) := by
  obtain ⟨context, type⟩ := s
  cases type with
  | collection ct' element =>
      by_cases same : ct' = ct <;> simp [elementSort, same]
  | base category =>
      simp only [elementSort]
      cases language.terms.find? (fun rule => rule.category == category &&
        (bareElement? ct rule).isSome) with
      | none => rfl
      | some rule => simp [Option.map_map, Function.comp_def]
  | arrow _ _ => rfl
  | multiBinder _ => rfl

theorem portSort_context (language : LanguageDef.Source) (s : Index) (c : String) (i : Nat)
    (free : FreeTypeContext) :
    (portSort language (free, s.2) c i).map (fun opened => (opened []).2) =
      (portSort language s c i).map fun opened => (opened []).2 := by
  unfold portSort
  cases language.terms.find? (·.label == c) with
  | none => rfl
  | some rule =>
      by_cases category : s.2 = .base rule.category
      · simp only [category, ite_true]
        cases rule.params[i]?.bind binderSorts <;> rfl
      · simp only [category, ite_false]

theorem cutSort_context (language : LanguageDef.Source) (s : Index) (ct : CollType) (unit : Option String)
    (free : FreeTypeContext) :
    cutSort language (free, s.2) ct unit = (cutSort language s ct unit).map fun cut => (cut.1, (free, cut.2.2)) := by
  have elements : (elementSort language (free, s.2) ct).map Prod.snd =
      (elementSort language s ct).map Prod.snd := by
    rw [elementSort_context]
    cases elementSort language s ct <;> rfl
  have units : unitFormedAt language (free, s.2) unit = unitFormedAt language s unit := rfl
  unfold cutSort
  rw [elements, units]
  by_cases holds : (elementSort language s ct).map Prod.snd = some s.2 ∧ unitFormedAt language s unit = true
  · simp only [holds, and_self, ite_true, Option.map_some]
  · simp only [holds, ite_false, Option.map_none]

/-- **The type of the hole at an address**, read from a start type and the declared heads. A port's
body is read unopened. -/
def typeAt (language : LanguageDef.Source) : TypeExpr → Pattern → Address → Option TypeExpr
  | t, _, [] => some t
  | t, .apply c args, .argument i :: p =>
      match (frames language).argument (FreeTypeContext.empty, t) c args i, args[i]? with
      | some s', some x => typeAt language s'.2 x p
      | _, _ => none
  | t, .apply c args, .port i :: p =>
      match (frames language).port (FreeTypeContext.empty, t) c args i, args[i]?.bind binderOf with
      | some opened, some (_, body) => typeAt language (opened []).2 body p
      | _, _ => none
  | t, .collection ct elems rest, .consume i :: p =>
      match (frames language).element (FreeTypeContext.empty, t) ct elems rest i, elems[i]? with
      | some s', some x => typeAt language s'.2 x p
      | _, _ => none
  | t, .collection _ elems rest, .keep i :: p =>
      match (frames language).element (FreeTypeContext.empty, t) .hashSet elems rest i, elems[i]? with
      | some s', some x => typeAt language s'.2 x p
      | _, _ => none
  | t, .collection ct elems rest, [.group _] =>
      ((frames language).group (FreeTypeContext.empty, t) ct elems rest).map fun cut => cut.2.2
  | t, .collection _ elems rest, [.segment _ _] =>
      ((frames language).group (FreeTypeContext.empty, t) .vec elems rest).map fun cut => cut.2.2
  | _, _, _ => none


theorem argument_map (language : LanguageDef.Source) (s : Index) (c : String) (args : List Pattern)
    (i : Nat) (f : Pattern → Pattern) :
    (frames language).argument s c (args.map f) i = (frames language).argument s c args i := by
  simp only [frames, FrameSet.declared, List.length_map]

theorem port_map (language : LanguageDef.Source) (s : Index) (c : String) (args : List Pattern)
    (i : Nat) (f : Pattern → Pattern) :
    (frames language).port s c (args.map f) i = (frames language).port s c args i := by
  simp only [frames, FrameSet.declared, List.length_map]

theorem element_map (language : LanguageDef.Source) (s : Index) (ct : CollType) (elems : List Pattern)
    (rest : Option String) (i : Nat) (f : Pattern → Pattern) :
    (frames language).element s ct (elems.map f) rest i = (frames language).element s ct elems rest i :=
  rfl

theorem binderOf_openBVar (k : Nat) (x : String) (b : Pattern) :
    binderOf (Mettapedia.OSLF.MeTTaIL.Substitution.openBVar k (.fvar x) b) =
      (binderOf b).map fun nb => (nb.1, Mettapedia.OSLF.MeTTaIL.Substitution.openBVar (k + nb.1) (.fvar x) nb.2) := by
  cases b with
  | bvar n =>
      simp only [Mettapedia.OSLF.MeTTaIL.Substitution.openBVar]
      split <;> rfl
  | lambda h body => simp [Mettapedia.OSLF.MeTTaIL.Substitution.openBVar, binderOf]
  | multiLambda n names body => simp [Mettapedia.OSLF.MeTTaIL.Substitution.openBVar, binderOf]
  | _ => simp [Mettapedia.OSLF.MeTTaIL.Substitution.openBVar, binderOf]

/-- **Opening changes no read type**: the type at an address is the same on a term and on the term
with a bound variable opened at a name. -/
theorem typeAt_openBVar (language : LanguageDef.Source) (x : String) :
    ∀ (p : Address) (t : TypeExpr) (a : Pattern) (k : Nat),
      typeAt language t (Mettapedia.OSLF.MeTTaIL.Substitution.openBVar k (.fvar x) a) p =
        typeAt language t a p := by
  intro p
  induction p with
  | nil => intro t a k; rfl
  | cons sel p ih =>
      intro t a k
      cases a with
      | bvar n =>
          simp only [Mettapedia.OSLF.MeTTaIL.Substitution.openBVar]
          split <;> cases sel <;> cases p <;> rfl
      | fvar y => simp only [Mettapedia.OSLF.MeTTaIL.Substitution.openBVar]
      | apply c args =>
          simp only [Mettapedia.OSLF.MeTTaIL.Substitution.openBVar]
          cases sel with
          | argument i =>
              simp only [typeAt, argument_map, List.getElem?_map]
              cases (frames language).argument (FreeTypeContext.empty, t) c args i <;>
                cases args[i]? <;> simp [ih]
          | port i =>
              simp only [typeAt, port_map, List.getElem?_map]
              cases (frames language).port (FreeTypeContext.empty, t) c args i with
              | none => rfl
              | some opened =>
                  cases args[i]? with
                  | none => rfl
                  | some b =>
                      simp only [Option.map_some, Option.bind_some, binderOf_openBVar]
                      cases binderOf b with
                      | none => rfl
                      | some nb => simp [ih]
          | _ => cases p <;> rfl
      | collection ct elems rest =>
          simp only [Mettapedia.OSLF.MeTTaIL.Substitution.openBVar]
          cases sel with
          | consume i =>
              simp only [typeAt, List.getElem?_map, element_map]
              cases (frames language).element (FreeTypeContext.empty, t) ct elems rest i <;>
                cases elems[i]? <;> simp [ih]
          | keep i =>
              simp only [typeAt, List.getElem?_map, element_map]
              cases (frames language).element (FreeTypeContext.empty, t) .hashSet elems rest i <;>
                cases elems[i]? <;> simp [ih]
          | group codes => cases p <;> rfl
          | segment start len => cases p <;> rfl
          | _ => rfl
      | lambda _ _ =>
          simp only [Mettapedia.OSLF.MeTTaIL.Substitution.openBVar]
          cases sel <;> cases p <;> rfl
      | multiLambda _ _ _ =>
          simp only [Mettapedia.OSLF.MeTTaIL.Substitution.openBVar]
          cases sel <;> cases p <;> rfl
      | subst _ _ =>
          simp only [Mettapedia.OSLF.MeTTaIL.Substitution.openBVar]
          cases sel <;> cases p <;> rfl

theorem typeAt_openNames (language : LanguageDef.Source) (p : Address) (t : TypeExpr) :
    ∀ (names : List String) (a : Pattern) (k : Nat),
      typeAt language t (openNames k names a) p = typeAt language t a p
  | [], _, _ => rfl
  | _ :: names, a, k => by
      simp only [openNames]
      rw [typeAt_openBVar, typeAt_openNames language p t names a (k + 1)]

/-- **The holes of an address** over a set of frames, at a sort: following the address from the term
through the frames, every hole is formed at one type, in the context the ports extend, at every
fresh choice of names. -/
inductive HoleAt (language : LanguageDef.Source) (guards : SortedFrameSet Index) :
    Index → Pattern → Address → TypeExpr → Prop
  | here {s : Index} {a : Pattern} : Formed language s a → HoleAt language guards s a [] s.2
  | argument {s s' : Index} {c : String} {args : List Pattern} {i : Nat} {x : Pattern} {p : Address}
      {t : TypeExpr} : guards.argument s c args i = some s' → args[i]? = some x →
      HoleAt language guards s' x p t → HoleAt language guards s (.apply c args) (.argument i :: p) t
  | port {s : Index} {opened : List String → Index} {c : String} {args : List Pattern} {i : Nat}
      {b : Pattern} {n : Nat} {body : Pattern} {p : Address} {t : TypeExpr} (avoid : List String) :
      guards.port s c args i = some opened → args[i]? = some b →
      binderOf b = some (n, body) →
      (∀ xs : List String, xs.length = n → xs.Nodup → (∀ name ∈ xs, name ∉ avoid) →
        HoleAt language guards (opened xs) (openNames 0 xs body) p t) →
      HoleAt language guards s (.apply c args) (.port i :: p) t
  | consume {s s' : Index} {ct : CollType} {elems : List Pattern} {rest : Option String} {i : Nat}
      {x : Pattern} {p : Address} {t : TypeExpr} :
      guards.element s ct elems rest i = some s' → elems[i]? = some x →
      HoleAt language guards s' x p t → HoleAt language guards s (.collection ct elems rest) (.consume i :: p) t
  | keep {s s' : Index} {elems : List Pattern} {rest : Option String} {i : Nat} {x : Pattern}
      {p : Address} {t : TypeExpr} :
      guards.element s .hashSet elems rest i = some s' → elems[i]? = some x →
      HoleAt language guards s' x p t → HoleAt language guards s (.collection .hashSet elems rest) (.keep i :: p) t
  | group {s s' : Index} {ct : CollType} {elems : List Pattern} {rest unit : Option String}
      {codes : List Take} : guards.group s ct elems rest = some (unit, s') →
      Formed language s (.collection ct elems rest) →
      HoleAt language guards s (.collection ct elems rest) [.group codes] s'.2
  | segment {s s' : Index} {elems : List Pattern} {rest unit : Option String} {start len : Nat} :
      guards.group s .vec elems rest = some (unit, s') →
      Formed language s (.collection .vec elems rest) →
      HoleAt language guards s (.collection .vec elems rest) [.segment start len] s'.2

theorem frames_argument_context {language : LanguageDef.Source} {s s' : Index} {c : String}
    {args : List Pattern} {i : Nat} (frame : (frames language).argument s c args i = some s') :
    (frames language).argument (FreeTypeContext.empty, s.2) c args i =
      some (FreeTypeContext.empty, s'.2) := by
  obtain ⟨_, declared, sort⟩ := Option.bind_eq_some_iff.mp frame
  show ((FrameSet.declared language).argument () c args i).bind
    (fun _ => argumentSort language (FreeTypeContext.empty, s.2) c i) = _
  rw [declared]
  simp [argumentSort_context, sort]

theorem frames_element_context {language : LanguageDef.Source} {s s' : Index} {ct : CollType}
    {elems : List Pattern} {rest : Option String} {i : Nat}
    (frame : (frames language).element s ct elems rest i = some s') :
    (frames language).element (FreeTypeContext.empty, s.2) ct elems rest i =
      some (FreeTypeContext.empty, s'.2) := by
  obtain ⟨_, declared, sort⟩ := Option.bind_eq_some_iff.mp frame
  show ((FrameSet.declared language).element () ct elems rest i).bind
    (fun _ => elementSort language (FreeTypeContext.empty, s.2) ct) = _
  rw [declared]
  simp [elementSort_context, sort]

theorem frames_group_context {language : LanguageDef.Source} {s s' : Index} {ct : CollType}
    {elems : List Pattern} {rest unit : Option String}
    (frame : (frames language).group s ct elems rest = some (unit, s')) :
    (frames language).group (FreeTypeContext.empty, s.2) ct elems rest =
      some (unit, (FreeTypeContext.empty, s'.2)) := by
  obtain ⟨cut, declared, sort⟩ := Option.bind_eq_some_iff.mp frame
  show ((FrameSet.declared language).group () ct elems rest).bind
    (fun cut => cutSort language (FreeTypeContext.empty, s.2) ct cut.1) = _
  rw [declared]
  simp [cutSort_context, sort]

/-- The opened body of a port has one type, whatever the names. -/
theorem port_codomain {language : LanguageDef.Source} {s : Index} {c : String} {args : List Pattern}
    {i : Nat} {opened : List String → Index} (frame : (frames language).port s c args i = some opened)
    (xs ys : List String) : (opened xs).2 = (opened ys).2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := frames_port frame
  rfl

theorem frames_port_context {language : LanguageDef.Source} {s : Index} {c : String}
    {args : List Pattern} {i : Nat} {opened : List String → Index}
    (frame : (frames language).port s c args i = some opened) :
    ∃ opened', (frames language).port (FreeTypeContext.empty, s.2) c args i = some opened' ∧
      (opened' []).2 = (opened []).2 := by
  obtain ⟨_, declared, sort⟩ := Option.bind_eq_some_iff.mp frame
  have types := portSort_context language s c i FreeTypeContext.empty
  rw [sort] at types
  simp only [Option.map_some] at types
  obtain ⟨opened', found, same⟩ := Option.map_eq_some_iff.mp types
  refine ⟨opened', ?_, same⟩
  show ((FrameSet.declared language).port () c args i).bind
    (fun _ => portSort language (FreeTypeContext.empty, s.2) c i) = _
  rw [declared]
  exact found

/-- **The read type is the holes' type.** -/
theorem typeAt_of_holeAt {language : LanguageDef.Source} {s : Index} {a : Pattern} {p : Address}
    {t : TypeExpr} (hole : HoleAt language (frames language) s a p t) :
    typeAt language s.2 a p = some t := by
  induction hole with
  | here _ => rfl
  | argument frame at' _ ih =>
      simp only [typeAt, frames_argument_context frame, at']
      exact ih
  | @port s opened c args i b n body p t avoid frame at' binder _ ih =>
      obtain ⟨xs, length, nodup, fresh⟩ := exists_fresh_names n avoid
      have inner := ih xs length nodup fresh
      rw [typeAt_openNames] at inner
      obtain ⟨opened', frame', same⟩ := frames_port_context frame
      simp only [typeAt, frame', at', Option.bind_some, binder]
      rw [same, port_codomain frame [] xs]
      exact inner
  | consume frame at' _ ih =>
      simp only [typeAt, frames_element_context frame, at']
      exact ih
  | keep frame at' _ ih =>
      simp only [typeAt, frames_element_context frame, at']
      exact ih
  | group frame _ => simp [typeAt, frames_group_context frame]
  | segment frame _ => simp [typeAt, frames_group_context frame]

/-! ## Axiom audit -/

#print axioms typeAt_openNames
#print axioms typeAt_of_holeAt

end Mettapedia.GSLT.LanguageDef.FormationFibred.Authored
