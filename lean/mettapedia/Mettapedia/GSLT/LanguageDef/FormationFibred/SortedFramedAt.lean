module

public import Mettapedia.GSLT.LanguageDef.FormationFibred.AddressSorts
public import Mettapedia.GSLT.Control.FramedCoherence

/-!
# The sorted addressed step, indexed by its witness

`Framed` is a framed step, `FramedAt` a framed step at an address, `SortedFramed` one at a sort, and
`SortedFramedAt` one at a sort and an address, with the declarations its witness names. At each node of
the address the witness names the declaration that types the node: the constructor of an application,
with its binder's frame at a port, or the carrier of a collection. The next sort is read from that
declaration, through the congruences the language declares, and a cut's unit is the carrier's own.
The root is indexed by the sort, so a reduction that holds at one typed occurrence of an ambiguous node
is a step at that occurrence and at no other.

* A step keeps formation when its root does (`sortedFramedAt_formed`). This needs neither determinism
  nor a sorted declaration, because the witness supplies every frame.
* The witness reads the sort of the step's hole (`typeAtVia_of_sortedFramedAt`).
* A step is a conversion of the declaration of all addressed occurrences (`addressedDeclaration`).
  Every typed occurrence of a node is one of its frames, and ports and cuts are laws at typed
  occurrences (`sortedFramedAt_conversion`).
* The set laws are read as rewriting modulo axioms (`SetLaw`). A permutation of members is an axiom.
  A set's repetitions are a normal form, not a law, so a kept member converts the set to the set with
  its contractum added only where that state repeats no member (`KeepsNew`). A keep is an element
  congruence at the presentation that lists the kept member twice, a presentation the law never
  admits (`keepLaw_modulo_sets`).
* The checked frames are the canonical witness. On a sorted declaration, every declared firing of a
  term formed at a base sort is a step whose witness is the checked source term's declarations
  (`sortedFramedAt_of_framedAt_checked`).
* A cut's unit is the carrier's own, so a kind with two flattening carriers has the cuts of both. The
  kind-level unit, an erasure, refuses them.
* The checked signature's conversion is contained in this one (`conversion_checked_le`).
* Exactness of the erasure is decided (`erasureExact_iff`). Under determinism, where it is exact,
  every witness collapses to the searched step (`sortedFramed_of_sortedFramedAt`). At the checked
  witness, a step is the checked sorted step (`sortedFramed_checked_of_sortedFramedAt`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred.Authored

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.Control (FrameSet binderOf withBody packPart exists_fresh_names)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (extend openNames openContext_typed_iff openNames_shape)
open Mettapedia.OSLF.MeTTaIL.CollectionLaws (splice)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address Take Cut Segment partOf restOf)
open Mettapedia.Logic.Relation.Fibred
open Mettapedia.GSLT.Control (PermStep keep_as_element lt_of_getElem? binderOf_eq_some)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon Same)

/-! ## The judgment -/

/-- **A carrier grants a cut** at a sort, with a unit: the kind's elements are frames, the carrier
flattens with that unit, the unit is formed at the sort, and every bare carrier of the kind at the
sort's category has that category for element type, so a contractum spliced back keeps the sort. -/
def CutCarrier (language : LanguageDef.Source) (s : Index) (ct : CollType) (frame : TypingFrame)
    (unit : Option String) : Prop :=
  language.rewrites.any (FrameSet.elementRule · ct) = true ∧ carrierUnit language frame = some unit ∧
    unitFormedAt language s unit = true ∧
    ∃ category, s.2 = .base category ∧ ownSortCarriers language category ct = true

/-- **The sorted addressed step**: a step at a sort, at an address, whose witness names at each node
the declaration that types it. The root is read at the hole's sort. -/
inductive SortedFramedAt (language : LanguageDef.Source) (root : Index → Pattern → Pattern → Prop) :
    Index → Pattern → Address → List TypingFrame → Pattern → Prop
  | root {s : Index} {a b : Pattern} : root s a b → SortedFramedAt language root s a [] [] b
  | argument {s : Index} {c : String} {args : List Pattern} {i d : Nat} {rule : GrammarRule}
      {name : String} {type : TypeExpr} {x y : Pattern} {p : Address} {via : List TypingFrame} :
      ApplicationVia language s c args d rule →
      (FrameSet.declared language).argument () c args i = some () →
      rule.params[i]? = some (.simple name type) → args[i]? = some x →
      SortedFramedAt language root (s.1, type) x p via y →
      SortedFramedAt language root s (.apply c args) (.argument i :: p) (.application d i :: via)
        (.apply c (args.set i y))
  | port {s : Index} {c : String} {args : List Pattern} {i d : Nat} {rule : GrammarRule}
      {parameter : TermParam} {domain codomain : TypeExpr} {b : Pattern} {n : Nat}
      {body body' : Pattern} {binder : TypingFrame} {p : Address} {via : List TypingFrame}
      (avoid : List String) :
      ApplicationVia language s c args d rule →
      (FrameSet.declared language).port () c args i ≠ none →
      rule.params[i]? = some parameter → binderSorts parameter = some (domain, codomain) →
      args[i]? = some b → binderOf b = some (n, body) → binderFrame domain b = some binder →
      (∀ xs : List String, xs.length = n → xs.Nodup → (∀ name ∈ xs, name ∉ avoid) →
        SortedFramedAt language root (extend s.1 (xs.map fun name => (name, domain)), codomain)
          (openNames 0 xs body) p via (openNames 0 xs body')) →
      SortedFramedAt language root s (.apply c args) (.port i :: p) (.application d i :: binder :: via)
        (.apply c (args.set i (withBody b body')))
  | consume {s : Index} {ct : CollType} {elems : List Pattern} {rest : Option String} {i : Nat}
      {frame : TypingFrame} {element : TypeExpr} {x y : Pattern} {p : Address}
      {via : List TypingFrame} :
      CollectionVia language s ct elems rest frame element →
      (FrameSet.declared language).element () ct elems rest i = some () → elems[i]? = some x →
      SortedFramedAt language root (s.1, element) x p via y →
      SortedFramedAt language root s (.collection ct elems rest) (.consume i :: p) (frame :: via)
        (.collection ct (elems.set i y) rest)
  | keep {s : Index} {elems : List Pattern} {rest : Option String} {i : Nat} {frame : TypingFrame}
      {element : TypeExpr} {x y : Pattern} {p : Address} {via : List TypingFrame} :
      CollectionVia language s .hashSet elems rest frame element →
      (FrameSet.declared language).element () .hashSet elems rest i = some () → elems[i]? = some x →
      SortedFramedAt language root (s.1, element) x p via y →
      SortedFramedAt language root s (.collection .hashSet elems rest) (.keep i :: p) (frame :: via)
        (.collection .hashSet (y :: elems) rest)
  | group {s : Index} {ct : CollType} {elems : List Pattern} {rest unit : Option String}
      {codes : List Take} {frame : TypingFrame} {y : Pattern} :
      CollectionVia language s ct elems rest frame s.2 → CutCarrier language s ct frame unit →
      ct ≠ .vec → Cut (ct == .hashSet) codes elems.length →
      root s (packPart ct unit (partOf codes elems)) y →
      SortedFramedAt language root s (.collection ct elems rest) [.group codes] [frame]
        (.collection ct (splice ⟨ct, unit⟩ y ++ restOf codes elems) rest)
  | segment {s : Index} {elems : List Pattern} {rest unit : Option String} {start len : Nat}
      {frame : TypingFrame} {y : Pattern} :
      CollectionVia language s .vec elems rest frame s.2 → CutCarrier language s .vec frame unit →
      Segment start len elems.length →
      root s (packPart .vec unit ((elems.drop start).take len)) y →
      SortedFramedAt language root s (.collection .vec elems rest) [.segment start len] [frame]
        (.collection .vec (elems.take start ++ splice ⟨.vec, unit⟩ y ++ elems.drop (start + len)) rest)

/-- Enlarging the root relation preserves an addressed firing and its witness. -/
theorem SortedFramedAt.mono {language : LanguageDef.Source} {root larger : Index → Pattern → Pattern → Prop}
    (le : root ≤ larger) {s : Index} {source target : Pattern} {address : Address}
    {via : List TypingFrame} (step : SortedFramedAt language root s source address via target) :
    SortedFramedAt language larger s source address via target := by
  induction step with
  | root firing => exact .root (le _ _ _ firing)
  | argument app permitted parameter selected _ ih => exact .argument app permitted parameter selected ih
  | port avoid app permitted parameter sorts selected binder frame _ ih =>
      exact .port avoid app permitted parameter sorts selected binder frame ih
  | consume carrier permitted selected _ ih => exact .consume carrier permitted selected ih
  | keep carrier permitted selected _ ih => exact .keep carrier permitted selected ih
  | group carrier unit unordered cut firing => exact .group carrier unit unordered cut (le _ _ _ firing)
  | segment carrier unit segment firing => exact .segment carrier unit segment (le _ _ _ firing)

/-! ## Content and refilling at the witness's declarations -/

section Refill

variable {language : LanguageDef.Source}

theorem argument_refill_via {s : Index} {c : String} {args : List Pattern} {d : Nat}
    {rule : GrammarRule} {i : Nat} {name : String} {type : TypeExpr} {y : Pattern}
    (via : ApplicationVia language s c args d rule) (param : rule.params[i]? = some (.simple name type))
    (formedY : Formed language (s.1, type) y) : Formed language s (.apply c (args.set i y)) := by
  obtain ⟨found, label, category, notBare, arguments, canonical, object, inScope⟩ := via
  obtain ⟨typedY, canonicalY, objectY, inScopeY⟩ := formedY
  refine ⟨?_, canonicalList_iff.mpr (forall_mem_set (canonicalList_iff.mp canonical) canonicalY),
    objectList_iff.mpr (forall_mem_set (objectList_iff.mp object) objectY),
    scopedList_iff.mpr (forall_mem_set (scopedList_iff.mp inScope) inScopeY)⟩
  rw [category, ← label]
  exact .constructor (List.mem_of_getElem? found) notBare (arguments.set param trivial rfl typedY)

theorem port_content_via {s : Index} {c : String} {args : List Pattern} {d : Nat} {rule : GrammarRule}
    {i : Nat} {parameter : TermParam} {domain codomain : TypeExpr} {b : Pattern} {n : Nat}
    {body : Pattern} (via : ApplicationVia language s c args d rule)
    (selected : rule.params[i]? = some parameter) (sorts : binderSorts parameter = some (domain, codomain))
    (at' : args[i]? = some b) (binder : binderOf b = some (n, body)) :
    ∀ xs : List String, xs.length = n → xs.Nodup → (∀ name ∈ xs, name ∉ body.freeFvarNames) →
      Formed language (extend s.1 (xs.map fun name => (name, domain)), codomain)
        (openNames 0 xs body) := by
  intro xs length nodup fresh
  obtain ⟨-, -, -, -, arguments, canonical, object, -⟩ := via
  obtain ⟨argument, expected, foundArgument, parameterType, represented, argumentTyped⟩ :=
    arguments.argument_at selected
  rw [at'] at foundArgument
  cases foundArgument
  have bodyTyped := binder_body_typed sorts represented parameterType argumentTyped binder
  have inside := List.mem_of_getElem? at'
  obtain ⟨canonicalBody, objectBody⟩ := binder_body_shape binder
    (canonicalList_iff.mp canonical b inside) (objectList_iff.mp object b inside)
  have openedTyped := (openContext_typed_iff (bound := []) (xs.map fun name => (name, domain))
    (by rw [entries_names]; exact nodup) (by rw [entries_names]; exact fresh)).mpr
    (by simpa [entries_sorts length] using bodyTyped)
  simp only [List.length_nil, openContext_entries] at openedTyped
  exact ⟨openedTyped, (openNames_shape 0 xs body).2.trans canonicalBody,
    (openNames_shape 0 xs body).1.trans objectBody, openedTyped.isWellScopedAt⟩

theorem port_refill_via {s : Index} {c : String} {args : List Pattern} {d : Nat} {rule : GrammarRule}
    {i : Nat} {parameter : TermParam} {domain codomain : TypeExpr} {b : Pattern} {n : Nat}
    {body body' : Pattern} (avoid : List String) (via : ApplicationVia language s c args d rule)
    (selected : rule.params[i]? = some parameter) (sorts : binderSorts parameter = some (domain, codomain))
    (at' : args[i]? = some b) (binder : binderOf b = some (n, body))
    (bodies : ∀ xs : List String, xs.length = n → xs.Nodup → (∀ name ∈ xs, name ∉ avoid) →
      Formed language (extend s.1 (xs.map fun name => (name, domain)), codomain)
        (openNames 0 xs body')) :
    Formed language s (.apply c (args.set i (withBody b body'))) := by
  obtain ⟨found, label, category, notBare, arguments, canonical, object, -⟩ := via
  obtain ⟨argument, expected, foundArgument, parameterType, represented, -⟩ :=
    arguments.argument_at selected
  rw [at'] at foundArgument
  cases foundArgument
  obtain ⟨xs, length, nodup, fresh⟩ := exists_fresh_names n (avoid ++ body'.freeFvarNames)
  obtain ⟨openedTyped, openedCanonical, openedObject, -⟩ :=
    bodies xs length nodup fun name member inside => fresh name member (List.mem_append_left _ inside)
  have bodyTyped : HasType language s.1 (List.replicate n domain) body' codomain := by
    have back := (openContext_typed_iff (bound := []) (xs.map fun name => (name, domain))
      (by rw [entries_names]; exact nodup)
      (by rw [entries_names]; exact fun name member inside =>
        fresh name member (List.mem_append_right _ inside))).mp
      (by simpa only [List.length_nil, openContext_entries] using openedTyped)
    simpa [entries_sorts length] using back
  obtain ⟨refilled, representedNew⟩ :=
    binder_refill_typed sorts represented parameterType binder bodyTyped
  have canonicalBody' : body'.hasCanonicalBinderMetadata = true :=
    (openNames_shape 0 xs body').2.symm.trans openedCanonical
  have objectBody' : isObjectPattern body' = true := (openNames_shape 0 xs body').1.symm.trans openedObject
  have inside := List.mem_of_getElem? at'
  obtain ⟨canonicalNew, objectNew⟩ :=
    withBody_shape binder (canonicalList_iff.mp canonical b inside) canonicalBody' objectBody'
  have typedNew : HasType language s.1 [] (.apply c (args.set i (withBody b body'))) s.2 := by
    rw [category, ← label]
    exact .constructor (List.mem_of_getElem? found) notBare
      (arguments.set selected representedNew parameterType refilled)
  exact ⟨typedNew, canonicalList_iff.mpr (forall_mem_set (canonicalList_iff.mp canonical) canonicalNew),
    objectList_iff.mpr (forall_mem_set (objectList_iff.mp object) objectNew), typedNew.isWellScopedAt⟩

theorem cons_via {s : Index} {ct : CollType} {elems : List Pattern} {rest : Option String}
    {frame : TypingFrame} {element : TypeExpr} {y : Pattern}
    (via : CollectionVia language s ct elems rest frame element)
    (formedY : Formed language (s.1, element) y) :
    CollectionVia language s ct (y :: elems) rest frame element :=
  ⟨via.1, fun e member => (List.mem_cons.mp member).elim (fun same => same ▸ formedY) (via.2.1 e),
    via.2.2⟩

/-- The carrier of a cut is an authored bare constructor at the collection's own sort. -/
theorem cut_carrier {s : Index} {ct : CollType} {elems : List Pattern} {rest unit : Option String}
    {frame : TypingFrame} (via : CollectionVia language s ct elems rest frame s.2)
    (cut : CutCarrier language s ct frame unit) :
    ∃ d rule name, frame = .authoredCollection d ∧ language.terms[d]? = some rule ∧
      s.2 = .base rule.category ∧ rule.bareParams = [.simple name (.collection ct s.2)] := by
  obtain ⟨-, unitOf, -⟩ := cut
  cases frame with
  | authoredCollection d =>
      obtain ⟨rule, name, at', sortRule, shape⟩ := via.1
      exact ⟨d, rule, name, rfl, at', sortRule, shape⟩
  | _ => simp [carrierUnit] at unitOf

/-- **The part of a cut is formed at the carrier's sort.** -/
theorem cut_part_formed_via {s : Index} {ct : CollType} {elems : List Pattern}
    {rest unit : Option String} {frame : TypingFrame} {part : List Pattern}
    (via : CollectionVia language s ct elems rest frame s.2) (cut : CutCarrier language s ct frame unit)
    (inside : ∀ e ∈ part, e ∈ elems) : Formed language s (packPart ct unit part) := by
  obtain ⟨d, rule, name, rfl, at', sortRule, shape⟩ := cut_carrier via cut
  obtain ⟨-, -, unitOk, -⟩ := cut
  have members : ∀ e ∈ elems, Formed language s e := via.2.1
  have member := List.mem_of_getElem? at'
  match part, inside with
  | [x], inside => exact members x (inside x (List.mem_singleton_self x))
  | x :: y :: more, inside =>
      refine ⟨?_, canonicalList_iff.mpr fun e member' => (members e (inside e member')).2.1, ?_,
        scopedList_iff.mpr fun e member' => (members e (inside e member')).2.2.2⟩
      · show HasType language s.1 [] (.collection ct (x :: y :: more) none) s.2
        rw [sortRule] at shape ⊢
        exact .collectionConstructor member shape
          (elements_typed fun e member' => by
            have typed := (members e (inside e member')).1
            rw [sortRule] at typed
            exact typed)
      · show (none : Option String).isNone && isObjectPatternList (x :: y :: more) = true
        simp only [Option.isNone_none, Bool.true_and]
        exact objectList_iff.mpr fun e member' => (members e (inside e member')).2.2.1
  | [], _ =>
      cases unit with
      | none =>
          refine ⟨?_, rfl, rfl, rfl⟩
          show HasType language s.1 [] (.collection ct [] none) s.2
          rw [sortRule]
          exact .collectionConstructor member shape (.nil _ _)
      | some label =>
          cases found : language.terms.find? (·.label == label) with
          | none => simp [unitFormedAt, found] at unitOk
          | some unitRule =>
              simp only [unitFormedAt, found, Option.any_some, Bool.and_eq_true, beq_iff_eq,
                List.isEmpty_iff] at unitOk
              obtain ⟨noParams, unitSort⟩ := unitOk
              have unitLabel : unitRule.label = label := by simpa using List.find?_some found
              refine ⟨?_, rfl, rfl, rfl⟩
              show HasType language s.1 [] (.apply label []) s.2
              rw [unitSort, ← unitLabel]
              refine .constructor (List.mem_of_find?_eq_some found) ?_ (by rw [noParams]; exact .nil)
              rintro ⟨_, _, _, bare'⟩
              unfold GrammarRule.bareParams at bare'
              split at bare'
              · rw [noParams] at bare'
                cases bare'
              · cases bare'

/-- **A contractum merged back keeps the carrier formed**: the members that stay, and the contractum's
members where it flattens, have the carrier's sort. -/
theorem cut_merge_formed_via {s : Index} {ct : CollType} {elems : List Pattern}
    {rest unit : Option String} {frame : TypingFrame} {pre post : List Pattern} {y : Pattern}
    (via : CollectionVia language s ct elems rest frame s.2) (cut : CutCarrier language s ct frame unit)
    (inside : ∀ e ∈ pre ++ post, e ∈ elems) (formedY : Formed language s y) :
    Formed language s (.collection ct (pre ++ splice ⟨ct, unit⟩ y ++ post) rest) := by
  obtain ⟨d, rule, name, rfl, at', sortRule, shape⟩ := cut_carrier via cut
  obtain ⟨-, -, -, category, sort, own⟩ := cut
  have members : ∀ e ∈ elems, Formed language s e := via.2.1
  have member := List.mem_of_getElem? at'
  have all : ∀ e ∈ pre ++ splice ⟨ct, unit⟩ y ++ post, Formed language s e := by
    intro e member'
    simp only [List.mem_append] at member'
    rcases member' with (inPre | inSplice) | inPost
    · exact members e (inside e (List.mem_append_left _ inPre))
    · rcases mem_splice inSplice with rfl | ⟨elements, rfl, inElements⟩
      · exact formedY
      · exact members_own_sort sort own formedY e inElements
    · exact members e (inside e (List.mem_append_right _ inPost))
  refine ⟨?_, canonicalList_iff.mpr fun e member' => (all e member').2.1, ?_,
    scopedList_iff.mpr fun e member' => (all e member').2.2.2⟩
  · show HasType language s.1 [] (.collection ct (pre ++ splice ⟨ct, unit⟩ y ++ post) rest) s.2
    rw [sortRule] at shape ⊢
    exact .collectionConstructor member shape
      (elements_typed fun e member' => by
        have typed := (all e member').1
        rw [sortRule] at typed
        exact typed)
  · show rest.isNone && isObjectPatternList (pre ++ splice ⟨ct, unit⟩ y ++ post) = true
    simp only [Bool.and_eq_true]
    exact ⟨via.2.2, objectList_iff.mpr fun e member' => (all e member').2.2.1⟩

end Refill

/-! ## A step keeps formation -/

/-- **A sorted addressed step keeps formation**, when its root does at its sort. No determinism and
no sorted declaration: the witness supplies the frames. -/
theorem sortedFramedAt_formed {language : LanguageDef.Source} {root : Index → Pattern → Pattern → Prop}
    (rootFormed : ∀ {s : Index} {r r' : Pattern}, root s r r' → Formed language s r → Formed language s r')
    {s : Index} {a : Pattern} {p : Address} {via : List TypingFrame} {b : Pattern}
    (step : SortedFramedAt language root s a p via b) : Formed language s a → Formed language s b := by
  induction step with
  | root contracts => exact rootFormed contracts
  | argument app _ param at' _ ih =>
      intro _
      exact argument_refill_via app param
        (ih (argument_formed_via app (by simp [argumentSortVia, app.1, param]) at'))
  | port avoid app _ selected sorts at' binder _ _ ih =>
      intro _
      exact port_refill_via (avoid ++ _) app selected sorts at' binder fun xs length nodup fresh =>
        ih xs length nodup (fun name member inside => fresh name member (List.mem_append_left _ inside))
          (port_content_via app selected sorts at' binder xs length nodup fun name member inside =>
            fresh name member (List.mem_append_right _ inside))
  | @consume s ct elems rest i frame element x y p via carrier _ at' _ ih =>
      intro _
      exact formed_collection_iff.mpr ⟨frame, element,
        refill_via carrier i (ih (member_formed_via carrier (List.mem_of_getElem? at')))⟩
  | @keep s elems rest i frame element x y p via carrier _ at' _ ih =>
      intro _
      exact formed_collection_iff.mpr ⟨frame, element,
        cons_via carrier (ih (member_formed_via carrier (List.mem_of_getElem? at')))⟩
  | group carrier cut _ _ contracts =>
      intro _
      exact cut_merge_formed_via (pre := []) carrier cut
        (fun _ member => Signature.mem_of_mem_restOf member)
        (rootFormed contracts (cut_part_formed_via carrier cut fun _ member =>
          Signature.mem_of_mem_partOf member))
  | segment carrier cut _ contracts =>
      intro _
      exact cut_merge_formed_via carrier cut
        (fun _ member => (List.mem_append.mp member).elim List.mem_of_mem_take List.mem_of_mem_drop)
        (rootFormed contracts (cut_part_formed_via carrier cut fun _ member =>
          List.mem_of_mem_drop (List.mem_of_mem_take member)))

/-! ## The witness reads the hole's sort -/

/-- **The witness reads the sort of the step's hole**: the root fires at the sort the witness's
declarations read. -/
theorem typeAtVia_of_sortedFramedAt {language : LanguageDef.Source} {root : Index → Pattern → Pattern → Prop}
    {s : Index} {a : Pattern} {p : Address} {via : List TypingFrame} {b : Pattern}
    (step : SortedFramedAt language root s a p via b) :
    ∃ s' r r', root s' r r' ∧ typeAtVia language s.2 a p via = some s'.2 := by
  induction step with
  | @root s a b contracts => exact ⟨s, a, b, contracts, typeAtVia_nil_nil ..⟩
  | @argument s c args i d rule name type x y p via app declared param at' _ ih =>
      obtain ⟨s', r, r', contracts, read⟩ := ih
      obtain ⟨found, label, category, -⟩ := app
      refine ⟨s', r, r', contracts, ?_⟩
      simp [typeAtVia, declaresAt, found, label, category, declared, argumentTypeAt, param, at', read]
  | @port s c args i d rule parameter domain codomain b n body body' binder p via avoid app declared
      selected sorts at' binderOf' binderEq _ ih =>
      obtain ⟨xs, length, nodup, fresh⟩ := exists_fresh_names n avoid
      obtain ⟨s', r, r', contracts, read⟩ := ih xs length nodup fresh
      rw [typeAtVia_openNames] at read
      obtain ⟨found, label, category, -⟩ := app
      obtain ⟨opened, declaredEq⟩ := Option.ne_none_iff_exists'.mp declared
      have portTypes : portTypesAt language d i = some (domain, codomain) := by
        simp [portTypesAt, found, selected, sorts]
      refine ⟨s', r, r', contracts, ?_⟩
      simp [typeAtVia, declaresAt, found, label, category, declaredEq, portTypes, at', binderOf',
        binderEq, read]
  | @consume s ct elems rest i frame element x y p via carrier declared at' _ ih =>
      obtain ⟨s', r, r', contracts, read⟩ := ih
      have elementFound : CollectionCarrier.elementType? language.terms ct s.2 frame = some element :=
        CollectionCarrier.elementType?_eq_some_iff.mpr carrier.1
      refine ⟨s', r, r', contracts, ?_⟩
      simp [typeAtVia, declared, elementFound, at', read]
  | @keep s elems rest i frame element x y p via carrier declared at' _ ih =>
      obtain ⟨s', r, r', contracts, read⟩ := ih
      have elementFound :
          CollectionCarrier.elementType? language.terms .hashSet s.2 frame = some element :=
        CollectionCarrier.elementType?_eq_some_iff.mpr carrier.1
      refine ⟨s', r, r', contracts, ?_⟩
      simp [typeAtVia, declared, elementFound, at', read]
  | @group s ct elems rest unit codes frame y carrier cut _ _ contracts =>
      refine ⟨s, _, y, contracts, ?_⟩
      obtain ⟨framesOk, unitOf, unitOk, -⟩ := cut
      have elementFound : CollectionCarrier.elementType? language.terms ct s.2 frame = some s.2 :=
        CollectionCarrier.elementType?_eq_some_iff.mpr carrier.1
      have unitEmpty : unitFormedAt language (FreeTypeContext.empty, s.2) unit = true := by
        rw [unitFormedAt_context language FreeTypeContext.empty s.1 s.2 unit]
        exact unitOk
      simp [typeAtVia, framesOk, unitOf, elementFound, unitEmpty]
  | @segment s elems rest unit start len frame y carrier cut _ contracts =>
      refine ⟨s, _, y, contracts, ?_⟩
      obtain ⟨framesOk, unitOf, unitOk, -⟩ := cut
      have elementFound : CollectionCarrier.elementType? language.terms .vec s.2 frame = some s.2 :=
        CollectionCarrier.elementType?_eq_some_iff.mpr carrier.1
      have unitEmpty : unitFormedAt language (FreeTypeContext.empty, s.2) unit = true := by
        rw [unitFormedAt_context language FreeTypeContext.empty s.1 s.2 unit]
        exact unitOk
      simp [typeAtVia, framesOk, unitOf, elementFound, unitEmpty]

/-! ## The declaration of all addressed occurrences

Every typed occurrence of a node is a frame, whatever declaration types it. So there is one fibred
declaration whose conversion contains the steps at every typed occurrence. -/

section Occurrences

variable (language : LanguageDef.Source)

/-- The terms formed at a sort. -/
abbrev Carrier (s : Index) : Type := {p : Pattern // Formed language s p}

/-- **An argument occurrence**: an argument position of a term, at a declaration that types the term,
where the language declares a congruence. Its hole has the parameter's sort. -/
structure ArgumentOccurrence (s' s : Index) where
  c : String
  args : List Pattern
  i : Nat
  d : Nat
  rule : GrammarRule
  name : String
  type : TypeExpr
  via : ApplicationVia language s c args d rule
  declared : (FrameSet.declared language).argument () c args i = some ()
  param : rule.params[i]? = some (.simple name type)
  hole : s' = (s.1, type)

/-- **An element occurrence**: an element position of a collection, at a carrier that types it, where
the language declares a congruence. Its hole has the carrier's element sort. -/
structure ElementOccurrence (s' s : Index) where
  ct : CollType
  elems : List Pattern
  rest : Option String
  i : Nat
  frame : TypingFrame
  element : TypeExpr
  via : CollectionVia language s ct elems rest frame element
  declared : (FrameSet.declared language).element () ct elems rest i = some ()
  hole : s' = (s.1, element)

variable {language}

/-- Refill an argument occurrence. -/
def ArgumentOccurrence.plug {s' s : Index} (f : ArgumentOccurrence language s' s)
    (y : Carrier language s') : Carrier language s :=
  ⟨.apply f.c (f.args.set f.i y.1), argument_refill_via f.via f.param (f.hole ▸ y.2)⟩

/-- Refill an element occurrence. -/
def ElementOccurrence.plug {s' s : Index} (f : ElementOccurrence language s' s)
    (y : Carrier language s') : Carrier language s :=
  ⟨.collection f.ct (f.elems.set f.i y.1) f.rest,
    formed_collection_iff.mpr ⟨f.frame, f.element, refill_via f.via f.i (f.hole ▸ y.2)⟩⟩

variable (language)

/-- **The typed frames of all addressed occurrences.** -/
def occurrenceFrames : TypedFrames.{0, 0, 0} (Carrier language) where
  Frame s' s := ArgumentOccurrence language s' s ⊕ ElementOccurrence language s' s
  plug
    | .inl f, y => f.plug y
    | .inr f, y => f.plug y

/-- **Port congruence at a typed occurrence**: a law that reads the relation at the port's bodies,
opened at every list of distinct names outside a finite set. -/
inductive PortLaw (R : SortedRel (Carrier language)) : (s : Index) → Carrier language s →
    Carrier language s → Prop
  | port {s : Index} {c : String} {args : List Pattern} {i d : Nat} {rule : GrammarRule}
      {parameter : TermParam} {domain codomain : TypeExpr} {b : Pattern} {n : Nat}
      {body body' : Pattern} (avoid : List String) (x y : Carrier language s) :
      ApplicationVia language s c args d rule → (FrameSet.declared language).port () c args i ≠ none →
      rule.params[i]? = some parameter → binderSorts parameter = some (domain, codomain) →
      args[i]? = some b → binderOf b = some (n, body) →
      x.1 = .apply c args → y.1 = .apply c (args.set i (withBody b body')) →
      (∀ xs : List String, xs.length = n → xs.Nodup → (∀ name ∈ xs, name ∉ avoid) →
        ∃ u v : Carrier language (extend s.1 (xs.map fun name => (name, domain)), codomain),
          u.1 = openNames 0 xs body ∧ v.1 = openNames 0 xs body' ∧ R _ u v) →
      PortLaw R s x y

theorem PortLaw.mono {R R' : SortedRel (Carrier language)} (le : R ≤ R') {s : Index}
    {x y : Carrier language s} (holds : PortLaw language R s x y) : PortLaw language R' s x y := by
  cases holds with
  | port avoid x y app declared selected sorts at' binder hx hy bodies =>
      refine .port avoid x y app declared selected sorts at' binder hx hy fun xs length nodup fresh => ?_
      obtain ⟨u, v, hu, hv, related⟩ := bodies xs length nodup fresh
      exact ⟨u, v, hu, hv, le _ _ _ related⟩

/-- **Cut congruence at a carrier**: the part of a cut is contracted at the carrier's sort, and the
contractum is merged back with the members that stay. -/
inductive CutLaw (R : SortedRel (Carrier language)) : (s : Index) → Carrier language s →
    Carrier language s → Prop
  | group {s : Index} {ct : CollType} {elems : List Pattern} {rest unit : Option String}
      {codes : List Take} {frame : TypingFrame} (x z u v : Carrier language s) :
      CollectionVia language s ct elems rest frame s.2 → CutCarrier language s ct frame unit →
      ct ≠ .vec → Cut (ct == .hashSet) codes elems.length → x.1 = .collection ct elems rest →
      u.1 = packPart ct unit (partOf codes elems) →
      z.1 = .collection ct (splice ⟨ct, unit⟩ v.1 ++ restOf codes elems) rest → R s u v →
      CutLaw R s x z
  | segment {s : Index} {elems : List Pattern} {rest unit : Option String} {start len : Nat}
      {frame : TypingFrame} (x z u v : Carrier language s) :
      CollectionVia language s .vec elems rest frame s.2 → CutCarrier language s .vec frame unit →
      Segment start len elems.length → x.1 = .collection .vec elems rest →
      u.1 = packPart .vec unit ((elems.drop start).take len) →
      z.1 = .collection .vec (elems.take start ++ splice ⟨.vec, unit⟩ v.1 ++ elems.drop (start + len))
        rest → R s u v →
      CutLaw R s x z

theorem CutLaw.mono {R R' : SortedRel (Carrier language)} (le : R ≤ R') {s : Index}
    {x y : Carrier language s} (holds : CutLaw language R s x y) : CutLaw language R' s x y := by
  cases holds with
  | group x y u v carrier cut notVec codes hx hu hy related =>
      exact .group x y u v carrier cut notVec codes hx hu hy (le _ _ _ related)
  | segment x y u v carrier cut segment hx hu hy related =>
      exact .segment x y u v carrier cut segment hx hu hy (le _ _ _ related)

/-- **The set laws, read the Meseguer way.** A permutation of the members of a bag or a set is an
axiom: one permutation step, in any context, relates two presentations of one state. A set's
repetitions are not a law. They are a normal form, so a kept member converts the set to the set with
its contractum added only where that state repeats no member. The presentation that lists the kept
member twice is never a witness (`keepLaw_modulo_sets`). -/
inductive SetLaw (R : SortedRel (Carrier language)) : (s : Index) → Carrier language s →
    Carrier language s → Prop
  | permute {s : Index} (x y : Carrier language s) : PermStep x.1 y.1 → SetLaw R s x y
  | keep {s : Index} {elems : List Pattern} {rest : Option String} {i : Nat} {frame : TypingFrame}
      {element : TypeExpr} (x z : Carrier language s) (u v : Carrier language (s.1, element)) :
      CollectionVia language s .hashSet elems rest frame element →
      (FrameSet.declared language).element () .hashSet elems rest i = some () →
      x.1 = .collection .hashSet elems rest → elems[i]? = some u.1 →
      z.1 = .collection .hashSet (v.1 :: elems) rest → ((v.1 :: elems).map canon).Nodup →
      R (s.1, element) u v → SetLaw R s x z

theorem SetLaw.mono {R R' : SortedRel (Carrier language)} (le : R ≤ R') {s : Index}
    {x y : Carrier language s} (holds : SetLaw language R s x y) : SetLaw language R' s x y := by
  cases holds with
  | permute x y step => exact .permute x y step
  | keep x y u v carrier declared hx at' hy nodup related =>
      exact .keep x y u v carrier declared hx at' hy nodup (le _ _ _ related)

/-- **The declaration of all addressed occurrences**, with laws at each sort: every typed occurrence's
frames, the congruences of ports and cuts at typed occurrences, and the set laws. -/
def addressedDeclaration (laws : SortedRel (Carrier language) →o SortedRel (Carrier language)) :
    Declaration.{0, 0, 0} (Carrier language) where
  frames := occurrenceFrames language
  laws :=
    { toFun := fun R s x y => laws R s x y ∨ PortLaw language R s x y ∨ CutLaw language R s x y ∨
        SetLaw language R s x y
      monotone' := fun _ _ le _ _ _ holds =>
        holds.imp (fun law => laws.monotone le _ _ _ law)
          (Or.imp (fun port => PortLaw.mono language le port)
            (Or.imp (fun cut => CutLaw.mono language le cut) (fun set => SetLaw.mono language le set))) }

end Occurrences

/-- **Every kept member is new**: along an address, every set a keep selects is, in the result, a
set state that repeats no member. -/
inductive KeepsNew : Pattern → Address → Prop
  | here {b : Pattern} : KeepsNew b []
  | argument {c : String} {args : List Pattern} {i : Nat} {x : Pattern} {p : Address} :
      args[i]? = some x → KeepsNew x p → KeepsNew (.apply c args) (.argument i :: p)
  | port {c : String} {args : List Pattern} {i : Nat} {b : Pattern} {n : Nat} {body : Pattern}
      {p : Address} (avoid : List String) :
      args[i]? = some b → binderOf b = some (n, body) →
      (∀ xs : List String, xs.length = n → xs.Nodup → (∀ name ∈ xs, name ∉ avoid) →
        KeepsNew (openNames 0 xs body) p) →
      KeepsNew (.apply c args) (.port i :: p)
  | consume {ct : CollType} {elems : List Pattern} {rest : Option String} {i : Nat} {x : Pattern}
      {p : Address} : elems[i]? = some x → KeepsNew x p →
      KeepsNew (.collection ct elems rest) (.consume i :: p)
  | keep {elems : List Pattern} {rest : Option String} {i : Nat} {y : Pattern} {p : Address} :
      ((y :: elems).map canon).Nodup → KeepsNew y p →
      KeepsNew (.collection .hashSet (y :: elems) rest) (.keep i :: p)
  | group {b : Pattern} {codes : List Take} : KeepsNew b [.group codes]
  | segment {b : Pattern} {start len : Nat} : KeepsNew b [.segment start len]

theorem KeepsNew.consume_inv {ct : CollType} {elems : List Pattern} {rest : Option String} {i : Nat}
    {p : Address} (admitted : KeepsNew (.collection ct elems rest) (.consume i :: p)) :
    ∃ x, elems[i]? = some x ∧ KeepsNew x p := by
  cases admitted with
  | consume at' admitted' => exact ⟨_, at', admitted'⟩

theorem binderOf_withBody {b body body' : Pattern} {n : Nat} (binder : binderOf b = some (n, body)) :
    binderOf (withBody b body') = some (n, body') := by
  rcases binderOf_eq_some binder with ⟨h, rfl, rfl⟩ | ⟨names, rfl⟩ <;> rfl

/-- **A kept member is an element congruence modulo the set laws**: the set is the same state as the
presentation listing the kept member twice, and the keep's result is that presentation with one copy
replaced. The law itself never admits the doubled presentation: its endpoints repeat no member. -/
theorem keepLaw_modulo_sets {elems : List Pattern} {rest : Option String} {i : Nat} {x : Pattern}
    (at' : elems[i]? = some x) (y : Pattern) :
    Same (.collection .hashSet elems rest) (.collection .hashSet (x :: elems) rest) ∧
      (x :: elems)[0]? = some x ∧ (x :: elems).set 0 y = y :: elems ∧
      ¬ ((x :: elems).map canon).Nodup := by
  obtain ⟨same, first, replaced⟩ := keep_as_element (rest := rest) at' y
  refine ⟨same, first, replaced, ?_⟩
  intro nodup
  have member : canon x ∈ elems.map canon := List.mem_map_of_mem (List.mem_of_getElem? at')
  exact (List.nodup_cons.mp (by simpa using nodup)).1 member

/-- **A sorted addressed step is a conversion** of the declaration of all addressed occurrences, when
its root keeps formation and its contractions are laws, and every set a keep selects gains a new
member, so no witness repeats a member. No determinism and no sorted declaration. -/
theorem sortedFramedAt_conversion {language : LanguageDef.Source}
    (laws : SortedRel (Carrier language) →o SortedRel (Carrier language))
    {root : Index → Pattern → Pattern → Prop}
    (rootFormed : ∀ {s : Index} {r r' : Pattern}, root s r r' → Formed language s r → Formed language s r')
    (rootLaw : ∀ {s : Index} {r r' : Pattern} (hr : Formed language s r) (hr' : Formed language s r'),
      root s r r' → laws (Conversion (addressedDeclaration language laws)) s ⟨r, hr⟩ ⟨r', hr'⟩)
    {s : Index} {a : Pattern} {p : Address} {via : List TypingFrame} {b : Pattern}
    (step : SortedFramedAt language root s a p via b) (ha : Formed language s a)
    (admitted : KeepsNew b p) :
    ∃ hb : Formed language s b, Conversion (addressedDeclaration language laws) s ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction step with
  | root contracts =>
      exact ⟨rootFormed contracts ha,
        contains (D := addressedDeclaration language laws) (.inl (rootLaw _ _ contracts))⟩
  | @argument s c args i d rule name type x y p via app declared param at' _ ih =>
      have hx : Formed language (s.1, type) x :=
        argument_formed_via app (by simp [argumentSortVia, app.1, param]) at'
      cases admitted with
      | argument atNew admitted' =>
          rw [List.getElem?_set_self (lt_of_getElem? at')] at atNew
          cases atNew
          obtain ⟨hy, inner⟩ := ih hx admitted'
          let f : ArgumentOccurrence language (s.1, type) s :=
            ⟨c, args, i, d, rule, name, type, app, declared, param, rfl⟩
          have moved := Mettapedia.Logic.Relation.Fibred.frame (D := addressedDeclaration language laws)
            (.inl f) inner
          have start : (f.plug ⟨x, hx⟩ : Carrier language s) = ⟨.apply c args, ha⟩ :=
            Subtype.ext (by simp only [ArgumentOccurrence.plug, f, Signature.set_of_getElem? at'])
          refine ⟨(f.plug ⟨y, hy⟩).2, ?_⟩
          have moved' : Conversion (addressedDeclaration language laws) s (f.plug ⟨x, hx⟩)
              (f.plug ⟨y, hy⟩) := moved
          rw [start] at moved'
          exact moved'
  | @port s c args i d rule parameter domain codomain b n body body' binder p via avoid app declared
      selected sorts at' binderOf' binderEq _ ih =>
      cases admitted with
      | port avoid'' atNew binderNew bodiesNew =>
          rw [List.getElem?_set_self (lt_of_getElem? at')] at atNew
          cases atNew
          rw [binderOf_withBody binderOf'] at binderNew
          cases binderNew
          have bodies : ∀ xs : List String, xs.length = n → xs.Nodup →
              (∀ name ∈ xs, name ∉ avoid ++ body.freeFvarNames ++ avoid'') →
              ∃ (hu : Formed language (extend s.1 (xs.map fun name => (name, domain)), codomain)
                  (openNames 0 xs body))
                (hv : Formed language (extend s.1 (xs.map fun name => (name, domain)), codomain)
                  (openNames 0 xs body')),
                Conversion (addressedDeclaration language laws) _ ⟨_, hu⟩ ⟨_, hv⟩ := by
            intro xs length nodup fresh
            have hu := port_content_via app selected sorts at' binderOf' xs length nodup
              fun name member inside =>
                fresh name member (List.mem_append_left _ (List.mem_append_right _ inside))
            obtain ⟨hv, related⟩ := ih xs length nodup
              (fun name member inside =>
                fresh name member (List.mem_append_left _ (List.mem_append_left _ inside))) hu
              (bodiesNew xs length nodup fun name member inside =>
                fresh name member (List.mem_append_right _ inside))
            exact ⟨hu, hv, related⟩
          have hb : Formed language s (.apply c (args.set i (withBody b body'))) :=
            port_refill_via (avoid ++ body.freeFvarNames ++ avoid'') app selected sorts at' binderOf'
              fun xs length nodup fresh => by
                obtain ⟨_, hv, _⟩ := bodies xs length nodup fresh
                exact hv
          refine ⟨hb, contains (D := addressedDeclaration language laws)
            (.inr (.inl (.port (avoid ++ body.freeFvarNames ++ avoid'') ⟨_, ha⟩ ⟨_, hb⟩ app declared
              selected sorts at' binderOf' rfl rfl fun xs length nodup fresh => ?_)))⟩
          obtain ⟨hu, hv, related⟩ := bodies xs length nodup fresh
          exact ⟨⟨_, hu⟩, ⟨_, hv⟩, rfl, rfl, related⟩
  | @consume s ct elems rest i frame element x y p via carrier declared at' _ ih =>
      have hx : Formed language (s.1, element) x := member_formed_via carrier (List.mem_of_getElem? at')
      obtain ⟨_, atNew, admitted'⟩ := KeepsNew.consume_inv admitted
      rw [List.getElem?_set_self (lt_of_getElem? at')] at atNew
      cases atNew
      obtain ⟨hy, inner⟩ := ih hx admitted'
      let f : ElementOccurrence language (s.1, element) s :=
        ⟨ct, elems, rest, i, frame, element, carrier, declared, rfl⟩
      have moved := Mettapedia.Logic.Relation.Fibred.frame (D := addressedDeclaration language laws)
        (.inr f) inner
      have start : (f.plug ⟨x, hx⟩ : Carrier language s) = ⟨.collection ct elems rest, ha⟩ :=
        Subtype.ext (by simp only [ElementOccurrence.plug, f, Signature.set_of_getElem? at'])
      refine ⟨(f.plug ⟨y, hy⟩).2, ?_⟩
      have moved' : Conversion (addressedDeclaration language laws) s (f.plug ⟨x, hx⟩)
          (f.plug ⟨y, hy⟩) := moved
      rw [start] at moved'
      exact moved'
  | @keep s elems rest i frame element x y p via carrier declared at' _ ih =>
      have hx : Formed language (s.1, element) x := member_formed_via carrier (List.mem_of_getElem? at')
      cases admitted with
      | keep nodup admitted' =>
          obtain ⟨hy, inner⟩ := ih hx admitted'
          have hb : Formed language s (.collection .hashSet (y :: elems) rest) :=
            formed_collection_iff.mpr ⟨frame, element, cons_via carrier hy⟩
          exact ⟨hb, contains (D := addressedDeclaration language laws) (.inr (.inr (.inr
            (.keep ⟨_, ha⟩ ⟨_, hb⟩ ⟨x, hx⟩ ⟨y, hy⟩ carrier declared rfl at' rfl nodup inner))))⟩
  | @group s ct elems rest unit codes frame y carrier cut notVec cutCodes contracts =>
      have hu : Formed language s (packPart ct unit (partOf codes elems)) :=
        cut_part_formed_via carrier cut fun _ member => Signature.mem_of_mem_partOf member
      have hy := rootFormed contracts hu
      have hz : Formed language s (.collection ct (splice ⟨ct, unit⟩ y ++ restOf codes elems) rest) :=
        cut_merge_formed_via (pre := []) carrier cut
          (fun _ member => Signature.mem_of_mem_restOf member) hy
      exact ⟨hz, contains (D := addressedDeclaration language laws) (.inr (.inr (.inl
        (.group ⟨_, ha⟩ ⟨_, hz⟩ ⟨_, hu⟩ ⟨y, hy⟩ carrier cut notVec cutCodes rfl rfl rfl
          (contains (D := addressedDeclaration language laws) (.inl (rootLaw hu hy contracts)))))))⟩
  | @segment s elems rest unit start len frame y carrier cut segment contracts =>
      have hu : Formed language s (packPart .vec unit ((elems.drop start).take len)) :=
        cut_part_formed_via carrier cut fun _ member => List.mem_of_mem_drop (List.mem_of_mem_take member)
      have hy := rootFormed contracts hu
      have hz : Formed language s (.collection .vec
          (elems.take start ++ splice ⟨.vec, unit⟩ y ++ elems.drop (start + len)) rest) :=
        cut_merge_formed_via carrier cut
          (fun _ member => (List.mem_append.mp member).elim List.mem_of_mem_take List.mem_of_mem_drop) hy
      exact ⟨hz, contains (D := addressedDeclaration language laws) (.inr (.inr (.inl
        (.segment ⟨_, ha⟩ ⟨_, hz⟩ ⟨_, hu⟩ ⟨y, hy⟩ carrier cut segment rfl rfl rfl
          (contains (D := addressedDeclaration language laws) (.inl (rootLaw hu hy contracts)))))))⟩

/-! ## The checked frames are the canonical witness

Every declared firing of a term formed at a base sort, over a sorted declaration, is a witnessed step at
the declarations the checked source term gives. No determinism. -/

section Checked

variable {language : LanguageDef.Source}

theorem applicationVia_of_checked {s : Index} {c : String} {args : List Pattern} {rule : GrammarRule}
    {d : Nat} (formed : Formed language s (.apply c args)) (found : checkedRule language s c args = some rule)
    (at' : language.terms[d]? = some rule) : ApplicationVia language s c args d rule := by
  obtain ⟨-, label, category, notBare, arguments⟩ := checkedRule_spec found
  obtain ⟨-, canonical, object, inScope⟩ := formed
  exact ⟨at', label, category, notBare, arguments, canonical, object, inScope⟩

theorem collectionVia_of_checked {s : Index} {ct : CollType} {elems : List Pattern}
    {rest : Option String} {frame : TypingFrame} {element : TypeExpr}
    (formed : Formed language s (.collection ct elems rest))
    (sorted : elementSortChecked language s ct elems = some (s.1, element))
    (read : CollectionCarrier.elementType? language.terms ct s.2 frame = some element) :
    CollectionVia language s ct elems rest frame element := by
  have typed := elements_typed_checked formed sorted
  obtain ⟨-, canonical, object, inScope⟩ := formed
  simp only [isObjectPattern, Bool.and_eq_true] at object
  refine ⟨CollectionCarrier.elementType?_eq_some_iff.mp read, fun x member => ?_, object.1⟩
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp member
  exact ⟨typed.element_at at', canonicalList_iff.mp canonical x member,
    objectList_iff.mp object.2 x member, scopedList_iff.mp inScope x member⟩

/-- A port's checked declarations, read past fresh names, are read in the bound context the binder
extends. -/
theorem viaChecked_opened {free : FreeTypeContext} {domain codomain : TypeExpr} {body : Pattern}
    {n : Nat} {p : Address} {xs : List String} (length : xs.length = n) (nodup : xs.Nodup)
    (fresh : ∀ name ∈ xs, name ∉ body.freeFvarNames) (object : isObjectPattern body = true) :
    viaChecked language (extend free (xs.map fun name => (name, domain))) [] codomain
        (openNames 0 xs body) p =
      viaChecked language free (List.replicate n domain) codomain body p := by
  have opening := viaChecked_open (language := language) (free := free)
    (xs.map fun name => (name, domain)) (by rw [entries_names]; exact nodup) p (inner := [])
    (t := codomain) (a := body) (by rw [entries_names]; exact fresh) object
  rw [entries_names, List.length_nil, List.nil_append, entries_sorts length] at opening
  exact opening

variable (check : declaredSortedCheck language = true)
include check

/-- **Every declared firing is a witnessed step at the checked witness**: from a term formed at a base
sort, a firing over the declared frames is a sorted addressed step whose witness is the checked source
term's declarations. No determinism. -/
theorem sortedFramedAt_of_framedAt_checked {root : Pattern → Pattern → Prop} {a b : Pattern}
    {p : Address} (step : Mettapedia.GSLT.Control.FramedAt (FrameSet.declared language) root a p b) :
    ∀ {s : Index}, BaseSort s → Formed language s a →
      ∃ via, viaChecked language s.1 [] s.2 a p = some via ∧
        SortedFramedAt language (fun _ => root) s a p via b := by
  induction step with
  | root contracts =>
      intro s _ _
      exact ⟨[], viaChecked_nil .., .root contracts⟩
  | @argument c args i x y p frame at' _ ih =>
      intro s base formed
      obtain ⟨s', sorted, base'⟩ := argument_sorted_checked check formed frame at'
      have content := argument_content_checked formed sorted at'
      obtain ⟨rule, name, type, found, param, rfl⟩ := framesChecked_argument sorted
      obtain ⟨d, decl, at''⟩ :=
        Option.bind_eq_some_iff.mp ((checkedRule_eq_declaration language s c args).symm.trans found)
      have app := applicationVia_of_checked formed found at''
      obtain ⟨via, readVia, inner⟩ := ih base' content
      simp only at readVia
      refine ⟨.application d i :: via, ?_, .argument app frame param at' inner⟩
      simp only [viaChecked, decl, Option.bind_some, argumentTypeAt, at'', param, at', readVia,
        Option.map_some]
  | @port c args i b n body body' p opened₀ avoid frame at' binder _ ih =>
      intro s base formed
      obtain ⟨opened, sorted, base'⟩ := port_sorted_checked check formed frame at'
      obtain ⟨avoid', bodies⟩ := port_content_checked formed sorted at' binder
      obtain ⟨rule, parameter, domain, codomain, found, selected, sorts, rfl⟩ := framesChecked_port sorted
      obtain ⟨d, decl, at''⟩ :=
        Option.bind_eq_some_iff.mp ((checkedRule_eq_declaration language s c args).symm.trans found)
      have app := applicationVia_of_checked formed found at''
      have objects : isObjectPatternList args = true := formed.2.2.1
      have objectBody : isObjectPattern body = true :=
        (binder_object binder).symm.trans (objectList_iff.mp objects b (List.mem_of_getElem? at'))
      obtain ⟨binderF, binderEq⟩ := binderFrame_of_binderOf binder domain
      have reads : ∀ xs : List String, xs.length = n → xs.Nodup →
          (∀ name ∈ xs, name ∉ avoid ++ avoid' ++ body.freeFvarNames) →
          ∃ via, viaChecked language s.1 (List.replicate n domain) codomain body p = some via ∧
            SortedFramedAt language (fun _ => root)
              (extend s.1 (xs.map fun name => (name, domain)), codomain) (openNames 0 xs body) p via
              (openNames 0 xs body') := by
        intro xs length nodup fresh
        obtain ⟨via, readVia, inner⟩ := ih xs length nodup
          (fun name member inside =>
            fresh name member (List.mem_append_left _ (List.mem_append_left _ inside)))
          (base' xs) (bodies xs length nodup fun name member inside =>
            fresh name member (List.mem_append_left _ (List.mem_append_right _ inside)))
        simp only at readVia
        rw [viaChecked_opened length nodup
          (fun name member inside => fresh name member (List.mem_append_right _ inside)) objectBody]
          at readVia
        exact ⟨via, readVia, inner⟩
      obtain ⟨xs₀, length₀, nodup₀, fresh₀⟩ :=
        exists_fresh_names n (avoid ++ avoid' ++ body.freeFvarNames)
      obtain ⟨via, readVia, -⟩ := reads xs₀ length₀ nodup₀ fresh₀
      have portTypes : portTypesAt language d i = some (domain, codomain) := by
        simp [portTypesAt, at'', selected, sorts]
      refine ⟨.application d i :: binderF :: via, ?_,
        .port (avoid ++ avoid' ++ body.freeFvarNames) app (by rw [frame]; exact Option.some_ne_none _)
          selected sorts at' binder binderEq fun xs length nodup fresh => ?_⟩
      · simp only [viaChecked, decl, Option.bind_some, portTypes, at', binder, binderEq,
          List.append_nil, readVia, Option.map_some]
      · obtain ⟨via', readVia', inner⟩ := reads xs length nodup fresh
        rw [readVia] at readVia'
        cases readVia'
        exact inner
  | @consume ct elems rest i x y p frame at' _ ih =>
      intro s base formed
      obtain ⟨s', sorted, base'⟩ := element_sorted_checked check formed base
      have sorted' := sorted
      rw [elementSortChecked_eq_carrier] at sorted'
      obtain ⟨carrier, carrierFound, elementRead⟩ := Option.bind_eq_some_iff.mp sorted'
      obtain ⟨element, elementFound, rfl⟩ := Option.map_eq_some_iff.mp elementRead
      have collectionVia := collectionVia_of_checked formed sorted elementFound
      have frame' : (framesChecked language).element s ct elems rest i = some (s.1, element) := by
        show ((FrameSet.declared language).element () ct elems rest i).bind
          (fun _ => elementSortChecked language s ct elems) = _
        rw [frame]
        exact sorted
      obtain ⟨via, readVia, inner⟩ := ih base' (element_content_checked formed frame' at')
      simp only at readVia
      refine ⟨carrier :: via, ?_, .consume collectionVia frame at' inner⟩
      simp only [viaChecked, carrierFound, Option.bind_some, elementFound, at', readVia, Option.map_some]
  | @keep elems rest i x y p frame at' _ ih =>
      intro s base formed
      obtain ⟨s', sorted, base'⟩ := element_sorted_checked check formed base
      have sorted' := sorted
      rw [elementSortChecked_eq_carrier] at sorted'
      obtain ⟨carrier, carrierFound, elementRead⟩ := Option.bind_eq_some_iff.mp sorted'
      obtain ⟨element, elementFound, rfl⟩ := Option.map_eq_some_iff.mp elementRead
      have collectionVia := collectionVia_of_checked formed sorted elementFound
      have frame' : (framesChecked language).element s .hashSet elems rest i = some (s.1, element) := by
        show ((FrameSet.declared language).element () .hashSet elems rest i).bind
          (fun _ => elementSortChecked language s .hashSet elems) = _
        rw [frame]
        exact sorted
      obtain ⟨via, readVia, inner⟩ := ih base' (element_content_checked formed frame' at')
      simp only at readVia
      refine ⟨carrier :: via, ?_, .keep collectionVia frame at' inner⟩
      simp only [viaChecked, carrierFound, Option.bind_some, elementFound, at', readVia, Option.map_some]
  | @group ct elems rest unit codes y frame notVec cut contracts =>
      intro s base formed
      have checkedGroup := cut_sorted_checked check formed base frame
      obtain ⟨-, ⟨category, sort, own⟩, elementOk, unitOk⟩ := framesChecked_group checkedGroup
      have cutUnitSome := cutUnit_of_declared frame
      obtain ⟨framesOk, -⟩ := cutUnit_eq_some cutUnitSome
      have elementOk' := elementOk
      rw [elementSortChecked_eq_carrier] at elementOk'
      obtain ⟨carrier, carrierFound, elementRead⟩ := Option.bind_eq_some_iff.mp elementOk'
      obtain ⟨element, elementFound, sameElement⟩ := Option.map_eq_some_iff.mp elementRead
      have elementIs : element = s.2 := congrArg Prod.snd sameElement
      subst elementIs
      have elementBase := elementFound
      rw [sort] at elementBase
      obtain ⟨d, rule, name, rfl, at', -, shape⟩ := carrier_kind elementBase
      have unitIs : carrierUnit language (.authoredCollection d) = some unit :=
        carrierUnit_of_cutUnit cutUnitSome at' (by simp [Mettapedia.OSLF.MeTTaIL.CollectionLaws.bareKind, shape])
      exact ⟨[.authoredCollection d], by simp [viaChecked, carrierFound],
        .group (collectionVia_of_checked formed elementOk elementFound)
          ⟨framesOk, unitIs, unitOk, category, sort, own⟩ notVec cut contracts⟩
  | @segment elems rest unit start len y frame segment contracts =>
      intro s base formed
      have checkedGroup := cut_sorted_checked check formed base frame
      obtain ⟨-, ⟨category, sort, own⟩, elementOk, unitOk⟩ := framesChecked_group checkedGroup
      have cutUnitSome := cutUnit_of_declared frame
      obtain ⟨framesOk, -⟩ := cutUnit_eq_some cutUnitSome
      have elementOk' := elementOk
      rw [elementSortChecked_eq_carrier] at elementOk'
      obtain ⟨carrier, carrierFound, elementRead⟩ := Option.bind_eq_some_iff.mp elementOk'
      obtain ⟨element, elementFound, sameElement⟩ := Option.map_eq_some_iff.mp elementRead
      have elementIs : element = s.2 := congrArg Prod.snd sameElement
      subst elementIs
      have elementBase := elementFound
      rw [sort] at elementBase
      obtain ⟨d, rule, name, rfl, at', -, shape⟩ := carrier_kind elementBase
      have unitIs : carrierUnit language (.authoredCollection d) = some unit :=
        carrierUnit_of_cutUnit cutUnitSome at' (by simp [Mettapedia.OSLF.MeTTaIL.CollectionLaws.bareKind, shape])
      exact ⟨[.authoredCollection d], by simp [viaChecked, carrierFound],
        .segment (collectionVia_of_checked formed elementOk elementFound)
          ⟨framesOk, unitIs, unitOk, category, sort, own⟩ segment contracts⟩

end Checked

/-! ## The checked signature's conversion embeds in the conversion of all occurrences -/

/-- **The checked signature's conversion is contained in the conversion of all addressed
occurrences**: every checked frame is a typed occurrence, and every checked law is a law at a typed
occurrence. -/
theorem conversion_checked_le {language : LanguageDef.Source}
    (laws : SortedRel (Carrier language) →o SortedRel (Carrier language)) {s : Index}
    {x y : Carrier language s}
    (related : Conversion ((signatureChecked language).declaration laws) s x y) :
    Conversion (addressedDeclaration language laws) s x y := by
  refine least (D := (signatureChecked language).declaration laws)
    (R := Conversion (addressedDeclaration language laws)) refl symm trans ?_ ?_ related
  · intro s x y holds
    rcases holds with law | port | dependent | cut
    · exact contains (D := addressedDeclaration language laws) (.inl law)
    · cases port with
      | @port opened c args i b n body body' avoid x y frame at' binder hx hy bodies =>
          obtain ⟨_, declared, -⟩ := Option.bind_eq_some_iff.mp frame
          obtain ⟨rule, parameter, domain, codomain, found, selected, sorts, rfl⟩ := framesChecked_port frame
          obtain ⟨d, decl, atRule⟩ := Option.bind_eq_some_iff.mp
            ((checkedRule_eq_declaration language s c args).symm.trans found)
          have formedX : Formed language s (.apply c args) := hx ▸ x.2
          exact contains (D := addressedDeclaration language laws) (.inr (.inl
            (.port avoid x y (applicationVia_of_checked formedX found atRule)
              (by rw [declared]; exact Option.some_ne_none _) selected sorts at' binder hx hy bodies)))
    · cases dependent with
      | argument _ _ _ _ _ dependence => cases dependence
    · cases cut with
      | @group s' ct elems rest unit codes x y u v frame notVec cutCodes hx hu hy related =>
          have declaredGroup := framesChecked_group_declared frame
          obtain ⟨rfl, ⟨category, sort, own⟩, elementOk, unitOk⟩ := framesChecked_group frame
          have cutUnitSome := cutUnit_of_declared declaredGroup
          obtain ⟨framesOk, -⟩ := cutUnit_eq_some cutUnitSome
          have elementOk' := elementOk
          rw [elementSortChecked_eq_carrier] at elementOk'
          obtain ⟨carrier, -, elementRead⟩ := Option.bind_eq_some_iff.mp elementOk'
          obtain ⟨element, elementFound, sameElement⟩ := Option.map_eq_some_iff.mp elementRead
          have elementIs : element = s'.2 := congrArg Prod.snd sameElement
          subst elementIs
          have elementBase := elementFound
          rw [sort] at elementBase
          obtain ⟨d, rule, name, rfl, atRule, -, shape⟩ := carrier_kind elementBase
          have unitIs : carrierUnit language (.authoredCollection d) = some unit :=
            carrierUnit_of_cutUnit cutUnitSome atRule
              (by simp [Mettapedia.OSLF.MeTTaIL.CollectionLaws.bareKind, shape])
          have formedX : Formed language s' (.collection ct elems rest) := hx ▸ x.2
          exact contains (D := addressedDeclaration language laws) (.inr (.inr (.inl
            (.group x y u v (collectionVia_of_checked formedX elementOk elementFound)
              ⟨framesOk, unitIs, unitOk, category, sort, own⟩ notVec cutCodes hx hu hy related))))
      | @segment s' elems rest unit start len x y u v frame segment hx hu hy related =>
          have declaredGroup := framesChecked_group_declared frame
          obtain ⟨rfl, ⟨category, sort, own⟩, elementOk, unitOk⟩ := framesChecked_group frame
          have cutUnitSome := cutUnit_of_declared declaredGroup
          obtain ⟨framesOk, -⟩ := cutUnit_eq_some cutUnitSome
          have elementOk' := elementOk
          rw [elementSortChecked_eq_carrier] at elementOk'
          obtain ⟨carrier, -, elementRead⟩ := Option.bind_eq_some_iff.mp elementOk'
          obtain ⟨element, elementFound, sameElement⟩ := Option.map_eq_some_iff.mp elementRead
          have elementIs : element = s'.2 := congrArg Prod.snd sameElement
          subst elementIs
          have elementBase := elementFound
          rw [sort] at elementBase
          obtain ⟨d, rule, name, rfl, atRule, -, shape⟩ := carrier_kind elementBase
          have unitIs : carrierUnit language (.authoredCollection d) = some unit :=
            carrierUnit_of_cutUnit cutUnitSome atRule
              (by simp [Mettapedia.OSLF.MeTTaIL.CollectionLaws.bareKind, shape])
          have formedX : Formed language s' (.collection .vec elems rest) := hx ▸ x.2
          exact contains (D := addressedDeclaration language laws) (.inr (.inr (.inl
            (.segment x y u v (collectionVia_of_checked formedX elementOk elementFound)
              ⟨framesOk, unitIs, unitOk, category, sort, own⟩ segment hx hu hy related))))
  · intro s' s f a b related
    rcases f with ⟨c, args, i, formed, declared, -⟩ | ⟨ct, elems, rest, i, formed, declared⟩
    · obtain ⟨_, declaredArgument, -⟩ := Option.bind_eq_some_iff.mp declared
      obtain ⟨rule, name, type, found, param, rfl⟩ := framesChecked_argument declared
      obtain ⟨d, decl, atRule⟩ := Option.bind_eq_some_iff.mp
        ((checkedRule_eq_declaration language s c args).symm.trans found)
      exact Mettapedia.Logic.Relation.Fibred.frame (D := addressedDeclaration language laws)
        (.inl ⟨c, args, i, d, rule, name, type, applicationVia_of_checked formed found atRule,
          declaredArgument, param, rfl⟩) related
    · obtain ⟨_, declaredElement, sorted⟩ := Option.bind_eq_some_iff.mp declared
      have sorted' : elementSortChecked language s ct elems = some s' := sorted
      have sorted'' := sorted'
      rw [elementSortChecked_eq_carrier] at sorted''
      obtain ⟨carrier, -, elementRead⟩ := Option.bind_eq_some_iff.mp sorted''
      obtain ⟨element, elementFound, rfl⟩ := Option.map_eq_some_iff.mp elementRead
      exact Mettapedia.Logic.Relation.Fibred.frame (D := addressedDeclaration language laws)
        (.inr ⟨ct, elems, rest, i, carrier, element,
          collectionVia_of_checked formed sorted' elementFound, declaredElement, rfl⟩) related

/-! ## Under determinism every witness collapses to the searched step -/

/-- **The deterministic collapse**: with labels and collection choices deterministic and the cut
erasure exact, a sorted addressed step is a sorted step over the searched frames, whatever its
witness. -/
theorem sortedFramed_of_sortedFramedAt {language : LanguageDef.Source} (deterministic : Deterministic language)
    (erasure : ErasureExact language) {root : Index → Pattern → Pattern → Prop} {s : Index}
    {a : Pattern} {p : Address} {via : List TypingFrame} {b : Pattern}
    (step : SortedFramedAt language root s a p via b) :
    Mettapedia.GSLT.Control.SortedFramed (frames language) root s a b := by
  induction step with
  | root contracts => exact .root contracts
  | @argument s c args i d rule name type x y p via app declared param at' _ ih =>
      obtain ⟨found, label, category, -⟩ := app
      have located := find_label deterministic.label (List.mem_of_getElem? found)
      rw [label] at located
      have frame : (frames language).argument s c args i = some (s.1, type) := by
        show ((FrameSet.declared language).argument () c args i).bind
          (fun _ => argumentSort language s c i) = _
        rw [declared]
        simp [argumentSort, located, category, param]
      exact .argument frame at' ih
  | @port s c args i d rule parameter domain codomain b n body body' binder p via avoid app declared
      selected sorts at' binderOf' binderEq _ ih =>
      obtain ⟨found, label, category, -⟩ := app
      have located := find_label deterministic.label (List.mem_of_getElem? found)
      rw [label] at located
      obtain ⟨opened₀, declaredEq⟩ := Option.ne_none_iff_exists'.mp declared
      have frame : (frames language).port s c args i =
          some fun names => (extend s.1 (names.map fun name => (name, domain)), codomain) := by
        show ((FrameSet.declared language).port () c args i).bind
          (fun _ => portSort language s c i) = _
        rw [declaredEq]
        simp [portSort, located, category, selected, sorts]
      exact .port avoid frame at' binderOf' ih
  | @consume s ct elems rest i frame element x y p via carrier declared at' _ ih =>
      have sorted := elementSort_of_elementType deterministic.collection
        (CollectionCarrier.elementType?_eq_some_iff.mpr carrier.1)
      have frame' : (frames language).element s ct elems rest i = some (s.1, element) := by
        show ((FrameSet.declared language).element () ct elems rest i).bind
          (fun _ => elementSort language s ct) = _
        rw [declared]
        exact sorted
      exact .element frame' at' ih
  | @keep s elems rest i frame element x y p via carrier declared at' _ ih =>
      have sorted := elementSort_of_elementType deterministic.collection
        (CollectionCarrier.elementType?_eq_some_iff.mpr carrier.1)
      have frame' : (frames language).element s .hashSet elems rest i = some (s.1, element) := by
        show ((FrameSet.declared language).element () .hashSet elems rest i).bind
          (fun _ => elementSort language s .hashSet) = _
        rw [declared]
        exact sorted
      exact .keep frame' at' ih
  | @group s ct elems rest unit codes frame y carrier cut notVec cutCodes contracts =>
      obtain ⟨d, rule, name, rfl, atRule, -, shape⟩ := cut_carrier carrier cut
      obtain ⟨framesOk, unitOf, unitOk, -⟩ := cut
      have cutUnitSome := erasure atRule
        (by simp [Mettapedia.OSLF.MeTTaIL.CollectionLaws.bareKind, shape]) unitOf framesOk
      have sorted := elementSort_of_elementType deterministic.collection
        (CollectionCarrier.elementType?_eq_some_iff.mpr carrier.1)
      have cond : (elementSort language s ct).map Prod.snd = some s.2 ∧
          unitFormedAt language s unit = true := ⟨by rw [sorted]; rfl, unitOk⟩
      have declaredGroup : (FrameSet.declared language).group () ct elems rest = some (unit, ()) := by
        show (FrameSet.cutUnit language ct).map (fun unit => (unit, ())) = _
        rw [cutUnitSome]
        rfl
      have frame' : (frames language).group s ct elems rest = some (unit, s) := by
        show ((FrameSet.declared language).group () ct elems rest).bind
          (fun cut => cutSort language s ct cut.1) = _
        rw [declaredGroup, Option.bind_some]
        simp only [cutSort]
        rw [ite_eq_left cond]
      exact .group frame' notVec cutCodes contracts
  | @segment s elems rest unit start len frame y carrier cut segment contracts =>
      obtain ⟨d, rule, name, rfl, atRule, -, shape⟩ := cut_carrier carrier cut
      obtain ⟨framesOk, unitOf, unitOk, -⟩ := cut
      have cutUnitSome := erasure atRule
        (by simp [Mettapedia.OSLF.MeTTaIL.CollectionLaws.bareKind, shape]) unitOf framesOk
      have sorted := elementSort_of_elementType deterministic.collection
        (CollectionCarrier.elementType?_eq_some_iff.mpr carrier.1)
      have cond : (elementSort language s .vec).map Prod.snd = some s.2 ∧
          unitFormedAt language s unit = true := ⟨by rw [sorted]; rfl, unitOk⟩
      have declaredGroup :
          (FrameSet.declared language).group () .vec elems rest = some (unit, ()) := by
        show (FrameSet.cutUnit language .vec).map (fun unit => (unit, ())) = _
        rw [cutUnitSome]
        rfl
      have frame' : (frames language).group s .vec elems rest = some (unit, s) := by
        show ((FrameSet.declared language).group () .vec elems rest).bind
          (fun cut => cutSort language s .vec cut.1) = _
        rw [declaredGroup, Option.bind_some]
        simp only [cutSort]
        rw [ite_eq_left cond]
      exact .segment frame' segment contracts

/-! ## A step at the checked witness is the checked sorted step -/

/-- **The converse at the canonical witness**: where the cut erasure is exact, a sorted addressed step
whose witness is the checked source term's declarations is a sorted step over the checked frames. -/
theorem sortedFramed_checked_of_sortedFramedAt {language : LanguageDef.Source} (erasure : ErasureExact language)
    {root : Index → Pattern → Pattern → Prop} {s : Index} {a : Pattern} {p : Address}
    {via : List TypingFrame} {b : Pattern} (step : SortedFramedAt language root s a p via b) :
    viaChecked language s.1 [] s.2 a p = some via →
      Mettapedia.GSLT.Control.SortedFramed (framesChecked language) root s a b := by
  induction step with
  | root contracts => exact fun _ => .root contracts
  | @argument s c args i d rule name type x y p via app declared param at' _ ih =>
      intro checked
      simp only [viaChecked] at checked
      obtain ⟨d', decl, rest₁⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨type', typeRead, rest₂⟩ := Option.bind_eq_some_iff.mp rest₁
      obtain ⟨x', atArgument, rest₃⟩ := Option.bind_eq_some_iff.mp rest₂
      obtain ⟨via', readVia, same⟩ := Option.map_eq_some_iff.mp rest₃
      simp only [List.cons.injEq, TypingFrame.application.injEq] at same
      obtain ⟨⟨rfl, -⟩, rfl⟩ := same
      rw [at'] at atArgument
      cases atArgument
      obtain ⟨found, -⟩ := app
      obtain ⟨rule', name', atRule, param'⟩ := argumentTypeAt_eq_some typeRead
      rw [found] at atRule
      cases atRule
      rw [param] at param'
      cases param'
      have checkedRuleIs : checkedRule language s c args = some rule := by
        simp [checkedRule_eq_declaration, decl, found]
      have frame : (framesChecked language).argument s c args i = some (s.1, type) := by
        show ((FrameSet.declared language).argument () c args i).bind
          (fun _ => argumentSortChecked language s c args i) = _
        rw [declared]
        simp [argumentSortChecked, checkedRuleIs, param]
      exact .argument frame at' (ih readVia)
  | @port s c args i d rule parameter domain codomain b n body body' binder p via avoid app declared
      selected sorts at' binderOf' binderEq _ ih =>
      intro checked
      simp only [viaChecked] at checked
      obtain ⟨d', decl, rest₁⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨sorts', sortsRead, rest₂⟩ := Option.bind_eq_some_iff.mp rest₁
      obtain ⟨b', atArgument, rest₃⟩ := Option.bind_eq_some_iff.mp rest₂
      rw [at'] at atArgument
      cases atArgument
      obtain ⟨nb, binderRead, rest₄⟩ := Option.bind_eq_some_iff.mp rest₃
      rw [binderOf'] at binderRead
      cases binderRead
      obtain ⟨binder', -, rest₅⟩ := Option.bind_eq_some_iff.mp rest₄
      obtain ⟨via', readVia, same⟩ := Option.map_eq_some_iff.mp rest₅
      simp only [List.cons.injEq, TypingFrame.application.injEq] at same
      obtain ⟨⟨rfl, -⟩, -, rfl⟩ := same
      obtain ⟨found, -, -, -, -, -, objects, -⟩ := app
      obtain ⟨rule', parameter', atRule, selected', sorts''⟩ := portTypesAt_eq_some sortsRead
      rw [found] at atRule
      cases atRule
      rw [selected] at selected'
      cases selected'
      rw [sorts] at sorts''
      cases sorts''
      simp only [List.append_nil] at readVia
      have objectBody : isObjectPattern body = true :=
        (binder_object binderOf').symm.trans (objectList_iff.mp objects b (List.mem_of_getElem? at'))
      have checkedRuleIs : checkedRule language s c args = some rule := by
        simp [checkedRule_eq_declaration, decl, found]
      obtain ⟨opened₀, declaredEq⟩ := Option.ne_none_iff_exists'.mp declared
      have frame : (framesChecked language).port s c args i =
          some fun names => (extend s.1 (names.map fun name => (name, domain)), codomain) := by
        show ((FrameSet.declared language).port () c args i).bind
          (fun _ => portSortChecked language s c args i) = _
        rw [declaredEq]
        simp [portSortChecked, checkedRuleIs, selected, sorts]
      refine .port (avoid ++ body.freeFvarNames) frame at' binderOf' fun xs length nodup fresh => ?_
      exact ih xs length nodup (fun name member inside => fresh name member (List.mem_append_left _ inside))
        (by
          rw [viaChecked_opened length nodup
            (fun name member inside => fresh name member (List.mem_append_right _ inside)) objectBody]
          exact readVia)
  | @consume s ct elems rest i frame element x y p via carrier declared at' _ ih =>
      intro checked
      simp only [viaChecked] at checked
      obtain ⟨frame', carrierFound, rest₁⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨element', elementFound, rest₂⟩ := Option.bind_eq_some_iff.mp rest₁
      obtain ⟨x', atElement, rest₃⟩ := Option.bind_eq_some_iff.mp rest₂
      obtain ⟨via', readVia, same⟩ := Option.map_eq_some_iff.mp rest₃
      simp only [List.cons.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      rw [at'] at atElement
      cases atElement
      have elementIs : CollectionCarrier.elementType? language.terms ct s.2 frame' = some element :=
        CollectionCarrier.elementType?_eq_some_iff.mpr carrier.1
      rw [elementIs] at elementFound
      cases elementFound
      have frameChecked : (framesChecked language).element s ct elems rest i = some (s.1, element) := by
        show ((FrameSet.declared language).element () ct elems rest i).bind
          (fun _ => elementSortChecked language s ct elems) = _
        rw [declared, Option.bind_some, elementSortChecked_eq_carrier, carrierFound, Option.bind_some,
          elementIs]
        rfl
      exact .element frameChecked at' (ih readVia)
  | @keep s elems rest i frame element x y p via carrier declared at' _ ih =>
      intro checked
      simp only [viaChecked] at checked
      obtain ⟨frame', carrierFound, rest₁⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨element', elementFound, rest₂⟩ := Option.bind_eq_some_iff.mp rest₁
      obtain ⟨x', atElement, rest₃⟩ := Option.bind_eq_some_iff.mp rest₂
      obtain ⟨via', readVia, same⟩ := Option.map_eq_some_iff.mp rest₃
      simp only [List.cons.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      rw [at'] at atElement
      cases atElement
      have elementIs :
          CollectionCarrier.elementType? language.terms .hashSet s.2 frame' = some element :=
        CollectionCarrier.elementType?_eq_some_iff.mpr carrier.1
      rw [elementIs] at elementFound
      cases elementFound
      have frameChecked :
          (framesChecked language).element s .hashSet elems rest i = some (s.1, element) := by
        show ((FrameSet.declared language).element () .hashSet elems rest i).bind
          (fun _ => elementSortChecked language s .hashSet elems) = _
        rw [declared, Option.bind_some, elementSortChecked_eq_carrier, carrierFound, Option.bind_some,
          elementIs]
        rfl
      exact .keep frameChecked at' (ih readVia)
  | @group s ct elems rest unit codes frame y carrier cut notVec cutCodes contracts =>
      intro checked
      simp only [viaChecked, Option.map_eq_some_iff, List.cons.injEq, and_true] at checked
      obtain ⟨frame', carrierFound, rfl⟩ := checked
      obtain ⟨d, rule, name, rfl, atRule, -, shape⟩ := cut_carrier carrier cut
      obtain ⟨framesOk, unitOf, unitOk, category, sort, own⟩ := cut
      have cutUnitSome := erasure atRule
        (by simp [Mettapedia.OSLF.MeTTaIL.CollectionLaws.bareKind, shape]) unitOf framesOk
      have elementIs : CollectionCarrier.elementType? language.terms ct s.2 (.authoredCollection d) =
          some s.2 := CollectionCarrier.elementType?_eq_some_iff.mpr carrier.1
      have sorted : elementSortChecked language s ct elems = some s := by
        rw [elementSortChecked_eq_carrier, carrierFound, Option.bind_some, elementIs]
        rfl
      have declaredGroup : (FrameSet.declared language).group () ct elems rest = some (unit, ()) := by
        show (FrameSet.cutUnit language ct).map (fun unit => (unit, ())) = _
        rw [cutUnitSome]
        rfl
      have cond : (elementSortChecked language s ct elems).map Prod.snd = some (.base category) ∧
          ownSortCarriers language category ct = true ∧ unitFormedAt language s unit = true :=
        ⟨by rw [sorted]; show some s.2 = some (.base category); rw [sort], own, unitOk⟩
      have frameChecked : (framesChecked language).group s ct elems rest = some (unit, s) := by
        show ((FrameSet.declared language).group () ct elems rest).bind
          (fun cut => cutSortChecked language s ct elems cut.1) = _
        rw [declaredGroup, Option.bind_some]
        simp only [cutSortChecked, sort]
        rw [ite_eq_left cond]
      exact .group frameChecked notVec cutCodes contracts
  | @segment s elems rest unit start len frame y carrier cut segment contracts =>
      intro checked
      simp only [viaChecked, Option.map_eq_some_iff, List.cons.injEq, and_true] at checked
      obtain ⟨frame', carrierFound, rfl⟩ := checked
      obtain ⟨d, rule, name, rfl, atRule, -, shape⟩ := cut_carrier carrier cut
      obtain ⟨framesOk, unitOf, unitOk, category, sort, own⟩ := cut
      have cutUnitSome := erasure atRule
        (by simp [Mettapedia.OSLF.MeTTaIL.CollectionLaws.bareKind, shape]) unitOf framesOk
      have elementIs : CollectionCarrier.elementType? language.terms .vec s.2 (.authoredCollection d) =
          some s.2 := CollectionCarrier.elementType?_eq_some_iff.mpr carrier.1
      have sorted : elementSortChecked language s .vec elems = some s := by
        rw [elementSortChecked_eq_carrier, carrierFound, Option.bind_some, elementIs]
        rfl
      have declaredGroup :
          (FrameSet.declared language).group () .vec elems rest = some (unit, ()) := by
        show (FrameSet.cutUnit language .vec).map (fun unit => (unit, ())) = _
        rw [cutUnitSome]
        rfl
      have cond : (elementSortChecked language s .vec elems).map Prod.snd = some (.base category) ∧
          ownSortCarriers language category .vec = true ∧ unitFormedAt language s unit = true :=
        ⟨by rw [sorted]; show some s.2 = some (.base category); rw [sort], own, unitOk⟩
      have frameChecked : (framesChecked language).group s .vec elems rest = some (unit, s) := by
        show ((FrameSet.declared language).group () .vec elems rest).bind
          (fun cut => cutSortChecked language s .vec elems cut.1) = _
        rw [declaredGroup, Option.bind_some]
        simp only [cutSortChecked, sort]
        rw [ite_eq_left cond]
      exact .segment frameChecked segment contracts

/-! ## Axiom audit -/

#print axioms SortedFramedAt.mono
#print axioms sortedFramedAt_formed
#print axioms typeAtVia_of_sortedFramedAt
#print axioms sortedFramedAt_conversion
#print axioms keepLaw_modulo_sets
#print axioms sortedFramedAt_of_framedAt_checked
#print axioms conversion_checked_le
#print axioms sortedFramed_of_sortedFramedAt
#print axioms sortedFramed_checked_of_sortedFramedAt

end Mettapedia.GSLT.LanguageDef.FormationFibred.Authored
