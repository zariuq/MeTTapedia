module

public import Mettapedia.GSLT.LanguageDef.FormationFibred.CheckedFrames

/-!
# Sorts at addresses, read from the declarations along them

An engine fires a rule at an address. Its witness carries, at each node of the address, the
declaration that the checked source term uses there, as a typing frame: the constructor of an
application, with the binder frame of a port, and the bare collection constructor of a collection,
or the collection type itself. The type at the end of the address is read from these declarations,
through the congruences the language declares, with no search (`typeAtVia`).

The checked source term gives the declarations the checked guards pick along the address
(`viaChecked`): at each node, the first declaration that types the node's actual subterms. A port's
body is checked in the bound context its binder extends, as the typing descent records it, so no
names are chosen. Opening at fresh names is a transport across that descent: it changes neither the
declarations picked (`viaChecked_open`) nor the type read (`typeAtVia_openNames`).

So the declarations read from the checked source term give the type of every hole of the checked
sorted step, with no determinism (`typeAtVia_of_holeAt`). Along every firing of a formed term they
are defined and read a base type, the type of the firing's holes (`typeAtVia_of_framedAt`).

A cut's unit is read from the carrier's declaration (`carrierUnit`). Reading it from the collection's
kind alone is an erasure, since an untyped literal names no carrier. The declared laws grant a kind's
cuts only when the kind has a single bare carrier, which flattens (`cutUnit_eq_some`). There the
erasure is the carrier's unit (`carrierUnit_of_cutUnit`), and where two carriers share a kind it
refuses (`cutUnit_refuses`).

Under determinism every declaration with a node's label and sort is the one the search finds. Where
the erasure is also exact, every witness reads the head-only type (`typeAt_of_typeAtVia`), and along
every firing the head-only theorems hold as corollaries (`holeAt_of_framedAt`,
`typeAt_of_framedAt`). Without determinism a node can have several typing declarations, each its own
typed occurrence reading its own type. The checked guards read the first.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred.Authored

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.Control (SortedFrameSet FrameSet Framed FramedAt binderOf binderOf_eq_some
  exists_fresh_names)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (extend openNames contextSorts openContext_typed_iff
  openNames_shape)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address Selector Take)

/-! ## Reading a type from declarations -/

/-- The type of a simple parameter of a declaration. -/
def argumentTypeAt (language : LanguageDef.Source) (d i : Nat) : Option TypeExpr :=
  (language.terms[d]?).bind fun rule =>
    match rule.params[i]? with
    | some (.simple _ type) => some type
    | _ => none

/-- The domain and codomain of a binder parameter of a declaration. -/
def portTypesAt (language : LanguageDef.Source) (d i : Nat) : Option (TypeExpr × TypeExpr) :=
  (language.terms[d]?).bind fun rule => rule.params[i]?.bind binderSorts

/-- Whether a declaration is a constructor with a label, at a type. -/
def declaresAt (language : LanguageDef.Source) (d : Nat) (c : String) (t : TypeExpr) : Bool :=
  (language.terms[d]?).any fun rule => rule.label == c && t == .base rule.category

/-- The unit a constructor's algebra declares, when it flattens. -/
def ruleUnit (rule : GrammarRule) : Option (Option String) :=
  rule.algebra?.bind fun algebra => if algebra.flatten then some algebra.unit else none

/-- **The cut unit a carrier declares**: an authored bare collection constructor that flattens, with
its unit. A collection type declares none. -/
def carrierUnit (language : LanguageDef.Source) : TypingFrame → Option (Option String)
  | .authoredCollection d => (language.terms[d]?).bind ruleUnit
  | _ => none

/-- The frame a binder argument records, at its domain. -/
def binderFrame (domain : TypeExpr) : Pattern → Option TypingFrame
  | .lambda _ _ => some (.lambda domain)
  | .multiLambda n _ _ => some (.multiLambda n domain)
  | _ => none

/-- **The type at an address, read from the declarations along it.** Each frame names the
declaration at its node, and the type at the next node is read from it, through the congruences the
language declares. A port takes the constructor's frame and the binder's frame. A cut's part has the
collection's own type, where the carrier flattens: its unit is read from the carrier's declaration. -/
def typeAtVia (language : LanguageDef.Source) :
    TypeExpr → Pattern → Address → List TypingFrame → Option TypeExpr
  | t, _, [], [] => some t
  | t, .apply c args, .argument i :: p, .application d j :: via =>
      if (declaresAt language d c t && j == i) = true then
        ((FrameSet.declared language).argument () c args i).bind fun _ =>
          (argumentTypeAt language d i).bind fun type =>
            (args[i]?).bind fun x => typeAtVia language type x p via
      else none
  | t, .apply c args, .port i :: p, .application d j :: binder :: via =>
      if (declaresAt language d c t && j == i) = true then
        ((FrameSet.declared language).port () c args i).bind fun _ =>
          (portTypesAt language d i).bind fun sorts =>
            (args[i]?).bind fun b =>
              (binderOf b).bind fun nb =>
                if binderFrame sorts.1 b = some binder then typeAtVia language sorts.2 nb.2 p via
                else none
      else none
  | t, .collection ct elems rest, .consume i :: p, frame :: via =>
      ((FrameSet.declared language).element () ct elems rest i).bind fun _ =>
        (CollectionCarrier.elementType? language.terms ct t frame).bind fun element =>
          (elems[i]?).bind fun x => typeAtVia language element x p via
  | t, .collection _ elems rest, .keep i :: p, frame :: via =>
      ((FrameSet.declared language).element () .hashSet elems rest i).bind fun _ =>
        (CollectionCarrier.elementType? language.terms .hashSet t frame).bind fun element =>
          (elems[i]?).bind fun x => typeAtVia language element x p via
  | t, .collection ct _ _, [.group _], [frame] =>
      if language.rewrites.any (FrameSet.elementRule · ct) = true then
        (carrierUnit language frame).bind fun unit =>
          (CollectionCarrier.elementType? language.terms ct t frame).bind fun element =>
            if element = t ∧ unitFormedAt language (FreeTypeContext.empty, t) unit = true then some t
            else none
      else none
  | t, .collection _ _ _, [.segment _ _], [frame] =>
      if language.rewrites.any (FrameSet.elementRule · .vec) = true then
        (carrierUnit language frame).bind fun unit =>
          (CollectionCarrier.elementType? language.terms .vec t frame).bind fun element =>
            if element = t ∧ unitFormedAt language (FreeTypeContext.empty, t) unit = true then some t
            else none
      else none
  | _, _, _, _ => none
termination_by structural _ _ p _ => p

/-! ## The declarations a checked source term gives -/

/-- **The checked declaration of an application**, by its coordinate in the grammar: the first
constructor with the node's label and type that types the node's actual arguments, in the free and
bound contexts. -/
def checkedDeclaration (language : LanguageDef.Source) (free : FreeTypeContext) (bound : List TypeExpr)
    (t : TypeExpr) (c : String) (args : List Pattern) : Option Nat :=
  language.terms.findIdx? fun rule => rule.label == c && t == .base rule.category &&
    !isBareCollection rule && checkArgumentsHaveTypes language free bound args rule.params

/-- **The checked carrier of a collection**: its own collection type, or the first bare collection
constructor of the category whose element type types the actual elements. -/
def checkedCarrier (language : LanguageDef.Source) (free : FreeTypeContext) (bound : List TypeExpr) :
    TypeExpr → CollType → List Pattern → Option TypingFrame
  | .collection ct' _, ct, _ => if ct' = ct then some (.directCollection ct) else none
  | .base category, ct, elems =>
      (language.terms.findIdx? fun rule => rule.category == category &&
        (bareElement? ct rule).any fun element =>
          checkElementsHaveType language free bound elems element).map .authoredCollection
  | _, _, _ => none

/-- **The declarations a checked source term gives along an address.** A port's body is checked in
the bound context its binder extends. -/
def viaChecked (language : LanguageDef.Source) :
    FreeTypeContext → List TypeExpr → TypeExpr → Pattern → Address → Option (List TypingFrame)
  | _, _, _, _, [] => some []
  | free, bound, t, .apply c args, .argument i :: p =>
      (checkedDeclaration language free bound t c args).bind fun d =>
        (argumentTypeAt language d i).bind fun type =>
          (args[i]?).bind fun x =>
            (viaChecked language free bound type x p).map (.application d i :: ·)
  | free, bound, t, .apply c args, .port i :: p =>
      (checkedDeclaration language free bound t c args).bind fun d =>
        (portTypesAt language d i).bind fun sorts =>
          (args[i]?).bind fun b =>
            (binderOf b).bind fun nb =>
              (binderFrame sorts.1 b).bind fun binder =>
                (viaChecked language free (List.replicate nb.1 sorts.1 ++ bound) sorts.2 nb.2 p).map
                  (.application d i :: binder :: ·)
  | free, bound, t, .collection ct elems _, .consume i :: p =>
      (checkedCarrier language free bound t ct elems).bind fun frame =>
        (CollectionCarrier.elementType? language.terms ct t frame).bind fun element =>
          (elems[i]?).bind fun x => (viaChecked language free bound element x p).map (frame :: ·)
  | free, bound, t, .collection _ elems _, .keep i :: p =>
      (checkedCarrier language free bound t .hashSet elems).bind fun frame =>
        (CollectionCarrier.elementType? language.terms .hashSet t frame).bind fun element =>
          (elems[i]?).bind fun x => (viaChecked language free bound element x p).map (frame :: ·)
  | free, bound, t, .collection ct elems _, [.group _] =>
      (checkedCarrier language free bound t ct elems).map ([·])
  | free, bound, t, .collection _ elems _, [.segment _ _] =>
      (checkedCarrier language free bound t .vec elems).map ([·])
  | _, _, _, _, _ => none
termination_by structural _ _ _ _ p => p

/-! ## Computation at the ends of an address -/

section Computation

variable (language : LanguageDef.Source)

theorem typeAtVia_nil_nil (t : TypeExpr) (a : Pattern) : typeAtVia language t a [] [] = some t := by
  cases a <;> rfl

theorem typeAtVia_nil_cons (t : TypeExpr) (a : Pattern) (frame : TypingFrame)
    (via : List TypingFrame) : typeAtVia language t a [] (frame :: via) = none := by
  cases a <;> rfl

theorem typeAtVia_bvar (t : TypeExpr) (n : Nat) (sel : Selector) (p : Address)
    (via : List TypingFrame) : typeAtVia language t (.bvar n) (sel :: p) via = none := by
  cases sel <;> cases p <;> rfl

theorem typeAtVia_fvar (t : TypeExpr) (y : String) (sel : Selector) (p : Address)
    (via : List TypingFrame) : typeAtVia language t (.fvar y) (sel :: p) via = none := by
  cases sel <;> cases p <;> rfl

theorem typeAtVia_lambda (t : TypeExpr) (h : Option String) (body : Pattern) (sel : Selector)
    (p : Address) (via : List TypingFrame) :
    typeAtVia language t (.lambda h body) (sel :: p) via = none := by
  cases sel <;> cases p <;> rfl

theorem typeAtVia_multiLambda (t : TypeExpr) (n : Nat) (hs : List String) (body : Pattern)
    (sel : Selector) (p : Address) (via : List TypingFrame) :
    typeAtVia language t (.multiLambda n hs body) (sel :: p) via = none := by
  cases sel <;> cases p <;> rfl

theorem typeAtVia_subst (t : TypeExpr) (body replacement : Pattern) (sel : Selector) (p : Address)
    (via : List TypingFrame) : typeAtVia language t (.subst body replacement) (sel :: p) via = none := by
  cases sel <;> cases p <;> rfl

theorem viaChecked_nil (free : FreeTypeContext) (bound : List TypeExpr) (t : TypeExpr) (a : Pattern) :
    viaChecked language free bound t a [] = some [] := by
  cases a <;> rfl

theorem viaChecked_bvar (free : FreeTypeContext) (bound : List TypeExpr) (t : TypeExpr) (n : Nat)
    (sel : Selector) (p : Address) : viaChecked language free bound t (.bvar n) (sel :: p) = none := by
  cases sel <;> cases p <;> rfl

theorem viaChecked_fvar (free : FreeTypeContext) (bound : List TypeExpr) (t : TypeExpr) (y : String)
    (sel : Selector) (p : Address) : viaChecked language free bound t (.fvar y) (sel :: p) = none := by
  cases sel <;> cases p <;> rfl

theorem viaChecked_lambda (free : FreeTypeContext) (bound : List TypeExpr) (t : TypeExpr)
    (h : Option String) (body : Pattern) (sel : Selector) (p : Address) :
    viaChecked language free bound t (.lambda h body) (sel :: p) = none := by
  cases sel <;> cases p <;> rfl

theorem viaChecked_multiLambda (free : FreeTypeContext) (bound : List TypeExpr) (t : TypeExpr)
    (n : Nat) (hs : List String) (body : Pattern) (sel : Selector) (p : Address) :
    viaChecked language free bound t (.multiLambda n hs body) (sel :: p) = none := by
  cases sel <;> cases p <;> rfl

theorem viaChecked_subst (free : FreeTypeContext) (bound : List TypeExpr) (t : TypeExpr)
    (body replacement : Pattern) (sel : Selector) (p : Address) :
    viaChecked language free bound t (.subst body replacement) (sel :: p) = none := by
  cases sel <;> cases p <;> rfl

theorem typeAt_nil (t : TypeExpr) (a : Pattern) : typeAt language t a [] = some t := by
  cases a <;> rfl

end Computation

/-! ## Opening at names keeps the shape -/

section Shape

open Mettapedia.OSLF.MeTTaIL.Substitution (openBVar)

theorem openNames_fvar (k : Nat) (xs : List String) (y : String) :
    openNames k xs (.fvar y) = .fvar y := by
  induction xs generalizing k with
  | nil => rfl
  | cons x rest ih => simp only [openNames, ih, openBVar]

theorem openNames_bvar (k : Nat) (xs : List String) (n : Nat) :
    openNames k xs (.bvar n) = .bvar n ∨ ∃ y, openNames k xs (.bvar n) = .fvar y := by
  induction xs generalizing k with
  | nil => exact .inl rfl
  | cons x rest ih =>
      rcases ih (k + 1) with same | ⟨y, opened⟩
      · simp only [openNames, same, openBVar]
        split
        · exact .inr ⟨x, rfl⟩
        · exact .inl rfl
      · exact .inr ⟨y, by simp only [openNames, opened, openBVar]⟩

theorem openNames_apply (k : Nat) (xs : List String) (c : String) (args : List Pattern) :
    openNames k xs (.apply c args) = .apply c (args.map (openNames k xs)) := by
  induction xs generalizing k with
  | nil => simp [openNames]
  | cons x rest ih => simp [openNames, ih, openBVar, List.map_map, Function.comp_def]

theorem openNames_collection (k : Nat) (xs : List String) (ct : CollType) (elems : List Pattern)
    (rest : Option String) :
    openNames k xs (.collection ct elems rest) = .collection ct (elems.map (openNames k xs)) rest := by
  induction xs generalizing k with
  | nil => simp [openNames]
  | cons x rest' ih => simp [openNames, ih, openBVar, List.map_map, Function.comp_def]

theorem openNames_lambda (k : Nat) (xs : List String) (h : Option String) (body : Pattern) :
    openNames k xs (.lambda h body) = .lambda h (openNames (k + 1) xs body) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x rest ih => simp only [openNames, ih, openBVar]

theorem openNames_multiLambda (k : Nat) (xs : List String) (n : Nat) (hs : List String)
    (body : Pattern) :
    openNames k xs (.multiLambda n hs body) = .multiLambda n hs (openNames (k + n) xs body) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x rest ih =>
      simp only [openNames, ih, openBVar]
      rw [Nat.add_right_comm]

theorem openNames_subst (k : Nat) (xs : List String) (body replacement : Pattern) :
    openNames k xs (.subst body replacement) =
      .subst (openNames (k + 1) xs body) (openNames k xs replacement) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x rest ih => simp only [openNames, ih, openBVar]

end Shape

theorem binderOf_openNames (k : Nat) (xs : List String) (b : Pattern) :
    binderOf (openNames k xs b) =
      (binderOf b).map fun nb => (nb.1, openNames (k + nb.1) xs nb.2) := by
  cases b with
  | bvar n =>
      rcases openNames_bvar k xs n with same | ⟨y, opened⟩
      · rw [same]; rfl
      · rw [opened]; rfl
  | fvar y => rw [openNames_fvar]; rfl
  | apply c args => rw [openNames_apply]; rfl
  | lambda h body => rw [openNames_lambda]; rfl
  | multiLambda n hs body => rw [openNames_multiLambda]; rfl
  | subst body replacement => rw [openNames_subst]; rfl
  | collection ct elems rest => rw [openNames_collection]; rfl

theorem binderFrame_openNames (domain : TypeExpr) (k : Nat) (xs : List String) (b : Pattern) :
    binderFrame domain (openNames k xs b) = binderFrame domain b := by
  cases b with
  | bvar n =>
      rcases openNames_bvar k xs n with same | ⟨y, opened⟩
      · rw [same]
      · rw [opened]; rfl
  | fvar y => rw [openNames_fvar]
  | apply c args => rw [openNames_apply]; rfl
  | lambda h body => rw [openNames_lambda]; rfl
  | multiLambda n hs body => rw [openNames_multiLambda]; rfl
  | subst body replacement => rw [openNames_subst]; rfl
  | collection ct elems rest => rw [openNames_collection]; rfl

theorem represents_openNames (parameter : TermParam) (k : Nat) (xs : List String) (a : Pattern) :
    MatchesParameterRepresentation parameter (openNames k xs a) ↔
      MatchesParameterRepresentation parameter a := by
  cases a with
  | bvar n =>
      rcases openNames_bvar k xs n with same | ⟨y, opened⟩
      · rw [same]
      · rw [opened]; cases parameter <;> simp [MatchesParameterRepresentation]
  | fvar y => rw [openNames_fvar]
  | apply c args => rw [openNames_apply]; cases parameter <;> simp [MatchesParameterRepresentation]
  | lambda h body => rw [openNames_lambda]; cases parameter <;> simp [MatchesParameterRepresentation]
  | multiLambda n hs body =>
      rw [openNames_multiLambda]; cases parameter <;> simp [MatchesParameterRepresentation]
  | subst body replacement =>
      rw [openNames_subst]; cases parameter <;> simp [MatchesParameterRepresentation]
  | collection ct elems rest =>
      rw [openNames_collection]; cases parameter <;> simp [MatchesParameterRepresentation]

theorem binder_fresh {b body : Pattern} {n : Nat} (binder : binderOf b = some (n, body)) :
    body.freeFvarNames = b.freeFvarNames := by
  rcases binderOf_eq_some binder with ⟨h, rfl, -⟩ | ⟨names, rfl⟩ <;> rfl

theorem binder_object {b body : Pattern} {n : Nat} (binder : binderOf b = some (n, body)) :
    isObjectPattern b = isObjectPattern body := by
  rcases binderOf_eq_some binder with ⟨h, rfl, -⟩ | ⟨names, rfl⟩ <;> rfl

theorem binderFrame_of_binderOf {b body : Pattern} {n : Nat} (binder : binderOf b = some (n, body))
    (domain : TypeExpr) : ∃ frame, binderFrame domain b = some frame := by
  rcases binderOf_eq_some binder with ⟨h, rfl, -⟩ | ⟨names, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem mem_freeFvarNamesList {x : Pattern} {name : String} {l : List Pattern} (member : x ∈ l)
    (inside : name ∈ x.freeFvarNames) : name ∈ Pattern.freeFvarNamesList l := by
  induction l with
  | nil => cases member
  | cons y l ih =>
      simp only [Pattern.freeFvarNamesList, List.mem_append]
      rcases List.mem_cons.mp member with rfl | member
      · exact .inl inside
      · exact .inr (ih member)

theorem fresh_member {names : List String} {x : Pattern} {l : List Pattern}
    (fresh : ∀ name ∈ names, name ∉ Pattern.freeFvarNamesList l) (member : x ∈ l) :
    ∀ name ∈ names, name ∉ x.freeFvarNames :=
  fun name inNames inside => fresh name inNames (mem_freeFvarNamesList member inside)

/-! ## The read type does not depend on the names a port is opened at -/

theorem declared_argument_map (language : LanguageDef.Source) (c : String) (args : List Pattern) (i : Nat)
    (f : Pattern → Pattern) :
    (FrameSet.declared language).argument () c (args.map f) i =
      (FrameSet.declared language).argument () c args i := by
  simp only [FrameSet.declared, List.length_map]

theorem declared_port_map (language : LanguageDef.Source) (c : String) (args : List Pattern) (i : Nat)
    (f : Pattern → Pattern) :
    (FrameSet.declared language).port () c (args.map f) i =
      (FrameSet.declared language).port () c args i := by
  simp only [FrameSet.declared, List.length_map]

/-- **Opening changes no read type.** -/
theorem typeAtVia_openNames (language : LanguageDef.Source) (xs : List String) :
    ∀ (p : Address) (via : List TypingFrame) (t : TypeExpr) (a : Pattern) (k : Nat),
      typeAtVia language t (openNames k xs a) p via = typeAtVia language t a p via := by
  intro p
  induction p with
  | nil =>
      intro via t a k
      cases via with
      | nil => rw [typeAtVia_nil_nil, typeAtVia_nil_nil]
      | cons frame via => rw [typeAtVia_nil_cons, typeAtVia_nil_cons]
  | cons sel p ih =>
      intro via t a k
      cases a with
      | bvar n =>
          rcases openNames_bvar k xs n with same | ⟨y, opened⟩
          · rw [same]
          · rw [opened, typeAtVia_fvar, typeAtVia_bvar]
      | fvar y => rw [openNames_fvar]
      | lambda h body => rw [openNames_lambda, typeAtVia_lambda, typeAtVia_lambda]
      | multiLambda n hs body =>
          rw [openNames_multiLambda, typeAtVia_multiLambda, typeAtVia_multiLambda]
      | subst body replacement => rw [openNames_subst, typeAtVia_subst, typeAtVia_subst]
      | apply c args =>
          rw [openNames_apply]
          cases sel with
          | argument i =>
              cases via with
              | nil => rfl
              | cons frame via =>
                  cases frame with
                  | application d j =>
                      simp only [typeAtVia, declared_argument_map, List.getElem?_map]
                      cases args[i]? <;> simp [ih]
                  | _ => rfl
          | port i =>
              cases via with
              | nil => rfl
              | cons frame via =>
                  cases frame with
                  | application d j =>
                      cases via with
                      | nil => rfl
                      | cons binder via =>
                          simp only [typeAtVia, declared_port_map, List.getElem?_map]
                          cases args[i]? with
                          | none => rfl
                          | some b =>
                              simp only [Option.map_some, Option.bind_some, binderOf_openNames,
                                binderFrame_openNames]
                              cases binderOf b <;> simp [ih]
                  | _ => rfl
          | _ => cases p <;> rfl
      | collection ct elems rest =>
          rw [openNames_collection]
          cases sel with
          | consume i =>
              cases via with
              | nil => rfl
              | cons frame via =>
                  simp only [typeAtVia, List.getElem?_map]
                  cases elems[i]? <;> simp [FrameSet.declared, ih]
          | keep i =>
              cases via with
              | nil => rfl
              | cons frame via =>
                  simp only [typeAtVia, List.getElem?_map]
                  cases elems[i]? <;> simp [FrameSet.declared, ih]
          | group codes =>
              cases p with
              | nil =>
                  cases via with
                  | nil => rfl
                  | cons frame via => cases via <;> rfl
              | cons q p => rfl
          | segment start len =>
              cases p with
              | nil =>
                  cases via with
                  | nil => rfl
                  | cons frame via => cases via <;> rfl
              | cons q p => rfl
          | _ => cases p <;> rfl

/-! ## Opening keeps the checked declarations

The checker reads a port's body in the bound context the binder extends; opening the body at fresh
distinct names reads it in the free context the names extend. Typing is the same in both
(`openContext_typed_iff`), the checker decides typing, and opening keeps every shape, so the checked
declarations are the same at every node. -/

section Opening

variable {language : LanguageDef.Source} {free : FreeTypeContext} (entries : List (String × TypeExpr))
  (distinct : (entries.map Prod.fst).Nodup)
include distinct

theorem arguments_open_iff {inner : List TypeExpr} {args : List Pattern} :
    ∀ {params : List TermParam}, (∀ name ∈ entries.map Prod.fst, name ∉ Pattern.freeFvarNamesList args) →
      (ArgumentsHaveTypes language (extend free entries) inner
          (args.map (openNames inner.length (entries.map Prod.fst))) params ↔
        ArgumentsHaveTypes language free (inner ++ contextSorts entries) args params) := by
  induction args with
  | nil =>
      intro params _
      cases params with
      | nil => exact ⟨fun _ => .nil, fun _ => .nil⟩
      | cons _ _ => exact ⟨fun typed => (nomatch typed), fun typed => (nomatch typed)⟩
  | cons arg args ih =>
      intro params fresh
      cases params with
      | nil => exact ⟨fun typed => (nomatch typed), fun typed => (nomatch typed)⟩
      | cons param params =>
          have freshArg : ∀ name ∈ entries.map Prod.fst, name ∉ arg.freeFvarNames :=
            fun name member inside => fresh name member (by
              simp only [Pattern.freeFvarNamesList, List.mem_append]; exact .inl inside)
          have rest := @ih params fun name member inside => fresh name member (by
            simp only [Pattern.freeFvarNamesList, List.mem_append]; exact .inr inside)
          constructor
          · intro typed
            cases typed with
            | cons represented expected argTyped restTyped =>
                exact .cons ((represents_openNames param _ _ arg).mp represented) expected
                  ((openContext_typed_iff entries distinct freshArg).mp argTyped) (rest.mp restTyped)
          · intro typed
            cases typed with
            | cons represented expected argTyped restTyped =>
                exact .cons ((represents_openNames param _ _ arg).mpr represented) expected
                  ((openContext_typed_iff entries distinct freshArg).mpr argTyped) (rest.mpr restTyped)

theorem elements_open_iff {inner : List TypeExpr} {element : TypeExpr} {elems : List Pattern} :
    (∀ name ∈ entries.map Prod.fst, name ∉ Pattern.freeFvarNamesList elems) →
      (ElementsHaveType language (extend free entries) inner
          (elems.map (openNames inner.length (entries.map Prod.fst))) element ↔
        ElementsHaveType language free (inner ++ contextSorts entries) elems element) := by
  induction elems with
  | nil => intro _; exact ⟨fun _ => .nil _ _, fun _ => .nil _ _⟩
  | cons x elems ih =>
      intro fresh
      have freshX : ∀ name ∈ entries.map Prod.fst, name ∉ x.freeFvarNames :=
        fun name member inside => fresh name member (by
          simp only [Pattern.freeFvarNamesList, List.mem_append]; exact .inl inside)
      have rest := ih fun name member inside => fresh name member (by
        simp only [Pattern.freeFvarNamesList, List.mem_append]; exact .inr inside)
      constructor
      · intro typed
        cases typed with
        | cons xTyped restTyped =>
            exact .cons ((openContext_typed_iff entries distinct freshX).mp xTyped) (rest.mp restTyped)
      · intro typed
        cases typed with
        | cons xTyped restTyped =>
            exact .cons ((openContext_typed_iff entries distinct freshX).mpr xTyped) (rest.mpr restTyped)

omit distinct in
theorem objects_open (inner : List TypeExpr) {l : List Pattern} (objects : isObjectPatternList l = true) :
    isObjectPatternList (l.map (openNames inner.length (entries.map Prod.fst))) = true :=
  objectList_iff.mpr fun y member => by
    obtain ⟨z, inside, rfl⟩ := List.mem_map.mp member
    exact (openNames_shape inner.length (entries.map Prod.fst) z).1.trans
      (objectList_iff.mp objects z inside)

theorem checkArguments_open {inner : List TypeExpr} {args : List Pattern}
    (fresh : ∀ name ∈ entries.map Prod.fst, name ∉ Pattern.freeFvarNamesList args)
    (objects : isObjectPatternList args = true) (params : List TermParam) :
    checkArgumentsHaveTypes language (extend free entries) inner
        (args.map (openNames inner.length (entries.map Prod.fst))) params =
      checkArgumentsHaveTypes language free (inner ++ contextSorts entries) args params := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro checked
    exact checkArgumentsHaveTypes_complete_of_objects
      ((arguments_open_iff entries distinct fresh).mp
        (checkArgumentsHaveTypes_sound_of (fun _ _ _ typed => checkHasType_sound typed) checked)) objects
  · intro checked
    exact checkArgumentsHaveTypes_complete_of_objects
      ((arguments_open_iff entries distinct fresh).mpr
        (checkArgumentsHaveTypes_sound_of (fun _ _ _ typed => checkHasType_sound typed) checked))
      (objects_open entries inner objects)

theorem checkElements_open {inner : List TypeExpr} {elems : List Pattern}
    (fresh : ∀ name ∈ entries.map Prod.fst, name ∉ Pattern.freeFvarNamesList elems)
    (objects : isObjectPatternList elems = true) (element : TypeExpr) :
    checkElementsHaveType language (extend free entries) inner
        (elems.map (openNames inner.length (entries.map Prod.fst))) element =
      checkElementsHaveType language free (inner ++ contextSorts entries) elems element := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro checked
    exact checkElementsHaveType_complete_of_objects
      ((elements_open_iff entries distinct fresh).mp (checkElementsHaveType_sound checked)) objects
  · intro checked
    exact checkElementsHaveType_complete_of_objects
      ((elements_open_iff entries distinct fresh).mpr (checkElementsHaveType_sound checked))
      (objects_open entries inner objects)

/-- **Opening keeps the checked declaration** of an application. -/
theorem checkedDeclaration_open {inner : List TypeExpr} {t : TypeExpr} {c : String}
    {args : List Pattern}
    (fresh : ∀ name ∈ entries.map Prod.fst, name ∉ Pattern.freeFvarNamesList args)
    (objects : isObjectPatternList args = true) :
    checkedDeclaration language (extend free entries) inner t c
        (args.map (openNames inner.length (entries.map Prod.fst))) =
      checkedDeclaration language free (inner ++ contextSorts entries) t c args := by
  simp only [checkedDeclaration, checkArguments_open entries distinct fresh objects]

/-- **Opening keeps the checked carrier** of a collection. -/
theorem checkedCarrier_open {inner : List TypeExpr} {t : TypeExpr} {ct : CollType}
    {elems : List Pattern}
    (fresh : ∀ name ∈ entries.map Prod.fst, name ∉ Pattern.freeFvarNamesList elems)
    (objects : isObjectPatternList elems = true) :
    checkedCarrier language (extend free entries) inner t ct
        (elems.map (openNames inner.length (entries.map Prod.fst))) =
      checkedCarrier language free (inner ++ contextSorts entries) t ct elems := by
  cases t with
  | base category => simp only [checkedCarrier, checkElements_open entries distinct fresh objects]
  | collection _ _ => rfl
  | arrow _ _ => rfl
  | multiBinder _ => rfl

/-- **Opening keeps the declarations a checked source term gives**, at every address. -/
theorem viaChecked_open (p : Address) :
    ∀ {inner : List TypeExpr} {t : TypeExpr} {a : Pattern},
      (∀ name ∈ entries.map Prod.fst, name ∉ a.freeFvarNames) → isObjectPattern a = true →
      viaChecked language (extend free entries) inner t
          (openNames inner.length (entries.map Prod.fst) a) p =
        viaChecked language free (inner ++ contextSorts entries) t a p := by
  induction p with
  | nil => intro inner t a _ _; rw [viaChecked_nil, viaChecked_nil]
  | cons sel p ih =>
      intro inner t a fresh object
      cases a with
      | bvar n =>
          rcases openNames_bvar inner.length (entries.map Prod.fst) n with same | ⟨y, opened⟩
          · rw [same, viaChecked_bvar, viaChecked_bvar]
          · rw [opened, viaChecked_fvar, viaChecked_bvar]
      | fvar y => rw [openNames_fvar, viaChecked_fvar, viaChecked_fvar]
      | lambda h body => rw [openNames_lambda, viaChecked_lambda, viaChecked_lambda]
      | multiLambda n hs body =>
          rw [openNames_multiLambda, viaChecked_multiLambda, viaChecked_multiLambda]
      | subst body replacement => rw [openNames_subst, viaChecked_subst, viaChecked_subst]
      | apply c args =>
          have freshArgs : ∀ name ∈ entries.map Prod.fst, name ∉ Pattern.freeFvarNamesList args :=
            fresh
          have objects : isObjectPatternList args = true := object
          rw [openNames_apply]
          cases sel with
          | argument i =>
              simp only [viaChecked, checkedDeclaration_open entries distinct freshArgs objects,
                List.getElem?_map]
              cases checkedDeclaration language free (inner ++ contextSorts entries) t c args with
              | none => rfl
              | some d =>
                  simp only [Option.bind_some]
                  cases argumentTypeAt language d i with
                  | none => rfl
                  | some type =>
                      simp only [Option.bind_some]
                      cases h : args[i]? with
                      | none => rfl
                      | some x =>
                          have inArgs := List.mem_of_getElem? h
                          simp only [Option.map_some, Option.bind_some]
                          rw [ih (fresh_member freshArgs inArgs) (objectList_iff.mp objects x inArgs)]
          | port i =>
              simp only [viaChecked, checkedDeclaration_open entries distinct freshArgs objects,
                List.getElem?_map]
              cases checkedDeclaration language free (inner ++ contextSorts entries) t c args with
              | none => rfl
              | some d =>
                  simp only [Option.bind_some]
                  cases portTypesAt language d i with
                  | none => rfl
                  | some sorts =>
                      simp only [Option.bind_some]
                      cases h : args[i]? with
                      | none => rfl
                      | some b =>
                          have inArgs := List.mem_of_getElem? h
                          simp only [Option.map_some, Option.bind_some, binderOf_openNames,
                            binderFrame_openNames]
                          cases hb : binderOf b with
                          | none => rfl
                          | some nb =>
                              obtain ⟨n, body⟩ := nb
                              simp only [Option.map_some, Option.bind_some]
                              cases binderFrame sorts.1 b with
                              | none => rfl
                              | some binder =>
                                  simp only [Option.bind_some]
                                  have depth : inner.length + n =
                                      (List.replicate n sorts.1 ++ inner).length := by
                                    simp only [List.length_append, List.length_replicate]
                                    omega
                                  have freshBody : ∀ name ∈ entries.map Prod.fst,
                                      name ∉ body.freeFvarNames := fun name member inside =>
                                    fresh_member freshArgs inArgs name member (binder_fresh hb ▸ inside)
                                  have objectBody : isObjectPattern body = true :=
                                    (binder_object hb).symm.trans (objectList_iff.mp objects b inArgs)
                                  rw [depth, ih freshBody objectBody, List.append_assoc]
          | _ => cases p <;> rfl
      | collection ct elems rest =>
          have freshElems : ∀ name ∈ entries.map Prod.fst,
              name ∉ Pattern.freeFvarNamesList elems :=
            fun name member inside => fresh name member (List.mem_append_left _ inside)
          have objects : isObjectPatternList elems = true := by
            simp only [isObjectPattern, Bool.and_eq_true] at object
            exact object.2
          rw [openNames_collection]
          cases sel with
          | consume i =>
              simp only [viaChecked, checkedCarrier_open entries distinct freshElems objects,
                List.getElem?_map]
              cases checkedCarrier language free (inner ++ contextSorts entries) t ct elems with
              | none => rfl
              | some frame =>
                  simp only [Option.bind_some]
                  cases CollectionCarrier.elementType? language.terms ct t frame with
                  | none => rfl
                  | some element =>
                      simp only [Option.bind_some]
                      cases h : elems[i]? with
                      | none => rfl
                      | some x =>
                          have inElems := List.mem_of_getElem? h
                          simp only [Option.map_some, Option.bind_some]
                          rw [ih (fresh_member freshElems inElems)
                            (objectList_iff.mp objects x inElems)]
          | keep i =>
              simp only [viaChecked, checkedCarrier_open entries distinct freshElems objects,
                List.getElem?_map]
              cases checkedCarrier language free (inner ++ contextSorts entries) t .hashSet elems with
              | none => rfl
              | some frame =>
                  simp only [Option.bind_some]
                  cases CollectionCarrier.elementType? language.terms .hashSet t frame with
                  | none => rfl
                  | some element =>
                      simp only [Option.bind_some]
                      cases h : elems[i]? with
                      | none => rfl
                      | some x =>
                          have inElems := List.mem_of_getElem? h
                          simp only [Option.map_some, Option.bind_some]
                          rw [ih (fresh_member freshElems inElems)
                            (objectList_iff.mp objects x inElems)]
          | group codes =>
              cases p with
              | nil => simp only [viaChecked, checkedCarrier_open entries distinct freshElems objects]
              | cons q p => rfl
          | segment start len =>
              cases p with
              | nil => simp only [viaChecked, checkedCarrier_open entries distinct freshElems objects]
              | cons q p => rfl
          | _ => cases p <;> rfl

end Opening

/-! ## At the root, the checked guards are the checked declarations -/

theorem checkedRule_eq_declaration (language : LanguageDef.Source) (s : Index) (c : String)
    (args : List Pattern) :
    checkedRule language s c args =
      (checkedDeclaration language s.1 [] s.2 c args).bind (language.terms[·]?) :=
  List.find?_eq_bind_findIdx?_getElem?

theorem elementType_authored {language : LanguageDef.Source} {d : Nat} {rule : GrammarRule}
    {ct : CollType} (at' : language.terms[d]? = some rule) :
    CollectionCarrier.elementType? language.terms ct (.base rule.category) (.authoredCollection d) =
      bareElement? ct rule := by
  cases bare : bareElement? ct rule with
  | some e =>
      obtain ⟨name, shape⟩ := bareElement?_eq_some bare
      exact CollectionCarrier.elementType?_eq_some_iff.mpr ⟨rule, name, at', rfl, shape⟩
  | none =>
      cases found : CollectionCarrier.elementType? language.terms ct (.base rule.category)
          (.authoredCollection d) with
      | none => rfl
      | some e =>
          obtain ⟨rule', name, at'', -, shape⟩ := CollectionCarrier.elementType?_eq_some_iff.mp found
          rw [at'] at at''
          cases at''
          simp [bareElement?, shape] at bare

theorem elementSortChecked_eq_carrier (language : LanguageDef.Source) (s : Index) (ct : CollType)
    (elems : List Pattern) :
    elementSortChecked language s ct elems =
      (checkedCarrier language s.1 [] s.2 ct elems).bind fun frame =>
        (CollectionCarrier.elementType? language.terms ct s.2 frame).map (s.1, ·) := by
  obtain ⟨free, t⟩ := s
  cases t with
  | collection ct' element =>
      by_cases same : ct' = ct
      · subst same
        simp [elementSortChecked, checkedCarrier, CollectionCarrier.elementType?]
      · simp [elementSortChecked, checkedCarrier, same]
  | base category =>
      have key : ∀ pred : GrammarRule → Bool, (∀ rule, pred rule = true → rule.category = category) →
          ((language.terms.find? pred).bind fun rule => (bareElement? ct rule).map (free, ·)) =
            ((language.terms.findIdx? pred).map TypingFrame.authoredCollection).bind fun frame =>
              (CollectionCarrier.elementType? language.terms ct (.base category) frame).map
                (free, ·) := by
        intro pred categoryOf
        rw [List.find?_eq_bind_findIdx?_getElem?]
        cases h : language.terms.findIdx? pred with
        | none => rfl
        | some d =>
            obtain ⟨lt, holds, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
            have at' : language.terms[d]? = some language.terms[d] := List.getElem?_eq_getElem lt
            simp only [Option.bind_some, Option.map_some, at']
            rw [← categoryOf _ holds, elementType_authored at']
      simp only [elementSortChecked, elementRuleChecked, checkedCarrier]
      exact key _ fun rule holds => by
        simp only [Bool.and_eq_true, beq_iff_eq] at holds
        exact holds.1
  | arrow _ _ => rfl
  | multiBinder _ => rfl

theorem cutSortChecked_unit {language : LanguageDef.Source} {s s' : Index} {ct : CollType}
    {elems : List Pattern} {unit unit' : Option String}
    (h : cutSortChecked language s ct elems unit = some (unit', s')) : unit' = unit := by
  unfold cutSortChecked at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

theorem framesChecked_group_declared {language : LanguageDef.Source} {s s' : Index} {ct : CollType}
    {elems : List Pattern} {rest unit : Option String}
    (frame : (framesChecked language).group s ct elems rest = some (unit, s')) :
    (FrameSet.declared language).group () ct elems rest = some (unit, ()) := by
  obtain ⟨cut, declared, sort⟩ := Option.bind_eq_some_iff.mp frame
  obtain ⟨u, ⟨⟩⟩ := cut
  have sameUnit : unit = u := cutSortChecked_unit sort
  rw [declared, sameUnit]

theorem unitFormedAt_context (language : LanguageDef.Source) (free free' : FreeTypeContext) (t : TypeExpr)
    (unit : Option String) : unitFormedAt language (free, t) unit = unitFormedAt language (free', t) unit := by
  cases unit <;> rfl

/-! ## The kind-level cut unit is an erasure

An untyped collection literal names no carrier, so a cut unit read from the collection's kind alone is
an erasure of the carrier's own unit. The declared laws grant a kind's cuts only when the kind has a
single bare carrier, which flattens (`cutUnit_eq_some`). There the erasure agrees with the carrier
(`carrierUnit_of_cutUnit`); where two carriers share a kind it refuses (`cutUnit_refuses`), though each
flattening carrier has its own unit. -/

open Mettapedia.OSLF.MeTTaIL.CollectionLaws (bareKind)

/-- **The kind-level cut unit**: a kind's cuts are declared only when its elements are frames and it
has exactly one bare carrier, which flattens; the unit is that carrier's. -/
theorem cutUnit_eq_some {language : LanguageDef.Source} {ct : CollType} {unit : Option String}
    (h : FrameSet.cutUnit language ct = some unit) :
    language.rewrites.any (FrameSet.elementRule · ct) = true ∧
      ∃ rule, language.terms.filter (fun rule => bareKind rule == some ct) = [rule] ∧
        ruleUnit rule = some unit := by
  unfold FrameSet.cutUnit at h
  split at h
  · rename_i frames
    refine ⟨frames, ?_⟩
    obtain ⟨law, found, rfl⟩ := Option.map_eq_some_iff.mp h
    have kind := List.find?_some found
    have member := List.mem_of_find?_eq_some found
    simp only [Mettapedia.OSLF.MeTTaIL.CollectionLaws.declared, List.mem_filterMap] at member
    obtain ⟨kind', -, made⟩ := member
    split at made
    · rename_i rule single
      cases algebra : rule.algebra? with
      | none => rw [algebra] at made; cases made
      | some algebra' =>
          rw [algebra] at made
          simp only at made
          split at made
          · rename_i flat
            cases made
            simp only [decide_eq_true_eq] at kind
            subst kind
            exact ⟨rule, single, by simp [ruleUnit, algebra, flat]⟩
          · cases made
    · cases made
  · cases h

/-- **Where the erasure grants a cut, it is the carrier's**: the kind's one bare carrier declares the
kind's unit. -/
theorem carrierUnit_of_cutUnit {language : LanguageDef.Source} {ct : CollType} {unit : Option String}
    {d : Nat} {rule : GrammarRule} (cut : FrameSet.cutUnit language ct = some unit)
    (at' : language.terms[d]? = some rule) (kind : bareKind rule = some ct) :
    carrierUnit language (.authoredCollection d) = some unit := by
  obtain ⟨-, single, singleEq, unitIs⟩ := cutUnit_eq_some cut
  have inFilter : rule ∈ language.terms.filter (fun rule => bareKind rule == some ct) :=
    List.mem_filter.mpr ⟨List.mem_of_getElem? at', by simp [kind]⟩
  rw [singleEq, List.mem_singleton] at inFilter
  subst inFilter
  simp only [carrierUnit, at', Option.bind_some]
  exact unitIs

/-- **The erasure refuses when two carriers share a kind**, whatever their units: a bare literal of
the kind does not say which carrier it is. -/
theorem cutUnit_refuses {language : LanguageDef.Source} {ct : CollType} {rule₁ rule₂ : GrammarRule}
    (member₁ : rule₁ ∈ language.terms) (member₂ : rule₂ ∈ language.terms)
    (kind₁ : bareKind rule₁ = some ct) (kind₂ : bareKind rule₂ = some ct) (distinct : rule₁ ≠ rule₂) :
    FrameSet.cutUnit language ct = none := by
  cases cut : FrameSet.cutUnit language ct with
  | none => rfl
  | some unit =>
      obtain ⟨-, single, singleEq, -⟩ := cutUnit_eq_some cut
      have in₁ : rule₁ ∈ language.terms.filter (fun rule => bareKind rule == some ct) :=
        List.mem_filter.mpr ⟨member₁, by simp [kind₁]⟩
      have in₂ : rule₂ ∈ language.terms.filter (fun rule => bareKind rule == some ct) :=
        List.mem_filter.mpr ⟨member₂, by simp [kind₂]⟩
      rw [singleEq, List.mem_singleton] at in₁ in₂
      exact absurd (in₁.trans in₂.symm) distinct

/-- **The erasure is exact** when every flattening carrier's unit is its kind's declared cut unit. -/
def ErasureExact (language : LanguageDef.Source) : Prop :=
  ∀ {d : Nat} {rule : GrammarRule} {ct : CollType} {unit : Option String},
    language.terms[d]? = some rule → bareKind rule = some ct →
      carrierUnit language (.authoredCollection d) = some unit →
      language.rewrites.any (FrameSet.elementRule · ct) = true → FrameSet.cutUnit language ct = some unit

/-- **Deciding exactness**: every flattening bare carrier whose kind's elements are frames has its
kind's declared unit. -/
def erasureExactCheck (language : LanguageDef.Source) : Bool :=
  language.terms.all fun rule =>
    match bareKind rule, ruleUnit rule with
    | some ct, some unit =>
        !(language.rewrites.any (FrameSet.elementRule · ct)) || FrameSet.cutUnit language ct == some unit
    | _, _ => true

/-- **Exactness of the erasure is decided by its check.** -/
theorem erasureExact_iff (language : LanguageDef.Source) :
    ErasureExact language ↔ erasureExactCheck language = true := by
  constructor
  · intro exactness
    refine List.all_eq_true.mpr fun rule member => ?_
    obtain ⟨d, at'⟩ := List.mem_iff_getElem?.mp member
    cases kind : bareKind rule with
    | none => simp
    | some ct =>
        cases unitOf : ruleUnit rule with
        | none => simp
        | some unit =>
            cases frames : language.rewrites.any (FrameSet.elementRule · ct) with
            | false => simp [frames]
            | true =>
                have cut := exactness at' kind
                  (show carrierUnit language (.authoredCollection d) = some unit by
                    simp [carrierUnit, at', unitOf]) frames
                simp [frames, cut]
  · intro checked d rule ct unit at' kind unitOf frames
    have holds := List.all_eq_true.mp checked rule (List.mem_of_getElem? at')
    have unitRule : ruleUnit rule = some unit := by simpa [carrierUnit, at'] using unitOf
    simpa [kind, unitRule, frames] using holds

instance (language : LanguageDef.Source) : Decidable (ErasureExact language) :=
  decidable_of_iff _ (erasureExact_iff language).symm

/-- The carrier a collection's element type is read from, at a base sort, is a bare constructor. -/
theorem carrier_kind {language : LanguageDef.Source} {ct : CollType} {category : String}
    {frame : TypingFrame} {element : TypeExpr}
    (h : CollectionCarrier.elementType? language.terms ct (.base category) frame = some element) :
    ∃ d rule name, frame = .authoredCollection d ∧ language.terms[d]? = some rule ∧
      rule.category = category ∧ rule.bareParams = [.simple name (.collection ct element)] := by
  have declares := CollectionCarrier.elementType?_eq_some_iff.mp h
  cases frame with
  | directCollection actual =>
      obtain ⟨-, sort⟩ := declares
      cases sort
  | authoredCollection d =>
      obtain ⟨rule, name, at', sort, shape⟩ := declares
      exact ⟨d, rule, name, rfl, at', (TypeExpr.base.inj sort).symm, shape⟩
  | application _ _ => exact declares.elim
  | lambda _ => exact declares.elim
  | multiLambda _ _ => exact declares.elim

/-! ## The witness reads the checked holes, with no determinism -/

/-- A port's hole, read past fresh names, is read in the bound context the binder extends. -/
theorem port_reading {language : LanguageDef.Source} {free : FreeTypeContext} {domain codomain : TypeExpr}
    {body : Pattern} {n : Nat} {p : Address} {t : TypeExpr} {xs : List String}
    (length : xs.length = n) (nodup : xs.Nodup) (fresh : ∀ name ∈ xs, name ∉ body.freeFvarNames)
    (object : isObjectPattern body = true)
    (read : ∃ via, viaChecked language (extend free (xs.map fun name => (name, domain))) [] codomain
        (openNames 0 xs body) p = some via ∧
      typeAtVia language codomain (openNames 0 xs body) p via = some t) :
    ∃ via, viaChecked language free (List.replicate n domain) codomain body p = some via ∧
      typeAtVia language codomain body p via = some t := by
  obtain ⟨via, readVia, readType⟩ := read
  have opening := viaChecked_open (language := language) (free := free)
    (xs.map fun name => (name, domain)) (by rw [entries_names]; exact nodup) p (inner := [])
    (t := codomain) (a := body) (by rw [entries_names]; exact fresh) object
  rw [entries_names, List.length_nil, List.nil_append, entries_sorts length] at opening
  rw [opening] at readVia
  rw [typeAtVia_openNames] at readType
  exact ⟨via, readVia, readType⟩

/-- **The witness reads the checked holes.** Along every hole of an address over the checked
frames, the declarations a checked source term gives are defined, and the type read from them is the
hole's type. No determinism. -/
theorem typeAtVia_of_holeAt {language : LanguageDef.Source} {s : Index} {a : Pattern} {p : Address}
    {t : TypeExpr} (hole : HoleAt language (framesChecked language) s a p t) :
    isObjectPattern a = true →
      ∃ via, viaChecked language s.1 [] s.2 a p = some via ∧
        typeAtVia language s.2 a p via = some t := by
  induction hole with
  | here _ => exact fun _ => ⟨[], viaChecked_nil .., typeAtVia_nil_nil ..⟩
  | @argument s s' c args i x p t frame at' _ ih =>
      intro object
      obtain ⟨u, declared, -⟩ := Option.bind_eq_some_iff.mp frame
      obtain ⟨rule, name, type, found, param, rfl⟩ := framesChecked_argument frame
      obtain ⟨-, label, category, -, -⟩ := checkedRule_spec found
      obtain ⟨d, decl, at''⟩ :=
        Option.bind_eq_some_iff.mp ((checkedRule_eq_declaration language s c args).symm.trans found)
      have objects : isObjectPatternList args = true := object
      obtain ⟨via, readVia, readType⟩ := ih (objectList_iff.mp objects x (List.mem_of_getElem? at'))
      simp only at readVia readType
      refine ⟨.application d i :: via, ?_, ?_⟩
      · simp only [viaChecked, decl, Option.bind_some, argumentTypeAt, at'', param, at', readVia,
          Option.map_some]
      · simp [typeAtVia, declaresAt, at'', label, category, declared, argumentTypeAt, param, at',
          readType]
  | @port s opened c args i b n body p t avoid frame at' binder _ ih =>
      intro object
      obtain ⟨u, declared, -⟩ := Option.bind_eq_some_iff.mp frame
      obtain ⟨rule, parameter, domain, codomain, found, selected, sorts, rfl⟩ := framesChecked_port frame
      obtain ⟨-, label, category, -, -⟩ := checkedRule_spec found
      obtain ⟨d, decl, at''⟩ :=
        Option.bind_eq_some_iff.mp ((checkedRule_eq_declaration language s c args).symm.trans found)
      have objects : isObjectPatternList args = true := object
      have objectBody : isObjectPattern body = true :=
        (binder_object binder).symm.trans (objectList_iff.mp objects b (List.mem_of_getElem? at'))
      obtain ⟨xs, length, nodup, fresh⟩ := exists_fresh_names n (avoid ++ body.freeFvarNames)
      have read := ih xs length nodup
        (fun name member inside => fresh name member (List.mem_append_left _ inside))
        ((openNames_shape 0 xs body).1.trans objectBody)
      obtain ⟨via, readVia, readType⟩ := port_reading length nodup
        (fun name member inside => fresh name member (List.mem_append_right _ inside)) objectBody read
      obtain ⟨binderFrameB, binderFrameEq⟩ := binderFrame_of_binderOf binder domain
      have portTypes : portTypesAt language d i = some (domain, codomain) := by
        simp [portTypesAt, at'', selected, sorts]
      refine ⟨.application d i :: binderFrameB :: via, ?_, ?_⟩
      · simp only [viaChecked, decl, Option.bind_some, portTypes, at', binder, binderFrameEq,
          List.append_nil, readVia, Option.map_some]
      · simp [typeAtVia, declaresAt, at'', label, category, declared, portTypes, at', binder,
          binderFrameEq, readType]
  | @consume s s' ct elems rest i x p t frame at' _ ih =>
      intro object
      obtain ⟨u, declared, sort⟩ := Option.bind_eq_some_iff.mp frame
      have sort' : elementSortChecked language s _ elems = some s' := sort
      rw [elementSortChecked_eq_carrier] at sort'
      obtain ⟨carrier, carrierFound, elementRead⟩ := Option.bind_eq_some_iff.mp sort'
      obtain ⟨element, elementFound, rfl⟩ := Option.map_eq_some_iff.mp elementRead
      have objects : isObjectPatternList elems = true := by
        simp only [isObjectPattern, Bool.and_eq_true] at object
        exact object.2
      obtain ⟨via, readVia, readType⟩ := ih (objectList_iff.mp objects x (List.mem_of_getElem? at'))
      simp only at readVia readType
      refine ⟨carrier :: via, ?_, ?_⟩
      · simp only [viaChecked, carrierFound, Option.bind_some, elementFound, at', readVia,
          Option.map_some]
      · simp [typeAtVia, declared, elementFound, at', readType]
  | @keep s s' elems rest i x p t frame at' _ ih =>
      intro object
      obtain ⟨u, declared, sort⟩ := Option.bind_eq_some_iff.mp frame
      have sort' : elementSortChecked language s _ elems = some s' := sort
      rw [elementSortChecked_eq_carrier] at sort'
      obtain ⟨carrier, carrierFound, elementRead⟩ := Option.bind_eq_some_iff.mp sort'
      obtain ⟨element, elementFound, rfl⟩ := Option.map_eq_some_iff.mp elementRead
      have objects : isObjectPatternList elems = true := by
        simp only [isObjectPattern, Bool.and_eq_true] at object
        exact object.2
      obtain ⟨via, readVia, readType⟩ := ih (objectList_iff.mp objects x (List.mem_of_getElem? at'))
      simp only at readVia readType
      refine ⟨carrier :: via, ?_, ?_⟩
      · simp only [viaChecked, carrierFound, Option.bind_some, elementFound, at', readVia,
          Option.map_some]
      · simp [typeAtVia, declared, elementFound, at', readType]
  | @group s s' ct elems rest unit codes frame formed =>
      intro _
      obtain ⟨same, ⟨category, sort, -⟩, elementOk, unitOk⟩ := framesChecked_group frame
      have cutUnitSome := cutUnit_of_declared (framesChecked_group_declared frame)
      obtain ⟨framesOk, -⟩ := cutUnit_eq_some cutUnitSome
      rw [elementSortChecked_eq_carrier] at elementOk
      obtain ⟨carrier, carrierFound, elementRead⟩ := Option.bind_eq_some_iff.mp elementOk
      obtain ⟨element, elementFound, sameElement⟩ := Option.map_eq_some_iff.mp elementRead
      have elementIs : element = s.2 := congrArg Prod.snd sameElement
      have elementBase := elementFound
      rw [sort] at elementBase
      obtain ⟨d, rule, name, rfl, at', -, shape⟩ := carrier_kind elementBase
      have unitIs : carrierUnit language (.authoredCollection d) = some unit :=
        carrierUnit_of_cutUnit cutUnitSome at' (by simp [bareKind, shape])
      have unitEmpty : unitFormedAt language (FreeTypeContext.empty, s.2) unit = true := by
        rw [unitFormedAt_context language FreeTypeContext.empty s.1 s.2 unit]
        exact unitOk
      rw [same]
      refine ⟨[.authoredCollection d], ?_, ?_⟩
      · simp [viaChecked, carrierFound]
      · simp [typeAtVia, framesOk, unitIs, elementFound, elementIs, unitEmpty]
  | @segment s s' elems rest unit start len frame formed =>
      intro _
      obtain ⟨same, ⟨category, sort, -⟩, elementOk, unitOk⟩ := framesChecked_group frame
      have cutUnitSome := cutUnit_of_declared (framesChecked_group_declared frame)
      obtain ⟨framesOk, -⟩ := cutUnit_eq_some cutUnitSome
      rw [elementSortChecked_eq_carrier] at elementOk
      obtain ⟨carrier, carrierFound, elementRead⟩ := Option.bind_eq_some_iff.mp elementOk
      obtain ⟨element, elementFound, sameElement⟩ := Option.map_eq_some_iff.mp elementRead
      have elementIs : element = s.2 := congrArg Prod.snd sameElement
      have elementBase := elementFound
      rw [sort] at elementBase
      obtain ⟨d, rule, name, rfl, at', -, shape⟩ := carrier_kind elementBase
      have unitIs : carrierUnit language (.authoredCollection d) = some unit :=
        carrierUnit_of_cutUnit cutUnitSome at' (by simp [bareKind, shape])
      have unitEmpty : unitFormedAt language (FreeTypeContext.empty, s.2) unit = true := by
        rw [unitFormedAt_context language FreeTypeContext.empty s.1 s.2 unit]
        exact unitOk
      rw [same]
      refine ⟨[.authoredCollection d], ?_, ?_⟩
      · simp [viaChecked, carrierFound]
      · simp [typeAtVia, framesOk, unitIs, elementFound, elementIs, unitEmpty]

/-- The checked holes at a port have one type, whatever fresh names open it. -/
theorem port_hole_unique {language : LanguageDef.Source} {free : FreeTypeContext}
    {domain codomain : TypeExpr} {body : Pattern} {n : Nat} {p : Address} {t t' : TypeExpr}
    {xs ys : List String} (lengthX : xs.length = n) (nodupX : xs.Nodup)
    (freshX : ∀ name ∈ xs, name ∉ body.freeFvarNames) (lengthY : ys.length = n) (nodupY : ys.Nodup)
    (freshY : ∀ name ∈ ys, name ∉ body.freeFvarNames) (object : isObjectPattern body = true)
    (holeX : HoleAt language (framesChecked language)
      (extend free (xs.map fun name => (name, domain)), codomain) (openNames 0 xs body) p t)
    (holeY : HoleAt language (framesChecked language)
      (extend free (ys.map fun name => (name, domain)), codomain) (openNames 0 ys body) p t') :
    t = t' := by
  obtain ⟨via, readVia, readType⟩ := port_reading lengthX nodupX freshX object
    (typeAtVia_of_holeAt holeX ((openNames_shape 0 xs body).1.trans object))
  obtain ⟨via', readVia', readType'⟩ := port_reading lengthY nodupY freshY object
    (typeAtVia_of_holeAt holeY ((openNames_shape 0 ys body).1.trans object))
  rw [readVia] at readVia'
  cases readVia'
  rw [readType] at readType'
  cases readType'
  rfl

section

variable {language : LanguageDef.Source} (check : declaredSortedCheck language = true)
include check

/-- **Every firing has checked holes**, at one base type. No determinism. -/
theorem holeAt_of_framedAt_checked {root : Pattern → Pattern → Prop} {a b : Pattern} {p : Address}
    (step : FramedAt (FrameSet.declared language) root a p b) :
    ∀ {s : Index}, BaseSort s → Formed language s a →
      ∃ t, HoleAt language (framesChecked language) s a p t ∧ isBase t = true := by
  induction step with
  | root _ =>
      intro s base formed
      obtain ⟨category, sort⟩ := base
      exact ⟨s.2, .here formed, by simp [sort, isBase]⟩
  | argument frame at' _ ih =>
      intro s base formed
      obtain ⟨s', sorted, base'⟩ := argument_sorted_checked check formed frame at'
      obtain ⟨t, hole, baseT⟩ := ih base' (argument_content_checked formed sorted at')
      exact ⟨t, .argument sorted at' hole, baseT⟩
  | @port c args i b n body body' p opened₀ avoid frame at' binder _ ih =>
      intro s base formed
      obtain ⟨opened, sorted, base'⟩ := port_sorted_checked check formed frame at'
      obtain ⟨avoid', bodies⟩ := port_content_checked formed sorted at' binder
      have objects : isObjectPatternList args = true := formed.2.2.1
      have objectBody : isObjectPattern body = true :=
        (binder_object binder).symm.trans (objectList_iff.mp objects b (List.mem_of_getElem? at'))
      have holes : ∀ xs : List String, xs.length = n → xs.Nodup →
          (∀ name ∈ xs, name ∉ avoid ++ avoid' ++ body.freeFvarNames) →
          ∃ t, HoleAt language (framesChecked language) (opened xs) (openNames 0 xs body) p t ∧
            isBase t = true :=
        fun xs length nodup fresh =>
          ih xs length nodup
            (fun name member inside =>
              fresh name member (List.mem_append_left _ (List.mem_append_left _ inside)))
            (base' xs) (bodies xs length nodup fun name member inside =>
              fresh name member (List.mem_append_left _ (List.mem_append_right _ inside)))
      obtain ⟨xs₀, length₀, nodup₀, fresh₀⟩ := exists_fresh_names n (avoid ++ avoid' ++ body.freeFvarNames)
      obtain ⟨t, hole₀, baseT⟩ := holes xs₀ length₀ nodup₀ fresh₀
      refine ⟨t, .port (avoid ++ avoid' ++ body.freeFvarNames) sorted at' binder
        fun xs length nodup fresh => ?_, baseT⟩
      obtain ⟨t', hole, -⟩ := holes xs length nodup fresh
      obtain ⟨rule, parameter, domain, codomain, -, -, -, rfl⟩ := framesChecked_port sorted
      have same := port_hole_unique length nodup
        (fun name member inside => fresh name member (List.mem_append_right _ inside))
        length₀ nodup₀ (fun name member inside => fresh₀ name member (List.mem_append_right _ inside))
        objectBody hole hole₀
      rw [same] at hole
      exact hole
  | @consume ct elems rest i x y p frame at' _ ih =>
      intro s base formed
      obtain ⟨s', sorted, base'⟩ := element_sorted_checked check formed base
      have frame' : (framesChecked language).element s ct elems rest i = some s' := by
        show ((FrameSet.declared language).element () ct elems rest i).bind
          (fun _ => elementSortChecked language s ct elems) = some s'
        rw [frame]
        exact sorted
      obtain ⟨t, hole, baseT⟩ := ih base' (element_content_checked formed frame' at')
      exact ⟨t, .consume frame' at' hole, baseT⟩
  | @keep elems rest i x y p frame at' _ ih =>
      intro s base formed
      obtain ⟨s', sorted, base'⟩ := element_sorted_checked check formed base
      have frame' : (framesChecked language).element s .hashSet elems rest i = some s' := by
        show ((FrameSet.declared language).element () .hashSet elems rest i).bind
          (fun _ => elementSortChecked language s .hashSet elems) = some s'
        rw [frame]
        exact sorted
      obtain ⟨t, hole, baseT⟩ := ih base' (element_content_checked formed frame' at')
      exact ⟨t, .keep frame' at' hole, baseT⟩
  | group frame _ _ _ =>
      intro s base formed
      obtain ⟨category, sort⟩ := base
      exact ⟨s.2, .group (cut_sorted_checked check formed ⟨category, sort⟩ frame) formed,
        by simp [sort, isBase]⟩
  | segment frame _ _ =>
      intro s base formed
      obtain ⟨category, sort⟩ := base
      exact ⟨s.2, .segment (cut_sorted_checked check formed ⟨category, sort⟩ frame) formed,
        by simp [sort, isBase]⟩

/-- **The engine's witness reads the firing's holes.** Along every firing of a term formed at a base
sort, the declarations the checked source term gives are defined, and the type read from them is a
base type, the type of the firing's holes over the checked frames. No determinism. -/
theorem typeAtVia_of_framedAt {root : Pattern → Pattern → Prop} {a b : Pattern} {p : Address}
    (step : FramedAt (FrameSet.declared language) root a p b) {s : Index} (base : BaseSort s)
    (formed : Formed language s a) :
    ∃ via t, viaChecked language s.1 [] s.2 a p = some via ∧
      typeAtVia language s.2 a p via = some t ∧ isBase t = true ∧
      HoleAt language (framesChecked language) s a p t := by
  obtain ⟨t, hole, baseT⟩ := holeAt_of_framedAt_checked check step base formed
  obtain ⟨via, readVia, readType⟩ := typeAtVia_of_holeAt hole formed.2.2.1
  exact ⟨via, t, readVia, readType, baseT, hole⟩

end

/-! ## Under determinism, every witness reads the head-only type -/

theorem reads_none {α : Type} {x : Option α} {y : α} (read : x = some y) (none : x = .none) : False := by
  rw [none] at read
  cases read

theorem argumentTypeAt_eq_some {language : LanguageDef.Source} {d i : Nat} {type : TypeExpr}
    (h : argumentTypeAt language d i = some type) :
    ∃ rule name, language.terms[d]? = some rule ∧ rule.params[i]? = some (.simple name type) := by
  obtain ⟨rule, at', param⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨rule, ?_⟩
  split at param
  · rename_i name type' selected
    cases param
    exact ⟨name, at', selected⟩
  · cases param

theorem portTypesAt_eq_some {language : LanguageDef.Source} {d i : Nat} {sorts : TypeExpr × TypeExpr}
    (h : portTypesAt language d i = some sorts) :
    ∃ rule parameter, language.terms[d]? = some rule ∧ rule.params[i]? = some parameter ∧
      binderSorts parameter = some sorts := by
  obtain ⟨rule, at', sorted⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨parameter, selected, sorts'⟩ := Option.bind_eq_some_iff.mp sorted
  exact ⟨rule, parameter, at', selected, sorts'⟩

theorem declaresAt_spec {language : LanguageDef.Source} {d : Nat} {c : String} {t : TypeExpr}
    (h : declaresAt language d c t = true) :
    ∃ rule, language.terms[d]? = some rule ∧ rule.label = c ∧ t = .base rule.category := by
  unfold declaresAt at h
  cases at' : language.terms[d]? with
  | none => rw [at'] at h; cases h
  | some rule =>
      rw [at'] at h
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨rule, rfl, h.1, h.2⟩

theorem elementSort_of_elementType {language : LanguageDef.Source}
    (choice : CollectionChoiceDeterministic language) {s : Index} {ct : CollType}
    {frame : TypingFrame} {element : TypeExpr}
    (h : CollectionCarrier.elementType? language.terms ct s.2 frame = some element) :
    elementSort language s ct = some (s.1, element) := by
  have declares := CollectionCarrier.elementType?_eq_some_iff.mp h
  cases frame with
  | directCollection actual =>
      obtain ⟨-, sort⟩ := declares
      simp [elementSort, sort]
  | authoredCollection d =>
      obtain ⟨rule, parameter, at', sort, shape⟩ := declares
      have member := List.mem_of_getElem? at'
      have bare : bareElement? ct rule = some element := by simp [bareElement?, shape]
      obtain ⟨found, element', -, member', sameCategory, bare', searched⟩ :=
        element_found member bare sort
      obtain ⟨name', shape'⟩ := bareElement?_eq_some bare'
      have same := choice member' member shape' shape sameCategory
      rw [searched, same]
  | application _ _ => exact declares.elim
  | lambda _ => exact declares.elim
  | multiLambda _ _ => exact declares.elim

/-- **Under determinism every witness reads the head-only type.** Each declaration a witness names
has the node's label and sort, so it is the one the search finds. -/
theorem typeAt_of_typeAtVia {language : LanguageDef.Source} (deterministic : Deterministic language)
    (erasure : ErasureExact language) :
    ∀ (p : Address) {t : TypeExpr} {a : Pattern} {via : List TypingFrame} {t' : TypeExpr},
      typeAtVia language t a p via = some t' → typeAt language t a p = some t'
  | [], t, a, via, t', read => by
      cases via with
      | nil =>
          rw [typeAtVia_nil_nil] at read
          cases read
          exact typeAt_nil language t a
      | cons _ _ => rw [typeAtVia_nil_cons] at read; cases read
  | sel :: p, t, a, via, t', read => by
      cases a with
      | bvar n => rw [typeAtVia_bvar] at read; cases read
      | fvar y => rw [typeAtVia_fvar] at read; cases read
      | lambda h body => rw [typeAtVia_lambda] at read; cases read
      | multiLambda n hs body => rw [typeAtVia_multiLambda] at read; cases read
      | subst body replacement => rw [typeAtVia_subst] at read; cases read
      | apply c args =>
          cases sel with
          | argument i =>
              cases via with
              | nil => exact (reads_none read rfl).elim
              | cons frame via =>
                  cases frame with
                  | application d j =>
                      simp only [typeAtVia] at read
                      split at read
                      · rename_i ok
                        simp only [Bool.and_eq_true, beq_iff_eq] at ok
                        obtain ⟨rule, at'', label, category⟩ := declaresAt_spec ok.1
                        obtain ⟨u, declared, read⟩ := Option.bind_eq_some_iff.mp read
                        obtain ⟨type, typeRead, read⟩ := Option.bind_eq_some_iff.mp read
                        obtain ⟨x, at', read⟩ := Option.bind_eq_some_iff.mp read
                        obtain ⟨rule', name, at''', param⟩ := argumentTypeAt_eq_some typeRead
                        rw [at''] at at'''
                        cases at'''
                        have located := find_label deterministic.label (List.mem_of_getElem? at'')
                        rw [label] at located
                        have searched : (frames language).argument (FreeTypeContext.empty, t) c args i =
                            some (FreeTypeContext.empty, type) := by
                          show ((FrameSet.declared language).argument () c args i).bind
                            (fun _ => argumentSort language (FreeTypeContext.empty, t) c i) = _
                          rw [declared]
                          simp [argumentSort, located, category, param]
                        simp only [typeAt, searched, at']
                        exact typeAt_of_typeAtVia deterministic erasure p read
                      · cases read
                  | _ => exact (reads_none read rfl).elim
          | port i =>
              cases via with
              | nil => exact (reads_none read rfl).elim
              | cons frame via =>
                  cases frame with
                  | application d j =>
                      cases via with
                      | nil => exact (reads_none read rfl).elim
                      | cons binder via =>
                          simp only [typeAtVia] at read
                          split at read
                          · rename_i ok
                            simp only [Bool.and_eq_true, beq_iff_eq] at ok
                            obtain ⟨rule, at'', label, category⟩ := declaresAt_spec ok.1
                            obtain ⟨u, declared, read⟩ := Option.bind_eq_some_iff.mp read
                            obtain ⟨sorts, sortsRead, read⟩ := Option.bind_eq_some_iff.mp read
                            obtain ⟨b, at', read⟩ := Option.bind_eq_some_iff.mp read
                            obtain ⟨⟨n, body⟩, hb, read⟩ := Option.bind_eq_some_iff.mp read
                            split at read
                            · obtain ⟨rule', parameter, at''', selected, sortsEq⟩ :=
                                portTypesAt_eq_some sortsRead
                              rw [at''] at at'''
                              cases at'''
                              have located :=
                                find_label deterministic.label (List.mem_of_getElem? at'')
                              rw [label] at located
                              have searched : (frames language).port (FreeTypeContext.empty, t) c args i =
                                  some fun names => (extend FreeTypeContext.empty
                                    (names.map fun name => (name, sorts.1)), sorts.2) := by
                                show ((FrameSet.declared language).port () c args i).bind
                                  (fun _ => portSort language (FreeTypeContext.empty, t) c i) = _
                                rw [declared]
                                simp [portSort, located, category, selected, sortsEq]
                              simp only [typeAt, searched, at', Option.bind_some, hb]
                              exact typeAt_of_typeAtVia deterministic erasure p read
                            · cases read
                          · cases read
                  | _ => exact (reads_none read rfl).elim
          | _ => cases p <;> exact (reads_none read rfl).elim
      | collection ct elems rest =>
          cases sel with
          | consume i =>
              cases via with
              | nil => exact (reads_none read rfl).elim
              | cons frame via =>
                  simp only [typeAtVia] at read
                  obtain ⟨u, declared, read⟩ := Option.bind_eq_some_iff.mp read
                  obtain ⟨element, elementFound, read⟩ := Option.bind_eq_some_iff.mp read
                  obtain ⟨x, at', read⟩ := Option.bind_eq_some_iff.mp read
                  have sorted := elementSort_of_elementType (s := (FreeTypeContext.empty, t))
                    deterministic.collection elementFound
                  have searched : (frames language).element (FreeTypeContext.empty, t) ct elems rest i =
                      some (FreeTypeContext.empty, element) := by
                    show ((FrameSet.declared language).element () ct elems rest i).bind
                      (fun _ => elementSort language (FreeTypeContext.empty, t) ct) = _
                    rw [declared]
                    exact sorted
                  simp only [typeAt, searched, at']
                  exact typeAt_of_typeAtVia deterministic erasure p read
          | keep i =>
              cases via with
              | nil => exact (reads_none read rfl).elim
              | cons frame via =>
                  simp only [typeAtVia] at read
                  obtain ⟨u, declared, read⟩ := Option.bind_eq_some_iff.mp read
                  obtain ⟨element, elementFound, read⟩ := Option.bind_eq_some_iff.mp read
                  obtain ⟨x, at', read⟩ := Option.bind_eq_some_iff.mp read
                  have sorted := elementSort_of_elementType (s := (FreeTypeContext.empty, t))
                    deterministic.collection elementFound
                  have searched :
                      (frames language).element (FreeTypeContext.empty, t) .hashSet elems rest i =
                        some (FreeTypeContext.empty, element) := by
                    show ((FrameSet.declared language).element () .hashSet elems rest i).bind
                      (fun _ => elementSort language (FreeTypeContext.empty, t) .hashSet) = _
                    rw [declared]
                    exact sorted
                  simp only [typeAt, searched, at']
                  exact typeAt_of_typeAtVia deterministic erasure p read
          | group codes =>
              cases p with
              | cons _ _ => exact (reads_none read rfl).elim
              | nil =>
                  cases via with
                  | nil => exact (reads_none read rfl).elim
                  | cons frame via =>
                      cases via with
                      | cons _ _ => exact (reads_none read rfl).elim
                      | nil =>
                          simp only [typeAtVia] at read
                          split at read
                          · rename_i framesOk
                            obtain ⟨unit, unitRead, read⟩ := Option.bind_eq_some_iff.mp read
                            obtain ⟨element, elementFound, read⟩ := Option.bind_eq_some_iff.mp read
                            split at read
                            · rename_i holds
                              cases read
                              cases frame with
                              | authoredCollection d =>
                                  obtain ⟨rule, name, at', -, shape⟩ :=
                                    CollectionCarrier.elementType?_eq_some_iff.mp elementFound
                                  have cutUnitSome :=
                                    erasure at' (by simp [bareKind, shape]) unitRead framesOk
                                  have declared : (FrameSet.declared language).group () ct elems rest =
                                      some (unit, ()) := by
                                    show (FrameSet.cutUnit language ct).map (fun unit => (unit, ())) = _
                                    rw [cutUnitSome]
                                    rfl
                                  have sorted := elementSort_of_elementType
                                    (s := (FreeTypeContext.empty, t)) deterministic.collection elementFound
                                  have cond :
                                      (elementSort language (FreeTypeContext.empty, t) ct).map Prod.snd =
                                        some t ∧
                                      unitFormedAt language (FreeTypeContext.empty, t) unit = true :=
                                    ⟨by rw [sorted, holds.1]; rfl, holds.2⟩
                                  have searched :
                                      (frames language).group (FreeTypeContext.empty, t) ct elems rest =
                                        some (unit, (FreeTypeContext.empty, t)) := by
                                    show ((FrameSet.declared language).group () ct elems rest).bind
                                      (fun cut => cutSort language (FreeTypeContext.empty, t) ct cut.1) = _
                                    rw [declared, Option.bind_some]
                                    simp only [cutSort]
                                    rw [ite_eq_left cond]
                                  simp only [typeAt, searched, Option.map_some]
                              | _ => simp [carrierUnit] at unitRead
                            · cases read
                          · cases read
          | segment start len =>
              cases p with
              | cons _ _ => exact (reads_none read rfl).elim
              | nil =>
                  cases via with
                  | nil => exact (reads_none read rfl).elim
                  | cons frame via =>
                      cases via with
                      | cons _ _ => exact (reads_none read rfl).elim
                      | nil =>
                          simp only [typeAtVia] at read
                          split at read
                          · rename_i framesOk
                            obtain ⟨unit, unitRead, read⟩ := Option.bind_eq_some_iff.mp read
                            obtain ⟨element, elementFound, read⟩ := Option.bind_eq_some_iff.mp read
                            split at read
                            · rename_i holds
                              cases read
                              cases frame with
                              | authoredCollection d =>
                                  obtain ⟨rule, name, at', -, shape⟩ :=
                                    CollectionCarrier.elementType?_eq_some_iff.mp elementFound
                                  have cutUnitSome :=
                                    erasure at' (by simp [bareKind, shape]) unitRead framesOk
                                  have declared : (FrameSet.declared language).group () .vec elems rest =
                                      some (unit, ()) := by
                                    show (FrameSet.cutUnit language .vec).map (fun unit => (unit, ())) = _
                                    rw [cutUnitSome]
                                    rfl
                                  have sorted := elementSort_of_elementType
                                    (s := (FreeTypeContext.empty, t)) deterministic.collection elementFound
                                  have cond :
                                      (elementSort language (FreeTypeContext.empty, t) .vec).map Prod.snd =
                                        some t ∧
                                      unitFormedAt language (FreeTypeContext.empty, t) unit = true :=
                                    ⟨by rw [sorted, holds.1]; rfl, holds.2⟩
                                  have searched :
                                      (frames language).group (FreeTypeContext.empty, t) .vec elems rest =
                                        some (unit, (FreeTypeContext.empty, t)) := by
                                    show ((FrameSet.declared language).group () .vec elems rest).bind
                                      (fun cut => cutSort language (FreeTypeContext.empty, t) .vec cut.1) = _
                                    rw [declared, Option.bind_some]
                                    simp only [cutSort]
                                    rw [ite_eq_left cond]
                                  simp only [typeAt, searched, Option.map_some]
                              | _ => simp [carrierUnit] at unitRead
                            · cases read
                          · cases read
          | _ => cases p <;> exact (reads_none read rfl).elim

/-! ## The head-only theorems are the deterministic case -/

section

variable {language : LanguageDef.Source} (deterministic : Deterministic language)
include deterministic

/-- **Under determinism a checked hole is a searched hole**, from a formed term. -/
theorem holeAt_of_checked {s : Index} {a : Pattern} {p : Address} {t : TypeExpr}
    (hole : HoleAt language (framesChecked language) s a p t) :
    Formed language s a → HoleAt language (frames language) s a p t := by
  induction hole with
  | here formed => exact fun _ => .here formed
  | argument frame at' _ ih =>
      intro formed
      exact .argument ((framesChecked_argument_eq deterministic _ formed).symm.trans frame) at'
        (ih (argument_content_checked formed frame at'))
  | port avoid frame at' binder _ ih =>
      intro formed
      obtain ⟨avoid', bodies⟩ := port_content_checked formed frame at' binder
      exact .port (avoid ++ avoid') ((framesChecked_port_eq deterministic _ formed).symm.trans frame) at'
        binder fun xs length nodup fresh =>
          ih xs length nodup (fun name member inside => fresh name member (List.mem_append_left _ inside))
            (bodies xs length nodup fun name member inside =>
              fresh name member (List.mem_append_right _ inside))
  | consume frame at' _ ih =>
      intro formed
      exact .consume ((framesChecked_element_eq deterministic _ formed).symm.trans frame) at'
        (ih (element_content_checked formed frame at'))
  | keep frame at' _ ih =>
      intro formed
      exact .keep ((framesChecked_element_eq deterministic _ formed).symm.trans frame) at'
        (ih (element_content_checked formed frame at'))
  | group frame formed =>
      intro _
      obtain ⟨-, ⟨category, sort, -⟩, -, -⟩ := framesChecked_group frame
      exact .group ((framesChecked_group_eq deterministic formed ⟨category, sort⟩).symm.trans frame) formed
  | segment frame formed =>
      intro _
      obtain ⟨-, ⟨category, sort, -⟩, -, -⟩ := framesChecked_group frame
      exact .segment ((framesChecked_group_eq deterministic formed ⟨category, sort⟩).symm.trans frame)
        formed

/-- **Every firing has holes, at the read type.** Along an addressed firing from a term formed at a
base sort, the holes are formed at one base type, in the context the ports extend, at every fresh
choice of names. The deterministic case of `holeAt_of_framedAt_checked`. -/
theorem holeAt_of_framedAt (check : declaredSortedCheck language = true)
    {root : Pattern → Pattern → Prop} {a b : Pattern} {p : Address}
    (step : FramedAt (FrameSet.declared language) root a p b) :
    ∀ {s : Index}, BaseSort s → Formed language s a →
      ∃ t, HoleAt language (frames language) s a p t ∧ isBase t = true := by
  intro s base formed
  obtain ⟨t, hole, baseT⟩ := holeAt_of_framedAt_checked check step base formed
  exact ⟨t, holeAt_of_checked deterministic hole formed, baseT⟩

/-- **The head-only reading is right under determinism.** Along every firing of a formed term, the
type read from the start type and the declared heads is defined, a base type, and the type of the
firing's holes: it is what the witness reads. -/
theorem typeAt_of_framedAt (check : declaredSortedCheck language = true)
    {root : Pattern → Pattern → Prop} {a b : Pattern} {p : Address}
    (step : FramedAt (FrameSet.declared language) root a p b) {s : Index} (base : BaseSort s)
    (formed : Formed language s a) :
    ∃ t, typeAt language s.2 a p = some t ∧ isBase t = true ∧ HoleAt language (frames language) s a p t := by
  obtain ⟨t, hole, baseT⟩ := holeAt_of_framedAt deterministic check step base formed
  exact ⟨t, typeAt_of_holeAt hole, baseT, hole⟩

end

/-! ## Axiom audit -/

#print axioms typeAtVia_openNames
#print axioms cutUnit_eq_some
#print axioms carrierUnit_of_cutUnit
#print axioms cutUnit_refuses
#print axioms erasureExact_iff
#print axioms viaChecked_open
#print axioms typeAtVia_of_holeAt
#print axioms holeAt_of_framedAt_checked
#print axioms typeAtVia_of_framedAt
#print axioms typeAt_of_typeAtVia
#print axioms holeAt_of_checked
#print axioms holeAt_of_framedAt
#print axioms typeAt_of_framedAt

end Mettapedia.GSLT.LanguageDef.FormationFibred.Authored
