module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar
public import Mettapedia.GSLT.LanguageDef.ModuleSource.EntryStages

/-!
# Module files, their imports and their selected entry

A reading chooses a parse at each file, before any use of an imported
theory. Hence all references to that file use the same choice. A
library argument is the resolved list of import keys and source texts.
Its keys have the same meaning as in the ordinary module algebra.

The entry formula exposes the module operations separately. It checks
the actual import and theory environment, the entry's closure, application
to the written arguments and the resulting elaboration. Joins, replacement,
scope and freshness use the original module evaluator throughout.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar

open Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate (Certificate)
open Mettapedia.GSLT.Parsing.PresentationExprSemantics (CST)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source RewriteRule)
open Mettapedia.GSLT.LanguageDef.LogicExtension (layer)

structure Files (A : Type) where
  library : List (String × A)
  main : A

abbrev Library := List (String × Document)
abbrev Texts := List (String × String)

def presentations (docs : Library) := docs.map fun pair => (pair.1, pair.2.presentation)

structure Reader where
  grammar : Grammar
  plan : Plan grammar
  scan : String → Option Input

namespace Reader

variable (R : Reader)

def decode (xs : Input) (t : CST) : Option Document := do
  let a ← project R.grammar.action xs t
  (LbnfDecode.decodeDocument a).toOption

/-- An authored whole-input derivation followed by the syntax actions. -/
def Reads (text : String) (d : Document) : Prop :=
  ∃ xs, R.scan text = some xs ∧ ∃ t,
    Nonempty (R.plan.Recognizes xs t) ∧ R.decode xs t = some d

def check (text : String) (c : Certificate) : Option Document :=
  (R.scan text).bind fun xs => (R.plan.replay xs c).bind (R.decode xs)

theorem reads_iff (text : String) (d : Document) :
    R.Reads text d ↔ ∃ c, R.check text c = some d := by
  constructor
  · rintro ⟨xs,scan,t,parsed,decoded⟩
    obtain ⟨c,h⟩ := (R.plan.recognizes_iff xs t).mp parsed
    exact ⟨c,by simp [check,scan,h,decoded]⟩
  · rintro ⟨c,h⟩
    obtain ⟨xs,scan,t,parsed,decoded⟩ := (by
      simpa only [check, Option.bind_eq_some_iff] using h :
      ∃ xs,R.scan text = some xs ∧ ∃ t, R.plan.replay xs c = some t ∧ R.decode xs t = some d)
    exact ⟨xs,scan,t,(R.plan.recognizes_iff xs t).mpr ⟨c,parsed⟩,decoded⟩

/-- Enumerate every certificate, including distinct derivations of
the same syntax. A failed projection drops only that alternative. -/
def alternatives (text : String) (height : Nat) : List (Certificate × Document) :=
  match R.scan text with
  | none => []
  | some xs => (R.plan.forest xs height).filterMap fun ⟨c,t⟩ =>
      (R.decode xs t).map fun d => (c,d)

theorem alternatives_iff (text : String) (c : Certificate) (d : Document) :
    (∃ h, (c,d) ∈ R.alternatives text h) ↔ R.check text c = some d := by
  cases scan : R.scan text with
  | none => simp [alternatives,check,scan]
  | some xs =>
    simp only [alternatives,check,scan]
    change (∃ h, (c,d) ∈ (R.plan.forest xs h).filterMap _) ↔
      (R.plan.replay xs c).bind (R.decode xs) = some d
    constructor
    · rintro ⟨h,m⟩
      obtain ⟨⟨c',tree⟩,found,recorded⟩ := List.mem_filterMap.mp m
      obtain ⟨d',ok,same⟩ := Option.map_eq_some_iff.mp recorded
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact Option.bind_eq_some_iff.mpr ⟨tree,(R.plan.occurs_iff _ _ _).mp ⟨h,found⟩,ok⟩
    · intro yes
      obtain ⟨t,replayed,read⟩ := Option.bind_eq_some_iff.mp yes
      obtain ⟨h,m⟩ := (R.plan.occurs_iff xs c t).mpr replayed
      exact ⟨h,List.mem_filterMap.mpr ⟨(c,t),m,Option.map_eq_some_iff.mpr ⟨d,read,rfl⟩⟩⟩

def library : Texts → List Certificate → Option Library
  | [], [] => some []
  | (key,text) :: tail, c :: cs =>
    (R.check text c).bind fun d => (library tail cs).map fun rest => (key,d) :: rest
  | _, _ => none

def ReadLibrary : Texts → Library → Prop :=
  List.Forall₂ (fun file doc => file.1 = doc.1 ∧ R.Reads file.2 doc.2)

/-- The choices are independent between files, including two files
whose alphabets or chosen syntax alternatives coincide. -/
theorem library_iff (source : Texts) (docs : Library) :
    R.ReadLibrary source docs ↔ ∃ cs, R.library source cs = some docs := by
  induction source generalizing docs with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨[],rfl⟩
    · rintro ⟨_|⟨_,_⟩,h⟩
      · obtain rfl := Option.some.inj h
        exact .nil
      · cases h
  | cons file rest ih =>
    obtain ⟨key,text⟩ := file
    constructor
    · intro h
      cases h with
      | @cons _ head _ tail taken more =>
        obtain ⟨name,d⟩ := head
        obtain ⟨same,parsed⟩ := taken
        change key = name at same
        subst name
        obtain ⟨c,hc⟩ := (R.reads_iff text d).mp parsed
        obtain ⟨cs,ok⟩ := (ih _).mp more
        exact ⟨c :: cs, by simp [library,hc,ok]⟩
    · rintro ⟨_|⟨c,cs⟩,h⟩
      · cases h
      · simp only [library, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨d,read,tail,ok,rfl⟩ := h
        exact .cons ⟨rfl,(R.reads_iff _ _).mpr ⟨c,read⟩⟩ ((ih _).mpr ⟨cs,ok⟩)

def Decodes (source : Files String) (docs : Files Document) :=
  R.ReadLibrary source.library docs.library ∧ R.Reads source.main docs.main

def load (source : Files String) (imports : List Certificate) (main : Certificate) :
    Option (Files Document) :=
  (R.library source.library imports).bind fun lib =>
    (R.check source.main main).map fun d => ⟨lib,d⟩

theorem load_iff (source : Files String) (docs : Files Document) :
    R.Decodes source docs ↔ ∃ cs c, R.load source cs c = some docs := by
  obtain ⟨ds,m⟩ := docs
  constructor
  · rintro ⟨library,main⟩
    obtain ⟨cs,h⟩ := (R.library_iff _ _).mp library
    obtain ⟨c,r⟩ := (R.reads_iff _ _).mp main
    exact ⟨cs,c,by simp [load,h,r]⟩
  · rintro ⟨cs,c,h⟩
    simp only [load,Option.bind_eq_some_iff,Option.map_eq_some_iff,Files.mk.injEq] at h
    obtain ⟨_,library,_,main,rfl,rfl⟩ := h
    exact ⟨(R.library_iff _ _).mpr ⟨cs,library⟩,(R.reads_iff _ _).mpr ⟨c,main⟩⟩

end Reader

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar
