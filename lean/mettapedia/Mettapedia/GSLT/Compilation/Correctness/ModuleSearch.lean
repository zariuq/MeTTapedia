module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleReplay

/-!
# Finite search for all textual readings of a typed witness

A source document need not have a terminating ambiguity analysis.
At level n, use derivations of height at most n for every file and
replay typed evidence at the same level. Each positive answer is
sound. A finite source derivation has a common level after which the
same tuple of parse certificates is always present. This includes
grammars with infinitely many derivations of a finite input.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Parsing
open ClassAwareParserPackCertificate ClassAwareParserPackEnumeration
open PresentationExprSemantics (CST)

theorem Plan.appears {g : Grammar} {p : Plan g} {xs : Input} {c : Certificate} {t : CST}
    (h : p.replay xs c = some t) : ∃ n, ∀ m ≥ n, (c,t) ∈ p.forest xs m := by
  obtain ⟨r⟩ := (p.replay_iff _ _ _).mp h
  refine ⟨r.derivation.height, fun m le => List.mem_map.mpr
    ⟨⟨Certificate.ofDerivation r.derivation,t⟩,?_,?_⟩⟩
  · exact ParserPackRootDerives.mem_enumerateRootWithin r.derivation le
  · exact congrArg (fun z => (z,t)) r.certificate_derivation

namespace Reader

variable (R : Reader)

/-- Keep syntactic alternatives up to projection. A proof or
polymorphic declaration may require a different document reading. -/
def parses (text : String) (n : Nat) : List Certificate :=
  match R.scan text with
  | none => []
  | some xs => (R.plan.forest xs n).map Prod.fst

theorem certificate_eventually {text : String} {c : Certificate} {xs : Input} {t : CST}
    (scan : R.scan text = some xs) (parsed : R.plan.replay xs c = some t) :
    ∃ n, ∀ m ≥ n, c ∈ R.parses text m := by
  obtain ⟨n,h⟩ := Plan.appears parsed
  refine ⟨n,fun m le => ?_⟩
  rw [parses,scan]
  exact List.mem_map.mpr ⟨(c,t),h m le,rfl⟩

theorem parses_eventually {text : String} {c : Certificate} {d : Document}
    (seen : R.check text c = some d) : ∃ n, ∀ m ≥ n, c ∈ R.parses text m := by
  obtain ⟨_,scan,rest⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨_,parsed,_⟩ := Option.bind_eq_some_iff.mp rest
  exact R.certificate_eventually scan parsed

/-- Each import is parsed once. Its certificate is shared by every
theory expression referring to that file. -/
def choices (files : Texts) (n : Nat) : List (List Certificate) :=
  files.mapM (fun x => R.parses x.2 n)

theorem choices_eventually {files : Texts} {cs : List Certificate} {lib : Library}
    (seen : R.library files cs = some lib) : ∃ n, ∀ m ≥ n, cs ∈ R.choices files m := by
  induction files generalizing cs lib with
  | nil =>
    cases cs with
    | nil => exact ⟨0,fun _ _ => by simp [choices]⟩
    | cons => contradiction
  | cons file rest ih =>
    cases cs with
    | nil => contradiction
    | cons c tail =>
      obtain ⟨d,atHead,h⟩ := Option.bind_eq_some_iff.mp seen
      obtain ⟨more,atTail,_⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨i,u⟩ := R.parses_eventually atHead
      obtain ⟨j,v⟩ := ih atTail
      refine ⟨max i j,fun m le => ?_⟩
      rw [choices,List.mapM_cons]
      exact List.mem_flatMap.mpr ⟨c,u m (by omega),
        List.mem_flatMap.mpr ⟨tail,v m (by omega),List.mem_singleton_self _⟩⟩

variable (input : Files String) (policy : ApplicationPolicy)

/-- Enumeration uses the same decoder and module application as the
independent packed chart. No parse priority is fixed. -/
def entriesAt (n : Nat) : List (Parse × Entry) :=
  (R.choices input.library n).flatMap fun lib =>
    (R.parses input.main n).filterMap fun c =>
      let p : Parse := ⟨lib,c⟩
      (R.entry input policy p).map (fun e => (p,e))

theorem entry_at {n : Nat} {p : Parse} {e : Entry}
    (mem : (p,e) ∈ R.entriesAt input policy n) :
    R.entry input policy p = some e := by
  obtain ⟨_,_,main⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,recorded⟩ := List.mem_filterMap.mp main
  obtain ⟨_,hit,same⟩ := Option.map_eq_some_iff.mp recorded
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  exact hit

theorem entry_eventually {p : Parse} {e : Entry}
    (h : R.entry input policy p = some e) :
    ∃ n, ∀ m ≥ n, (p,e) ∈ R.entriesAt input policy m := by
  obtain ⟨docs,ready,_⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨lib,ok,more⟩ := Option.bind_eq_some_iff.mp ready
  obtain ⟨d,q,_⟩ := Option.map_eq_some_iff.mp more
  obtain ⟨i,u⟩ := R.choices_eventually ok
  obtain ⟨j,v⟩ := R.parses_eventually q
  exact ⟨max i j,fun m le => List.mem_flatMap.mpr ⟨p.imports,u m (by omega),
    List.mem_filterMap.mpr ⟨p.main,v m (by omega),Option.map_eq_some_iff.mpr ⟨e,h,rfl⟩⟩⟩⟩

theorem entriesAt_iff (e : Entry) :
    (∃ n p, (p,e) ∈ R.entriesAt input policy n) ↔ R.Selects input policy e := by
  rw [← entry_iff]
  constructor
  · rintro ⟨_,p,m⟩
    exact ⟨p,R.entry_at input policy m⟩
  · rintro ⟨p,h⟩
    obtain ⟨n,m⟩ := R.entry_eventually input policy h
    exact ⟨n,p,m n le_rfl⟩

open Mettapedia.OSLF.MeTTaIL
open Syntax Engine ReferenceStep
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open ModuleReplay
open TypedOccurrenceReader (Reading)
open TypedFirings (visits)

variable (declared : List LogicRelationDecl)
  (env : RelationEnv) (free : FreeTypeContext)
  (Γ : List TypeExpr) (a b : TypeExpr) (s : Pattern) (w : Witness) (t : Pattern)

/-- A finite search repeated at increasing bounds. A missing answer
at any one level does not rule out a later answer. -/
def search (receipts : Receipts) (n : Nat) : List (Parse × Entry) :=
  (R.entriesAt input policy n).filter
    (fun x => accepted declared env free Γ a b s w t receipts n x.2)

/-- A successful receipt and all its parse choices survive at every
sufficiently high bound. The displayed witness, every selected source
position, and the original ordered formation choices agree. -/
theorem search_at (receipts : Receipts) (p : Parse) (e : Entry) :
    (∃ n, (p,e) ∈ R.search input policy declared env free Γ a b s w t receipts n) ↔
      R.entry input policy p = some e ∧
        ∃ (r : Reading e.language), r.standalone declared ∧
          ∃ tr : TypedOccurrences.Trace env e.language r.sites free Γ a b s w t,
            e.Respects r (visits tr) ∧ (visits tr).map (record r) = receipts e r := by
  constructor
  · rintro ⟨n,mem⟩
    obtain ⟨available,ok⟩ := List.mem_filter.mp mem
    refine ⟨R.entry_at input policy available,?_⟩
    change accepted declared env free Γ a b s w t receipts n e = true at ok
    unfold accepted at ok
    split at ok
    · contradiction
    · rename_i r h
      exact ⟨r,(Entry.reading_iff ⟨e.language,declared⟩ r).mp h,
        verifySource_sound r env free Γ a b s w t e ok⟩
  · rintro ⟨found,r,same,tr,kept,exactly⟩
    obtain ⟨i,u⟩ := R.entry_eventually input policy found
    obtain ⟨j,v⟩ := verifySource_complete r env free Γ a b s w t e tr kept
    rw [exactly] at v
    refine ⟨max i j,List.mem_filter.mpr ⟨u _ (le_max_left _ _),?_⟩⟩
    change accepted declared env free Γ a b s w t receipts (max i j) e = true
    have read : TypedOccurrenceReader.read e.language declared = .ok r :=
      (Entry.reading_iff ⟨e.language,declared⟩ r).mpr same
    rw [accepted,read]
    exact v _ (le_max_right _ _)

/-- The parse choice can be hidden without a determinism hypothesis. -/
theorem search_iff (receipts : Receipts) (e : Entry) :
    (∃ n p, (p,e) ∈ R.search input policy declared env free Γ a b s w t receipts n) ↔
      R.Selects input policy e ∧
        ∃ (r : Reading e.language), r.standalone declared ∧
          ∃ tr : TypedOccurrences.Trace env e.language r.sites free Γ a b s w t,
            e.Respects r (visits tr) ∧ (visits tr).map (record r) = receipts e r := by
  rw [exists_comm,← entry_iff,← exists_and_right]
  exact exists_congr fun p => R.search_at input policy declared env free Γ a b s w t receipts p e

/-- Whenever the chart finishes, the two algorithms recognize the
same proof at each *particular* tuple of parse certificates. -/
theorem search_chart (receipts : Receipts) (p : Parse) (e : Entry)
    {rounds : Nat} {es : List (Parse × Entry)}
    (done : R.entries rounds input policy = some es) :
    (∃ n out, answers R input policy rounds declared env free Γ a b s w t receipts n = some out ∧
      (p,e) ∈ out) ↔
    (∃ n, (p,e) ∈ R.search input policy declared env free Γ a b s w t receipts n) :=
  (answers_iff R input policy rounds declared env free Γ a b s w t done receipts p e).trans
    (R.search_at input policy declared env free Γ a b s w t receipts p e).symm

/-- At the presentation reading, ordinary witness replay needs no
typing evidence. The existential quantifier retains all choices of
parse even when some declaration has no admissible sorts. -/
theorem raw_at (select : Nat → Bool) (e : Entry) :
    (∃ n p, (p,e) ∈ R.entriesAt input policy n ∧ checkStep env e.language s w = some t) ↔
      R.Selects input policy e ∧
        ScopedContexts.fires .presentation select (ScopedContexts.compile env e.language) s w t := by
  rw [exists_congr (fun _ => exists_and_right),exists_and_right,
    entriesAt_iff, ScopedContexts.fires_iff,checkStep_eq_some_iff]
  rfl


theorem search_eventually (receipts : Receipts) {p : Parse} {e : Entry} {k : Nat}
    (seen : (p,e) ∈ R.search input policy declared env free Γ a b s w t receipts k) :
    ∃ n, ∀ m ≥ n, (p,e) ∈ R.search input policy declared env free Γ a b s w t receipts m := by
  obtain ⟨entry,r,same,tr,kept,exactly⟩ :=
    (R.search_at input policy declared env free Γ a b s w t receipts p e).mp ⟨k,seen⟩
  obtain ⟨i,u⟩ := R.entry_eventually input policy entry
  obtain ⟨j,v⟩ := verifySource_complete r env free Γ a b s w t e tr kept
  rw [exactly] at v
  have read : TypedOccurrenceReader.read e.language declared = .ok r :=
    (Entry.reading_iff ⟨e.language,declared⟩ r).mpr same
  refine ⟨max i j,fun m le => List.mem_filter.mpr ⟨u m (by omega),?_⟩⟩
  change accepted declared env free Γ a b s w t receipts m e = true
  rw [accepted,read]
  exact v m (by omega)

/-- Hide the preorder, keeping the very same rule tree and endpoints.
Every typed source step gives finite data that the executable reader
can check. There is no global annotation inference hypothesis. -/
theorem typed_step_iff (e : Entry) (r : Reading e.language) :
    (∃ n p data, (p,e) ∈ R.entriesAt input policy n ∧
        TypedOccurrenceReader.read e.language declared = .ok r ∧
        verifySource r env free Γ a b s w t e data n = true) ↔
      R.Selects input policy e ∧ r.standalone declared ∧
        ∃ tr : TypedOccurrences.Trace env e.language r.sites free Γ a b s w t, e.Respects r (visits tr) := by
  constructor
  · rintro ⟨n,p,data,mem,read,ok⟩
    obtain ⟨tr,kept,_⟩ := verifySource_sound r env free Γ a b s w t e ok
    exact ⟨(R.entriesAt_iff input policy e).mp ⟨n,p,mem⟩,
      (Entry.reading_iff ⟨e.language,declared⟩ r).mp read, tr,kept⟩
  · rintro ⟨selected,same,tr,kept⟩
    obtain ⟨p,h⟩ := (R.entry_iff input policy e).mpr selected
    obtain ⟨i,u⟩ := R.entry_eventually input policy h
    obtain ⟨j,v⟩ := verifySource_complete r env free Γ a b s w t e tr kept
    exact ⟨max i j,p,_,u _ (le_max_left _ _),
      (Entry.reading_iff ⟨e.language,declared⟩ r).mpr same,v _ (le_max_right _ _)⟩


end Reader

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar
