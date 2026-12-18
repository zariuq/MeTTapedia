module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredChoices

/-!
# Finding the parse, the declarations and a typed execution together

A signature specifies the reading of the written judgments and the
available relations. For each admitted signature, the enumeration
includes every checked choice of argument sorts and collection heads.
The same numerical stage bounds the parser, formation search and
replay of a proposed derivation. No ordering of the source alternatives
is required for completeness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation

open Mettapedia.OSLF.MeTTaIL
open Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open ModuleGrammar ModuleGrammar.Notation
open ContextualReduction (Judgment)
open AuthoredFormation (Signature Submission Observed)

abbrev Signatures := (e : Entry) → List (Signature e)

def signatures (modes : List Selection) : Signatures :=
  fun e => modes.filterMap fun m => (m.signature e).toOption

theorem signatures_iff (modes : List Selection) (e : Entry) (s : Signature e) :
    s ∈ signatures modes e ↔ ∃ m ∈ modes, m.signature e = .ok s := by
  rw [signatures,List.mem_filterMap]
  apply exists_congr
  intro m
  apply and_congr_right
  intro _
  cases m.signature e <;> simp [Except.toOption]

variable (choices : Signatures)

/-- A finite list for complete exploration up to the supplied level.
The independent check of a proposed submission does not need this list. -/
def proposalsAt (n : Nat) : Proposals :=
  fun e => (choices e).flatMap (·.atLevel n)

theorem signature_of {e : Entry} {s : Submission e} {n}
    (seen : s ∈ proposalsAt choices n e) :
    s.signature ∈ choices e := by
  obtain ⟨env,selected,formed⟩ := List.mem_flatMap.mp seen
  exact (env.fixed formed).symm ▸ selected

theorem offered (d : Declaration)
    (selected : d.submitted.signature ∈ choices d.source) :
    ∃ n, ∀ k ≥ n, d ∈ declarations (proposalsAt choices k) d.source := by
  obtain ⟨n,occurs⟩ := d.submitted.reached d.received
  exact ⟨n,fun k le => (declarations_iff ..).mpr ⟨rfl,
    List.mem_flatMap.mpr ⟨_,selected,occurs k le⟩⟩⟩

variable (env : Engine.RelationEnv) (specification : String)
  (input : Files String) (pick : ApplicationPolicy)

def atLevel (n : Nat) : Option (List DeclaredImage) :=
  interpretAt env specification input pick Declaration.language
    (declarations (proposalsAt choices n)) n

/-- The selected syntax, the actual installation and the program
are all fixed before bounding the exploration. -/
def ReadingOf (t : DeclaredImage) : Prop :=
  (∃ fmt, readFormat specification = some fmt ∧
    fmt.parser.entry input pick t.parse = some t.entry.source) ∧
  t.entry.submitted.signature ∈ choices t.entry.source ∧
  t.program = ScopedContexts.compile env t.entry.language

theorem reading_of {n : Nat} {batch : List DeclaredImage} {t : DeclaredImage}
    (seen : atLevel choices env specification input pick n = some batch) (here : t ∈ batch) :
    ReadingOf choices env specification input pick t := by
  have issued : Compiled env specification input pick (proposalsAt choices n) t :=
    ⟨n,batch,seen,here⟩
  obtain ⟨read,used,exactly⟩ := (compiled_iff _ _ _ _ _ _).mp issued
  exact ⟨read,signature_of choices used,exactly⟩

theorem cofinal {t : DeclaredImage} (known : ReadingOf choices env specification input pick t) :
    ∃ n, ∀ k ≥ n, ∃ batch, atLevel choices env specification input pick k = some batch ∧
      t ∈ batch := by
  obtain ⟨⟨fmt,hf,hp⟩,chosen,exactly⟩ := known
  obtain ⟨i,parsed⟩ := fmt.parser.entry_eventually input pick hp
  obtain ⟨j,formed⟩ := offered choices t.entry chosen
  refine ⟨max i j,fun k le => ⟨_,Option.map_eq_some_iff.mpr ⟨fmt.parser,
    (readGrammar_iff _ _).mpr ⟨fmt,hf,rfl⟩,rfl⟩,?_⟩⟩
  exact List.mem_flatMap.mpr ⟨(t.parse,t.entry.source),parsed k (le_trans (le_max_left ..) le),
    List.mem_map.mpr ⟨_,formed k (le_trans (le_max_right ..) le),by simp [present,← exactly]⟩⟩

theorem listed (t : DeclaredImage) :
    (∃ n batch, atLevel choices env specification input pick n = some batch ∧ t ∈ batch) ↔
      ReadingOf choices env specification input pick t := by
  constructor
  · rintro ⟨_,_,a,b⟩
    exact reading_of _ _ _ _ _ a b
  · intro known
    obtain ⟨n,persist⟩ := cofinal _ _ _ _ _ known
    exact ⟨n,persist n le_rfl⟩

variable (j : Judgment) (s : Pattern) (w : Witness) (u : Pattern)

/-- A finite typed observation of an installed source is found at
a common level and remains available from then on. In particular,
a finite failure to find that evidence cannot justify a refusal. -/
theorem simultaneous_step (d : Declaration)
    (data : List (ModuleReplay.Offer d.installation.receiver)) :
    (∃ n batch t,
      atLevel choices env specification input pick n = some batch ∧
      t ∈ batch ∧ t.entry = d ∧ replayAt env j s w u d data n) ↔
      (Admits specification input pick d.source ∧ d.submitted.signature ∈ choices d.source) ∧
        Observed env j.free j.ambient j.input j.output s w u d.installation data := by
  constructor
  · rintro ⟨n,batch,t,compiledAt,hit,rfl,yes⟩
    obtain ⟨⟨fmt,read,parsed⟩,selected,_⟩ := reading_of _ _ _ _ _ compiledAt hit
    exact ⟨⟨⟨fmt,read,(fmt.parser.entry_iff ..).mp ⟨_,parsed⟩⟩,selected⟩,
      ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ yes⟩
  · rintro ⟨⟨⟨fmt,read,ok⟩,chosen⟩,tr,held,seen⟩
    obtain ⟨p,hp⟩ := (fmt.parser.entry_iff _ _ _).mpr ok
    let t := present env Declaration.language p d
    have formed : ReadingOf choices env specification input pick t :=
      ⟨⟨fmt,read,hp⟩,chosen,rfl⟩
    obtain ⟨i,formedAt⟩ := cofinal _ _ _ _ _ formed
    obtain ⟨k,verified⟩ := ModuleReplay.verifySource_complete d.installation.receiver env
      j.free j.ambient j.input j.output s w u d.source tr held
    rw [seen] at verified
    obtain ⟨batch,legal,member⟩ := formedAt (max i k) (le_max_left ..)
    exact ⟨max i k,batch,t,legal,member,rfl,verified _ (le_max_right ..)⟩

/-- No firing is lost when more syntax, sorts or typing proofs are
examined. The program and its repeated citations are fixed in advance. -/
theorem occurrence_eventually {n batch} {t : DeclaredImage}
    (seen : atLevel choices env specification input pick n = some batch) (here : t ∈ batch)
    {data : List (ModuleReplay.Offer t.entry.installation.receiver)}
    (ok : replayAt env j s w u t.entry data n) :
    ∃ k, ∀ h ≥ k, ∃ results, atLevel choices env specification input pick h = some results ∧
      t ∈ results ∧ replayAt env j s w u t.entry data h := by
  obtain ⟨i,presentAt⟩ := cofinal _ _ _ _ _ (reading_of _ _ _ _ _ seen here)
  obtain ⟨trace,held,labeled⟩ :=
    ModuleReplay.verifySource_sound t.entry.installation.receiver env j.free j.ambient j.input j.output
      s w u t.entry.source ok
  obtain ⟨b,typedAt⟩ := ModuleReplay.verifySource_complete t.entry.installation.receiver env
    j.free j.ambient j.input j.output s w u t.entry.source trace held
  rw [labeled] at typedAt
  refine ⟨max i b,fun h le => ?_⟩
  obtain ⟨results,closed,occurs⟩ := presentAt h (le_trans (le_max_left ..) le)
  exact ⟨results,closed,occurs,typedAt h (le_trans (le_max_right ..) le)⟩

/-- An observation obtained at a finite level applies to the actual
emitted program, at the same ordered citation and the original sorts. -/
theorem observed_step {n batch} {t : DeclaredImage}
    (seen : atLevel choices env specification input pick n = some batch) (here : t ∈ batch)
    (select : Nat → Bool) {data : List (ModuleReplay.Offer t.entry.installation.receiver)}
    (ok : replayAt env j s w u t.entry data n) :
    ScopedContexts.fires .presentation select t.program s w u ∧
      StepValid env t.entry.language s w u ∧
      ReferenceStep.checkStep env t.entry.language s w = some u ∧
      Mettapedia.GSLT.LanguageDef.WellSorted.HasType t.entry.language j.free j.ambient s j.input ∧
      Mettapedia.GSLT.LanguageDef.WellSorted.HasType t.entry.language j.free j.ambient u j.output :=
  checked_step env specification input pick (proposalsAt choices n) j s w u t
    ⟨n,batch,seen,here⟩ select ok

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation

#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.listed
#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.simultaneous_step
#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.occurrence_eventually
#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.observed_step

/-! ## Source conditions for producing a declared language -/


namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open ModuleGrammar (Entry Files)
open AuthoredFormation (Plan Signature)

variable (env : Engine.RelationEnv) (text : String) (input : Files String)
  (pick : ApplicationPolicy) (modes : List Selection)

/-- Existence of an emitted program depends only on the source choices.
No declaration, parse, installation or enumeration bound
is supplied. One usable signature has to cover all positions at once. -/
theorem source_positions_iff (e : Entry) :
    (Admits text input pick e ∧ ∃ m ∈ modes, ∃ s : Signature e,
      m.signature e = .ok s ∧ Plan.Covers e s.proposals) ↔
    ∃ t : DeclaredImage, t.entry.source = e ∧
      ∃ n, ∀ k ≥ n, ∃ batch, atLevel (signatures modes) env text input pick k = some batch ∧
        t ∈ batch := by
  constructor
  · rintro ⟨⟨fmt,parsed,entry⟩,m,allowed,s,typed,all⟩
    obtain ⟨p,seen⟩ := (fmt.parser.entry_iff ..).mpr entry
    obtain ⟨x,c,eq,issued⟩ := Plan.offered s all
    let d : Declaration := ⟨e,x,c,issued⟩
    refine ⟨present env Declaration.language p d,rfl,cofinal _ _ _ _ _ ?_⟩
    exact ⟨⟨fmt,parsed,seen⟩,(signatures_iff modes e x.signature).mpr
      ⟨m,allowed,by rw [eq]; exact typed⟩,rfl⟩
  · rintro ⟨t,rfl,n,available⟩
    obtain ⟨batch,found,here⟩ := available n le_rfl
    obtain ⟨⟨fmt,parsed,entry⟩,chosen,_⟩ := reading_of _ _ _ _ _ found here
    obtain ⟨m,allowed,typed⟩ := (signatures_iff ..).mp chosen
    exact ⟨⟨fmt,parsed,(fmt.parser.entry_iff ..).mp ⟨t.parse,entry⟩⟩,m,allowed,_,typed,
      Plan.submitted t.entry.submitted t.entry.received⟩

#print axioms source_positions_iff

/-- Retain any observation of the particular installation. This
prevents an existential choice of a second parse for a later request. -/
theorem installation_from_files (e : Entry)
    (observe : ∀ a, AuthoredFormation.Installation a → Prop) :
    (Admits text input pick e ∧ ∃ s ∈ signatures modes e,
      ∃ (p : Plan e s.proposals) (h : p.Formed), observe e (p.installation s.origin h)) ↔
    ∃ t : DeclaredImage, t.entry.source = e ∧ ReadingOf (signatures modes) env text input pick t ∧
      observe t.entry.source t.entry.installation := by
  constructor
  · rintro ⟨⟨fmt,parsed,entry⟩,s,included,p,h,ok⟩
    obtain ⟨q,read⟩ := (fmt.parser.entry_iff ..).mpr entry
    obtain ⟨o,seen⟩ := (Plan.installation_iff (R := s.proposals) s.origin _).mpr ⟨p,h,rfl⟩
    let d : Declaration := ⟨e,⟨_,s.origin,s.proposals,o⟩,p.installation s.origin h,seen⟩
    exact ⟨present env Declaration.language q d,rfl,⟨⟨fmt,parsed,read⟩,included,rfl⟩,ok⟩
  · rintro ⟨t,rfl,⟨⟨fmt,parsed,read⟩,included,_⟩,ok⟩
    obtain ⟨p,h,same⟩ := (Plan.installation_iff (R := t.entry.submitted.proposals)
      t.entry.submitted.origin _).mp ⟨t.entry.submitted.choices,t.entry.received⟩
    exact ⟨⟨fmt,parsed,(fmt.parser.entry_iff ..).mp ⟨t.parse,read⟩⟩,_,included,p,h,same ▸ ok⟩

#print axioms installation_from_files

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation
