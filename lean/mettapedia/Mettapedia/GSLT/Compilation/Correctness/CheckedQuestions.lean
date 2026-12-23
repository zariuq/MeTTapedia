module

public import Mettapedia.GSLT.Compilation.Correctness.SourceExecution
public import Mettapedia.GSLT.Compilation.Correctness.EntryPresentation
public import Mettapedia.GSLT.Compilation.Correctness.BinderFreshness

/-!
# Checked source applications in operational search

A checked application supplies an exact source witness and the ordered
visits of its typing derivation. The ordinary answer search must find
that result at the same parse and declaration. The visits can be
replayed at the very same finite level, and the two observations
continue to hold at every larger level.

For comparison with a different spelling, the emitted program still
produces the actual named result. The enclosing observation selects
its alpha class after replay.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Question

open Mettapedia.OSLF.MeTTaIL Syntax
open ReferenceStep (Witness StepValid checkStep equivalentSetoid stepValid_equational_of_presentation)
open LanguageDef.ModuleSource (ApplicationPolicy)
open ContextualReduction (Observation Judgment)
open ModuleGrammar (Files Reader Entry)
open ModuleGrammar.Notation (readFormat)
open EvaluationScopedValues (scope)
open AuthoredFormation (Observed Submission Installation Receipt)
open IndexedOperational.OperationalColimits (Test)

variable (q : Question) (choices : Signatures) (text : String)
  (files : Files String) (pick : ApplicationPolicy)
  (j : Judgment) (w : Witness)

/-- The chosen occurrence is at the root and records the actual terms
and witness, with the original order of all of its children. -/
def root (x : Pattern) (w : Witness) (y : Pattern) : Observation :=
  ⟨[],fun a u b => a = x ∧ u = w ∧ b = y⟩

theorem exact_edge {t : DeclaredImage} {y : Pattern}
    (read : q.Has choices text files pick t)
    (step : StepValid q.provider t.entry.language q.input w y) :
    ContextualReduction.segment q.reading q.select (q.positions t.entry.language)
      t.program (root q.input w y) (scope q.input) (scope y) := by
  rw [read.2.2]
  apply (ContextualReduction.segment_iff _ _ _ _ _ _ _ _).mpr
  let refl := (equivalentSetoid q.provider t.entry.language).iseqv.refl
  refine ⟨y,⟨q.input,y,refl _,.root ⟨w,⟨rfl,rfl,rfl⟩,?_⟩,refl _⟩,rfl⟩
  cases q.reading with
  | presentation => exact step
  | equational => exact stepValid_equational_of_presentation _ w step

/-- A fixed visit list distinguishes derivations of the same result. -/
def SeenWith (t : DeclaredImage) (y : Pattern)
    (data : List (ModuleReplay.Offer t.entry.installation.receiver)) (level : Nat) : Prop :=
  q.Seen choices text files pick t y level ∧
    replayAt q.provider j q.input w y t.entry data level

theorem stable {t : DeclaredImage} {y : Pattern}
    {data : List (ModuleReplay.Offer t.entry.installation.receiver)}
    (asking : q.observation = .contraction) (read : q.Has choices text files pick t)
    (typed : Observed q.provider j.free j.ambient j.input j.output q.input w y
      t.entry.installation data) :
    ∃ n, ∀ k ≥ n, q.SeenWith choices text files pick j w t y data k := by
  have firing := (AuthoredFormation.forget _ _ _ _ _ _ _ _ typed).1
  have proof : Nonempty ((q.stage choices text files pick t read).Evidence
      t q.input y q.observation) := by
    rw [asking]
    exact ⟨⟨root q.input w y,⟨q.exact_edge choices text files pick w read firing⟩⟩⟩
  obtain ⟨n,found⟩ := (q.evidence choices text files pick t y).mpr ⟨read,proof⟩
  obtain ⟨i,eventually⟩ := q.eventual choices text files pick
    (q.sound choices text files pick found)
  obtain ⟨trace,held,recorded⟩ := typed
  obtain ⟨b,typedAt⟩ := ModuleReplay.verifySource_complete t.entry.installation.receiver
    q.provider j.free j.ambient j.input j.output q.input w y t.entry.source trace held
  rw [recorded] at typedAt
  exact ⟨max i b,fun k le => ⟨eventually k (le_trans (le_max_left ..) le),
    typedAt k (le_trans (le_max_right ..) le)⟩⟩

theorem seenWith_sound {t : DeclaredImage} {y : Pattern} {level : Nat}
    {data : List (ModuleReplay.Offer t.entry.installation.receiver)}
    (found : q.SeenWith choices text files pick j w t y data level) :
    q.Has choices text files pick t ∧
    Observed q.provider j.free j.ambient j.input j.output q.input w y
      t.entry.installation data := by
  obtain ⟨h,_⟩ := q.sound choices text files pick found.1
  exact ⟨h,ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ found.2⟩

/-- One successful search and replay already fixes the emitted
contraction and the source ordinals of the complete proof. -/
theorem occurrence_evidence {t : DeclaredImage} {y : Pattern} {level : Nat}
    {data : List (ModuleReplay.Offer t.entry.installation.receiver)}
    (found : q.SeenWith choices text files pick j w t y data level) :
    ContextualReduction.segment q.reading q.select (q.positions t.entry.language)
      t.program (root q.input w y) (scope q.input) (scope y) ∧
    checkStep q.provider t.entry.language q.input w = some y ∧
    ∀ o ∈ data, ∃ k : t.entry.installation.receiver.Selection,
      ModuleReplay.record t.entry.installation.receiver k = o ∧
      (t.entry.source.language.rewrites.map LocalFreshness.rule)[o.position]? = some (TypedSourceContexts.ruleBody k.result.source) := by
  obtain ⟨h,observed⟩ := q.seenWith_sound choices text files pick j w found
  have step := AuthoredFormation.forget _ _ _ _ _ _ _ _ observed
  exact ⟨q.exact_edge choices text files pick w h step.1,step.2.1,
    AuthoredFormation.source_sites _ _ _ _ _ _ _ _ observed⟩

/-- Begin with the chosen parse of the actual files and an untrusted
proposal. The comparison succeeds exactly for results for which the
same installed alternative and its actual replay persist together. -/
theorem comparison_iff {e : Entry} (p : Reader.Parse) (s : Submission e)
    (ids : Receipt e) (expected : Pattern) (asking : q.observation = .contraction) :
    ((∃ fmt, readFormat text = some fmt ∧ fmt.parser.entry files pick p = some e) ∧
      s.signature ∈ choices e ∧
      ∃ bound, AuthoredFormation.compareResult q.provider j.free j.ambient j.input j.output
        q.input w expected s ids bound) ↔
      ∃ (c : Installation e) (installed : s.issue = .ok c) (actual : Pattern),
        actual.AlphaEquiv expected ∧
        ∃ n, ∀ k ≥ n, q.SeenWith choices text files pick j w
          (present q.provider Declaration.language p ⟨e,s,c,installed⟩)
          actual (ids c) k := by
  rw [AuthoredFormation.compareResult_iff]
  constructor
  · rintro ⟨parsed,selected,c,y,installed,typed,same⟩
    exact ⟨c,installed,y,same,q.stable choices text files pick j w asking
      (t := present q.provider Declaration.language p ⟨e,s,c,installed⟩)
      ⟨parsed,selected,rfl⟩ typed⟩
  · rintro ⟨c,installed,y,same,n,seen⟩
    obtain ⟨read,typed⟩ := q.seenWith_sound choices text files pick j w (seen n le_rfl)
    exact ⟨read.1,read.2.1,c,y,installed,typed,same⟩

section Selection

variable (p : Reader.Parse) (mode : Selection) (hint : Option Nat)
  (ids : ∀ e : Entry, Receipt e) (expected : Pattern)

/-- Check one proposed reading without enumerating every reading
at the same height. A failed proposal supplies no negative verdict. -/
def compareAt (level : Nat) : Bool :=
  match readFormat text with
  | none => false
  | some fmt =>
    match fmt.parser.entry files pick p with
    | none => false
    | some e =>
      match mode.tryAt e hint with
      | .error _ => false
      | .ok s => AuthoredFormation.compareResult q.provider j.free j.ambient j.input j.output
          q.input w expected s (ids e) level

theorem selected_signature {e : Entry} {s : Submission e}
    (used : mode.tryAt e hint = .ok s) :
    s.signature ∈ signatures [mode] e := by
  refine (signatures_iff ..).mpr ⟨mode,List.mem_cons_self,?_⟩
  unfold Selection.tryAt at used
  cases h : mode.signature e with
  | error msg => simp [h,bind,Except.bind] at used
  | ok data =>
    simp only [h,bind,Except.bind,AuthoredFormation.submit] at used
    split at used
    · contradiction
    · cases used
      rfl

/-- The selected parser derivation and the supplied signature determine
the same persistent alternative in the ordinary search. -/
theorem selected_iff (asking : q.observation = .contraction) :
    (∃ h, q.compareAt text files pick j w p mode hint ids expected h) ↔
      ∃ (e : Entry) (s : Submission e) (c : Installation e)
        (installed : s.issue = .ok c) (actual : Pattern),
        mode.tryAt e hint = .ok s ∧ actual.AlphaEquiv expected ∧
        ∃ n, ∀ k ≥ n, q.SeenWith (signatures [mode]) text files pick j w
          (present q.provider Declaration.language p ⟨e,s,c,installed⟩)
          actual (ids e c) k := by
  constructor
  · rintro ⟨k,yes⟩
    unfold compareAt at yes
    split at yes <;> try contradiction
    rename_i fmt grammar
    split at yes <;> try contradiction
    rename_i e parsed
    split at yes <;> try contradiction
    rename_i s chosen
    obtain ⟨c,issued,y,same,stable⟩ := (q.comparison_iff (signatures [mode]) text files pick j w
      p s (ids e) expected asking).mp
      ⟨⟨fmt,grammar,parsed⟩,selected_signature mode hint chosen,k,yes⟩
    exact ⟨e,s,c,issued,y,chosen,same,stable⟩
  · rintro ⟨e,s,c,issued,y,chosen,same,stable⟩
    obtain ⟨⟨fmt,grammar,parsed⟩,_,k,yes⟩ := (q.comparison_iff (signatures [mode]) text files pick j w
      p s (ids e) expected asking).mpr ⟨c,issued,y,same,stable⟩
    exact ⟨k,by simpa only [compareAt,grammar,parsed,chosen] using yes⟩

end Selection

#print axioms selected_iff

#print axioms exact_edge
#print axioms stable
#print axioms occurrence_evidence
#print axioms comparison_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Question
