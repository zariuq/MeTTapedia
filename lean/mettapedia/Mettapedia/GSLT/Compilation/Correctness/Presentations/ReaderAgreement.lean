module

public import Mettapedia.GSLT.Compilation.Correctness.Presentations.IndexedApplications
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LocalApplications

/-!
# Where the source readers agree

The ordinary and parameterized front ends can both reach the same
declarations. The comparison includes formation markers, repeated
occurrences, local contexts and ordered providers. A supplied notation
may change a reading. The indexed comparison is on the common vocabulary,
before any extra notation is added.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.GSLT.LanguageDef
open ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files Reader)
open IndCompiler.Contextual
open DependentJudgments
open SortReadback (bind_ok)

namespace ReadingAgreement

variable {src : ParametricAssembly.Source Atom} {tree : Atom} {pick : Option String}
    {docs : Files Atom} {library : JudgmentTelescopes.Library}

/-- The formation pass uses the same headers, block positions and
source rows if every successful block pass agrees. -/
theorem annotations {a b : TheoryArguments.Selected}
    (blocks : a.blocks = b.blocks)
    (each : ∀ rd x, a.read rd = .ok x → b.read rd = .ok x)
    {s : MovementTelescopes.Selection} (advice : Motion.Advice)
    (ok : Formation.annotated a advice = .ok (some s)) :
    Formation.annotated b advice = .ok (some s) := by
  rcases a with ⟨ds,f⟩
  rcases b with ⟨es,g⟩
  change ds = es at blocks
  subst es
  change ∀ rd x, f rd = .ok x → g rd = .ok x at each
  unfold Formation.annotated at ok ⊢
  dsimp only at ok ⊢
  split at ok
  · cases ok
  rename_i markers
  obtain ⟨⟨ann,s₁⟩,headers,ok⟩ := bind_ok ok
  obtain ⟨⟨js,s₂⟩,modes,ok⟩ := bind_ok ok
  split at ok <;> try contradiction
  rename_i unique
  obtain ⟨hs,typed,ok⟩ := bind_ok ok
  obtain ⟨selected,read,ok⟩ := bind_ok ok
  have same := each _ _ read
  simp only [markers,headers,modes,unique,typed,same,↓reduceIte,bind,Except.bind]
  exact ok

/-- This covers theories with any number of formal or actual arguments,
including repeated and discarded arguments, in a file without imports. -/
theorem local_formation {a : TheoryArguments.Selected}
    (parsed : ParametricAssembly.decompose tree = .ok src) (localFile : src.spine.imports = [])
    (applied : TheoryArguments.select [] tree pick = .ok a)
    {s : MovementTelescopes.Selection} (advice : Motion.Advice)
    (ok : Formation.annotated a advice = .ok (some s)) :
    ∃ b, TheoryArguments.closed [] tree pick = .ok b ∧
      Formation.annotated b advice = .ok (some s) := by
  obtain ⟨b,seen,blocks,each⟩ := TheoryArguments.local_agreement parsed localFile applied
  exact ⟨b,seen,annotations blocks each advice ok⟩

/-- A shared closed selection, including across imports, agrees with
the telescope reader on every subsequent choice of block syntax. -/
theorem site_reader {a : TheoryArguments.Selected}
    (closed : TheoryArguments.closed library tree pick = .ok a)
    {s : MovementTelescopes.Selection}
    (read : a.read MovementTelescopes.sectionAt = .ok s) :
    Motion.selectSites library tree pick = Motion.resolveSelection library tree pick s Motion.infer :=
  Motion.selectSites_before (by rwa [TheoryArguments.closed_reader closed] at read)

/-- The indexed reader contributes operation declarations and movement
sites. With no judgment headers it cannot add an inference to a
computed judgment. -/
theorem indexed_conclusions {result : MovementTelescopes.Selection}
    (indexed : Indexed.select library tree pick {} = .ok result) :
    Motion.admitConclusions result = .ok result := by
  simp only [Indexed.select] at indexed
  split at indexed <;> try contradiction
  obtain ⟨_,_,indexed⟩ := bind_ok indexed
  split at indexed <;> try contradiction
  obtain ⟨_,_,indexed⟩ := bind_ok indexed
  obtain ⟨_,_,indexed⟩ := bind_ok indexed
  obtain ⟨_,_,indexed⟩ := bind_ok indexed
  simp only [Indexed.selection] at indexed
  split at indexed <;> try contradiction
  obtain ⟨_,_,indexed⟩ := bind_ok indexed
  obtain ⟨_,_,indexed⟩ := bind_ok indexed
  split at indexed <;> try contradiction
  obtain ⟨_,_,indexed⟩ := bind_ok indexed
  split at indexed <;> try contradiction
  cases indexed
  unfold Motion.admitConclusions
  rw [ite_eq_left]
  unfold Motion.ordinaryConclusions
  refine List.all_eq_true.mpr (fun x _ => ?_)
  cases x.statement <;> rfl

def inherited (lib : JudgmentTelescopes.Library) (file : Atom) (name : Option String)
    (s : MovementTelescopes.Selection) : LbnfDecode.Decode Unit :=
  if s.parts.any (fun | .objects (.inductives _) => true | _ => false) then
    DependentFormation.Inherited.check lib file name
  else pure ()

/-- The ordinary front end can defer an inductive block to the indexed
reader after lexical preparation. These are syntactic conditions on the
file, independent of formation or the resulting rule list. -/
structure IndexedBlock (library : JudgmentTelescopes.Library) (tree : Atom)
    (pick : Option String) where
  written : MovementTelescopes.Selection
  prepared : MovementTelescopes.Selection
  resolved : MovementTelescopes.Selection
  source : Motion.writtenSites library tree pick = .ok written
  ordinary : ProfileMessages.expand written = none
  inheritedOk : inherited library tree pick written = .ok ()
  scalar : (Motion.collections (Motion.supplyResults written)).isEmpty
  blocks : Blocks.prepare (Motion.supplyResults written) = .ok prepared
  lexical : Ordinary.protect prepared = .ok resolved
  indexed : resolved.parts.any fun
    | .objects (.inductives _) => true
    | _ => false

theorem IndexedBlock.agree (overlap : IndexedBlock library tree pick)
    {result : MovementTelescopes.Selection}
    (indexed : Indexed.select library tree pick {} = .ok result) :
    Motion.selectSites library tree pick = .ok result := by
  rw [Motion.selectSites,Motion.selectRaw,overlap.source]
  change Motion.resolveSelection library tree pick overlap.written Motion.infer = _
  have scopeOk := overlap.inheritedOk
  unfold inherited at scopeOk
  have link : Links.ordinary library tree pick (Motion.supplyResults overlap.written)
      Motion.infer = .ok result := by
    simp only [Links.ordinary,overlap.blocks,overlap.lexical,bind,Except.bind,indexed]
    split
    · rfl
    · rename_i missing
      exact (missing overlap.indexed).elim
  have raw : Motion.resolveRaw library tree pick overlap.written Motion.infer = .ok result := by
    simp only [Motion.resolveRaw,overlap.ordinary,overlap.scalar,Bool.not_true,
      Bool.and_false,Bool.false_eq_true,↓reduceIte,link]
    split
    · rename_i has
      split at scopeOk
      · rw [scopeOk]; rfl
      · rename_i no
        exact (no has).elim
    · rfl
  rw [Motion.resolveSelection,raw]
  exact indexed_conclusions indexed

/-- Recover this comparison directly from the selected blocks. The
test is independent of the indexed elaboration and the service table. -/
def inductiveBlock (lib : JudgmentTelescopes.Library) (file : Atom) (name : Option String) :
    Option (IndexedBlock lib file name) :=
  match found : Motion.writtenSites lib file name with
  | .error _ => none
  | .ok s =>
    if ordinary : ProfileMessages.expand s = none then
      if validity : inherited lib file name s = .ok () then
       if scalar : (Motion.collections (Motion.supplyResults s)).isEmpty then
        match made : Blocks.prepare (Motion.supplyResults s) with
        | .error _ => none
        | .ok b =>
          match opened : Ordinary.protect b with
          | .error _ => none
          | .ok c =>
            if hasIndex : c.parts.any (fun | .objects (.inductives _) => true | _ => false) then
              some ⟨s,b,c,found,ordinary,validity,scalar,made,opened,hasIndex⟩
            else none
       else none
      else none
    else none

theorem indexed_sites {result : MovementTelescopes.Selection}
    (shared : (inductiveBlock library tree pick).isSome)
    (indexed : Indexed.select library tree pick {} = .ok result) :
    Motion.selectSites library tree pick = .ok result :=
  ((inductiveBlock library tree pick).get shared).agree indexed

/-- With the same hints, provider vocabulary and named objects the
two choices result in literally the same contextual program. -/
theorem IndexedBlock.program (s : Selection) (overlap : IndexedBlock docs.library docs.main s.name)
    {result : MovementTelescopes.Selection}
    (indexed : Indexed.select docs.library docs.main s.name {} = .ok result) :
    ({s with indexed? := none} : Selection).read docs =
      ({s with indexed? := some {}} : Selection).read docs := by
  simp only [Selection.read,Selection.declarations,Selection.selectedSites,
    overlap.agree indexed,indexed,Selection.services]

/-- The selected programs agree on the very parse supplied to both
installations. In particular every use of a provider keeps its ordinal. -/
theorem installed {r : Reader} {files : Files String} {p : Reader.Parse} (env : Atom)
    (seen : r.fileTrees files p = some docs) (overlap : IndexedBlock docs.library docs.main pick)
    {ordinary : SourceInstallation.Selected ⟨r,files,SourceInstallation.selection pick env⟩ p}
    (indexed : IndexedApplications.Checked r files pick p env {}) :
    ordinary.program = indexed.program := by
  obtain ⟨d,r₁,a⟩ := (Installation.submitted _ _ _ ordinary.checked).2.1
  obtain ⟨d',r₂,b⟩ := (Installation.submitted _ _ _ indexed.checked).2.1
  cases Option.some.inj (seen.symm.trans r₁)
  cases Option.some.inj (seen.symm.trans r₂)
  let s := SourceInstallation.selection pick env
  let t : Selection := {s with indexed? := some {}}
  have left : s.read docs = .ok ordinary.program := (s.read_iff ..).mpr a
  have right : t.read docs = .ok indexed.program := (t.read_iff ..).mpr b
  have common : s.read docs = t.read docs := IndexedBlock.program s overlap b.1
  exact Except.ok.inj (left.symm.trans (common.trans right))

/-- Characterize a successful installation by its reading and formation.
The proof of admission belongs to the proposed program, whatever route
was used to obtain that program. -/
theorem installation {s : Source} {p : Reader.Parse} (seen : s.parser.fileTrees s.input p = some docs)
    (P : Program) :
    (∃ i : SourceInstallation.Selected s p, i.program = P) ↔
      s.pick.read docs = .ok P ∧ ∃ c, SourceInstallation.proposal P.root = some c ∧ P.accepts c := by
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨_,⟨d,h,provided⟩,formed⟩ := Installation.submitted _ _ _ i.checked
    cases Option.some.inj (seen.symm.trans h)
    exact ⟨(s.pick.read_iff ..).mpr provided,formed⟩
  · rintro ⟨issued,c,proposed,accepted⟩
    have formed := P.accepts_iff.mp ⟨c,accepted⟩
    let stage : Installation := ⟨s,P,⟨docs,(s.parser.fileTrees_iff ..).mp ⟨p,seen⟩,
      (s.pick.read_iff ..).mp issued⟩,formed.1,formed.2⟩
    refine ⟨⟨stage,?_⟩,rfl⟩
    rw [Installation.submit_eq _ _ _ seen]
    unfold Installation.submitParsed
    split
    · rename_i bad
      rw [issued] at bad
      contradiction
    · rename_i other read
      cases Except.ok.inj (issued.symm.trans read)
      simp only [proposed,dite_eq_left accepted]
      rfl

/-- On the overlap, successful installation by either method suffices.
The environment is fixed, including dependent provider keys. -/
theorem both {r : Reader} {files : Files String} {p : Reader.Parse} (env : Atom)
    (seen : r.fileTrees files p = some docs) (overlap : IndexedBlock docs.library docs.main pick)
    {result : MovementTelescopes.Selection}
    (indexed : Indexed.select docs.library docs.main pick {} = .ok result) (P : Program) :
    (∃ i : SourceInstallation.Selected ⟨r,files,SourceInstallation.selection pick env⟩ p,
      i.program = P) ↔
      ∃ i : IndexedApplications.Checked r files pick p env {}, i.program = P := by
  let s := SourceInstallation.selection pick env
  let t : Selection := {s with indexed? := some {}}
  refine (installation (s := ⟨r,files,s⟩) (p := p) seen P).trans
    (Iff.trans ?_ (installation (s := ⟨r,files,t⟩) (p := p) seen P).symm)
  exact and_congr_left fun _ => iff_of_eq (congrArg (fun m : Except String Program => m = .ok P)
    (IndexedBlock.program s overlap indexed))

#print axioms both
#print axioms local_formation
#print axioms site_reader
#print axioms installed

end ReadingAgreement
end Mettapedia.GSLT.Compilation.Correctness
