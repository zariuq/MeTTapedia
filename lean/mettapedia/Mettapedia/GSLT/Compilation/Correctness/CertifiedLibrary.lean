module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedStages
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Printer

/-!
# Operational and inference programs from one selected module

An installed module retains the original parse and the selected declaration
family. The operational image is the library used by ordinary authored
stages. Its inference program is interpreted over a supplied frame. The
relationship between that interpretation and an external relation provider
is an additional semantic question.

For consumers restricted to ordinary stages the object projection is
printed and read back. Acceptance requires equality of the selected value,
the complete installed language and the relation signature. This check is
also available with other proposed serializations of the projection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Control (FrameSet)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open ModuleGrammar ModuleGrammar.Proofs
open AuthoredCompilation (Declaration DeclaredImage present)
open AuthoredStages (Stage)
open FormationLaws (relations prepared)
open TypedSourceContexts (ruleBody equationBody)

structure ModuleAt (input : Files String) (q : Request) where
  parse : Reader.Parse
  family : Assembly
  entry : Declaration
  evidence : Accepted Notation.reader input q direct parse family entry

variable {input : Files String} {q : Request}

/-- Verification of a parse uses replay, independently of chart saturation. -/
def verify (input : Files String) (q : Request) (p : Reader.Parse) :
    List (ModuleAt input q) :=
  match parsed : Notation.reader.fileTrees input p with
  | none => []
  | some trees =>
    match selected : read q trees with
    | none => []
    | some s => (installs direct s).attach.map fun d =>
      ⟨p,s,d.val,⟨⟨trees,parsed,(read_iff ..).mp selected⟩,(installs_iff ..).mp d.property⟩⟩

theorem verify_iff (p : Reader.Parse) (s : Assembly) (d : Declaration) :
    (∃ a ∈ verify input q p, a.family = s ∧ a.entry = d) ↔
      Accepted Notation.reader input q direct p s d := by
  constructor
  · rintro ⟨a,hit,rfl,rfl⟩
    have h := a.evidence
    unfold verify at hit
    split at hit
    · contradiction
    split at hit
    · contradiction
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
    exact h
  · rintro ⟨⟨trees,parsed,selected⟩,installed⟩
    unfold verify
    split <;> rename_i eq
    · rw [parsed] at eq
      contradiction
    obtain rfl := Option.some.inj (parsed.symm.trans eq)
    split <;> rename_i eq
    · rw [(read_iff ..).mpr selected] at eq
      contradiction
    obtain rfl := Option.some.inj (((read_iff ..).mpr selected).symm.trans eq)
    exact ⟨_,List.mem_map.mpr ⟨⟨d,(installs_iff ..).mpr installed⟩,List.mem_attach ..,rfl⟩,rfl,rfl⟩

namespace ModuleAt

variable (a : ModuleAt input q) (env : Engine.RelationEnv)

abbrev definition := a.entry.language
abbrev signature := a.family.typed.context.signature
def result : DeclaredImage := present env Declaration.language a.parse a.entry

theorem source : a.entry.source = a.family.entry := a.evidence.2.1

theorem vocabulary : a.entry.installation.receiver.relations = relations a.family :=
  a.evidence.2.2.2

theorem labels :
    a.definition.rewrites.map (·.name) = a.family.entry.toAssembled.written.rewrites.map (·.name) ∧
    a.definition.equations.map (·.name) = a.family.entry.toAssembled.written.equations.map (·.name) := by
  rw [← a.source]
  exact a.entry.installation.labels

theorem bodies :
    a.definition.rewrites.map ruleBody = a.family.entry.language.rewrites.map LocalFreshness.rule ∧
    a.definition.equations.map equationBody = a.family.entry.language.equations.map LocalFreshness.law := by
  rw [← a.source]
  exact a.entry.installation.chosen.projected

theorem sites :
    (∀ i, (a.result env).program.image.rules.get i =
      ScopedPremiseCorrespondence.RequestInputs.encode .schematic (a.definition.rewrites.get i)) ∧
    a.definition.rewrites.length = a.family.entry.language.rewrites.length ∧
    (a.result env).program.laws.length = a.family.entry.language.equations.length := by
  rw [← a.source]
  exact ⟨ScopedPremiseCorrespondence.RequestInputs.rule_at .schematic env _,
    a.entry.installation.chosen.counts.1,
    (List.length_map _).trans a.entry.installation.chosen.counts.2⟩

theorem inference (i : Fin a.family.origins.length) :
    ∃ k : FamilyFormation.Site a.signature, k.position.val = i.val ∧
      (a.signature.rules.get k.position).body.label = (a.family.origins.get i).inference.name ∧
      (a.family.inferences.map Proofs.signature)[i.val]? =
        some (Proofs.signature (a.family.origins.get i).inference) := by
  obtain ⟨_,_,⟨_,_,selected⟩,formed⟩ := a.evidence.1
  exact Proofs.site_at selected (prepared _ formed) i

theorem firings (m : ScopedContexts.Reading) (order : Nat → Bool)
    (x : Pattern) (w : Witness) (y : Pattern) :
    ScopedContexts.fires m order (a.result env).program x w y ↔
      StepValid env a.definition x w y (ScopedContexts.policy env a.definition m) :=
  ScopedContexts.fires_iff env a.definition m order x w y

theorem judgments {V : Type} [DecidableEq V] (B : Frame (ParametricSource.objects a.signature V))
    (C : GuardedPremises.Interpretation B) (s : FamilyFormation.Request a.signature B) :
    (FamilyFormation.program a.signature B C).leastModel s () ↔
      FamilyFormation.Derives a.signature B C s :=
  FamilyFormation.transform_iff a.signature B C s

/-- Equality at the common object language, with ownership checked
against the full application value. The parse remains available on
each side of this comparison. -/
def compatible (b : Stage) : Bool :=
  b.entry.source.name == a.family.entry.name &&
  Owned.same b.entry.source.value a.family.entry.value &&
  decide (b.definition = a.definition) &&
  b.entry.installation.receiver.relations == relations a.family

theorem compatible_iff (b : Stage) :
    a.compatible b ↔ b.entry.source.name = a.family.entry.name ∧
      b.entry.source.value = a.family.entry.value ∧ b.definition = a.definition ∧
      b.entry.installation.receiver.relations = relations a.family := by
  simp [compatible,Owned.same_iff,and_assoc]

def projection : Files String :=
  let docs := a.family.entry.files
  Files.mk (docs.library.map fun d => (d.1, Printer.printDocument d.2)) (Printer.printDocument docs.main)

def stages (proposal : Files String) (m : ScopedContexts.Reading) (order : Nat → Bool)
    (places : LanguageDef.Source → FrameSet) (rounds : Nat) : Option (List Stage) :=
  (Stage.packed env Notation.source proposal .nominal (direct a.family) m order places rounds).map
    (List.filter a.compatible)

theorem retained {proposal : Files String} {m : ScopedContexts.Reading} {order : Nat → Bool}
    {places : LanguageDef.Source → FrameSet} {rounds : Nat} {output : List Stage}
    (done : a.stages env proposal m order places rounds = some output)
    {b : Stage} (member : b ∈ output) :
    b.provider = env ∧ b.files = proposal ∧ b.entry.source.value = a.family.entry.value ∧
    b.definition = a.definition ∧
    (⟨b.definition,b.result.program⟩ : Σ l : LanguageDef.Source, PathsModulo.Library l.rewrites.length) =
      ⟨a.definition,(a.result env).program⟩ := by
  obtain ⟨batch,packed,rfl⟩ := Option.map_eq_some_iff.mp done
  obtain ⟨hit,agrees⟩ := List.mem_filter.mp member
  obtain ⟨_,value,same,_⟩ := (a.compatible_iff b).mp agrees
  unfold Stage.packed at packed
  split at packed
  · contradiction
  obtain rfl := Option.some.inj packed
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
  refine ⟨rfl,rfl,value,same,?_⟩
  exact congrArg (fun l : LanguageDef.Source =>
    (⟨l,ScopedContexts.compile env l⟩ : Σ l : LanguageDef.Source, PathsModulo.Library l.rewrites.length)) same

end ModuleAt

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages
