module

public import Mettapedia.GSLT.Compilation.Correctness.FormationChoices
public import Mettapedia.GSLT.Compilation.Correctness.GuardedSources

/-!
# A finite selection of authored rewrites as guarded inferences

A choice fixes a source position, the sorts left implicit at that
position and a constructor for each collection. Its inference has the
same label, hypotheses and endpoints. The checked declaration reader
then forms the inference under the selected scopes. During replay the
same sort arguments are required at every citation of this declaration.

A whole presentation can be selected in order, or a proof can name
particular positions several times with distinct formations. The two
views use the same selection operation. Equations are separate from
the rewrite projection considered here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SelectedFamilies

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricDecode (heads Declarations Rule)
open TypedOccurrenceReader (Reading)
open ModuleGrammar (Entry Reader Files)
open ModuleReplay (Offer accept record)

variable {l : LanguageDef.Source} (R : Reading l)

/-- Reattach the label at the original position, even when two
otherwise identical declarations have different labels. -/
def inference (s : R.Selection) : Scheme (heads R.source.families) Rule :=
  ⟨[],.nil,{s.result.schema with label := s.result.source.name}⟩

def compile (xs : List R.Selection) : Declarations (heads R.source.families) :=
  {R.source.signature with rules := xs.map (inference R)}

def source (xs : List R.Selection) : ParametricDecode.Context :=
  ⟨R.source.families,compile R xs⟩

variable (xs : List R.Selection)

theorem labels :
    (compile R xs).rules.map (·.body.label) =
      (xs.map (·.position)).map (fun i => (l.rewrites.get i).name) := by
  simp only [compile,inference,List.map_map,Function.comp_def,Reading.Selection.source_eq]

def Ordered : Prop := xs.map (·.position) = List.finRange l.rewrites.length

theorem ordered_labels (e : Entry) (r : Reading e.language) (ids : List r.Selection)
    (ok : Ordered r ids) :
    (compile r ids).rules.map (·.body.label) = e.toAssembled.written.rewrites.map (·.name) := by
  rw [labels,show ids.map (·.position) = _ from ok,← e.ordered_labels.1]
  apply List.ext_getElem
  · simp
  · intro i h k
    simp

abbrev Position := FamilyFormation.Position (compile R xs)

def original (i : Position R xs) : R.Selection :=
  xs.get ⟨i.val,by simpa [compile] using i.isLt⟩

theorem rule_at (i : Position R xs) :
    (compile R xs).rules.get i = inference R (original R xs i) := by
  have hi : i.val < (xs.map (inference R)).length := i.isLt
  exact List.getElem_map (f := inference R) (l := xs) (i := i.val) (h := hi)

theorem unquantified (i : Position R xs) : ((compile R xs).rules.get i).names = [] := by
  rw [rule_at]
  rfl

def supplied (i : Position R xs) : FamilyFormation.Arguments (compile R xs) i :=
  cast (congrArg (fun names => List (Ty (heads R.source.families) (Parameter names)))
    (unquantified R xs i).symm) (original R xs i).supplied

/-- Selection does not infer a second set of sort arguments. -/
def instanceAt (i : Position R xs) :=
  SortEnumeration.accept R.source.families (compile R xs) i (supplied R xs i)

theorem instanceAt_iff (i : Position R xs) :
    (instanceAt R xs i).isSome ↔
      ∃ s : FamilyFormation.Site (compile R xs), s.position = i ∧
        s.arguments = supplied R xs s.position := by
  constructor
  · unfold instanceAt SortEnumeration.accept
    split
    · exact fun _ => ⟨⟨_,_,_,by assumption⟩,rfl,rfl⟩
    · simp
  · rintro ⟨⟨j,ts,body,ok⟩,rfl,same⟩
    change ts = supplied R xs j at same
    subst ts
    unfold instanceAt SortEnumeration.accept
    split
    · rfl
    · rename_i h
      rw [ok] at h
      contradiction

def Formed := ∀ i : Position R xs,
  ∃ body, FamilyFormation.Formed (compile R xs) i (supplied R xs i) body

def forms : Bool :=
  (List.finRange (compile R xs).rules.length).all (fun i => (instanceAt R xs i).isSome)

theorem forms_iff : forms R xs ↔ Formed R xs := by
  simp only [forms,Formed,List.all_eq_true,List.mem_finRange,forall_const,instanceAt_iff]
  constructor
  · intro checked i
    obtain ⟨⟨j,ts,b,ok⟩,rfl,same⟩ := checked i
    change ts = supplied R xs j at same
    subst ts
    exact ⟨b,(FamilyFormation.validate_iff _ _ _ _).mp ok⟩
  · intro checked i
    obtain ⟨body,h⟩ := checked i
    exact ⟨⟨i,_,body,(FamilyFormation.validate_iff _ _ _ body).mpr h⟩,rfl,rfl⟩

/-- Data from a candidate derivation must recover checked source choices
and every explicit collection head in the source file. -/
def read (e : Entry) (input : List (Offer R)) : Option (List R.Selection) := do
  let chosen ← input.mapM (accept R)
  guard (e.retains R chosen)
  guard (forms R chosen)
  return chosen

theorem read_iff (e : Entry) (input : List (Offer R)) :
    read R e input = some xs ↔
      xs.map (record R) = input ∧ e.Respects R xs ∧ Formed R xs := by
  simp [read,Option.bind_eq_some_iff,ModuleReplay.accept_all,Entry.retains_iff,forms_iff]

/-- Every checked selection occurs at all sufficiently large finite
stages. This applies to repeated positions with unrelated choices. -/
theorem occurs (e : Entry) :
    (∃ n, ∀ m ≥ n, ∀ s ∈ xs, s ∈ FormationChoices.authored R e s.position m) ↔
      e.Respects R xs := by
  constructor
  · rintro ⟨n,h⟩ s mem
    exact (FormationChoices.authored_iff R e s).mp ⟨n,h n le_rfl s mem⟩
  · exact FormationChoices.all_visits R e xs

variable {V : Type} [DecidableEq V]
  (B : Frame (ParametricSource.objects (compile R xs) V)) [DecidableEq B.Names]
  (C : GuardedPremises.Interpretation B)

def replay :=
  FamilyFormation.Replay.verify (compile R xs) B C (fun s _ => s.arguments = supplied R xs s.position)

def Derives :=
  FamilyFormation.DerivesWithin (compile R xs) B C (fun s _ => s.arguments = supplied R xs s.position)

theorem replay_iff (s : FamilyFormation.Request (compile R xs) B) :
    (∃ moves, replay R xs B C s moves) ↔
      Derives R xs B C s :=
  (FamilyFormation.Replay.verify_iff _ _ _ (fun site _ => site.arguments = supplied R xs site.position) s).trans
    (FamilyFormation.selected_execution_iff _ _ _ _ _)


/-- The selected parser derivation and the selected type solutions are
visible together at one finite stage. Every machine proof is then
recoverable by a finite list of checked instructions. -/
theorem from_source (reader : Reader) (files : Files String) (policy : ApplicationPolicy)
    (e : Entry) (r : Reading e.language) (ids : List r.Selection) (data : List (Offer r))
    (frame : Frame (ParametricSource.objects (compile r ids) V)) [DecidableEq frame.Names]
    (guards : GuardedPremises.Interpretation frame)
    (goal : FamilyFormation.Request (compile r ids) frame) :
    (∃ n p moves, (p,e) ∈ reader.entriesAt files policy n ∧
        (∀ id ∈ ids, id ∈ FormationChoices.authored r e id.position n) ∧
        read r e data = some ids ∧ replay r ids frame guards goal moves) ↔
      reader.Selects files policy e ∧ ids.map (record r) = data ∧ e.Respects r ids ∧
        Formed r ids ∧ Derives r ids frame guards goal := by
  constructor
  · rintro ⟨n,p,moves,parsed,_,checked,ran⟩
    obtain ⟨cited,authored,formed⟩ := (read_iff r ids e data).mp checked
    exact ⟨(reader.entriesAt_iff files policy e).mp ⟨n,p,parsed⟩,cited,authored,formed,
      (replay_iff r ids frame guards goal).mp ⟨moves,ran⟩⟩
  · rintro ⟨selected,cited,authored,formed,run⟩
    obtain ⟨p,parsed⟩ := (reader.entry_iff files policy e).mpr selected
    obtain ⟨i,visible⟩ := reader.entry_eventually files policy parsed
    obtain ⟨j,seen⟩ := (occurs r ids e).mpr authored
    obtain ⟨moves,ran⟩ := (replay_iff r ids frame guards goal).mpr run
    exact ⟨max i j,p,moves,visible _ (le_max_left ..),seen _ (le_max_right ..),
      (read_iff r ids e data).mpr ⟨cited,authored,formed⟩,ran⟩

end Mettapedia.GSLT.Compilation.Correctness.SelectedFamilies

#print axioms Mettapedia.GSLT.Compilation.Correctness.SelectedFamilies.ordered_labels
#print axioms Mettapedia.GSLT.Compilation.Correctness.SelectedFamilies.forms_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.SelectedFamilies.read_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.SelectedFamilies.replay_iff

#print axioms Mettapedia.GSLT.Compilation.Correctness.SelectedFamilies.from_source
