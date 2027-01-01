module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentOwnership

public import Mettapedia.GSLT.Compilation.Correctness.ModuleTrees
public import Mettapedia.GSLT.Compilation.Correctness.GuardedFamilies
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentFormation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode

/-!
# Judgment and polymorphic declarations in complete source programs

A theory may supply evidence rules in addition to its terms, or use
families of sorts directly. The first reading retains the ordinary
module evaluation and the selected judgment blocks. The second uses
the parametric signature algebra. Both issue all checked formations
of every declaration at the corresponding original position.

Dependency keys are the written file names. An import of an ordinary
module can select one of its theories. Parametric imports select the
declared closed export. Parameter passing, joins and shared applications
use the module planner in both readings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open LbnfDecode (Decode)
open Judgments (Blocks)

theorem option_iff {A : Type} (x : Decode A) (a : A) :
    x.toOption = some a ↔ x = .ok a := by
  cases x <;> simp [Except.toOption]

namespace Proofs

abbrev Authored := Owned.Source Blocks

def modules (files : Files Authored) : Files Document :=
  ⟨files.library.map (fun x => (x.1,x.2.document)),files.main.document⟩

def decode (files : Files Atom) : Option (Files Authored) := do
  let lib ← files.library.mapM fun (file,tree) => do
    return (file,← (Owned.read tree).toOption)
  return ⟨lib,← (Owned.read files.main).toOption⟩

structure Assembly where
  entry : Entry
  family : Owned.Family Blocks
  typed : JudgmentFormation.Reading

def select (docs : Files Authored) : Option Assembly := do
  guard (docs.library.map Prod.fst).Nodup
  let entry ← Entry.choose (modules docs) .nominal
  let family ← (Owned.select docs.library docs.main entry.value).toOption
  let typed ← (JudgmentFormation.read entry.language family.contents).toOption
  return ⟨entry,family,typed⟩

def assemble (files : Files Atom) : Option Assembly := (decode files).bind select

/-- Selection keeps the origin of each declaration. The syntax projection
of the interpreted declaration family is the value of the selected
theory application, including all its instantiated imports. -/
def Selected (docs : Files Authored) (s : Assembly) : Prop :=
  (docs.library.map Prod.fst).Nodup ∧ modules docs = s.entry.files ∧ s.entry.Selected .nominal ∧
  Owned.apply docs.library docs.main = .ok s.family ∧ s.family.objects = s.entry.value ∧
  JudgmentFormation.read s.entry.language s.family.contents = .ok s.typed

theorem select_iff (docs : Files Authored) (s : Assembly) :
    select docs = some s ↔ Selected docs s := by
  obtain ⟨e,bs,r⟩ := s
  by_cases valid : (docs.library.map Prod.fst).Nodup
  · simp [select,Selected,valid,Option.bind_eq_some_iff,guard,
      Entry.choose_iff,option_iff,Owned.selected_iff,and_assoc]
  · simp [select,Selected,valid,guard]

theorem assemble_iff (files : Files Atom) (s : Assembly) :
    assemble files = some s ↔ ∃ docs, decode files = some docs ∧ Selected docs s := by
  simp only [assemble,Option.bind_eq_some_iff,select_iff]

def declarations (files : Files Atom) : Option ParametricDecode.Context :=
  (assemble files).map (fun s => s.typed.context)


theorem linked {A B : Type} {x : Decode A} {f : A → Decode B} {y : B}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

theorem ordered_map {A B : Type} {f : A → Decode B} {xs : List A} {ys : List B}
    (fromName : A → String) (toName : B → String)
    (label : ∀ a b, f a = .ok b → toName b = fromName a)
    (ok : xs.mapM f = .ok ys) : ys.map toName = xs.map fromName := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl := Except.ok.inj ok
    rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨a,head,tail⟩ := linked ok
    obtain ⟨more,next,eq⟩ := linked tail
    obtain rfl := Except.ok.inj eq
    exact congrArg₂ List.cons (label _ _ head) (ih next)

open Mettapedia.GSLT.LanguageDef.Parametric
  (Sorts Scheme)
open ParametricDecode (Rule)

theorem inference_label (H : Sorts) (a : Judgments.Inference) (b : Scheme H Rule)
    (ok : JudgmentFormation.inference H a = .ok b) :
    b.body.label = a.name := by
  unfold JudgmentFormation.inference at ok
  split at ok
  case isFalse => contradiction
  obtain ⟨s,seen,out⟩ := linked ok
  obtain rfl := Except.ok.inj out
  unfold ParametricDeclarations.rule at seen
  obtain ⟨_,_,next⟩ := linked seen
  obtain ⟨_,_,next⟩ := linked next
  obtain ⟨_,_,out⟩ := linked next
  obtain rfl := Except.ok.inj out
  rfl

theorem choice_label (l : LanguageDef.Source) {H : Sorts} (d : ParametricDecode.Declarations H)
    (position : Nat → Nat) (a : Judgments.Inference × Nat) (b : Scheme H Rule)
    (ok : JudgmentFormation.choose l d a.1 (position a.2) = .ok b) :
    b.body.label = a.1.name := by
  obtain ⟨selected,member,read⟩ :=
    (JudgmentFormation.chosen_iff l d a.1 b).mp ⟨position a.2,ok⟩
  exact (inference_label H selected b read).trans (JudgmentViews.positions l member).1

theorem names_checked {x y : ParametricDecode.Context}
    (h : ParametricImports.checkNames x = .ok y) : y = x := by
  unfold ParametricImports.checkNames at h
  split at h <;> split at h <;> first | contradiction | exact (Except.ok.inj h).symm

/-- The selected sequence contains one position per written inference.
Repeated names do not identify positions. -/
theorem orderedAt {l : LanguageDef.Source} {bs : List Blocks} {r : JudgmentFormation.Reading}
    {position : Nat → Nat} (h : JudgmentFormation.readAt position l bs = .ok r) :
    r.formation = bs.flatMap Blocks.formation ∧
    r.context.signature.rules.map (·.body.label) =
      (bs.flatMap Blocks.inferences).map (·.name) := by
  unfold JudgmentFormation.readAt at h
  obtain ⟨vocab,_,next⟩ := linked h
  obtain ⟨js,_,next⟩ := linked next
  dsimp only at next
  obtain ⟨rs,read,next⟩ := linked next
  obtain ⟨_,_,next⟩ := linked next
  obtain ⟨_,checked,out⟩ := linked next
  obtain rfl := names_checked checked
  obtain rfl := Except.ok.inj out
  refine ⟨rfl,?_⟩
  have mapped := ordered_map (Judgments.Inference.name ∘ Prod.fst) (·.body.label)
    (choice_label l _ position) read
  rwa [← List.map_map,List.zipIdx_map_fst] at mapped

theorem ordered {l : LanguageDef.Source} {bs : List Blocks} {r : JudgmentFormation.Reading}
    (h : JudgmentFormation.read l bs = .ok r) :
    r.formation = bs.flatMap Blocks.formation ∧
    r.context.signature.rules.map (·.body.label) =
      (bs.flatMap Blocks.inferences).map (·.name) :=
  orderedAt (position := fun _ => 0) h



/-- If every declared rule has a formation, each selected source
inference is the target of an actual compiled site, at its own index. -/
theorem reachable_position {l : LanguageDef.Source} {bs : List Blocks} {r : JudgmentFormation.Reading}
    (h : JudgmentFormation.read l bs = .ok r)
    (admission : FamilyFormation.Admissible r.context.signature)
    (i : Fin (bs.flatMap Blocks.inferences).length) :
    ∃ k : FamilyFormation.Site r.context.signature, k.position.val = i.val ∧
      (r.context.signature.rules.get k.position).body.label =
        ((bs.flatMap Blocks.inferences).get i).name := by
  have labels := (ordered h).2
  have sizes := congrArg List.length labels
  simp only [List.length_map] at sizes
  let j : FamilyFormation.Position r.context.signature := ⟨i.val,by rw [sizes]; exact i.isLt⟩
  obtain ⟨k,same⟩ := (FamilyFormation.admissible_iff _).mp admission j
  refine ⟨k,by rw [same],?_⟩
  rw [same]
  have atIndex := congrArg (fun xs => xs[i.val]?) labels
  have inside : i.val < r.context.signature.rules.length := j.isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem inside,Option.map_some,Option.some.injEq] at atIndex
  exact atIndex


end Proofs

namespace Polymorphic

abbrev Library := List (String × Atom)
abbrev Dependencies := List (String × ParametricAssembly.Dependency)

/-- The supplied treatment of an import selects a reader. Selecting
the typed alternative still requires reconstructing its declarations
from the actual imported tree. -/
def plain (typed : String → Bool) (lib : Library) : List (String × ModuleData) :=
  lib.filterMap fun (file,tree) =>
    if typed file then none else (LbnfDecode.decode tree).toOption.map (file,·)

def dependencies (typed : String → Bool) (lib : Library) :
    Nat → List Import → Decode Dependencies
  | 0, [] => pure []
  | 0, _ :: _ => throw "cyclic parametric import"
  | n+1, imports => imports.mapM fun i => do
    let some tree := lib.lookup i.file | throw s!"unknown import {i.file}"
    if typed i.file then
      let src ← ParametricAssembly.decompose tree
      let prior ← dependencies typed lib n src.spine.imports
      return (i.file,.typed (← ParametricAssembly.read prior tree))
    else
      return (i.file,.ordinary (← LbnfDecode.decode tree) (plain typed lib))

def assemble (typed : String → Bool) (files : Files Atom) : Option ParametricAssembly.Export := do
  guard (files.library.map Prod.fst).Nodup
  let source ← (ParametricAssembly.decompose files.main).toOption
  let deps ← (dependencies typed files.library files.library.length source.spine.imports).toOption
  (ParametricAssembly.read deps files.main).toOption

def Selected (typed : String → Bool) (files : Files Atom) (s : ParametricAssembly.Export) : Prop :=
  (files.library.map Prod.fst).Nodup ∧ ∃ src,
    ParametricAssembly.decompose files.main = .ok src ∧ ∃ deps,
    dependencies typed files.library files.library.length src.spine.imports = .ok deps ∧
    ParametricAssembly.read deps files.main = .ok s

theorem assemble_iff (typed : String → Bool) (files : Files Atom) (s : ParametricAssembly.Export) :
    assemble typed files = some s ↔ Selected typed files s := by
  by_cases valid : (files.library.map Prod.fst).Nodup
  · simp [assemble,Selected,valid,guard,Option.bind_eq_some_iff,option_iff]
  · simp [assemble,Selected,valid,guard]

def declarations (typed : String → Bool) (files : Files Atom) : Option ParametricDecode.Context :=
  (assemble typed files).map ParametricAssembly.Export.declarations

end Polymorphic


/-- The selected reading of a signature. In the polymorphic case,
the caller specifies which dependencies export parametrized signatures. -/
inductive Declarations where
  | judgments
  | polymorphic (typed : String → Bool)

namespace Declarations

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (Sequent)
open ParametricDecode (Context)
open ParametricSource (objects arities)

def read : Declarations → Files Atom → Option Context
  | .judgments => Proofs.declarations
  | .polymorphic typed => Polymorphic.declarations typed

def Provides (docs : Files Atom) (c : Context) : Declarations → Prop
  | .judgments =>
    ∃ src, Proofs.decode docs = some src ∧ ∃ proof, Proofs.Selected src proof ∧ proof.typed.context = c
  | .polymorphic typed =>
    ∃ selected, Polymorphic.Selected typed docs selected ∧ selected.declarations = c

theorem read_iff (kind : Declarations) (docs : Files Atom) (c : Context) :
    kind.read docs = some c ↔ kind.Provides docs c := by
  cases kind with
  | judgments =>
    simp only [read,Proofs.declarations,Option.map_eq_some_iff,Proofs.assemble_iff,Provides]
    constructor
    · rintro ⟨proof,⟨src,first,selection⟩,same⟩
      exact ⟨src,first,proof,selection,same⟩
    · rintro ⟨src,first,proof,selection,same⟩
      exact ⟨proof,⟨src,first,selection⟩,same⟩
  | polymorphic typed =>
    simp [read,Polymorphic.declarations,Option.map_eq_some_iff,
      Polymorphic.assemble_iff,Provides]

variable (kind : Declarations) (R : Reader) (input : Files String) (c : Context)

theorem from_source :
    (∃ n p, (p,c) ∈ R.enumerate input kind.read n) ↔
      ∃ docs, R.Parses input docs ∧ kind.Provides docs c := by
  rw [R.enumerate_iff]
  exact exists_congr fun docs => and_congr_right (fun _ => kind.read_iff docs c)

/-- Selection of a complete source and validation of one explicitly
instantiated rule. The conditional search for other formations is
irrelevant to this witness. -/
theorem formation_iff (i : FamilyFormation.Position c.signature)
    (ts : FamilyFormation.Arguments c.signature i) (body : FamilyFormation.Body c.signature i ts) :
    (∃ n p, (p,c) ∈ R.enumerate input kind.read n ∧
        FamilyFormation.validate c.signature i ts = .ok body) ↔
      ∃ docs, R.Parses input docs ∧ kind.Provides docs c ∧
        FamilyFormation.Formed c.signature i ts body := by
  rw [exists_congr (fun _ => exists_and_right),exists_and_right,kind.from_source,
    FamilyFormation.validate_iff,← exists_and_right]
  exact exists_congr fun _ => and_assoc

variable {V : Type} [DecidableEq V] (B : Frame (objects c.signature V)) (C : GuardedPremises.Interpretation B)
  (s : Sequent (arities c.signature V) B)

/-- A tuple of parse certificates, an admitted formation at each
visited site and exactly the hypotheses of the requested sequent.
No uniform choice of sort arguments is imposed. -/
theorem transform_iff :
    (∃ n p, (p,c) ∈ R.enumerate input kind.read n ∧
      (FamilyFormation.program c.signature B C).leastModel s ()) ↔
      ∃ docs, R.Parses input docs ∧ kind.Provides docs c ∧
        FamilyFormation.Derives c.signature B C s := by
  rw [exists_congr (fun _ => exists_and_right),exists_and_right,kind.from_source,
    FamilyFormation.transform_iff c.signature B C s,← exists_and_right]
  exact exists_congr fun _ => and_assoc

theorem packed_transform_iff {rounds : Nat} {outputs : List (Reader.Parse × Context)}
    (done : R.packed input rounds kind.read = some outputs) :
    (∃ p, (p,c) ∈ outputs ∧
      (FamilyFormation.program c.signature B C).leastModel s ()) ↔
      ∃ docs, R.Parses input docs ∧ kind.Provides docs c ∧
        FamilyFormation.Derives c.signature B C s := by
  rw [← kind.transform_iff R input c B C s, exists_and_right,
    exists_congr (fun _ => exists_and_right), exists_and_right,
    R.packed_iff input rounds done,R.enumerate_iff]

end Declarations


end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar
