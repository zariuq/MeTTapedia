module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionSteps
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CopiedConstructors
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EliminationTags
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Record information for a projection

An explicit structure carries its own marker. An older declaration
licenses a single unmarked constructor after the parameters. Any
further applications advance through indices and leave its type alone.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace RecordSources

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts unit empty)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open Articles (name)
open UnseenValues (head declared atLevel declaredAt atLevelAt sameLevel sameLevelAt headSays saysAt)
open ConstructorLookup (seqTy eta after ctor stop marker flag)
open ConstructorFormation (entryAt closeAt)
open CopiedConstructors (nameAt nextAt)
open InductiveAdmission (abstractHead memberAt firstAt declarationAt declaration)
open DeclaredFeatures (recTy)
open EquationPermission (elimination)
open Elimination (block whereAt formerAt markedAt oneAt)
open BlockFormation (nestedAt)
open AppliedFamily (appAt)
open ContainerInstance (beneath substitute)
open ProjectionInputs (structureAt earlierAt record earlier Rule rulesAt)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

section
variable (τ : Parameter [] → Ty H V)

def namedAt (h : T B Γ head) (c : T B Γ name) : J B Γ :=
  ⟨⟨.inl (judgment% "named"), τ⟩, .cons h (.cons c .nil)⟩

def rowsAt (h : T B Γ head) (k : T B Γ pos) (p : T B (head :: Γ) expr)
    (b : T B Γ block) (g : T B Γ seqTy) : J B Γ :=
  ⟨⟨.inl (judgment% "inside"), τ⟩,
    .cons h (.cons k (.cons (abstractHead p) (.cons b (.cons g .nil))))⟩

def afterAt (i : T B Γ pos) (g f : T B Γ seqTy) : J B Γ :=
  ⟨⟨.inl (judgment% "after"), τ⟩, .cons i (.cons g (.cons f .nil))⟩

def inferredAt (e : T B Γ elimination) : J B Γ :=
  ⟨⟨.inl (judgment% "inferred"), τ⟩, .cons e .nil⟩

def withoutAt : T B Γ eta :=
  .op (.inl ⟨.declared ⟨.inl (operation% "WithoutEta"), τ⟩, rfl⟩) .nil

end

abbrev named (h : T B Γ head) (c : T B Γ name) := namedAt noSorts h c
abbrev rows (h : T B Γ head) (k : T B Γ pos) (p : T B (head :: Γ) expr)
    (b : T B Γ block) (g : T B Γ seqTy) := rowsAt noSorts h k p b g

def rootSites : List Nat := evaluated% (["NamedStart", "NamedLevel"].map names.idxOf)
def rowsSites : List Nat := evaluated% (["InsideType", "InsideWhere", "InsideNested"].map names.idxOf)
def inferredSites : List Nat := evaluated% (["EarlierRecord", "EarlierIndex"].map names.idxOf)
def viewSites : List Nat := evaluated% (["StructureOf", "EarlierProjection"].map names.idxOf)

def start : Rule rootSites :=
  let E := scope (names := [])
    [("c", name)]
  let c : T (unknowns E) [] name := .op (.inr (.mk (0 : Fin 1))) .nil
  .mk [] E ([],
    named (declared c) c)

def more : Rule rootSites :=
  let E := scope (names := [])
    [("h", head), ("l", level), ("c", name)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 3))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (1 : Fin 3))) .nil
  let c : T (unknowns E) [] name := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] (named h c)],
    named (atLevel h l) c)

def family : Rule rowsSites :=
  let E := scope (names := [])
    [("h", head), ("k", pos), ("p", .arrow head expr), ("T", expr), ("B", .arrow expr block), ("G", seqTy)]
    [("p",1),("B",1),("p",1),("p",1),("B",1),("h",0),("k",0),("p",0),("T",0),("B",0),("G",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 6))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 6))) .nil
  let p {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (2 : Fin 6))) (.cons x .nil)
  let t : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 6))) .nil
  let b {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (4 : Fin 6))) (.cons x .nil)
  let cs : T (unknowns E) [] seqTy := .op (.inr (.mk (5 : Fin 6))) .nil
  .mk [] E ([premise [] (rows h (following k) (p (.var .zero)) (b (p (memberAt noSorts h k))) cs)],
    rows h k (p (.var .zero)) (formerAt noSorts t (b (.var .zero))) cs)

def finish : Rule rowsSites :=
  let E := beneath (selection := rulesAt rowsSites) [("p",[head])] <|
    scope (names := [])
    [("h", head), ("k", pos), ("p", .arrow head expr), ("G", seqTy)]
    [("p",1),("h",0),("k",0),("p",0),("G",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 4))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 4))) .nil
  let p {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (2 : Fin 4))) (.cons x .nil)
  let cs : T (unknowns E) [] seqTy := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([],
    rows h k (p (.var .zero)) (whereAt noSorts cs) cs)

def nested : Rule rowsSites :=
  let E := beneath (selection := rulesAt rowsSites) [("p",[head])] <|
    scope (names := [])
    [("h", head), ("k", pos), ("p", .arrow head expr), ("F", expr), ("T", expr), ("B", .arrow expr block), ("G", seqTy)]
    [("p",1),("B",1),("p",1),("B",1),("h",0),("k",0),("p",0),("F",0),("T",0),("B",0),("G",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 7))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 7))) .nil
  let p {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (2 : Fin 7))) (.cons x .nil)
  let f : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 7))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 7))) .nil
  let b {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (5 : Fin 7))) (.cons x .nil)
  let cs : T (unknowns E) [] seqTy := .op (.inr (.mk (6 : Fin 7))) .nil
  .mk [] E ([premise [] (rows h (following k) (p (.var .zero)) (b f) cs)],
    rows h k (p (.var .zero)) (nestedAt noSorts f t (b (.var .zero))) cs)

def fromBlock : Rule inferredSites :=
  let E := scope (names := [])
    [("S", expr), ("g", head), ("k", pos), ("q", .arrow head expr), ("B", block), ("c", name), ("G", seqTy), ("l", level), ("E", elimination), ("r", recTy), ("I", block), ("C", expr), ("H", seqTy)]
    [("q",1),("q",1),("q",1),("S",0),("g",0),("k",0),("q",0),("B",0),("c",0),("G",0),("l",0),("E",0),("r",0),("I",0),("C",0),("H",0)]
  let s : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 13))) .nil
  let g : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 13))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 13))) .nil
  let q {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (3 : Fin 13))) (.cons x .nil)
  let b : T (unknowns E) [] block := .op (.inr (.mk (4 : Fin 13))) .nil
  let c : T (unknowns E) [] name := .op (.inr (.mk (5 : Fin 13))) .nil
  let cs : T (unknowns E) [] seqTy := .op (.inr (.mk (6 : Fin 13))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (7 : Fin 13))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (8 : Fin 13))) .nil
  let r : T (unknowns E) [] recTy := .op (.inr (.mk (9 : Fin 13))) .nil
  let init : T (unknowns E) [] block := .op (.inr (.mk (10 : Fin 13))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (11 : Fin 13))) .nil
  let rest : T (unknowns E) [] seqTy := .op (.inr (.mk (12 : Fin 13))) .nil
  .mk [] E ([premise [] (ContainerInstance.ask s g k (q (.var .zero)) b),
    premise [] (headSays g (declaration l e r init)),
    premise [] (EliminationTags.ask .earlier e),
    premise [] (named g c),
    premise [] (rows g first (q (.var .zero)) b cs),
    premise [] (after k cs (ctor t (stop rest)))],
    earlier s c k (q (nameAt noSorts g k first)) t l)

def index : Rule inferredSites :=
  let E := scope (names := [])
    [("F", expr), ("i", expr), ("c", name), ("k", pos), ("b", expr), ("C", expr), ("l", level)]
  let f : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 7))) .nil
  let i : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 7))) .nil
  let c : T (unknowns E) [] name := .op (.inr (.mk (2 : Fin 7))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (3 : Fin 7))) .nil
  let b : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 7))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 7))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (6 : Fin 7))) .nil
  .mk [] E ([premise [] (earlier f c k b t l)],
    earlier (appAt noSorts f i) c k b t l)

def explicit : Rule viewSites :=
  let E := scope (names := [])
    [("S", expr), ("g", head), ("k", pos), ("q", .arrow head expr), ("I", block), ("c", name), ("G", seqTy), ("w", eta), ("C", expr), ("H", seqTy)]
    [("q",1),("q",1),("q",1),("S",0),("g",0),("k",0),("q",0),("I",0),("c",0),("G",0),("w",0),("C",0),("H",0)]
  let s : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 10))) .nil
  let g : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 10))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 10))) .nil
  let q {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (3 : Fin 10))) (.cons x .nil)
  let init : T (unknowns E) [] block := .op (.inr (.mk (4 : Fin 10))) .nil
  let c : T (unknowns E) [] name := .op (.inr (.mk (5 : Fin 10))) .nil
  let cs : T (unknowns E) [] seqTy := .op (.inr (.mk (6 : Fin 10))) .nil
  let w : T (unknowns E) [] eta := .op (.inr (.mk (7 : Fin 10))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (8 : Fin 10))) .nil
  let rest : T (unknowns E) [] seqTy := .op (.inr (.mk (9 : Fin 10))) .nil
  .mk [] E ([premise [] (ContainerInstance.ask s g k (q (.var .zero)) init),
    premise [] (named g c),
    premise [] (rows g first (q (.var .zero)) init cs),
    premise [] (after k cs (marker w (ctor t rest)))],
    record s c k w (q (nameAt noSorts g k first)) t)

def bounded : Rule viewSites :=
  let E := scope (names := [])
    [("S", expr), ("c", name), ("k", pos), ("b", expr), ("C", expr), ("l", level)]
  let s : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 6))) .nil
  let c : T (unknowns E) [] name := .op (.inr (.mk (1 : Fin 6))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 6))) .nil
  let b : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 6))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 6))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (5 : Fin 6))) .nil
  .mk [] E ([premise [] (earlier s c k b t l),
    premise [] (sameLevel (FieldLevels.sup (oneAt noSorts) l) l)],
    record s c k (flag false) b t)

theorem root_read :
    readings (withRules logicText (rulesAt rootSites)) = .ok [start, more] := by
  kernel_reflexivity

theorem rows_read :
    readings (withRules logicText (rulesAt rowsSites)) = .ok [family, finish, nested] := by
  kernel_reflexivity

theorem inferred_read :
    readings (withRules logicText (rulesAt inferredSites)) = .ok [fromBlock, index] := by
  kernel_reflexivity

theorem view_read :
    readings (withRules logicText (rulesAt viewSites)) = .ok [explicit, bounded] := by
  kernel_reflexivity

end

end RecordSources
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
