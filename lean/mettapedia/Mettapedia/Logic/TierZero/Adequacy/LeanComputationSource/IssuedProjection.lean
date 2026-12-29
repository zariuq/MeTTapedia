module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IssuedRecord
public import Mettapedia.Languages.Lean.Spec.FieldTransport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyViews
import all Init.Data.Repr
import all Lean.Level

/-!
# From a projection on an issued group to its typed field

An entry describes a named scheme at a given member and application.
It contains no field selection or typing conclusions.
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

namespace IssuedProjection

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Facts)
open CodedDerivations
open Lean4Lean (VLevel)
open HeadLevels (instanceAt localContext origin)
open LevelAgreement (context)
open NamedContainer (TermAt)
open IssuedRecord (Local)
open ProjectionInputs (selection)
open ProjectionTrace (Walk)
open RecordParameters (familyAt builder)
open ConstructorLookup (Row seqTy)
open ContainerInstance (Consumes underHead)
open FieldIndices.Scope (position)
open DeclaredFeatures (recTy)
open RecursorTarget (describe)
open InductiveAdmission (declaration)
open Elimination (block)
open Ordinary (From)
open Files (Names Issued)
open ProjectionAgreement (Separate)
open Spec (Revision)
open Spec.ProjectionWalk (Parameters Reads Allowed Through)
open Spec.FieldGuard (Instances Pointwise)
open Spec.ProjectionFormation (Domains)
open Spec.Expr (forallTel)

/-- Three ways the declaration can license the lookup. The first
two do not require a separate source proof for every field. -/
inductive Right {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
    (revision : Revision) (mark : Option Bool)
    (indices : List (T B Γ UnseenValues.expr)) (l : VLevel) : Bool → Prop
  | declared : indices = [] → mark.isSome = true → Right revision mark indices l false
  | positive : mark = none → revision = .v436 → (∀ ρ, 0 < l.eval ρ) →
      Right revision mark indices l false
  | guarded : mark = none → revision = .v436 → Right revision mark indices l true

variable {N : Type} (M : Places N) (Δ : List (Ty H Empty)) {U : Nat}
    {lib : List (N × Files.Says N)} {group : N} {ls : List VLevel}
    {hs : Facts LogicRange.Judged (Names N) (context Δ U)}
    {src : Scope (Names N) (context Δ U)}
    {xs us : List (TermAt N Δ U expr)}
    {w z ans v : TermAt N Δ U expr} {j n : Nat}
    {revision : Revision}
    {l : VLevel} {owner : Lean.Name} {x s : Spec.Expr} {params : List Spec.Expr}

structure Entry (M : Places N) (Δ : List (Ty H Empty)) {U : Nat}
    (lib : List (N × Files.Says N)) (group : N) (ls : List VLevel)
    (hs : Facts LogicRange.Judged (Names N) (context Δ U))
    (src : Scope (Names N) (context Δ U)) (owner : Lean.Name) (j : Nat)
    (xs : List (TermAt N Δ U expr)) (revision : Revision)
    (l : VLevel) (mark : Option Bool) (z : TermAt N Δ U expr) where
  scheme : Files.Says N
  impredicative : Bool
  policy : Spec.Recursors.Policy
  recursion : TermAt N Δ U recTy
  initial : TermAt N Δ U block
  afterParams : TermAt N Δ U block
  data : List (Row (Names N) (context Δ U))
  tail : TermAt N Δ U seqTy
  ordered : (lib.map (·.1)).Nodup
  localFacts : ∀ a ∈ hs, Local a
  levels : ∀ u ∈ ls, u.WF U
  listed : (group,scheme) ∈ lib
  opened : HeadInstantiation.Opens (origin M Δ U)
    (HeadInstantiation.inContext (context Δ U) scheme) ls.reverse
    (declaration (origin M Δ U l) (describe revision impredicative policy) recursion initial)
  levelScope : l.WF U
  supplied : Consumes initial xs afterParams
  table : RecordOpening.Opens (instanceAt M Δ U group ls) (underHead xs) first afterParams
    (RecordOpening.rowsBefore data tail)
  constructor : data[j]? = some ⟨mark,[z]⟩
  directory : src.recordAt owner = (constant group,position j)

variable {mark : Option Bool} (entry : Entry M Δ lib group ls hs src owner j xs revision l mark z)

theorem clean : ∀ a, Issued lib a → Separate a := by
  rintro _ ⟨_,_,rfl⟩
  exact ⟨⟨by nofun,by nofun,by nofun⟩,show (5 : Nat) ≠ 2 by decide⟩

include entry

theorem quiet : ∀ a ∈ hs, Separate a :=
  fun a h => ⟨(entry.localFacts a h).disjoint.walk,(entry.localFacts a h).ordinary.universeFact⟩

theorem answer_iff :
    let g := instanceAt M Δ U group ls
    let ctx := localContext M Δ hs
    From (Issued lib) ⟨_,ctx,selection (familyAt g (position j) (xs ++ us)) (src.recordAt owner).1
      (src.recordAt owner).2 w (position n) v ans⟩ ↔
      v = builder g (position j) xs ∧
        ∃ guarded, Right revision mark us l guarded ∧
          Walk (From (Issued lib)) ctx (if guarded then some (origin M Δ U l) else none)
            (src.recordAt owner).1 (src.recordAt owner).2 w (position n) first z ans := by
  intro g ctx
  have full := IssuedRecord.selection_iff M Δ (us := us) (v := v) (a := ans)
    (x := w) (i := (src.recordAt owner).2) (c := (src.recordAt owner).1) (n := position n)
    entry.ordered entry.localFacts entry.levels entry.listed entry.opened entry.levelScope
    entry.supplied entry.table entry.constructor
  refine full.trans ?_
  rw [entry.directory]
  simp only [List.head?_cons, Option.some.injEq, List.cons.injEq, and_true,
    true_and, exists_eq_left']
  apply and_congr_right
  intro _
  constructor
  · rintro (⟨nil,marked,walk⟩ | ⟨no,earlier,walk | ⟨large,walk⟩⟩)
    · exact ⟨false,.declared nil marked,walk⟩
    · exact ⟨true,.guarded no earlier,walk⟩
    · exact ⟨false,.positive no earlier large,walk⟩
  · rintro ⟨_,granted,walk⟩
    cases granted with
    | declared nil marked => exact .inl ⟨nil,marked,walk⟩
    | positive no past large => exact .inr ⟨no,past,.inr ⟨large,walk⟩⟩
    | guarded no past => exact .inr ⟨no,past,.inl walk⟩


noncomputable abbrev Compare (M : Places N) (Δ : List (Ty H Empty)) {U : Nat}
    (lib : List (N × Files.Says N)) (group : N) (ls : List VLevel)
    (hs : Facts LogicRange.Judged (Names N) (context Δ U))
    (src : Scope (Names N) (context Δ U)) (owner : Lean.Name) (j : Nat)
    (xs us : List (TermAt N Δ U expr)) (w : TermAt N Δ U expr)
    (n : Nat) (v ans : TermAt N Δ U expr) :=
  From (Issued lib) ⟨_,localContext M Δ hs,selection
    (familyAt (instanceAt M Δ U group ls) (position j) (xs ++ us)) (src.recordAt owner).1
    (src.recordAt owner).2 w (position n) v ans⟩

def test (M : Places N) (Δ : List (Ty H Empty)) {U : Nat}
    (lib : List (N × Files.Says N)) (src : Scope (Names N) (context Δ U))
    (hs : Facts LogicRange.Judged (Names N) (context Δ U)) (l : VLevel) (guarded : Bool) :=
  if guarded then ProjectionAgreement.Admissible noParameters M Δ (Issued lib) src hs l
  else fun a => (src.write a).isSome = true

variable {E : Spec.Env} {eqs : Spec.Equation → Prop} {safety : _root_.Lean.DefinitionSafety}
    {Γ : List Spec.LocalDecl} {info : Spec.Check.StructRec} {indices : List Spec.Expr}

theorem opened_iff {ds : List Spec.Expr} {body : Spec.Expr}
    (object : src.write x = some w) (args : Parameters (forallTel ds body) params s)
    (domain : src.write s = some z) (room : params.length + n < ds.length) :
    Compare M Δ lib group ls hs src owner j xs us w n v ans ↔
      v = builder (instanceAt M Δ U group ls) (position j) xs ∧
        ∃ guarded, Right revision mark us l guarded ∧
          ∃ a, src.write a = some ans ∧
            Reads (test M Δ lib src hs l guarded) owner x params n (forallTel ds body) a := by
  refine (answer_iff M Δ entry).trans (and_congr_right (fun _ => ?_))
  refine exists_congr fun tag => and_congr_right fun _ => ?_
  have clear := ProjectionAgreement.clear_context noParameters M Δ (quiet M Δ entry)
  cases tag with
  | false =>
    exact (ProjectionTrace.plain_iff (A := Issued lib) (fun a h => (clean a h).1) clear).symm.trans
      (ProjectionAgreement.absolute (B := Names N) (A := Issued lib) (owner := owner)
        (src := src) (locals := hs) (u := ans) (n := n) noParameters M clean Δ (quiet M Δ entry)
        object args domain room)
  | true =>
    exact (ProjectionTrace.conditional_iff (A := Issued lib) (fun a h => (clean a h).1) clear).symm.trans
      (ProjectionAgreement.conditional (B := Names N) (A := Issued lib) (owner := owner)
        (src := src) (locals := hs) (u := ans) (n := n) noParameters M clean Δ (quiet M Δ entry)
        entry.levelScope object args domain room)

theorem fields_iff (record : Spec.Check.structRec? E owner = some info)
    (within : n < info.nF) (np : params.length = info.nP)
    (object : src.write x = some w) (args : Parameters (info.ctorTy.instL ls) params s)
    (domain : src.write s = some z) :
    Compare M Δ lib group ls hs src owner j xs us w n v ans ↔
      v = builder (instanceAt M Δ U group ls) (position j) xs ∧
        ∃ guarded, Right revision mark us l guarded ∧
          ∃ a, src.write a = some ans ∧
            Reads (test M Δ lib src hs l guarded) owner x params n (info.ctorTy.instL ls) a := by
  obtain ⟨_,_,_,_,_,_,_,_,width⟩ := Spec.Check.structRec?_sound record
  unfold Spec.Check.StructRec.ctorTy at *
  rw [Spec.Expr.instL_forallTel] at args
  simp only [Spec.Expr.instL_forallTel]
  exact opened_iff M Δ entry object args domain (by rw [List.length_map]; omega)

/-- The non-projection premises checked in the typed environment.
The calculation of a field type is a consequence, so it is absent
from these data. -/
structure Receiver (E : Spec.Env) (eqs : Spec.Equation → Prop)
    (safety : _root_.Lean.DefinitionSafety) (Γ : List Spec.LocalDecl)
    (owner : Lean.Name) (info : Spec.Check.StructRec) (ls : List VLevel)
    (params indices : List Spec.Expr) (x y s : Spec.Expr) (levels : List VLevel) where
  closed : Spec.EnvClosed E eqs
  record : Spec.Check.structRec? E owner = some info
  np : params.length = info.nP
  ni : indices.length = info.nI
  ti : ls.length = info.indU
  ci : ls.length = info.ctorU
  levelScope : info.ctorTy.LevelWF info.ctorU
  typed : Instances E eqs safety Γ
    ((Spec.Expr.const owner ls).appN (params ++ indices))
    ((Spec.Expr.const owner ls).appN (params ++ indices)) (.sort (info.lT.inst ls))
  same : Instances E eqs safety Γ x y ((Spec.Expr.const owner ls).appN (params ++ indices))
  parameters : List VLevel
  formed : Domains E eqs safety [] info.ctorTy (parameters ++ levels)
  args : Through (Spec.ProjectionBeta.arguments E eqs safety Γ) 0 (info.ctorTy.instL ls) params s
  count : parameters.length = params.length
  size : levels.length = info.nF

variable {y : Spec.Expr} {levels : List VLevel}

omit entry in
theorem Receiver.use {P : Spec.Expr → Prop} {a : Spec.Expr}
    (seen : Receiver E eqs safety Γ owner info ls params indices x y s levels)
    (within : n < info.nF)
    (bound : ∀ u ∈ levels.map (VLevel.inst ls), Pointwise (info.lT.inst ls) u)
    (read : Reads P owner x params n (info.ctorTy.instL ls) a) :
    Reads (Allowed E eqs safety Γ (info.lT.inst ls)) owner x params n (info.ctorTy.instL ls) a :=
  Spec.ProjectionFormation.license seen.closed seen.record seen.np seen.ni seen.ti seen.ci
    seen.levelScope seen.typed seen.same seen.formed seen.args seen.count seen.size bound within read

omit entry

/-- All members of a mutual declaration live at the same semantic
level. Their written universe expressions may differ. -/
theorem move_approval {l m : VLevel} {a : Spec.Expr} {ctor : Spec.Expr}
    (same : m ≈ l) (granted : Reads (Allowed E eqs safety Γ l) owner x params n ctor a) :
    Reads (Allowed E eqs safety Γ m) owner x params n ctor a := by
  obtain ⟨s,start,steps⟩ := granted
  refine ⟨s,start,(Spec.ProjectionObligations.change_iff steps).mpr ?_⟩
  intro o used
  obtain ⟨level,proof,typed⟩ :=
    Spec.ProjectionWalk.allowed_iff.mp (Spec.ProjectionObligations.checked steps o used)
  exact Spec.ProjectionWalk.allowed_iff.mpr ⟨level,proof.congr same rfl,typed⟩

variable (page : Entry M Δ lib group ls hs src owner j xs revision l mark z)
    (sameLevel : info.lT.inst ls ≈ l)
    (seen : Receiver E eqs safety Γ owner info ls params indices x y s levels)
    (within : n < info.nF)
    (object : src.write x = some w) (domain : src.write s = some z)
    (declared : mark.isSome = true →
      ∀ u ∈ levels.map (VLevel.inst ls), Pointwise (info.lT.inst ls) u)
    (older : revision = .v436 → mark = none →
      (∀ u ∈ levels.map (VLevel.inst ls), Pointwise (info.lT.inst ls) u) ∨
      ProjectionRealization.Discharges noParameters M Δ (Issued lib) src hs
        E eqs safety Γ owner x s n l)

include page sameLevel seen within object domain declared older

/-- All three paths through the actual selection judgment. The
marked and uniformly positive cases recover field typing by
substitution in the constructor. An older declaration can also
supply just the inspected domains when some fields are hidden. -/
theorem licensed (decision : Compare M Δ lib group ls hs src owner j xs us w n v ans) :
    v = builder (instanceAt M Δ U group ls) (position j) xs ∧
      ∃ a, src.write a = some ans ∧
        Reads (Allowed E eqs safety Γ (info.lT.inst ls)) owner x params n (info.ctorTy.instL ls) a := by
  have args := Spec.ProjectionFormation.parameters seen.args
  obtain ⟨pick,tag,right,t,written,read⟩ :=
    (fields_iff M Δ page seen.record within seen.np object args domain).mp decision
  refine ⟨pick,?_⟩
  cases right with
  | declared _ grant => exact ⟨t,written,seen.use within (declared grant) read⟩
  | positive _ _ large =>
    have positive : ∀ ρ, 0 < (info.lT.inst ls).eval ρ := by
      intro ρ
      rw [VLevel.equiv_def.mp sameLevel]
      exact large ρ
    exact ⟨t,written,seen.use within (Spec.ProjectionFormation.positive positive _) read⟩
  | guarded unmarked legacy =>
    rcases older legacy unmarked with bound | checked
    · exact ⟨t,written,seen.use within bound read⟩
    exact ⟨t,written,move_approval sameLevel (ProjectionRealization.discharge
      (B := Names N) (A := Issued lib) (locals := hs) (src := src) noParameters M Δ args read checked)⟩

theorem congruence (decision : Compare M Δ lib group ls hs src owner j xs us w n v ans) :
    ∃ a, src.write a = some ans ∧
      Instances E eqs safety Γ (.proj owner n x) (.proj owner n y) a := by
  obtain ⟨_,a,written,read⟩ := licensed M Δ page sameLevel seen within object domain declared older decision
  exact ⟨a,written,Spec.ProjectionWalk.project seen.record within seen.np seen.ni seen.ti seen.ci
    seen.levelScope seen.typed seen.same read⟩


/-- The selected constructor value at the returned dependent type.
The constructor telescope supplies the conversion from actual
earlier values to earlier projections at the selected occurrence. -/
theorem computation {fields : List Spec.Expr} {value : Spec.Expr}
    (decision : Compare M Δ lib group ls hs src owner j xs us w n v ans)
    (permitted : ∀ ci, E.lookup info.ctorNm = some ci → Spec.constAllowed safety ci)
    (count : fields.length = info.nF)
    (app : x = (Spec.Expr.const info.ctorNm ls).appN (params ++ fields))
    (steps : Through (Spec.ProjectionBeta.arguments E eqs safety Γ) 0
      (info.ctorTy.instL ls) (params ++ fields)
      ((Spec.Expr.const owner ls).appN (params ++ indices)))
    (hit : fields[n]? = some value) :
    ∃ a, src.write a = some ans ∧
      Instances E eqs safety Γ (.proj owner n x) value a := by
  obtain ⟨_,a,written,read⟩ := licensed M Δ page sameLevel seen within object domain declared older decision
  subst x
  have formed := Spec.ProjectionFormation.restore seen.closed seen.record seen.formed seen.args seen.count
  exact ⟨a,written,Spec.FieldTransport.compute seen.closed seen.record permitted seen.np count seen.ni
    seen.ti seen.ci seen.levelScope seen.typed seen.args formed
    (by rw [List.length_map,seen.size]) steps hit read⟩

omit page sameLevel seen within object domain declared older

/-- The same scope must name the type former and its constructor.
A constant in the role of a constructor does not receive indices. -/
structure NamesFamily (M : Places N) (Δ : List (Ty H Empty)) {U : Nat}
    (src : Scope (Names N) (context Δ U)) (group : N) (j : Nat)
    (owner ctor : Lean.Name) (ls : List VLevel) (params indices : List Spec.Expr)
    (xs us : List (TermAt N Δ U expr)) : Prop where
  former : src.constantAt owner ls =
    InductiveAdmission.memberAt noSorts (instanceAt M Δ U group ls) (position j)
  constructor : src.constantAt ctor ls =
    CopiedConstructors.nameAt noSorts (instanceAt M Δ U group ls) (position j) first
  parameters : ScopedConstructors.arguments src params = some xs
  indicesAt : ScopedConstructors.arguments src indices = some us

theorem NamesFamily.writes {ctor : Lean.Name}
    (same : NamesFamily M Δ src group j owner ctor ls params indices xs us) :
    let g := instanceAt M Δ U group ls
    src.write ((Spec.Expr.const owner ls).appN (params ++ indices)) =
      some (familyAt g (position j) (xs ++ us)) ∧
    src.write ((Spec.Expr.const ctor ls).appN params) =
      some (builder g (position j) xs) := by
  intro g
  have former := FamilyViews.write_spine (e := .const owner ls) (dst := src)
    (f := UnseenValues.const (InductiveAdmission.memberAt noSorts g (position j)))
    (by rw [Scope.write,same.former]) same.parameters
  have next := FamilyViews.write_spine former same.indicesAt
  have ctorName := FamilyViews.write_spine (e := .const ctor ls) (dst := src)
    (f := UnseenValues.const (CopiedConstructors.nameAt noSorts g (position j) first))
    (by rw [Scope.write,same.constructor]) same.parameters
  refine ⟨?_,ctorName⟩
  simpa only [familyAt, Spec.Expr.appN_append, ContainerInstance.applyArgs,List.foldl_append] using next

end IssuedProjection
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
