module

public import Mettapedia.Languages.Lean.Spec.FieldTransport
public import Mettapedia.Languages.Lean.Spec.CheckControls
import all Lean.Level

/-!
# The second field of a dependent pair

The constructor takes A, B, a and b, where b has type B a. Projecting
the second field gives a term of type B (fst pair). To compute its
value a checker must convert the first projection inside this type.
Both universes can specialize to zero.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProjectionPair

open Lean4Lean
open Check Block FieldGuard ProjectionWalk ProjectionFormation

def u := VLevel.param 0
def v := VLevel.param 1
def top := VLevel.max u v
def levels := [u,v]
def dep := Expr.forallE (.bvar 0) (.sort v)
def cod := Expr.app (.bvar 1) (.bvar 0)
def family := Expr.forallE (.sort u) (.forallE dep (.sort top))
def pack (A B : Expr) := Expr.app (.app (.const `Guard.Pack levels) A) B
def ctor : Constructor :=
  ⟨`Guard.Pack.mk, [.sort u, dep],
    [⟨.bvar 1, .bvar 1, u, .nonrecursive⟩, ⟨cod,cod,v,.nonrecursive⟩], []⟩
def ty : InductiveType where
  name := `Guard.Pack
  type := family
  indices := []
  level := top
  ctors := [ctor]
def decl : InductDecl := { uvars := 2, params := [.sort u,dep], types := [ty] }
def features : Features := ⟨false,false,false,true,false⟩
def theory := (blockInfos decl false).foldl Env.extend Env.empty
def laws (df : Equation) := False ∨ df ∈ blockEqns decl false

theorem checked (pg : ProjGuardPolicy) :
    checkB true pg Env.empty ((typeInfos decl false).foldl Env.extend Env.empty)
      [] .safe 64 decl = true := by
  cases pg <;> rw [Env.foldl_extend_empty] <;> decide +kernel

theorem features_ok : Features.Permitted decl ty features :=
  Features.check_iff.mp (by decide +kernel)

theorem names : (blockInfos decl false).map ConstInfo.name =
    [`Guard.Pack,`Guard.Pack.mk,recName `Guard.Pack] := rfl

theorem reserved : ∀ ci ∈ blockInfos decl false, isQuotFamily ci.name = false := by
  intro ci hit
  have inside := List.mem_map_of_mem (f := ConstInfo.name) hit
  rw [names] at inside
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at inside
  rcases inside with h | h | h <;> rw [h] <;>
    simp [recName, isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]

theorem admitted (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep true pg policy (Env.empty, fun _ => False) (theory, laws) :=
  admit_of_checkB (CheckControls.nil_eqs _) (checked pg) rfl (fun h => nomatch h) reserved
    (fun _ _ => rfl) (by rw [names]; simp [recName])

theorem closed : EnvClosed theory laws :=
  (admitted .semEqZero .standard).envClosed envClosed_empty

def header : StructRec :=
  ⟨2,2,0,false,`Guard.Pack.mk,2,2,[.sort u,dep],top,[.sort u,dep,.bvar 1,cod],
    pack (.bvar 3) (.bvar 2)⟩

theorem former :
    theory.lookup `Guard.Pack = some (.inductInfo `Guard.Pack 2 family 2 0 0
      [`Guard.Pack] [`Guard.Pack.mk] false false false) := by
  rw [theory, Env.foldl_extend_empty]
  rfl

theorem constructor :
    theory.lookup `Guard.Pack.mk = some (.ctorInfo `Guard.Pack.mk 2
      header.ctorTy `Guard.Pack 0 2 2 false) := by
  rw [theory, Env.foldl_extend_empty]
  rfl

theorem record : structRec? theory `Guard.Pack = some header := by
  unfold structRec?
  rw [former]
  dsimp only
  rw [constructor]
  rfl

def widths := [VLevel.succ u, VLevel.imax u (.succ v)]

theorem domains : Domains theory laws .safe [] header.ctorTy (widths ++ levels) := by
  refine .next ?_ (.next ?_ (.next ?_ (.next ?_ .stop)))
  · intro U us good
    exact .sortDF (VLevel.WF.inst good) (VLevel.WF.inst good) rfl
  · intro U us good
    exact .forallEDF (.bvar .zeroC) (.sortDF (VLevel.WF.inst good) (VLevel.WF.inst good) rfl)
  · intro U us _
    exact .bvar (.succ .zeroC)
  · intro U us _
    exact .appDF (A := .bvar 2) (B := .sort (v.inst us)) (.bvar (.succ .zeroC)) (.bvar .zeroC)


/-- Four binders in dependency order, with the newest first. -/
def ctx : List LocalDecl :=
  [.cdecl cod, .cdecl (.bvar 1), .cdecl dep, .cdecl (.sort u)]

def args : List Expr := [.bvar 3, .bvar 2]
def values : List Expr := [.bvar 1, .bvar 0]
def result := pack (.bvar 3) (.bvar 2)
def obj := (Expr.const `Guard.Pack.mk levels).appN (args ++ values)
def fst := Expr.proj `Guard.Pack 0 obj
def snd := Expr.proj `Guard.Pack 1 obj
def fiber (a : Expr) := Expr.app (.bvar 2) a
def afterParams := Expr.forallE (.bvar 3) (.forallE (.app (.bvar 3) (.bvar 0))
  (pack (.bvar 5) (.bvar 4)))

theorem variableType {i : Nat} {t : Expr} (hit : LocalTyLookup ctx i t) :
    Instances theory laws .safe ctx (.bvar i) (.bvar i) t :=
  fun _ us _ => .bvar (LocalTyLookup.instL us hit)

theorem base : Instances theory laws .safe ctx (.bvar 3) (.bvar 3) (.sort u) :=
  variableType (.succ (.succ (.succ .zeroC)))

theorem child : Instances theory laws .safe ctx (.bvar 2) (.bvar 2)
    (.forallE (.bvar 3) (.sort v)) :=
  variableType (.succ (.succ .zeroC))

theorem input : Instances theory laws .safe ctx (.bvar 1) (.bvar 1) (.bvar 3) :=
  variableType (.succ .zeroC)

theorem output : Instances theory laws .safe ctx (.bvar 0) (.bvar 0) (fiber (.bvar 1)) :=
  variableType .zeroC

theorem typed : Instances theory laws .safe ctx result result (.sort top) := by
  have head : Instances theory laws .safe ctx (.const `Guard.Pack levels) (.const `Guard.Pack levels)
      (family.instL levels) := ProjectionBeta.constant former (by decide) (by decide) rfl
  have steps : Through (ProjectionBeta.arguments theory laws .safe ctx) 0 (family.instL levels)
      args (.sort top) := .enter base (.enter child .stop)
  exact ProjectionBeta.applied steps head

theorem supplied : Through (ProjectionBeta.arguments theory laws .safe ctx) 0
    (header.ctorTy.instL levels) args afterParams :=
  .enter base (.enter child .stop)

theorem arguments : Through (ProjectionBeta.arguments theory laws .safe ctx) 0
    (header.ctorTy.instL levels) (args ++ values) result :=
  .enter base (.enter child (.enter input (.enter output .stop)))

theorem built : Instances theory laws .safe ctx obj obj result :=
  ProjectionBeta.applied arguments (ProjectionBeta.constant constructor (by decide) (by decide) rfl)

theorem licensed {n : Nat} (within : n < 2) :
    ∃ t, Reads (Allowed theory laws .safe ctx top) `Guard.Pack obj args n
      (header.ctorTy.instL levels) t := by
  apply selectable (indices := []) (ls := levels) closed record rfl rfl rfl rfl
    (by decide) typed built (parameters supplied) (restore closed record domains supplied rfl)
    _ rfl within
  exact marked features_ok rfl (ctor := ctor) List.mem_cons_self levels

theorem permit : ∀ ci, theory.lookup header.ctorNm = some ci → constAllowed .safe ci := by
  intro ci hit
  change theory.lookup `Guard.Pack.mk = _ at hit
  rw [constructor] at hit
  cases hit
  decide

theorem first_read :
    Reads (Allowed theory laws .safe ctx top) `Guard.Pack obj args 0
      (header.ctorTy.instL levels) (.bvar 3) := by
  obtain ⟨_,result⟩ := licensed (n := 0) (by decide)
  have shape : Reads (fun z => z = .bvar 3) `Guard.Pack obj args 0
      (header.ctorTy.instL levels) (.bvar 3) :=
    ⟨_, parameters supplied, .here rfl⟩
  rw [shape.unique result]
  exact result

theorem second_read :
    Reads (Allowed theory laws .safe ctx top) `Guard.Pack obj args 1
      (header.ctorTy.instL levels) (fiber fst) := by
  obtain ⟨_,result⟩ := licensed (n := 1) (by decide)
  have shape : Reads (fun z => z = .bvar 3 ∨ z = fiber fst) `Guard.Pack obj args 1
      (header.ctorTy.instL levels) (fiber fst) :=
    ⟨_, parameters supplied, .later (fun _ => .inl rfl) (.here (.inr rfl))⟩
  rw [shape.unique result]
  exact result


theorem first_domain {a b : Expr}
    (h : Parameters (header.ctorTy.instL levels) (args ++ values.take 0) (.forallE a b)) :
    a = .bvar 3 :=
  (Expr.forallE.inj (h.unique (parameters supplied) : Expr.forallE a b = afterParams)).1

theorem second_domain {a b : Expr}
    (h : Parameters (header.ctorTy.instL levels) (args ++ values.take 1) (.forallE a b)) :
    a = fiber (.bvar 1) := by
  have before : Parameters (header.ctorTy.instL levels) (args ++ values.take 1)
      (.forallE (fiber (.bvar 1)) (pack (.bvar 4) (.bvar 3))) :=
    .apply (.apply (.apply .start))
  exact (Expr.forallE.inj (h.unique before)).1

theorem first_value : Instances theory laws .safe ctx fst (.bvar 1) (.bvar 3) :=
  ProjectionBeta.compute (indices := []) (ls := levels) (params := args)
    (fields := values) (n := 0) record permit rfl rfl rfl rfl rfl (by decide)
    typed arguments rfl first_read (fun _ _ h => .inl (first_domain h))

/-- The expressions before and after the conversion are distinct.
Dropping the conversion would leave the second field at another type. -/
theorem different : fiber (.bvar 1) ≠ fiber fst := by nofun

theorem transport : Instances theory laws .safe ctx (fiber (.bvar 1)) (fiber fst) (.sort v) := by
  intro U us wf
  exact .appDF (A := .bvar 3) (B := .sort (v.inst us))
    (child U us wf) (.symm (first_value U us wf))

/-- The general computation derives the conversion inside the family.
It requires neither an equality of the two domains nor the earlier
computation as an extra premise. -/
theorem second_value : Instances theory laws .safe ctx snd (.bvar 0) (fiber fst) :=
  FieldTransport.compute (indices := []) (ls := levels) (params := args)
    (values := values) (n := 1) closed record permit rfl rfl rfl rfl rfl (by decide)
    typed supplied (restore closed record domains supplied rfl) rfl arguments rfl second_read

/-- The immediate answer uses the projection. The convertible type
of the constructor argument requires a separate conversion. -/
theorem wrong_spelling :
    ¬ Reads (Allowed theory laws .safe ctx top) `Guard.Pack obj args 1
      (header.ctorTy.instL levels) (fiber (.bvar 1)) :=
  fun wrong => different (wrong.unique second_read)

end Mettapedia.Languages.Lean.Spec.ProjectionPair
