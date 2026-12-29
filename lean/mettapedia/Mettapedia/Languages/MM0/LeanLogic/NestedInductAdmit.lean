module

public import Mettapedia.Tools.Formats.Lean.ArenaNDJSON
public import Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
public import Mettapedia.Tools.Formats.Lean.KernelRead
public import Mettapedia.Languages.Lean.Spec.CheckDecl
public import Mettapedia.Languages.Lean.Spec.NestedBudget
public import Mettapedia.Languages.Lean.Spec.NestedRefusals
public import Mettapedia.Languages.Lean.Spec.NestedScan
public import Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission
public import Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit
public import Mettapedia.Languages.MM0.LeanLogic.ProjStatement

/-!
# Unified Ordinary, Mutual, and Nested Inductive Admission

Connects decoded Lean Kernel Arena `"inductive"` blocks (`ArenaInductBlock`) to the
specification's own admission theory:
- Ordinary single and mutual blocks: `Spec.Nested.uniform` + `Spec.Check.verdict`
  (`Spec.Check.checkDecl_sound`).
- Nested single and mutual blocks: `Spec.Nested.scan` + `Spec.Nested.check`
  (`Spec.Nested.check_sound`, `Spec.Nested.admission`, `Spec.Nested.Checked.admission`,
  `Spec.Nested.Checked.projection`).

There is one theory and no second nested checker:
- Source elaboration (`elaborateSpecInductSource`) reads only the declared type formers
  and constructor telescopes (canonicalized by `declaredInductSource`), never exported
  recursors, computation rules, `numNested`, `k`, `isRec`, or `isReflexive`.
- Every constructor of every block (ordinary, mutual, or nested) is checked against
  `Spec.Nested.uniform` before WHNF, refusing pre-WHNF nonuniform occurrences even under
  constant/erasing functions.
- After admission succeeds (`Check.verdict` or `Spec.Nested.check`), exported records are
  checked field-for-field against `Spec.Block.blockInfos d false` (`exportMatchesSpecInduct`),
  refuting any forged auxiliary recursor, motive, copy count, or rule with `.rejected`.

Imports no derivation search, proof compiler, or proof renderer so both independent
statement generation (`scripts/arena_statements.lean`) and claim replay (`scripts/arena_mm0.lean`)
share the exact same admission pass.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit

open Lean4Lean
open Mettapedia.Tools.Formats.Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
open Mettapedia.Languages.Lean
open Mettapedia.Languages.MM0.Kernel (Preterm)
open Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission
open Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit
open Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding

/-! ## Candidate block map over `Spec.InductDecl` -/

/-- Verified candidate `Spec.InductDecl` witness per inductive block, keyed by the block's
first declared type former name (`b.primaryName`). Covers ordinary single, mutual, and
restored nested blocks uniformly. -/
abbrev SpecBlockMap := Lean.Name → Option Spec.InductDecl

/-- Convert an admitted `(primaryName, Spec.InductDecl)` association list into a `SpecBlockMap`. -/
def specBlockMapOfList (blocks : List (Lean.Name × Spec.InductDecl)) : SpecBlockMap :=
  fun nm => (blocks.find? fun p => p.1 == nm).map Prod.snd

/-- Embed a legacy `BlockMap` (`VInductDecl`) into a `SpecBlockMap` (`Spec.InductDecl`). -/
def specBlockMapOfV (vOf : BlockMap) : SpecBlockMap :=
  fun nm => (vOf nm).map Spec.InductDecl.ofV

/-! ## Canonical mutual source recovery and source-only elaboration -/

def lookupInOrder {α : Type} (rows : List (Lean.Name × α)) :
    List Lean.Name → Option (List (Lean.Name × α))
  | [] => some []
  | n :: ns =>
      match rows.lookup n, lookupInOrder rows ns with
      | some a, some rest => some ((n, a) :: rest)
      | _, _ => none

/-- Recover the ordered mutual source declaration from `b`'s shared `all` list and each type's
`ctors` list, without reading exported recursors or flags. Inconsistent `all` lists, missing
families, duplicate constructors, or unlisted constructors are rejected. -/
def declaredInductSource (b : SpecInductBlock) : Except InductAdmitError SpecInductSource := do
  let src := b.source
  let names := b.headType.all
  if hasDuplicateNames names then
    throw (.rejected s!"duplicate family name in 'all' list of block '{b.primaryName}'")
  if !(names.isPerm (src.types.map Prod.fst) &&
      b.types.all (fun t => Spec.Check.namesEqB t.all names)) then
    throw (.rejected s!"inconsistent mutual family 'all' list in block '{b.primaryName}'")
  let some types := lookupInOrder src.types names
    | throw (.rejected s!"missing declared family in block '{b.primaryName}'")
  let some groups := lookupInOrder (b.types.map fun t => (t.name, t.ctors)) names
    | throw (.rejected s!"missing constructor list in block '{b.primaryName}'")
  let listed := groups.flatMap fun (owner, cs) => cs.map fun c => (c, owner)
  let ids := listed.map Prod.fst
  if hasDuplicateNames ids then
    throw (.rejected s!"constructor listed more than once in block '{b.primaryName}'")
  for (c, _, _) in src.ctors do
    if !ids.contains c then
      throw (.rejected s!"unlisted constructor '{c}' in block '{b.primaryName}'")
  let some ctors := lookupInOrder src.ctors ids
    | throw (.rejected s!"missing listed constructor in block '{b.primaryName}'")
  if !(ctors.map (fun c => (c.1, c.2.1)) == listed) then
    throw (.rejected s!"constructor owner mismatch in block '{b.primaryName}'")
  return { src with types, ctors }

/-- Peel exactly `n` leading `∀` binders from a `Spec.Expr`. -/
def peelForallSpec : Nat → Spec.Expr → Option (List Spec.Expr × Spec.Expr)
  | 0, e => some ([], e)
  | n + 1, .forallE A b =>
      match peelForallSpec n b with
      | some (As, body) => some (A :: As, body)
      | none => none
  | _ + 1, _ => none

/-- Peel visible products and reduce any residual head in `Spec.Check.run ext pg`. -/
def readTelescopeSpec (ext : Bool) (pg : Spec.ProjGuardPolicy) (E : Spec.Env)
    (eqL : List Spec.Equation) (fuel U : Nat) :
    Nat → List Spec.Expr → Spec.Expr → Except String (List Spec.Expr × Spec.Expr)
  | remaining, Γ, e => do
      let (domains, body) := KernelRead.peelAll e
      let xs := domains.map Spec.Expr.consumeTypeAnnotations
      if let .sort _ := body then return (xs, body)
      let Δ := xs.reverse ++ Γ
      match Spec.Check.run ext pg E eqL [] U .safe fuel (.whnfTy (Δ.map .cdecl) body) with
      | .out => throw "fuel exhausted reducing the inductive telescope"
      | .no => return (xs, body)
      | .ok head =>
          match head, remaining with
          | .forallE .., 0 => throw "computed inductive telescope exceeds work allowance"
          | .forallE .., n + 1 =>
              let (ys, final) ← readTelescopeSpec ext pg E eqL fuel U n Δ head
              return (xs ++ ys, final)
          | _, _ => return (xs, head)

/-- Classify a constructor field relative to all mutual family names in `names`. -/
def fieldKindSpec (ext : Bool) (pg : Spec.ProjGuardPolicy) (ET : Spec.Env)
    (eqL : List Spec.Equation) (fuel U : Nat) (Γ : List Spec.Expr)
    (names : List Lean.Name) (np : Nat) (ty : Spec.Expr) : Except String Spec.FieldKind := do
  if !ty.mentions names then return .nonrecursive
  let (xs, body) ← readTelescopeSpec ext pg ET eqL fuel U fuel Γ ty
  let (hd, args) := body.unApp
  match hd with
  | .const nm _ =>
      match KernelRead.typeIdx names nm with
      | some j => return .recursive xs j (args.drop np)
      | none => return .nonrecursive
  | _ => return .nonrecursive

/-- Source-only elaborator for single or mutual inductive blocks over `Spec.Expr`.
Never reads exported recursors, computation rules, `numNested`, `k`, `isRec`, or `isReflexive`.
Synthesizes field sorts via `Spec.Check.sortOf ext pg` and leaves all well-formedness,
strict-positivity, universe, and subsingleton checks to `Spec.Check.verdict` / `Spec.Nested.check`. -/
def elaborateSpecInductSource (ext : Bool) (pg : Spec.ProjGuardPolicy) (E : Spec.Env)
    (eqL : List Spec.Equation) (fuel : Nat) (src : SpecInductSource) :
    Except String Spec.InductDecl := do
  if src.isUnsafe then
    throw "unsafe inductive block is outside safe core"
  if src.types.isEmpty then
    throw "empty inductive block"
  let U := src.levelParams.length
  let np := src.numParams
  let names := src.types.map (·.1)
  if !src.ctors.all (fun c => names.contains c.2.1) then
    throw "constructor with no owner in the block"
  -- 1. Read every type former's parameter/index telescope and result sort in `E`.
  let parsedTypes ← src.types.mapM fun (tName, tType) => do
    let (domains, bodySort) ← readTelescopeSpec ext pg E eqL fuel U fuel [] tType
    let (params, indices) := domains.splitAt np
    if params.length < np then
      throw s!"inductive type '{tName}' has fewer than {np} parameter binders"
    match bodySort with
    | .sort lvl => return (tName, tType, params, indices, lvl)
    | _ =>
        throw s!"inductive type '{tName}' body after {np} parameters and {indices.length} indices does not reduce to a sort"
  let (_, _, blockParams, _, _) :: _ := parsedTypes | throw "empty inductive block"
  -- 2. Extend `E` with all mutual type-former headers for field-sort inference.
  let ET := parsedTypes.foldl (fun env (tName, tType, _, indices, _) =>
    let ctorNames := (src.ctors.filter (·.2.1 == tName)).map (·.1)
    Spec.Check.extendN env
      (.inductInfo tName U tType np indices.length 0 names ctorNames false false false)) E
  let paramsΓ := blockParams.reverse
  -- 3. Elaborate constructors for each mutual family.
  let rec elabFields (tName : Lean.Name) (Γ : List Spec.Expr) :
      List Spec.Expr → Except String (List Spec.Field)
    | [] => .ok []
    | dom :: doms =>
        match Spec.Check.sortOf ext pg ET eqL .safe fuel U Γ dom with
        | .ok flvl => do
            let ty := Spec.Expr.consumeTypeAnnotations dom
            let kind ← fieldKindSpec ext pg ET eqL fuel U Γ names np ty
            let fs ← elabFields tName (ty :: Γ) doms
            return ⟨dom, ty, flvl, kind⟩ :: fs
        | .out =>
            .error s!"fuel exhausted synthesizing field sort in inductive block '{tName}'"
        | .no =>
            .error s!"could not synthesize field sort in inductive block '{tName}'"
  let indTypes ← parsedTypes.mapM fun (tName, tType, _, indices, lvl) => do
    let ni := indices.length
    let tCtors := src.ctors.filter (·.2.1 == tName)
    let ctors ← tCtors.mapM fun (cName, _, cType) => do
      let some (cParams, cRest) := peelForallSpec np cType
        | throw s!"constructor '{cName}' has fewer than {np} parameter binders"
      let (fieldDoms, cRet) := KernelRead.peelAll cRest
      let (retHead, retArgs) := cRet.unApp
      let expectedParams := Spec.Expr.bvarsFrom fieldDoms.length np
      match retHead with
      | .const nm ls =>
          if !Spec.nameEqB nm tName || ls != VLevel.params U ||
              retArgs.length != np + ni || retArgs.take np != expectedParams then
            throw s!"constructor '{cName}' result is outside inductive shape"
          let retIndices := retArgs.drop np
          let fields ← elabFields tName paramsΓ fieldDoms
          return ({ name := cName, params := cParams, fields := fields, ret := retIndices } : Spec.Constructor)
      | _ =>
          throw s!"constructor '{cName}' result is outside inductive shape"
    return ({ name := tName, type := tType, indices := indices, level := lvl,
              ctors := ctors, container := none } : Spec.InductiveType)
  return { uvars := U, params := blockParams, types := indTypes }

/-! ## Unified Spec-backed admission (ordinary, mutual, and nested) -/

/-- Decidable syntactic uniformity preflight over all constructors of `src`, using
`Spec.Nested.uniform` directly before any reduction or argument erasure. -/
def allCtorsUniformB (src : Spec.InductDecl) : Bool :=
  src.ctors.all fun p => Spec.Nested.uniform src 0 (src.ctorType p.1 p.2)

theorem allCtorsUniformB_iff (src : Spec.InductDecl) :
    allCtorsUniformB src = true ↔
      ∀ p ∈ src.ctors, Spec.Nested.uniform src 0 (src.ctorType p.1 p.2) = true := by
  simp [allCtorsUniformB]

/-- Scan source constructor telescopes with `Spec.Nested.scan` to detect nested occurrences
without reading the export's claimed `numNested`. -/
def scanNestedOccurrences (E : Spec.Env) (src : Spec.InductDecl) (fuel : Nat) :
    Except Spec.Nested.Error Bool :=
  let ts := (src.types.map (Spec.Nested.sourceRow src)).flatMap Spec.Nested.Row.ctors
  match Spec.Nested.scan E src fuel ts {} with
  | .error e => .error e
  | .ok q => .ok (!q.requests.isEmpty)

/-- Witness produced by admitting a single inductive block through the Spec's own checkers. -/
inductive AdmittedSpecInduct where
  | ordinary (d : Spec.InductDecl)
  | nested (src : Spec.InductDecl) (p : Spec.Nested.Expansion)

namespace AdmittedSpecInduct

/-- The public `Spec.InductDecl` installed in the environment (`d` for ordinary/mutual,
`Spec.Nested.restore p` for nested). -/
def publicDecl : AdmittedSpecInduct → Spec.InductDecl
  | .ordinary d => d
  | .nested _ p => Spec.Nested.restore p

end AdmittedSpecInduct

/-- Admit a single exported `"inductive"` block `b` in `(E, eqL, prior)` using one theory:
1. Canonicalize declared `types`/`ctors` order (`declaredInductSource`).
2. Source-only elaboration (`elaborateSpecInductSource`, never reading exported `recs`/`numNested`).
3. Syntactic pre-WHNF uniformity check (`Spec.Nested.uniform`, `allCtorsUniformB`).
4. Scan for nested occurrences (`Spec.Nested.scan`):
   - If none: admit via `Spec.Check.verdict ext pg arenaAxiomPolicy E eqL [] limit.replay (.inductDecl false src)`,
     where the parameters have to be written in the type of the first type former
     (`Spec.Block.parametersB`): a type that hides them behind a definition is `.rejected`.
   - If nested: admit via `limit.run E eqL prior src ext pg`, which asks the same of the expansion,
     and restore `Spec.Nested.restore p`.
5. Compare the exported records against `Spec.Block.blockInfos d false` (`exportMatchesSpecInduct`);
   any disagreement after successful admission emits `.rejected`. -/
def admitInductWithBudget (ext : Bool) (pg : Spec.ProjGuardPolicy) (limit : Spec.Nested.Budget)
    (E : Spec.Env) (eqL : List Spec.Equation) (prior : List Spec.InductDecl)
    (b : SpecInductBlock) : Except InductAdmitError AdmittedSpecInduct :=
  match declaredInductSource b with
  | .error e => .error e
  | .ok src0 =>
      match elaborateSpecInductSource ext pg E eqL limit.fields src0 with
      | .error msg => .error (.declined msg)
      | .ok src =>
          if !allCtorsUniformB src then
            .error (.declined s!"non-uniform inductive occurrence in '{b.primaryName}' (Spec.Nested.uniform)")
          else
            match scanNestedOccurrences E src limit.probes with
            | .error e =>
                .error (.declined s!"nested inductive scan refused '{b.primaryName}' ({repr e})")
            | .ok false =>
                if !Spec.Block.parametersB src then
                  .error (.rejected s!"the type of '{b.primaryName}' is not written with its parameters")
                else
                match Spec.Check.verdict ext pg arenaAxiomPolicy E eqL [] limit.replay (.inductDecl false src) with
                | .out =>
                    .error (.declined s!"inductive admission fuel exhausted on '{b.primaryName}'")
                | .no =>
                    .error (.declined s!"inductive admission checker refused '{b.primaryName}' (incomplete checker verdict = DECLINE)")
                | .ok () =>
                    if !exportMatchesSpecInduct b src then
                      .error (.rejected (specExportMismatchReason b src))
                    else
                      .ok (.ordinary src)
            | .ok true =>
                match limit.run E eqL prior src ext pg with
                | .error e =>
                    .error (.declined s!"nested inductive expansion refused '{b.primaryName}' ({repr e})")
                | .ok .out =>
                    .error (.declined s!"nested inductive admission fuel exhausted on '{b.primaryName}'")
                | .ok .no =>
                    .error (.declined s!"nested inductive admission checker refused '{b.primaryName}' (incomplete checker verdict = DECLINE)")
                | .ok (.ok p) =>
                    let d := Spec.Nested.restore p
                    if !exportMatchesSpecInduct b d then
                      .error (.rejected (specExportMismatchReason b d))
                    else
                      .ok (.nested src p)

/-- Historical admission with a single allowance for every phase. -/
def admitSingleSpecInduct (ext : Bool) (pg : Spec.ProjGuardPolicy) (fuel : Nat)
    (E : Spec.Env) (eqL : List Spec.Equation) (prior : List Spec.InductDecl)
    (b : SpecInductBlock) : Except InductAdmitError AdmittedSpecInduct :=
  admitInductWithBudget ext pg (.shared fuel) E eqL prior b

/-! ## Soundness of single-block admission (directly via `Spec.Check` and `Spec.Nested`) -/

/-- Semantic meaning of an admitted inductive block at `(E, eqs)`. -/
def SpecInductAdmitted (ext : Bool) (pg : Spec.ProjGuardPolicy) (fuel : Nat)
    (E : Spec.Env) (eqs : Spec.Equation → Prop)
    (b : SpecInductBlock) (d : Spec.InductDecl) : Prop :=
  exportMatchesSpecInduct b d = true ∧
  (exportedSpecInductInfos b).Perm (Spec.Block.blockInfos d false) ∧
  ((∀ p ∈ d.ctors, Spec.Nested.uniform d 0 (d.ctorType p.1 p.2) = true) ∧
    Spec.TypedDeclStep ext pg arenaAxiomPolicy (E, eqs)
      (Spec.Nested.published E d, Spec.Nested.equations eqs d) ∨
   ∃ (src : Spec.InductDecl) (p : Spec.Nested.Expansion),
     d = Spec.Nested.restore p ∧
     (∀ q ∈ src.ctors, Spec.Nested.uniform src 0 (src.ctorType q.1 q.2) = true) ∧
     Spec.Nested.Checked ext pg E eqs fuel src p ∧
     Spec.TypedDeclStep ext pg arenaAxiomPolicy (E, eqs)
       (Spec.Nested.published E p.auxiliary, Spec.Nested.equations eqs p.auxiliary) ∧
     (Spec.Block.blockInfos p.auxiliary false).filterMap (Spec.Nested.projectInfo p) =
       Spec.Block.blockInfos d false ∧
     (Spec.Block.blockEqns p.auxiliary false).map (Spec.Nested.restoreEquation p) =
       Spec.Block.blockEqns d false)

private theorem verdict_ok_implies_checkDecl_true_gen
    {ext : Bool} {pg : Spec.ProjGuardPolicy} {E : Spec.Env}
    {eqL : List Spec.Equation} {fuel : Nat} {d : Spec.Check.Decl}
    (h : Spec.Check.verdict ext pg arenaAxiomPolicy E eqL [] fuel d = .ok ()) :
    Spec.Check.checkDecl ext pg arenaAxiomPolicy E eqL [] fuel d = true := by
  exact Spec.Check.verdict_ok_iff.mp h

/-- Once a block is licensed, a larger allowance preserves that very
block, including its generated names, typing derivation and equations. -/
theorem SpecInductAdmitted.more {ext : Bool} {pg : Spec.ProjGuardPolicy} {f g : Nat}
    {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {b : SpecInductBlock} {d : Spec.InductDecl} (le : f ≤ g)
    (ready : SpecInductAdmitted ext pg f E eqs b d) :
    SpecInductAdmitted ext pg g E eqs b d := by
  obtain ⟨same,perm,proof⟩ := ready
  refine ⟨same,perm,?_⟩
  rcases proof with ordinary | ⟨src,p,printed,uniform,checked,rest⟩
  · exact .inl ordinary
  · obtain ⟨eqL,allowed,generated⟩ := checked.generated
    exact .inr ⟨src,p,printed,uniform,
      { checked with generated := ⟨eqL,allowed,Spec.Nested.expand_mono le generated⟩ },rest⟩

/-- Every success supplies the scanned source and a typed admission,
with a permutation of precisely the exported records. For nested blocks
the single bound is the maximum of the independent allowances. -/
theorem admitInductWithBudget_sound {ext : Bool} {pg : Spec.ProjGuardPolicy} {limit : Spec.Nested.Budget}
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {eqL : List Spec.Equation}
    {prior : List Spec.InductDecl} {b : SpecInductBlock} {adm : AdmittedSpecInduct}
    (hL : ∀ df ∈ eqL, eqs df)
    (hok : admitInductWithBudget ext pg limit E eqL prior b = .ok adm) :
    SpecInductAdmitted ext pg limit.maximum E eqs b adm.publicDecl := by
  unfold admitInductWithBudget at hok
  cases hdecl : declaredInductSource b with
  | error e => simp [hdecl] at hok
  | ok src0 =>
      simp only [hdecl] at hok
      cases helab : elaborateSpecInductSource ext pg E eqL limit.fields src0 with
      | error msg => simp [helab] at hok
      | ok src =>
          simp only [helab] at hok
          cases hunif : allCtorsUniformB src with
          | false => simp [hunif] at hok
          | true =>
              simp only [hunif, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
              have hUnifAll : ∀ p ∈ src.ctors, Spec.Nested.uniform src 0 (src.ctorType p.1 p.2) = true :=
                (allCtorsUniformB_iff src).mp hunif
              cases hscan : scanNestedOccurrences E src limit.probes with
              | error e => simp [hscan] at hok
              | ok isNested =>
                  cases isNested with
                  | false =>
                      simp only [hscan] at hok
                      cases written : Spec.Block.parametersB src with
                      | false => simp [written] at hok
                      | true =>
                      simp only [written, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                      cases hv : Spec.Check.verdict ext pg arenaAxiomPolicy E eqL [] limit.replay
                          (.inductDecl false src) with
                      | out => simp [hv] at hok
                      | no => simp [hv] at hok
                      | ok u =>
                          cases u
                          simp only [hv] at hok
                          cases hmatch : exportMatchesSpecInduct b src with
                          | false => simp [hmatch] at hok
                          | true =>
                              simp only [hmatch, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                Except.ok.injEq] at hok
                              subst hok
                              have hcd := verdict_ok_implies_checkDecl_true_gen hv
                              have hstep := Spec.Check.checkDecl_sound (eqs := eqs) (arithL := [])
                                hL (fun _ _ _ h => nomatch h) hcd written
                              have hpub : (Spec.Check.Decl.inductDecl false src).env E =
                                  Spec.Nested.published E src := by
                                rw [Spec.Nested.published_eq]; rfl
                              have heqs : (Spec.Check.Decl.inductDecl false src).eqs eqs =
                                  Spec.Nested.equations eqs src := rfl
                              rw [hpub, heqs] at hstep
                              exact ⟨hmatch, exportMatchesSpecInduct_perm hmatch,
                                Or.inl ⟨hUnifAll, hstep⟩⟩
                  | true =>
                      simp only [hscan] at hok
                      cases hnc : limit.run E eqL prior src ext pg with
                      | error e => simp [hnc] at hok
                      | ok res =>
                          cases res with
                          | out => simp [hnc] at hok
                          | no => simp [hnc] at hok
                          | ok p =>
                              simp only [hnc] at hok
                              cases hmatch : exportMatchesSpecInduct b (Spec.Nested.restore p) with
                              | false => simp [hmatch] at hok
                              | true =>
                                  simp only [hmatch, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                    Except.ok.injEq] at hok
                                  subst hok
                                  have hchk := Spec.Nested.Budget.sound hL hnc
                                  have hadm := hchk.admission arenaAxiomPolicy
                                  have hproj := hchk.projection
                                  exact ⟨hmatch, exportMatchesSpecInduct_perm hmatch,
                                    Or.inr ⟨src, p, rfl, hUnifAll, hchk, hadm, hproj.1, hproj.2⟩⟩

theorem admitSingleSpecInduct_sound {ext : Bool} {pg : Spec.ProjGuardPolicy} {fuel : Nat}
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {eqL : List Spec.Equation}
    {prior : List Spec.InductDecl} {b : SpecInductBlock} {adm : AdmittedSpecInduct}
    (hL : ∀ df ∈ eqL, eqs df)
    (hok : admitSingleSpecInduct ext pg fuel E eqL prior b = .ok adm) :
    SpecInductAdmitted ext pg fuel E eqs b adm.publicDecl := by
  have result := admitInductWithBudget_sound (limit := .shared fuel) hL hok
  simpa only [Spec.Nested.Budget.maximum, Spec.Nested.Budget.shared, max_self] using result

/-! ## Formal negative controls for uniformity, non-positivity, and forged auxiliaries -/

/-- **Uniformity negative control (covers `w2_06a`/`w2_06b` and `0-nonuniform-application`):**
if the elaborated source block has any constructor failing `Spec.Nested.uniform`, then
`admitSingleSpecInduct` refuses it regardless of whether it is ordinary or nested. -/
theorem nonuniform_induct_refused {ext : Bool} {pg : Spec.ProjGuardPolicy} {fuel : Nat}
    {E : Spec.Env} {eqL : List Spec.Equation} {prior : List Spec.InductDecl}
    {b : SpecInductBlock} {src0 : SpecInductSource} {src : Spec.InductDecl}
    {p : Nat × Spec.Constructor}
    (hdecl : declaredInductSource b = .ok src0)
    (helab : elaborateSpecInductSource ext pg E eqL fuel src0 = .ok src)
    (hmem : p ∈ src.ctors)
    (hbad : Spec.Nested.uniform src 0 (src.ctorType p.1 p.2) = false) :
    ∀ adm, admitSingleSpecInduct ext pg fuel E eqL prior b ≠ .ok adm := by
  intro adm hok
  unfold admitSingleSpecInduct admitInductWithBudget at hok
  simp only [Spec.Nested.Budget.original] at hok
  dsimp only [Spec.Nested.Budget.shared] at hok
  simp only [hdecl, helab] at hok
  have hf : allCtorsUniformB src = false := by
    rw [allCtorsUniformB, List.all_eq_false]
    exact ⟨p, hmem, by rw [hbad]; decide⟩
  simp [hf] at hok

/-- **Non-positivity / nested refusal negative control:**
whenever `Spec.Nested.scan` finds a nested occurrence and `Spec.Nested.check` refuses it
(`.error .positivity` or `.ok .no`), `admitSingleSpecInduct` refuses it — and when
`Spec.Nested.check = .ok .no`, `Spec.Nested.no_admission` precludes admission at every fuel bound. -/
theorem nested_check_refusal_not_admitted {ext : Bool} {pg : Spec.ProjGuardPolicy} {fuel : Nat}
    {E : Spec.Env} {eqL : List Spec.Equation} {prior : List Spec.InductDecl}
    {b : SpecInductBlock} {src0 : SpecInductSource} {src : Spec.InductDecl}
    (hdecl : declaredInductSource b = .ok src0)
    (helab : elaborateSpecInductSource ext pg E eqL fuel src0 = .ok src)
    (hscan : scanNestedOccurrences E src fuel = .ok true)
    (href : (∃ e, Spec.Nested.check E eqL prior src fuel ext pg = .error e) ∨
            Spec.Nested.check E eqL prior src fuel ext pg = .ok .no) :
    ∀ adm, admitSingleSpecInduct ext pg fuel E eqL prior b ≠ .ok adm := by
  intro adm hok
  unfold admitSingleSpecInduct admitInductWithBudget at hok
  simp only [Spec.Nested.Budget.original] at hok
  dsimp only [Spec.Nested.Budget.shared] at hok
  simp only [hdecl, helab] at hok
  cases hunif : allCtorsUniformB src with
  | false => simp [hunif] at hok
  | true =>
      simp only [hunif, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hscan] at hok
      rcases href with ⟨e, he⟩ | hno
      · simp [he] at hok
      · simp [hno] at hok

/-- **Forged nested auxiliary negative control:**
once `Spec.Nested.check` computes the unique restored block `d = Spec.Nested.restore p` from
`(E, src)`, any export `b` whose claimed records disagree with `d` (`exportMatchesSpecInduct b d = false`)
is **rejected** (`.error (.rejected _)`), never admitted or silently accepted. -/
theorem forged_nested_auxiliary_rejected {ext : Bool} {pg : Spec.ProjGuardPolicy} {fuel : Nat}
    {E : Spec.Env} {eqL : List Spec.Equation} {prior : List Spec.InductDecl}
    {b : SpecInductBlock} {src0 : SpecInductSource} {src : Spec.InductDecl}
    {p : Spec.Nested.Expansion}
    (hdecl : declaredInductSource b = .ok src0)
    (helab : elaborateSpecInductSource ext pg E eqL fuel src0 = .ok src)
    (hunif : allCtorsUniformB src = true)
    (hscan : scanNestedOccurrences E src fuel = .ok true)
    (hnc : Spec.Nested.check E eqL prior src fuel ext pg = .ok (.ok p))
    (hforged : exportMatchesSpecInduct b (Spec.Nested.restore p) = false) :
    admitSingleSpecInduct ext pg fuel E eqL prior b =
      .error (.rejected (specExportMismatchReason b (Spec.Nested.restore p))) := by
  unfold admitSingleSpecInduct admitInductWithBudget
  simp only [Spec.Nested.Budget.original]
  dsimp only [Spec.Nested.Budget.shared]
  simp [hdecl, helab, hunif, hscan, hnc, hforged]

/-! ## File-level admission over `ArenaProjDeclM mode` -/

/-- Thread Spec environment state `(rcis, eqL, quotInit, prior)` and admitted `Spec.InductDecl`
blocks across `decls : List (ArenaProjDeclM mode)`. -/
def admitProjInductBlocksSpecAux {mode : LitMode} (fuel : Nat)
    (rcis : List Spec.ConstInfo) (eqL : List Spec.Equation) (quotInit : Bool)
    (prior : List Spec.InductDecl)
    (blocks : List (Lean.Name × Spec.InductDecl)) :
    List (ArenaProjDeclM mode) → Except InductAdmitError (List (Lean.Name × Spec.InductDecl))
  | [] => .ok blocks
  | .thm t :: rest =>
      let ci : Spec.ConstInfo := .opaqueInfo t.name t.levelParams.length t.type t.value false
      admitProjInductBlocksSpecAux fuel (ci :: rcis) eqL quotInit prior blocks rest
  | .defn d :: rest =>
      let ci : Spec.ConstInfo :=
        if d.isOpaque then
          .opaqueInfo d.name d.levelParams.length d.type d.value false
        else
          .defnInfo d.name d.levelParams.length d.type d.value .safe
      admitProjInductBlocksSpecAux fuel (ci :: rcis) eqL quotInit prior blocks rest
  | .axm a :: rest =>
      let ci : Spec.ConstInfo := .axiomInfo a.name a.levelParams.length a.type false
      admitProjInductBlocksSpecAux fuel (ci :: rcis) eqL quotInit prior blocks rest
  | .induct b :: rest =>
      if blocks.any (fun p => p.1 == b.primaryName) then
        .error (.rejected s!"duplicate inductive block '{b.primaryName}'")
      else
        let E := Spec.Check.envOf rcis quotInit
        match admitSingleSpecInduct true .strictNeverZero fuel E eqL prior b with
        | .error e => .error e
        | .ok adm =>
            let d := adm.publicDecl
            let rcis' := (Spec.Block.blockInfos d false).reverse ++ rcis
            let eqL' := eqL ++ Spec.Block.blockEqns d false
            admitProjInductBlocksSpecAux fuel rcis' eqL' quotInit (prior ++ [d])
              (blocks ++ [(b.primaryName, d)]) rest
  | .quot q :: rest =>
      let E := Spec.Check.envOf rcis quotInit
      if !exportMatchesQuot q then
        .error (.rejected "exported quotient declaration disagrees with canonical Spec.quotInfos")
      else if quotInit then
        .error (.rejected "duplicate quotient declaration")
      else if Spec.quotInfos.any fun ci => (E.lookup ci.name).isSome then
        .error (.rejected "quotient constant name already declared")
      else if (E.lookup Spec.eqName).isNone then
        .error (.declined "Eq not admitted yet before quotient declaration")
      else if !Spec.Check.eqInstalledB E then
        .error (.rejected "Eq is not the standard inductive type required by quotient declaration")
      else
        match Spec.Check.verdict true .strictNeverZero arenaAxiomPolicy E eqL [] fuel .quotDecl with
        | .out => .error (.declined "quotient admission fuel exhausted")
        | .no => .error (.declined "quotient admission checker refused declaration")
        | .ok () =>
            let rcis' := Spec.quotInfos.reverse ++ rcis
            let eqL' := eqL ++ [Spec.quotEqn]
            admitProjInductBlocksSpecAux fuel rcis' eqL' true prior blocks rest

/-- Admit all ordinary, mutual, and nested inductive blocks (plus quotient blocks) in
`decls : List (ArenaProjDeclM mode)` through the Spec's own checkers. -/
def admitProjInductBlocksSpec {mode : LitMode} (decls : List (ArenaProjDeclM mode))
    (fuel : Nat := 256) : Except InductAdmitError (List (Lean.Name × Spec.InductDecl)) :=
  admitProjInductBlocksSpecAux fuel [] [] false [] [] decls

/-- File-level Spec state `(rcis, eqL, quotInit)` induced by `decls` under `dOf : SpecBlockMap`. -/
def projSpecInfosOfDecl {mode : LitMode} (dOf : SpecBlockMap) :
    ArenaProjDeclM mode → Option (List Spec.ConstInfo)
  | .thm t => some [.opaqueInfo t.name t.levelParams.length t.type t.value false]
  | .defn d =>
      some [if d.isOpaque then
              .opaqueInfo d.name d.levelParams.length d.type d.value false
            else
              .defnInfo d.name d.levelParams.length d.type d.value .safe]
  | .axm a => some [.axiomInfo a.name a.levelParams.length a.type false]
  | .induct b => (dOf b.primaryName).map (fun d => Spec.Block.blockInfos d false)
  | .quot _ => some Spec.quotInfos

def projSpecEqnsOfDecl {mode : LitMode} (dOf : SpecBlockMap) :
    ArenaProjDeclM mode → Option (List Spec.Equation)
  | .thm _ | .defn _ | .axm _ => some []
  | .induct b => (dOf b.primaryName).map (fun d => Spec.Block.blockEqns d false)
  | .quot _ => some [Spec.quotEqn]

def projDeclIsQuot {mode : LitMode} : ArenaProjDeclM mode → Bool
  | .quot _ => true
  | _ => false

def projSpecStateFold {mode : LitMode} (dOf : SpecBlockMap)
    (st : List Spec.ConstInfo × List Spec.Equation × Bool) :
    List (ArenaProjDeclM mode) → Option (List Spec.ConstInfo × List Spec.Equation × Bool)
  | [] => some st
  | d :: rest => do
      let cis ← projSpecInfosOfDecl dOf d
      let eqs ← projSpecEqnsOfDecl dOf d
      projSpecStateFold dOf (cis.reverse ++ st.1, st.2.1 ++ eqs, st.2.2 || projDeclIsQuot d) rest

private theorem projSpecStateFold_append {mode : LitMode} (dOf : SpecBlockMap)
    (st : List Spec.ConstInfo × List Spec.Equation × Bool)
    (xs ys : List (ArenaProjDeclM mode)) :
    projSpecStateFold dOf st (xs ++ ys) =
      (projSpecStateFold dOf st xs).bind (fun st' => projSpecStateFold dOf st' ys) := by
  induction xs generalizing st with
  | nil => simp [projSpecStateFold]
  | cons d rest ih =>
      simp only [List.cons_append, projSpecStateFold, Bind.bind, Option.bind]
      cases projSpecInfosOfDecl dOf d with
      | none => rfl
      | some cis =>
          cases projSpecEqnsOfDecl dOf d with
          | none => rfl
          | some eqs => exact ih _

/-- Every inductive block (ordinary, mutual, or nested) and every quotient block in `decls` is
admitted at its exact preceding Spec state `(rcis, eqL, quotInit)`. -/
def AllProjInductsAdmittedSpec {mode : LitMode} (dOf : SpecBlockMap) (fuel : Nat)
    (decls : List (ArenaProjDeclM mode)) : Prop :=
  (∀ earlier b later, decls = earlier ++ .induct b :: later →
    ∃ rcis eqL quotInit d,
      projSpecStateFold dOf ([], [], false) earlier = some (rcis, eqL, quotInit) ∧
      dOf b.primaryName = some d ∧
      SpecInductAdmitted true .strictNeverZero fuel
        (Spec.Check.envOf rcis quotInit) (fun df => df ∈ eqL) b d) ∧
  (∀ earlier q later, decls = earlier ++ .quot q :: later →
    ∃ rcis eqL quotInit,
      projSpecStateFold dOf ([], [], false) earlier = some (rcis, eqL, quotInit) ∧
      exportMatchesQuot q = true ∧
      Spec.TypedDeclStep true .strictNeverZero arenaAxiomPolicy
        (Spec.Check.envOf rcis quotInit, fun df => df ∈ eqL)
        ((Spec.Check.Decl.quotDecl).env (Spec.Check.envOf rcis quotInit),
         (Spec.Check.Decl.quotDecl).eqs (fun df => df ∈ eqL)))

private theorem admitProjInductBlocksSpecAux_extends {mode : LitMode} {fuel : Nat}
    {rcis : List Spec.ConstInfo} {eqL : List Spec.Equation} {quotInit : Bool}
    {prior : List Spec.InductDecl}
    {blocks finalBlocks : List (Lean.Name × Spec.InductDecl)}
    {rest : List (ArenaProjDeclM mode)}
    (hok : admitProjInductBlocksSpecAux fuel rcis eqL quotInit prior blocks rest = .ok finalBlocks) :
    ∃ more, finalBlocks = blocks ++ more := by
  induction rest generalizing rcis eqL quotInit prior blocks with
  | nil =>
      simp only [admitProjInductBlocksSpecAux, Except.ok.injEq] at hok
      exact ⟨[], by simpa using hok.symm⟩
  | cons d rest ih =>
      cases d with
      | thm _ | defn _ | axm _ => exact ih hok
      | induct b =>
          unfold admitProjInductBlocksSpecAux at hok
          split at hok
          · cases hok
          · cases hadm : admitSingleSpecInduct true .strictNeverZero fuel
                (Spec.Check.envOf rcis quotInit) eqL prior b with
            | error _ => simp [hadm] at hok
            | ok adm =>
                simp only [hadm] at hok
                obtain ⟨more, hmore⟩ := ih hok
                exact ⟨(b.primaryName, adm.publicDecl) :: more, by simpa [List.append_assoc] using hmore⟩
      | quot q =>
          unfold admitProjInductBlocksSpecAux at hok
          dsimp only at hok
          split at hok; · cases hok
          split at hok; · cases hok
          split at hok; · cases hok
          split at hok; · cases hok
          split at hok; · cases hok
          cases hv : Spec.Check.verdict true .strictNeverZero arenaAxiomPolicy
              (Spec.Check.envOf rcis quotInit) eqL [] fuel .quotDecl with
          | out | no => simp [hv] at hok
          | ok u =>
              cases u
              simp only [hv] at hok
              exact ih hok

private theorem specBlockMapOfList_mem_nodup {blocks more : List (Lean.Name × Spec.InductDecl)}
    {nm : Lean.Name} {d : Spec.InductDecl}
    (hnd : (blocks.map Prod.fst).Nodup)
    (hmem : (nm, d) ∈ blocks) :
    specBlockMapOfList (blocks ++ more) nm = some d := by
  unfold specBlockMapOfList
  have hfind : blocks.find? (fun p => p.1 == nm) = some (nm, d) := by
    induction blocks with
    | nil => cases hmem
    | cons p rest ih =>
        rw [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp hmem with rfl | htl
        · simp
        · have hne : p.1 ≠ nm := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨(nm, d), htl, rfl⟩)
          have hbeq : (p.1 == nm) = false := beq_false_of_ne hne
          simp [hbeq, ih hnd.2 htl]
  rw [List.find?_append, hfind]
  rfl

private theorem admitProjInductBlocksSpecAux_allAdmitted {mode : LitMode} {fuel : Nat}
    {earlier rest : List (ArenaProjDeclM mode)}
    {rcis : List Spec.ConstInfo} {eqL : List Spec.Equation} {quotInit : Bool}
    {prior : List Spec.InductDecl}
    {blocks finalBlocks : List (Lean.Name × Spec.InductDecl)}
    (hnd : (blocks.map Prod.fst).Nodup)
    (hPreSpec : ∀ more, projSpecStateFold (specBlockMapOfList (blocks ++ more)) ([], [], false) earlier =
      some (rcis, eqL, quotInit))
    (hPreAdm : ∀ more, AllProjInductsAdmittedSpec (specBlockMapOfList (blocks ++ more)) fuel earlier)
    (hok : admitProjInductBlocksSpecAux fuel rcis eqL quotInit prior blocks rest = .ok finalBlocks) :
    AllProjInductsAdmittedSpec (specBlockMapOfList finalBlocks) fuel (earlier ++ rest) := by
  induction rest generalizing earlier rcis eqL quotInit prior blocks with
  | nil =>
      simp only [admitProjInductBlocksSpecAux, Except.ok.injEq] at hok
      subst finalBlocks
      simpa using hPreAdm []
  | cons d rest ih =>
      have hsplitEq : earlier ++ d :: rest = (earlier ++ [d]) ++ rest := by
        simp [List.append_assoc]
      rw [hsplitEq]
      cases d with
      | thm t =>
          refine ih (earlier := earlier ++ [.thm t]) hnd ?_ ?_ hok
          · intro more
            rw [projSpecStateFold_append, hPreSpec more]
            simp [projSpecStateFold, projSpecInfosOfDecl, projSpecEqnsOfDecl, projDeclIsQuot]
          · intro more
            refine ⟨?_, ?_⟩
            · intro e b l hsp
              cases l using List.reverseRecOn with
              | nil => have h1 := congrArg List.getLast? hsp; simp at h1
              | append_singleton l' x =>
                  have h1 : earlier ++ [.thm t] = (e ++ .induct b :: l') ++ [x] := by
                    simpa [List.append_assoc] using hsp
                  exact (hPreAdm more).1 e b l' (List.append_inj_left' h1 rfl)
            · intro e q l hsp
              cases l using List.reverseRecOn with
              | nil => have h1 := congrArg List.getLast? hsp; simp at h1
              | append_singleton l' x =>
                  have h1 : earlier ++ [.thm t] = (e ++ .quot q :: l') ++ [x] := by
                    simpa [List.append_assoc] using hsp
                  exact (hPreAdm more).2 e q l' (List.append_inj_left' h1 rfl)
      | defn dfn =>
          refine ih (earlier := earlier ++ [.defn dfn]) hnd ?_ ?_ hok
          · intro more
            rw [projSpecStateFold_append, hPreSpec more]
            simp [projSpecStateFold, projSpecInfosOfDecl, projSpecEqnsOfDecl, projDeclIsQuot]
          · intro more
            refine ⟨?_, ?_⟩
            · intro e b l hsp
              cases l using List.reverseRecOn with
              | nil => have h1 := congrArg List.getLast? hsp; simp at h1
              | append_singleton l' x =>
                  have h1 : earlier ++ [.defn dfn] = (e ++ .induct b :: l') ++ [x] := by
                    simpa [List.append_assoc] using hsp
                  exact (hPreAdm more).1 e b l' (List.append_inj_left' h1 rfl)
            · intro e q l hsp
              cases l using List.reverseRecOn with
              | nil => have h1 := congrArg List.getLast? hsp; simp at h1
              | append_singleton l' x =>
                  have h1 : earlier ++ [.defn dfn] = (e ++ .quot q :: l') ++ [x] := by
                    simpa [List.append_assoc] using hsp
                  exact (hPreAdm more).2 e q l' (List.append_inj_left' h1 rfl)
      | axm a =>
          refine ih (earlier := earlier ++ [.axm a]) hnd ?_ ?_ hok
          · intro more
            rw [projSpecStateFold_append, hPreSpec more]
            simp [projSpecStateFold, projSpecInfosOfDecl, projSpecEqnsOfDecl, projDeclIsQuot]
          · intro more
            refine ⟨?_, ?_⟩
            · intro e b l hsp
              cases l using List.reverseRecOn with
              | nil => have h1 := congrArg List.getLast? hsp; simp at h1
              | append_singleton l' x =>
                  have h1 : earlier ++ [.axm a] = (e ++ .induct b :: l') ++ [x] := by
                    simpa [List.append_assoc] using hsp
                  exact (hPreAdm more).1 e b l' (List.append_inj_left' h1 rfl)
            · intro e q l hsp
              cases l using List.reverseRecOn with
              | nil => have h1 := congrArg List.getLast? hsp; simp at h1
              | append_singleton l' x =>
                  have h1 : earlier ++ [.axm a] = (e ++ .quot q :: l') ++ [x] := by
                    simpa [List.append_assoc] using hsp
                  exact (hPreAdm more).2 e q l' (List.append_inj_left' h1 rfl)
      | induct b =>
          unfold admitProjInductBlocksSpecAux at hok
          split at hok
          · cases hok
          · rename_i hnotdup
            cases hadm : admitSingleSpecInduct true .strictNeverZero fuel
                (Spec.Check.envOf rcis quotInit) eqL prior b with
            | error _ => simp [hadm] at hok
            | ok adm =>
                simp only [hadm] at hok
                have hnd' : ((blocks ++ [(b.primaryName, adm.publicDecl)]).map Prod.fst).Nodup := by
                  rw [List.map_append]
                  refine List.nodup_append.mpr ⟨hnd, by simp, ?_⟩
                  intro x hx y hy hxy
                  subst hxy
                  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
                  subst hy
                  obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hx
                  exact hnotdup (List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr hpeq⟩)
                have hsound := admitSingleSpecInduct_sound (eqs := fun df => df ∈ eqL)
                  (fun _ h => h) hadm
                refine ih (earlier := earlier ++ [.induct b]) hnd' ?_ ?_ hok
                · intro more
                  have hlook : specBlockMapOfList ((blocks ++ [(b.primaryName, adm.publicDecl)]) ++ more)
                      b.primaryName = some adm.publicDecl :=
                    specBlockMapOfList_mem_nodup hnd' (by simp)
                  have hpre : projSpecStateFold
                      (specBlockMapOfList ((blocks ++ [(b.primaryName, adm.publicDecl)]) ++ more))
                      ([], [], false) earlier = some (rcis, eqL, quotInit) := by
                    simpa [List.append_assoc] using hPreSpec ((b.primaryName, adm.publicDecl) :: more)
                  rw [projSpecStateFold_append, hpre]
                  simp only [projSpecStateFold, projSpecInfosOfDecl,
                    projSpecEqnsOfDecl, projDeclIsQuot, hlook, Option.map_some, Bind.bind,
                    Option.bind, Bool.or_false]
                · intro more
                  refine ⟨?_, ?_⟩
                  · intro e b' l hsp
                    cases l using List.reverseRecOn with
                    | nil =>
                        have h1 : earlier ++ [.induct b] = e ++ [.induct b'] := by simpa using hsp
                        have heqL := List.append_inj_left' h1 rfl
                        have heqR := List.append_inj_right' h1 rfl
                        subst heqL
                        cases List.cons.inj heqR |>.1
                        have hlook : specBlockMapOfList ((blocks ++ [(b.primaryName, adm.publicDecl)]) ++ more)
                            b.primaryName = some adm.publicDecl :=
                          specBlockMapOfList_mem_nodup hnd' (by simp)
                        have hpre : projSpecStateFold
                            (specBlockMapOfList ((blocks ++ [(b.primaryName, adm.publicDecl)]) ++ more))
                            ([], [], false) earlier = some (rcis, eqL, quotInit) := by
                          simpa [List.append_assoc] using hPreSpec ((b.primaryName, adm.publicDecl) :: more)
                        exact ⟨rcis, eqL, quotInit, adm.publicDecl, hpre, hlook, hsound⟩
                    | append_singleton l' x =>
                        have h1 : earlier ++ [.induct b] = (e ++ .induct b' :: l') ++ [x] := by
                          simpa [List.append_assoc] using hsp
                        have hEqPre := List.append_inj_left' h1 rfl
                        simpa [List.append_assoc] using
                          (hPreAdm ((b.primaryName, adm.publicDecl) :: more)).1 e b' l' hEqPre
                  · intro e q l hsp
                    cases l using List.reverseRecOn with
                    | nil => have h1 := congrArg List.getLast? hsp; simp at h1
                    | append_singleton l' x =>
                        have h1 : earlier ++ [.induct b] = (e ++ .quot q :: l') ++ [x] := by
                          simpa [List.append_assoc] using hsp
                        have hEqPre := List.append_inj_left' h1 rfl
                        simpa [List.append_assoc] using
                          (hPreAdm ((b.primaryName, adm.publicDecl) :: more)).2 e q l' hEqPre
      | quot q =>
          unfold admitProjInductBlocksSpecAux at hok
          dsimp only at hok
          split at hok; · cases hok
          rename_i hmatchNot
          have hmatch : exportMatchesQuot q = true := by
            cases hm : exportMatchesQuot q <;> simp_all
          split at hok; · cases hok
          split at hok; · cases hok
          split at hok; · cases hok
          split at hok; · cases hok
          cases hv : Spec.Check.verdict true .strictNeverZero arenaAxiomPolicy
              (Spec.Check.envOf rcis quotInit) eqL [] fuel .quotDecl with
          | out | no => simp [hv] at hok
          | ok u =>
              cases u
              simp only [hv] at hok
              have hcd := verdict_ok_implies_checkDecl_true_gen hv
              have hqstep := Spec.Check.checkDecl_sound (eqs := fun df => df ∈ eqL) (arithL := [])
                (fun _ h => h) (fun _ _ _ h => nomatch h) hcd rfl
              refine ih (earlier := earlier ++ [.quot q]) hnd ?_ ?_ hok
              · intro more
                rw [projSpecStateFold_append, hPreSpec more]
                simp [projSpecStateFold, projSpecInfosOfDecl, projSpecEqnsOfDecl, projDeclIsQuot]
              · intro more
                refine ⟨?_, ?_⟩
                · intro e b l hsp
                  cases l using List.reverseRecOn with
                  | nil => have h1 := congrArg List.getLast? hsp; simp at h1
                  | append_singleton l' x =>
                      have h1 : earlier ++ [.quot q] = (e ++ .induct b :: l') ++ [x] := by
                        simpa [List.append_assoc] using hsp
                      exact (hPreAdm more).1 e b l' (List.append_inj_left' h1 rfl)
                · intro e q' l hsp
                  cases l using List.reverseRecOn with
                  | nil =>
                      have h1 : earlier ++ [.quot q] = e ++ [.quot q'] := by simpa using hsp
                      have heqL := List.append_inj_left' h1 rfl
                      have heqR := List.append_inj_right' h1 rfl
                      subst heqL
                      cases List.cons.inj heqR |>.1
                      exact ⟨rcis, eqL, quotInit, hPreSpec more, hmatch, hqstep⟩
                  | append_singleton l' x =>
                      have h1 : earlier ++ [.quot q] = (e ++ .quot q' :: l') ++ [x] := by
                        simpa [List.append_assoc] using hsp
                      exact (hPreAdm more).2 e q' l' (List.append_inj_left' h1 rfl)

/-- **File-level soundness of `admitProjInductBlocksSpec`**:
any export admitted by `admitProjInductBlocksSpec` satisfies `AllProjInductsAdmittedSpec`
at every ordinary, mutual, nested, and quotient block in `decls`. -/
theorem admitProjInductBlocksSpec_sound {mode : LitMode} {decls : List (ArenaProjDeclM mode)}
    {fuel : Nat} {blocks : List (Lean.Name × Spec.InductDecl)}
    (hok : admitProjInductBlocksSpec decls fuel = .ok blocks) :
    AllProjInductsAdmittedSpec (specBlockMapOfList blocks) fuel decls :=
  admitProjInductBlocksSpecAux_allAdmitted (earlier := []) (blocks := []) .nil
    (fun _ => rfl)
    (fun _ => ⟨(fun _ _ _ h => by simp at h), (fun _ _ _ h => by simp at h)⟩) hok

/-! ## `SpecBlockMap`-parameterized `ProjAdmittedEntry` & independent statement builder -/

/-- Construct a `ProjAdmittedEntry` from a declaration using `dOf : SpecBlockMap` (covering
ordinary single, mutual, and restored nested inductive blocks uniformly). -/
def projAdmittedEntryOfDeclWithSpec {mode : LitMode} (dOf : SpecBlockMap) :
    ArenaProjDeclM mode → Option ProjAdmittedEntry
  | .thm t =>
      some {
        constInfos := [.opaqueInfo t.name t.levelParams.length t.type t.value false]
        equations := []
        structInfos := []
      }
  | .defn d =>
      let ci : Spec.ConstInfo :=
        if d.isOpaque then
          .opaqueInfo d.name d.levelParams.length d.type d.value false
        else
          .defnInfo d.name d.levelParams.length d.type d.value .safe
      some {
        constInfos := [ci]
        equations := []
        structInfos := extractStructInfos [ci]
      }
  | .axm a =>
      some {
        constInfos := [.axiomInfo a.name a.levelParams.length a.type false]
        equations := []
        structInfos := []
      }
  | .induct b =>
      match dOf b.primaryName with
      | none => none
      | some d =>
          let infos := Spec.Block.blockInfos d false
          let eqns := Spec.Block.blockEqns d false
          some {
            constInfos := infos
            equations := eqns
            structInfos := extractStructInfos infos
          }
  | .quot _ =>
      some {
        constInfos := Spec.quotInfos
        equations := [Spec.quotEqn]
        structInfos := []
      }

theorem projAdmittedEntryOfDeclWithSpec_ofV {mode : LitMode} (vOf : BlockMap)
    (d : ArenaProjDeclM mode) :
    projAdmittedEntryOfDeclWithSpec (specBlockMapOfV vOf) d =
      ProjAdmittedEntry.ofDeclWithBlocks vOf d := by
  cases d with
  | thm _ | defn _ | axm _ | quot _ => rfl
  | induct b =>
      simp only [projAdmittedEntryOfDeclWithSpec, ProjAdmittedEntry.ofDeclWithBlocks, specBlockMapOfV]
      cases vOf b.primaryName <;> rfl

theorem projAdmittedEntryOfDeclWithSpec_structInfos {mode : LitMode} {dOf : SpecBlockMap}
    {d : ArenaProjDeclM mode} {e : ProjAdmittedEntry}
    (h : projAdmittedEntryOfDeclWithSpec dOf d = some e) :
    ∀ r ∈ e.structInfos, r.DeclaredIn e.constInfos := by
  cases d with
  | thm _ | axm _ | quot _ =>
      simp only [projAdmittedEntryOfDeclWithSpec, Option.some.injEq] at h
      subst h; intro r hr; cases hr
  | defn _ =>
      simp only [projAdmittedEntryOfDeclWithSpec, Option.some.injEq] at h
      subst h; intro r hr; exact extractStructInfos_sound hr
  | induct b =>
      simp only [projAdmittedEntryOfDeclWithSpec] at h
      cases hd : dOf b.primaryName with
      | none => simp [hd] at h
      | some decl =>
          simp only [hd, Option.some.injEq] at h
          subst h; intro r hr; exact extractStructInfos_sound hr

/-- Relating `projSpecStateFold` directly to `xs.filterMap (projAdmittedEntryOfDeclWithSpec dOf)`:
every declaration in `xs` admits a `ProjAdmittedEntry`, `rcis` is
`(entries.flatMap constInfos).reverse ++ rcis0`, and `eqL` is `eqL0 ++ entries.flatMap equations`. -/
theorem projSpecStateFold_eq_entries {mode : LitMode} {dOf : SpecBlockMap}
    {xs : List (ArenaProjDeclM mode)}
    {rcis0 rcis : List Spec.ConstInfo} {eqL0 eqL : List Spec.Equation} {q0 q : Bool}
    (h : projSpecStateFold dOf (rcis0, eqL0, q0) xs = some (rcis, eqL, q)) :
    let entries := xs.filterMap (projAdmittedEntryOfDeclWithSpec dOf)
    rcis = (entries.flatMap ProjAdmittedEntry.constInfos).reverse ++ rcis0 ∧
    eqL = eqL0 ++ entries.flatMap ProjAdmittedEntry.equations := by
  induction xs generalizing rcis0 eqL0 q0 with
  | nil =>
      simp only [projSpecStateFold, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, _⟩ := h
      simp
  | cons d rest ih =>
      simp only [projSpecStateFold, Bind.bind, Option.bind] at h
      cases hcis : projSpecInfosOfDecl dOf d with
      | none => simp [hcis] at h
      | some cis =>
          cases heqs : projSpecEqnsOfDecl dOf d with
          | none => simp [hcis, heqs] at h
          | some eqs =>
              simp only [hcis, heqs] at h
              obtain ⟨hrcis, heqL⟩ := ih h
              have hent : ∃ e, projAdmittedEntryOfDeclWithSpec dOf d = some e ∧
                  e.constInfos = cis ∧ e.equations = eqs := by
                cases d with
                | thm t =>
                    simp [projSpecInfosOfDecl] at hcis; simp [projSpecEqnsOfDecl] at heqs
                    exact ⟨_, rfl, hcis, heqs.symm⟩
                | defn dfn =>
                    simp [projSpecInfosOfDecl] at hcis; simp [projSpecEqnsOfDecl] at heqs
                    exact ⟨_, rfl, hcis, heqs.symm⟩
                | axm a =>
                    simp [projSpecInfosOfDecl] at hcis; simp [projSpecEqnsOfDecl] at heqs
                    exact ⟨_, rfl, hcis, heqs.symm⟩
                | quot q =>
                    simp [projSpecInfosOfDecl] at hcis; simp [projSpecEqnsOfDecl] at heqs
                    exact ⟨_, rfl, hcis, heqs⟩
                | induct b =>
                    simp only [projSpecInfosOfDecl] at hcis
                    simp only [projSpecEqnsOfDecl] at heqs
                    cases hd : dOf b.primaryName with
                    | none => simp [hd] at hcis
                    | some decl =>
                        simp [hd] at hcis heqs
                        exact ⟨⟨Spec.Block.blockInfos decl false, Spec.Block.blockEqns decl false,
                          extractStructInfos (Spec.Block.blockInfos decl false)⟩,
                          by simp [projAdmittedEntryOfDeclWithSpec, hd], hcis, heqs⟩
              obtain ⟨e, he, hce, hqe⟩ := hent
              simp only [List.filterMap_cons, he, List.flatMap_cons, List.reverse_append,
                List.append_assoc, hce, hqe]
              exact ⟨hrcis, by simpa [List.append_assoc] using heqL⟩

private theorem find?_reverse_eq_of_nodup {α : Type} {f : α → Lean.Name} {xs : List α}
    (hnd : (xs.map f).Nodup) (nm : Lean.Name) :
    xs.reverse.find? (fun x => Spec.nameEqB (f x) nm) = xs.find? (fun x => f x == nm) := by
  have hpred : (fun x : α => Spec.nameEqB (f x) nm) = (fun x : α => f x == nm) := by
    funext x
    cases h : (f x == nm)
    · have hne : f x ≠ nm := by simpa using h
      exact Bool.eq_false_iff.mpr fun h' => hne (Spec.nameEqB_iff.mp h')
    · have heq : f x = nm := by simpa using h
      exact Spec.nameEqB_iff.mpr heq
  rw [hpred]
  cases hfind : xs.find? (fun x => f x == nm) with
  | none =>
      refine List.find?_eq_none.mpr fun x hx => ?_
      exact List.find?_eq_none.mp hfind x (List.mem_reverse.mp hx)
  | some a =>
      have hmem : a ∈ xs := List.mem_of_find?_eq_some hfind
      have hpa : (f a == nm) = true := List.find?_some (p := fun x => f x == nm) hfind
      have hfeq : f a = nm := by simpa using hpa
      have hndRev : (xs.reverse.map f).Nodup := by
        rw [List.map_reverse]; exact List.nodup_reverse.mpr hnd
      have hmemRev : a ∈ xs.reverse := List.mem_reverse.mpr hmem
      clear hfind hnd hmem hpa hpred
      generalize xs.reverse = rev at hndRev hmemRev ⊢
      induction rev with
      | nil => cases hmemRev
      | cons y ys ih =>
          rw [List.map_cons, List.nodup_cons] at hndRev
          rcases List.mem_cons.mp hmemRev with rfl | htl
          · simp [hfeq]
          · have hne : f y ≠ nm := fun h => hndRev.1 (h ▸ hfeq ▸ List.mem_map.mpr ⟨a, htl, rfl⟩)
            have hbeq : (f y == nm) = false := beq_false_of_ne hne
            simp [hbeq, ih hndRev.2 htl]

/-- Under `Nodup`, the `Spec.Env` built by `admitProjInductBlocksSpec` at `earlier`
has the exact same constant lookup table and equation predicate as the MMB replay history
`(specEnvOfProjHistory prior, specEqsOfProjHistory prior)`. -/
theorem projSpecStateFold_agrees_with_projHistory {mode : LitMode} {dOf : SpecBlockMap}
    {earlier : List (ArenaProjDeclM mode)}
    {rcis : List Spec.ConstInfo} {eqL : List Spec.Equation} {q : Bool}
    (hfold : projSpecStateFold dOf ([], [], false) earlier = some (rcis, eqL, q))
    (hnd : (((earlier.filterMap (projAdmittedEntryOfDeclWithSpec dOf)).flatMap
      ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup) :
    (∀ nm, (Spec.Check.envOf rcis q).lookup nm =
      (specEnvOfProjHistory (earlier.filterMap (projAdmittedEntryOfDeclWithSpec dOf))).lookup nm) ∧
    (fun df => df ∈ eqL) =
      specEqsOfProjHistory (earlier.filterMap (projAdmittedEntryOfDeclWithSpec dOf)) := by
  obtain ⟨hrcis, heqL⟩ := projSpecStateFold_eq_entries hfold
  simp only [List.append_nil, List.nil_append] at hrcis heqL
  refine ⟨fun nm => ?_, ?_⟩
  · simp only [Spec.Check.envOf, specEnvOfProjHistory, hrcis]
    exact find?_reverse_eq_of_nodup hnd nm
  · funext df; simp [specEqsOfProjHistory, heqL]

/-! ## Independent public statement builder over `SpecBlockMap` -/

/-- Build a public MM0 statement for `d : ArenaProjDeclM mode` using `dOf : SpecBlockMap`
(covering ordinary single, mutual, and restored nested inductive blocks uniformly).
Delegates all non-inductive declarations directly to `mkPublicProjDeclStatementWith`. -/
def mkPublicProjDeclStatementWithSpec (mode : LitMode) (dOf : SpecBlockMap)
    (admitted : List ProjAdmittedEntry) (d : ArenaProjDeclM mode) :
    Except StatementError (PublicProjDeclStatementM mode) :=
  match d with
  | .induct b =>
      match dOf b.primaryName with
      | none => .error (.declined s!"unadmitted inductive block '{b.primaryName}'")
      | some decl =>
          if !exportMatchesSpecInduct b decl then
            .error (.rejected (specExportMismatchReason b decl))
          else
            .ok {
              label := ""
              decl := .induct b
              cited := []
              facts := []
              claim := .inductBlock b decl
              bound := 0
              formation? := none
              letClaims := []
            }
  | d => mkPublicProjDeclStatementWith mode (fun _ => none) admitted d

/-- Bounded tree-node budget walk on `Spec.Expr`: stops in `O(budget)` steps even on shared-DAG
equations (such as `Spec.InductDecl.etaRule` for 200-field dependent structures) whose unfolded
tree size is super-polynomial. -/
def specExprWithinSize : Nat → Spec.Expr → Option Nat
  | 0, _ => none
  | n + 1, .bvar _ | n + 1, .sort _ | n + 1, .const _ _ | n + 1, .lit _ => some n
  | n + 1, .app f a =>
      (specExprWithinSize n f).bind fun n1 => specExprWithinSize n1 a
  | n + 1, .lam A b | n + 1, .forallE A b =>
      (specExprWithinSize n A).bind fun n1 => specExprWithinSize n1 b
  | n + 1, .letE A v b =>
      (specExprWithinSize n A).bind fun n1 =>
        (specExprWithinSize n1 v).bind fun n2 => specExprWithinSize n2 b
  | n + 1, .proj _ _ s => specExprWithinSize n s

/-- Upper bound on unfolded tree nodes for a single admitted constant or equation term. -/
def maxProjEntryTermNodes : Nat := 262144

/-- Guard before `projEntryScoped` so shared-DAG terms whose unfolded tree exceeds
`maxProjEntryTermNodes` decline in milliseconds instead of exhausting memory. -/
def projEntryWithinSize (e : ProjAdmittedEntry) : Bool :=
  e.constInfos.all (fun ci =>
    (specExprWithinSize maxProjEntryTermNodes ci.type).isSome &&
    match ci.deltaValue? with
    | none => true
    | some v => (specExprWithinSize maxProjEntryTermNodes v).isSome) &&
  e.equations.all (fun df =>
    (specExprWithinSize maxProjEntryTermNodes df.lhs).isSome &&
    (specExprWithinSize maxProjEntryTermNodes df.rhs).isSome &&
    (specExprWithinSize maxProjEntryTermNodes df.type).isSome)

/-- Build ordered public MM0 statements over `dOf : SpecBlockMap`, enforcing duplicate-name
freedom, bounded term size, scoping, Nat-literal readiness, and label disjointness at every step. -/
def buildProjDeclStatementsAuxWithSpec (mode : LitMode) (dOf : SpecBlockMap)
    (admitted : List ProjAdmittedEntry) (seen : List String) :
    List (ArenaProjDeclM mode) → Except StatementError (List (PublicProjDeclStatementM mode))
  | [] => .ok []
  | d :: ds =>
      if d.usesAsWrittenNatLit && !projHistoryHasNat admitted then
        .error (.declined s!"Nat literal in '{d.name}' requires earlier admitted Nat inductive block")
      else
        match mkPublicProjDeclStatementWithSpec mode dOf admitted d with
        | .error e => .error e
        | .ok stmt =>
            match projAdmittedEntryOfDeclWithSpec dOf d with
            | none => .error (.declined s!"unadmitted declaration '{d.name}'")
            | some entry =>
                let priorNames := admitted.flatMap ProjAdmittedEntry.names
                if hasDuplicateNames entry.names then
                  .error (.rejected s!"duplicate constant name inside declaration '{d.name}'")
                else if entry.names.any (priorNames.contains ·) then
                  .error (.rejected s!"duplicate constant name in declaration '{d.name}'")
                else if !projEntryWithinSize entry then
                  .error (.declined s!"admitted declaration '{d.name}' exceeds MM0 term size limit ({maxProjEntryTermNodes} nodes)")
                else if !projEntryScoped entry then
                  .error (.rejected s!"out-of-scope term in declaration '{d.name}'")
                else if stmt.allLabels.any (seen.contains ·) then
                  .error (.declined s!"MM0 theorem label collision '{stmt.label}'")
                else
                  match buildProjDeclStatementsAuxWithSpec mode dOf (admitted ++ [entry]) (stmt.allLabels ++ seen) ds with
                  | .error e => .error e
                  | .ok rest => .ok (stmt :: rest)

def buildProjDeclStatementsWithSpec (mode : LitMode) (dOf : SpecBlockMap)
    (decls : List (ArenaProjDeclM mode)) :
    Except StatementError (List (PublicProjDeclStatementM mode)) :=
  buildProjDeclStatementsAuxWithSpec mode dOf [] [] decls

private theorem projHistoryInv_step_withSpec {mode : LitMode} {dOf : SpecBlockMap}
    {hist : List ProjAdmittedEntry} {d : ArenaProjDeclM mode} {e : ProjAdmittedEntry}
    (hinv : ProjHistoryInv hist)
    (he : projAdmittedEntryOfDeclWithSpec dOf d = some e)
    (hdup : hasDuplicateNames e.names = false)
    (hfresh : e.names.any ((hist.flatMap ProjAdmittedEntry.names).contains ·) = false)
    (hscoped : projEntryScoped e = true) :
    ProjHistoryInv (hist ++ [e]) where
  nodup := by
    rw [List.flatMap_append, List.map_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine List.nodup_append.mpr ⟨hinv.nodup, nodup_of_hasDuplicateNames_false hdup, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [← flatMap_names_eq] at hx
    have htrue : e.names.any ((hist.flatMap ProjAdmittedEntry.names).contains ·) = true :=
      List.any_eq_true.mpr ⟨x, hy, List.contains_iff_mem.mpr hx⟩
    rw [hfresh] at htrue; cases htrue
  structSound e' he' := by
    rcases List.mem_append.mp he' with h1 | h2
    · exact hinv.structSound e' h1
    · rw [List.mem_singleton.mp h2]
      exact projAdmittedEntryOfDeclWithSpec_structInfos he
  entriesScoped e' he' := by
    rcases List.mem_append.mp he' with h1 | h2
    · exact hinv.entriesScoped e' h1
    · rw [List.mem_singleton.mp h2]; exact hscoped

/-- **Unified prefix extraction theorem for `buildProjDeclStatementsAuxWithSpec`**:
recovers the exact admitted prefix history `hist` (covering ordinary, mutual, and restored nested
inductives), its `ProjHistoryInv hist`, and `stmt ∈ ss` with zero external premises. -/
theorem buildProjDeclStatementsAuxWithSpec_split {mode : LitMode} {dOf : SpecBlockMap} :
    ∀ {earlier : List (ArenaProjDeclM mode)} {d : ArenaProjDeclM mode} {later : List (ArenaProjDeclM mode)}
      {hist0 : List ProjAdmittedEntry} {seen : List String} {ss : List (PublicProjDeclStatementM mode)},
      ProjHistoryInv hist0 →
      buildProjDeclStatementsAuxWithSpec mode dOf hist0 seen (earlier ++ d :: later) = .ok ss →
      ∃ (hist : List ProjAdmittedEntry) (stmt : PublicProjDeclStatementM mode),
        hist = hist0 ++ earlier.filterMap (projAdmittedEntryOfDeclWithSpec dOf) ∧
        ProjHistoryInv hist ∧
        mkPublicProjDeclStatementWithSpec mode dOf hist d = .ok stmt ∧
        stmt ∈ ss ∧
        (d.usesAsWrittenNatLit = true → projHistoryHasNat hist = true)
  | [], d, later, hist0, seen, ss, hinv, hbuild => by
      simp only [List.nil_append, buildProjDeclStatementsAuxWithSpec] at hbuild
      split at hbuild
      · cases hbuild
      · rename_i hnatNot
        cases hmk : mkPublicProjDeclStatementWithSpec mode dOf hist0 d with
        | error _ => simp [hmk] at hbuild
        | ok stmt =>
            simp only [hmk] at hbuild
            cases hent : projAdmittedEntryOfDeclWithSpec dOf d with
            | none => simp [hent] at hbuild
            | some entry =>
                simp only [hent] at hbuild
                split at hbuild
                · cases hbuild
                · split at hbuild
                  · cases hbuild
                  · split at hbuild
                    · cases hbuild
                    · split at hbuild
                      · cases hbuild
                      · split at hbuild
                        · cases hbuild
                        · cases hrest : buildProjDeclStatementsAuxWithSpec mode dOf (hist0 ++ [entry]) (stmt.allLabels ++ seen) later with
                          | error _ => simp [hrest] at hbuild
                          | ok rest =>
                              simp only [hrest, Except.ok.injEq] at hbuild
                              subst hbuild
                              refine ⟨hist0, stmt, by simp, hinv, hmk, List.mem_cons_self, ?_⟩
                              intro huses
                              cases hhas : projHistoryHasNat hist0 with
                              | true => rfl
                              | false => exfalso; apply hnatNot; simp [huses, hhas]
  | a :: earlier, d, later, hist0, seen, ss, hinv, hbuild => by
      simp only [List.cons_append, buildProjDeclStatementsAuxWithSpec] at hbuild
      split at hbuild
      · cases hbuild
      · cases hmk : mkPublicProjDeclStatementWithSpec mode dOf hist0 a with
        | error _ => simp [hmk] at hbuild
        | ok stmtA =>
            simp only [hmk] at hbuild
            cases hent : projAdmittedEntryOfDeclWithSpec dOf a with
            | none => simp [hent] at hbuild
            | some entry =>
                simp only [hent] at hbuild
                split at hbuild
                · cases hbuild
                · rename_i hdup
                  split at hbuild
                  · cases hbuild
                  · rename_i hfresh
                    split at hbuild
                    · cases hbuild
                    · split at hbuild
                      · cases hbuild
                      · rename_i hsc
                        split at hbuild
                        · cases hbuild
                        · cases hrest : buildProjDeclStatementsAuxWithSpec mode dOf (hist0 ++ [entry]) (stmtA.allLabels ++ seen) (earlier ++ d :: later) with
                          | error _ => simp [hrest] at hbuild
                          | ok rest =>
                              simp only [hrest, Except.ok.injEq] at hbuild
                              subst hbuild
                              have hdupF : hasDuplicateNames entry.names = false := Bool.eq_false_iff.mpr hdup
                              have hfreshF : entry.names.any ((hist0.flatMap ProjAdmittedEntry.names).contains ·) = false :=
                                Bool.eq_false_iff.mpr hfresh
                              have hscT : projEntryScoped entry = true := by
                                cases hb : projEntryScoped entry
                                · exfalso; apply hsc; simp [hb]
                                · rfl
                              have hinv' := projHistoryInv_step_withSpec hinv hent hdupF hfreshF hscT
                              obtain ⟨hist, stmt, hhistEq, hinvH, hmkD, hmemD, hnatD⟩ :=
                                buildProjDeclStatementsAuxWithSpec_split hinv' hrest
                              refine ⟨hist, stmt, ?_, hinvH, hmkD, List.mem_cons_of_mem _ hmemD, hnatD⟩
                              rw [hhistEq]
                              simp [hent, List.append_assoc]

theorem buildProjDeclStatementsWithSpec_split {mode : LitMode} {dOf : SpecBlockMap}
    {earlier : List (ArenaProjDeclM mode)} {d : ArenaProjDeclM mode} {later : List (ArenaProjDeclM mode)}
    {ss : List (PublicProjDeclStatementM mode)}
    (hbuild : buildProjDeclStatementsWithSpec mode dOf (earlier ++ d :: later) = .ok ss) :
    ∃ (hist : List ProjAdmittedEntry) (stmt : PublicProjDeclStatementM mode),
      hist = earlier.filterMap (projAdmittedEntryOfDeclWithSpec dOf) ∧
      ProjHistoryInv hist ∧
      mkPublicProjDeclStatementWithSpec mode dOf hist d = .ok stmt ∧
      stmt ∈ ss ∧
      (d.usesAsWrittenNatLit = true → projHistoryHasNat hist = true) := by
  have hinv0 : ProjHistoryInv [] := ⟨.nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  simpa using buildProjDeclStatementsAuxWithSpec_split hinv0 hbuild

end Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit
