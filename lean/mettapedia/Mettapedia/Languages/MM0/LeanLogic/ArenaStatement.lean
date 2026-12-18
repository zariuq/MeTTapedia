module

public import Mettapedia.Tools.Formats.Lean.ArenaNDJSON
public import Mettapedia.Languages.MM0.LeanLogic.ApartEncoding
public import Mettapedia.Languages.MM0.LeanLogic.ScopeEncoding
public import Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission
public import Mettapedia.Languages.MM0.LeanLogic.NameLabel

/-!
# Independent MM0 public statement generator for Lean NDJSON exports

Maps each decoded declaration in source order directly to its public MM0
theorem statement `eq E n empty v v T` (plus ordered `has E c k T_c` world
hypotheses for strictly earlier declarations transitively referenced in `v` or `T`),
using only the injective, globally binder-apart encoding of `ApartEncoding`.

This module imports no derivation search, proof compiler, or proof renderer.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.ArenaStatement

open Lean4Lean Kernel
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.AlphaSoundness
open Mettapedia.Languages.MM0.LeanLogic.ApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ScopeEncoding
open Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON

/-! ## Independent encoding primitives -/

/-- World fact declaring a previously admitted constant in MM0, using the globally
binder-apart encoding (`ApartEncoding.declarationApart`). -/
def worldHas (c : Lean.Name) (ci : VConstant) : Term :=
  declarationApart c ci

/-- Public typing conclusion `eq E n empty v v T` for a decoded theorem, using the
globally binder-apart encoding (`ApartEncoding.judgmentApart`). -/
def statementConclusion (d : ArenaTheorem) : Term :=
  judgmentApart d.levelParams.length d.value d.value d.type

/-- Public formation conclusion `eq E n empty T T (univ base)` (`T : Prop`) for a decoded
theorem, using the same globally binder-apart encoding (`ApartEncoding.judgmentApart`). -/
def statementFormation (d : ArenaTheorem) : Term :=
  judgmentApart d.levelParams.length d.type d.type (.sort .zero)

/-- Constant names referenced in an expression (duplicates preserved; filtered by admitted order). -/
def constRefs : VExpr → List Lean.Name
  | .bvar _ | .sort _ => []
  | .const c _ => [c]
  | .app f a => constRefs f ++ constRefs a
  | .lam A b | .forallE A b => constRefs A ++ constRefs b

/-- Reverse-pass transitive closure over strictly earlier admitted declarations. -/
def collectCitedRev (needed : List Lean.Name) :
    List (Lean.Name × VConstant) → List (Lean.Name × VConstant)
  | [] => []
  | (c, ci) :: rest =>
    if needed.contains c then
      (c, ci) :: collectCitedRev (constRefs ci.type ++ needed) rest
    else
      collectCitedRev needed rest

private theorem collectCitedRev_mem {needed : List Lean.Name}
    {xs : List (Lean.Name × VConstant)} {p : Lean.Name × VConstant}
    (h : p ∈ collectCitedRev needed xs) : p ∈ xs := by
  induction xs generalizing needed with
  | nil => simp [collectCitedRev] at h
  | cons hd tl ih =>
    obtain ⟨c, ci⟩ := hd
    unfold collectCitedRev at h
    split at h
    · rcases List.mem_cons.mp h with rfl | htl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih htl)
    · exact List.mem_cons_of_mem _ (ih h)

/-- Preceding admitted declarations transitively referenced in `d.type`, preserving
source declaration order. Used for the formation theorem's minimal world hypotheses. -/
def citedTypeAdmitted (admitted : List (Lean.Name × VConstant)) (d : ArenaTheorem) :
    List (Lean.Name × VConstant) :=
  (collectCitedRev (constRefs d.type) admitted.reverse).reverse

theorem citedTypeAdmitted_mem {admitted : List (Lean.Name × VConstant)} {d : ArenaTheorem}
    {p : Lean.Name × VConstant} (h : p ∈ citedTypeAdmitted admitted d) : p ∈ admitted := by
  have h1 : p ∈ collectCitedRev (constRefs d.type) admitted.reverse :=
    List.mem_reverse.mp h
  exact List.mem_reverse.mp (collectCitedRev_mem h1)

/-- Preceding admitted declarations transitively referenced in `d`, preserving
source declaration order. -/
def citedAdmitted (admitted : List (Lean.Name × VConstant)) (d : ArenaTheorem) :
    List (Lean.Name × VConstant) :=
  (collectCitedRev (constRefs d.type ++ constRefs d.value) admitted.reverse).reverse

theorem citedAdmitted_mem {admitted : List (Lean.Name × VConstant)} {d : ArenaTheorem}
    {p : Lean.Name × VConstant} (h : p ∈ citedAdmitted admitted d) : p ∈ admitted := by
  have h1 : p ∈ collectCitedRev (constRefs d.type ++ constRefs d.value) admitted.reverse :=
    List.mem_reverse.mp h
  exact List.mem_reverse.mp (collectCitedRev_mem h1)

/-! ## Public statement record and ordered builder -/

inductive StatementError where
  | rejected (reason : String)
  | declined (reason : String)
  deriving Repr

structure PublicStatement where
  label : String
  decl : ArenaTheorem
  cited : List (Lean.Name × VConstant)
  facts : List Term
  conclusion : Term
  bound : Nat
  formationLabel : String
  formationCited : List (Lean.Name × VConstant)
  formationFacts : List Term
  formationConclusion : Term
  formationBound : Nat

/-- Reversible, injective MM0 theorem identifier derived from a non-anonymous `Lean.Name`
(`NameLabel.encodeNameLabel`). Every non-anonymous declaration encodes with a leading `_`
(`_d<esc>` / `_n<dec>` per component) and contains no `__`, making declaration labels,
`__prop`, `__let<i>`, and all base-layer identifiers (which never start with `_`) pairwise
disjoint and injective. -/
def mm0Label (n : Lean.Name) : Except StatementError String :=
  match n with
  | .anonymous => .error (.rejected "anonymous declaration name cannot be an MM0 theorem identifier")
  | _ => .ok (NameLabel.encodeNameLabel n)

theorem mm0Label_injective {n₁ n₂ : Lean.Name} {s : String}
    (h₁ : mm0Label n₁ = .ok s) (h₂ : mm0Label n₂ = .ok s) : n₁ = n₂ := by
  cases n₁ <;> cases n₂ <;> simp [mm0Label] at h₁ h₂
  all_goals exact NameLabel.encodeNameLabel_injective (h₁.trans h₂.symm)

def statementBound (cited : List (Lean.Name × VConstant)) (d : ArenaTheorem) : Nat :=
  let base := max (binderCount d.value) (binderCount d.type)
  cited.foldl (fun acc (_, ci) => max acc (binderCount ci.type)) base

def statementFormationBound (cited : List (Lean.Name × VConstant)) (d : ArenaTheorem) : Nat :=
  cited.foldl (fun acc (_, ci) => max acc (binderCount ci.type)) (binderCount d.type)

def mkPublicStatement (admitted : List (Lean.Name × VConstant)) (d : ArenaTheorem) :
    Except StatementError PublicStatement :=
  match mm0Label d.name with
  | .error e => .error e
  | .ok label =>
    let cited := citedAdmitted admitted d
    let facts := cited.map fun (c, ci) => worldHas c ci
    let formCited := citedTypeAdmitted admitted d
    let formFacts := formCited.map fun (c, ci) => worldHas c ci
    .ok {
      label := label
      decl := d
      cited := cited
      facts := facts
      conclusion := statementConclusion d
      bound := statementBound cited d
      formationLabel := label ++ "__prop"
      formationCited := formCited
      formationFacts := formFacts
      formationConclusion := statementFormation d
      formationBound := statementFormationBound formCited d
    }

/-- Build public MM0 statements in source declaration order.
Each declaration may cite only strictly earlier declarations in `decls`, and both its
value label and its formation label (`<label>__prop`) must be fresh in `seenLabels`. -/
def buildStatementsAux (admitted : List (Lean.Name × VConstant)) (seenLabels : List String) :
    List ArenaTheorem → Except StatementError (List PublicStatement)
  | [] => .ok []
  | d :: ds =>
    match mkPublicStatement admitted d with
    | .error e => .error e
    | .ok stmt =>
      if seenLabels.contains stmt.label || seenLabels.contains stmt.formationLabel then
        .error (.declined s!"MM0 theorem label collision '{stmt.label}'")
      else
        match buildStatementsAux (admitted ++ [(d.name, d.constantInfo)])
            (stmt.formationLabel :: stmt.label :: seenLabels) ds with
        | .error e => .error e
        | .ok rest => .ok (stmt :: rest)

def buildStatements (decls : List ArenaTheorem) : Except StatementError (List PublicStatement) :=
  buildStatementsAux [] [] decls

/-! ## Standalone MM0 term and statement renderer (independent of proof formats) -/

def renderTerm (idents : List String) (t : Term) (args : List String := []) :
    Except String String := do
  match t with
  | .var i =>
    unless args.isEmpty do throw "MM0 variable in function position"
    let some x := idents[i]? | throw s!"unbound variable index {i}"
    return x
  | .term i =>
    let some name := Symbol.names[i]? | throw s!"unknown MM0 symbol index {i}"
    return if args.isEmpty then name else "(" ++ String.intercalate " " (name :: args) ++ ")"
  | .app f a => renderTerm idents f ((← renderTerm idents a []) :: args)
termination_by structural t

def renderMath (idents : List String) (t : Term) : Except String String := do
  return "$ " ++ (← renderTerm idents t) ++ " $"

def statementIdents (bound : Nat) : List String :=
  "E" :: (List.range bound).map fun i => s!"x{i}"

def renderTheoremBlock (label : String) (bound : Nat) (facts : List Term) (conclusion : Term) :
    Except String String := do
  let xs := (List.range bound).map fun i => s!"x{i}"
  let idents := "E" :: xs
  let binders := if xs.isEmpty then "" else " {" ++ String.intercalate " " xs ++ ": expr}"
  let hs ← facts.mapM fun f => do return "  " ++ (← renderMath idents f) ++ " >\n"
  let concl ← renderMath idents conclusion
  return "theorem " ++ label ++ " (E: world)" ++ binders ++ ":\n" ++
    String.join hs ++ "  " ++ concl ++ ";\n"

/-- Render a declaration's ordered public MM0 statements: formation (`T : Prop`) first,
followed by value typing (`v : T`). -/
def renderPublicStatement (s : PublicStatement) : Except String String := do
  let formBlk ← renderTheoremBlock s.formationLabel s.formationBound s.formationFacts s.formationConclusion
  let valBlk ← renderTheoremBlock s.label s.bound s.facts s.conclusion
  return formBlk ++ "\n" ++ valBlk

/-- Render an independent `.mm0` file for a decoded declaration sequence. -/
def renderSpecFile (importLine : String) (stmts : List PublicStatement) : Except String String := do
  let blocks ← stmts.mapM renderPublicStatement
  let header := "-- Public statements generated independently from NDJSON export.\n" ++
    importLine ++ "\n\n"
  return header ++ String.intercalate "\n" blocks

/-! ## Semantic meaning, `AlphaReads`, injectivity, and variable-range theorems -/

private theorem op_args_inj {s : Symbol} :
    ∀ {xs ys : List Term}, xs.length = ys.length → op s xs = op s ys → xs = ys := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro ys hlen _
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | append_singleton xs x ih =>
    intro ys hlen heq
    cases ys using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton ys y =>
      simp only [op, List.foldl_append, List.foldl_cons, List.foldl_nil] at heq
      obtain ⟨hf, ha⟩ := Preterm.app.inj heq
      simp only [List.length_append, List.length_singleton] at hlen
      have hxs := ih (by omega) hf
      rw [hxs, ha]

/-- The public statement's conclusion is the binder-apart `judgmentApart` of
`(U, v, v, T)`, its value and type read back via `Binding.Reads`, and both are
`AlphaReads`-equivalent to `Encoding.expr 0`. -/
theorem statementConclusion_meaning (d : ArenaTheorem) :
    statementConclusion d =
      op .eq [world, num d.levelParams.length, op .empty,
              exprApart d.value, exprApart d.value, exprApart d.type] ∧
    Binding.Reads (Binding.ambient 0) (exprApart d.value) d.value ∧
    Binding.Reads (Binding.ambient 0) (exprApart d.type) d.type ∧
    AlphaReads (exprApart d.value) (expr 0 d.value) ∧
    AlphaReads (exprApart d.type) (expr 0 d.type) :=
  ⟨rfl,
   exprApart_reads (Binding.ambient 0) d.valueClosed,
   exprApart_reads (Binding.ambient 0) d.typeClosed,
   exprApart_alphaReads d.valueClosed,
   exprApart_alphaReads d.typeClosed⟩

/-- Injectivity of the public conclusion encoding: equal MM0 conclusions force
identical universe parameter counts, proof values, and types. -/
theorem statementConclusion_injective {d₁ d₂ : ArenaTheorem}
    (h : statementConclusion d₁ = statementConclusion d₂) :
    d₁.levelParams.length = d₂.levelParams.length ∧
    d₁.value = d₂.value ∧
    d₁.type = d₂.type := by
  have hargs := op_args_inj (s := .eq) (by rfl) h
  simp only [List.cons.injEq] at hargs
  obtain ⟨_, hU, _, hv, _, hT, _⟩ := hargs
  exact ⟨Universe.num_injective hU,
         exprApart_injective d₁.valueClosed d₂.valueClosed hv,
         exprApart_injective d₁.typeClosed d₂.typeClosed hT⟩

/-- Injectivity of the `has` world-fact encoding on closed constant types. -/
theorem worldHas_injective {c₁ c₂ : Lean.Name} {ci₁ ci₂ : VConstant}
    (h₁ : ci₁.type.ClosedN 0) (h₂ : ci₂.type.ClosedN 0)
    (heq : worldHas c₁ ci₁ = worldHas c₂ ci₂) :
    c₁ = c₂ ∧ ci₁ = ci₂ :=
  declarationApart_injective h₁ h₂ heq

/-- Every variable index occurring in a `Term` is strictly below `limit`. -/
def VarsBelow (limit : Nat) : Term → Prop
  | .var i => i < limit
  | .term _ => True
  | .app f a => VarsBelow limit f ∧ VarsBelow limit a

theorem varsBelow_of_allVarsIn {lo hi limit : Nat} {t : Term}
    (hhi : hi ≤ limit) (ht : AllVarsIn lo hi t) : VarsBelow limit t := by
  induction t with
  | var i => exact Nat.lt_of_lt_of_le ht.2 hhi
  | term _ => trivial
  | app f a ihf iha => exact ⟨ihf ht.1, iha ht.2⟩

/-- The public formation statement's conclusion is `judgmentApart U T T (Sort 0)`,
its type reads back via `Binding.Reads`, and it is `AlphaReads`-equivalent to `Encoding.expr 0`. -/
theorem statementFormation_meaning (d : ArenaTheorem) :
    statementFormation d =
      op .eq [world, num d.levelParams.length, op .empty,
              exprApart d.type, exprApart d.type, exprApart (.sort .zero)] ∧
    Binding.Reads (Binding.ambient 0) (exprApart d.type) d.type ∧
    AlphaReads (exprApart d.type) (expr 0 d.type) :=
  ⟨rfl,
   exprApart_reads (Binding.ambient 0) d.typeClosed,
   exprApart_alphaReads d.typeClosed⟩

/-- Injectivity of the public formation encoding. -/
theorem statementFormation_injective {d₁ d₂ : ArenaTheorem}
    (h : statementFormation d₁ = statementFormation d₂) :
    d₁.levelParams.length = d₂.levelParams.length ∧
    d₁.type = d₂.type := by
  have hargs := op_args_inj (s := .eq) (by rfl) h
  simp only [List.cons.injEq] at hargs
  obtain ⟨_, hU, _, hT, _, _, _⟩ := hargs
  exact ⟨Universe.num_injective hU, exprApart_injective d₁.typeClosed d₂.typeClosed hT⟩

theorem varsBelow_statementFormation (d : ArenaTheorem) :
    VarsBelow (1 + binderCount d.type) (statementFormation d) := by
  apply varsBelow_of_allVarsIn (lo := 0) (hi := 1 + binderCount d.type) le_rfl
  unfold statementFormation judgmentApart
  apply allVarsIn_op
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Nat.zero_le _, by omega⟩
  · exact allVarsIn_num _ _ _
  · exact allVarsIn_op (by simp)
  · exact allVarsIn_mono (Nat.zero_le _) (by omega) (exprApart_allVarsIn d.typeClosed)
  · exact allVarsIn_mono (Nat.zero_le _) (by omega) (exprApart_allVarsIn d.typeClosed)
  · exact allVarsIn_mono (Nat.zero_le _) (by simp [binderCount])
      (exprApart_allVarsIn (e := .sort .zero) trivial)

theorem varsBelow_statementConclusion (d : ArenaTheorem) :
    VarsBelow (1 + max (binderCount d.value) (binderCount d.type)) (statementConclusion d) := by
  apply varsBelow_of_allVarsIn (lo := 0) (hi := 1 + max (binderCount d.value) (binderCount d.type)) le_rfl
  unfold statementConclusion judgmentApart
  apply allVarsIn_op
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Nat.zero_le _, by omega⟩
  · exact allVarsIn_num _ _ _
  · exact allVarsIn_op (by simp)
  · exact allVarsIn_mono (Nat.zero_le _) (by omega) (exprApart_allVarsIn d.valueClosed)
  · exact allVarsIn_mono (Nat.zero_le _) (by omega) (exprApart_allVarsIn d.valueClosed)
  · exact allVarsIn_mono (Nat.zero_le _) (by omega) (exprApart_allVarsIn d.typeClosed)

theorem foldl_max_ge (init : Nat) (xs : List (Lean.Name × VConstant)) :
    init ≤ xs.foldl (fun acc (_, ci) => max acc (binderCount ci.type)) init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons hd tl ih =>
    exact Nat.le_trans (Nat.le_max_left _ _) (ih (max init (binderCount hd.2.type)))

theorem foldl_max_mem {init : Nat} {xs : List (Lean.Name × VConstant)}
    {p : Lean.Name × VConstant} (hp : p ∈ xs) :
    binderCount p.2.type ≤ xs.foldl (fun acc (_, ci) => max acc (binderCount ci.type)) init := by
  induction xs generalizing init with
  | nil => cases hp
  | cons hd tl ih =>
    rcases List.mem_cons.mp hp with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge _ tl)
    · exact ih htl

/-- Every `PublicStatement` built by `buildStatementsAux` has its exact conclusion,
its exact `worldHas` hypotheses, sufficient `bound` for conclusion and all cited types,
and every cited constant comes from strictly earlier declarations. -/
theorem buildStatementsAux_spec {admitted : List (Lean.Name × VConstant)} {seen : List String}
    {decls : List ArenaTheorem} {stmts : List PublicStatement}
    (h : buildStatementsAux admitted seen decls = .ok stmts) :
    stmts.map (·.decl) = decls ∧
    ∀ s ∈ stmts,
      s.conclusion = statementConclusion s.decl ∧
      s.facts = s.cited.map (fun (c, ci) => worldHas c ci) ∧
      max (binderCount s.decl.value) (binderCount s.decl.type) ≤ s.bound ∧
      (∀ p ∈ s.cited, binderCount p.2.type ≤ s.bound) ∧
      ∀ p ∈ s.cited, p ∈ admitted ∨ ∃ d' ∈ decls, p = (d'.name, d'.constantInfo) := by
  induction decls generalizing admitted seen stmts with
  | nil =>
    simp [buildStatementsAux] at h
    subst stmts
    simp
  | cons d ds ih =>
    unfold buildStatementsAux at h
    cases hmk : mkPublicStatement admitted d with
    | error e => simp [hmk] at h
    | ok stmt =>
      simp only [hmk] at h
      split at h
      · cases h
      · cases hrest : buildStatementsAux (admitted ++ [(d.name, d.constantInfo)])
            (stmt.formationLabel :: stmt.label :: seen) ds with
        | error e => simp [hrest] at h
        | ok rest =>
          simp only [hrest, Except.ok.injEq] at h
          subst stmts
          obtain ⟨hmap, hspec⟩ := ih hrest
          have hstmt_props :
              stmt.decl = d ∧
              stmt.conclusion = statementConclusion stmt.decl ∧
              stmt.facts = stmt.cited.map (fun (c, ci) => worldHas c ci) ∧
              max (binderCount stmt.decl.value) (binderCount stmt.decl.type) ≤ stmt.bound ∧
              (∀ p ∈ stmt.cited, binderCount p.2.type ≤ stmt.bound) ∧
              ∀ p ∈ stmt.cited, p ∈ admitted := by
            unfold mkPublicStatement at hmk
            cases hl : mm0Label d.name with
            | error e => simp [hl] at hmk
            | ok lbl =>
              simp only [hl, Except.ok.injEq] at hmk
              subst stmt
              refine ⟨rfl, rfl, rfl, foldl_max_ge _ _, fun p hp => foldl_max_mem hp, ?_⟩
              intro p hp
              exact citedAdmitted_mem hp
          refine ⟨by simp [hstmt_props.1, hmap], ?_⟩
          intro s hs
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hmem
          · exact ⟨hstmt_props.2.1, hstmt_props.2.2.1, hstmt_props.2.2.2.1,
                   hstmt_props.2.2.2.2.1, fun p hp => .inl (hstmt_props.2.2.2.2.2 p hp)⟩
          · obtain ⟨hc, hf, hbd, hcbd, hcite⟩ := hspec s hmem
            refine ⟨hc, hf, hbd, hcbd, fun p hp => ?_⟩
            rcases hcite p hp with hadm | ⟨d', hd', hpeq⟩
            · simp only [List.mem_append, List.mem_singleton] at hadm
              rcases hadm with h1 | rfl
              · exact .inl h1
              · exact .inr ⟨d, List.mem_cons_self .., rfl⟩
            · exact .inr ⟨d', List.mem_cons_of_mem _ hd', hpeq⟩

/-- Specialization of `buildStatementsAux_spec` to a full export starting from the empty world. -/
theorem buildStatements_spec {decls : List ArenaTheorem} {stmts : List PublicStatement}
    (h : buildStatements decls = .ok stmts) :
    stmts.map (·.decl) = decls ∧
    ∀ s ∈ stmts,
      s.conclusion = statementConclusion s.decl ∧
      s.facts = s.cited.map (fun (c, ci) => worldHas c ci) ∧
      max (binderCount s.decl.value) (binderCount s.decl.type) ≤ s.bound ∧
      (∀ p ∈ s.cited, binderCount p.2.type ≤ s.bound) ∧
      ∀ p ∈ s.cited, ∃ d' ∈ decls, p = (d'.name, d'.constantInfo) := by
  obtain ⟨hmap, hspec⟩ := buildStatementsAux_spec h
  refine ⟨hmap, fun s hs => ?_⟩
  obtain ⟨hc, hf, hbd, hcbd, hcite⟩ := hspec s hs
  refine ⟨hc, hf, hbd, hcbd, fun p hp => ?_⟩
  rcases hcite p hp with hnil | hfound
  · cases hnil
  · exact hfound

/-- Formation-claim companion to `buildStatementsAux_spec`. -/
theorem buildStatementsAux_formation_spec {admitted : List (Lean.Name × VConstant)} {seen : List String}
    {decls : List ArenaTheorem} {stmts : List PublicStatement}
    (h : buildStatementsAux admitted seen decls = .ok stmts) :
    ∀ s ∈ stmts,
      s.formationConclusion = statementFormation s.decl ∧
      s.formationFacts = s.formationCited.map (fun (c, ci) => worldHas c ci) ∧
      binderCount s.decl.type ≤ s.formationBound ∧
      (∀ p ∈ s.formationCited, binderCount p.2.type ≤ s.formationBound) ∧
      ∀ p ∈ s.formationCited, p ∈ admitted ∨ ∃ d' ∈ decls, p = (d'.name, d'.constantInfo) := by
  induction decls generalizing admitted seen stmts with
  | nil =>
    simp [buildStatementsAux] at h
    subst stmts
    simp
  | cons d ds ih =>
    unfold buildStatementsAux at h
    cases hmk : mkPublicStatement admitted d with
    | error e => simp [hmk] at h
    | ok stmt =>
      simp only [hmk] at h
      split at h
      · cases h
      · cases hrest : buildStatementsAux (admitted ++ [(d.name, d.constantInfo)])
            (stmt.formationLabel :: stmt.label :: seen) ds with
        | error e => simp [hrest] at h
        | ok rest =>
          simp only [hrest, Except.ok.injEq] at h
          subst stmts
          have hspec := ih hrest
          have hstmt_props :
              stmt.decl = d ∧
              stmt.formationConclusion = statementFormation stmt.decl ∧
              stmt.formationFacts = stmt.formationCited.map (fun (c, ci) => worldHas c ci) ∧
              binderCount stmt.decl.type ≤ stmt.formationBound ∧
              (∀ p ∈ stmt.formationCited, binderCount p.2.type ≤ stmt.formationBound) ∧
              ∀ p ∈ stmt.formationCited, p ∈ admitted := by
            unfold mkPublicStatement at hmk
            cases hl : mm0Label d.name with
            | error e => simp [hl] at hmk
            | ok lbl =>
              simp only [hl, Except.ok.injEq] at hmk
              subst stmt
              refine ⟨rfl, rfl, rfl, foldl_max_ge _ _, fun p hp => foldl_max_mem hp, ?_⟩
              intro p hp
              exact citedTypeAdmitted_mem hp
          intro s hs
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hmem
          · exact ⟨hstmt_props.2.1, hstmt_props.2.2.1, hstmt_props.2.2.2.1,
                   hstmt_props.2.2.2.2.1, fun p hp => .inl (hstmt_props.2.2.2.2.2 p hp)⟩
          · obtain ⟨hc, hf, hbd, hcbd, hcite⟩ := hspec s hmem
            refine ⟨hc, hf, hbd, hcbd, fun p hp => ?_⟩
            rcases hcite p hp with hadm | ⟨d', hd', hpeq⟩
            · simp only [List.mem_append, List.mem_singleton] at hadm
              rcases hadm with h1 | rfl
              · exact .inl h1
              · exact .inr ⟨d, List.mem_cons_self .., rfl⟩
            · exact .inr ⟨d', List.mem_cons_of_mem _ hd', hpeq⟩

/-- Formation-claim companion to `buildStatements_spec` starting from the empty world. -/
theorem buildStatements_formation_spec {decls : List ArenaTheorem} {stmts : List PublicStatement}
    (h : buildStatements decls = .ok stmts) :
    ∀ s ∈ stmts,
      s.formationConclusion = statementFormation s.decl ∧
      s.formationFacts = s.formationCited.map (fun (c, ci) => worldHas c ci) ∧
      binderCount s.decl.type ≤ s.formationBound ∧
      (∀ p ∈ s.formationCited, binderCount p.2.type ≤ s.formationBound) ∧
      ∀ p ∈ s.formationCited, ∃ d' ∈ decls, p = (d'.name, d'.constantInfo) := by
  have hspec := buildStatementsAux_formation_spec h
  intro s hs
  obtain ⟨hc, hf, hbd, hcbd, hcite⟩ := hspec s hs
  refine ⟨hc, hf, hbd, hcbd, fun p hp => ?_⟩
  rcases hcite p hp with hnil | hfound
  · cases hnil
  · exact hfound

#print axioms statementConclusion_meaning
#print axioms statementConclusion_injective
#print axioms statementFormation_meaning
#print axioms statementFormation_injective
#print axioms worldHas_injective
#print axioms varsBelow_statementConclusion
#print axioms varsBelow_statementFormation
#print axioms buildStatements_spec
#print axioms buildStatements_formation_spec

/-! ## Mixed declaration (`thm` + safe non-mutual `def` + `axiom` + `induct`) public statements and `equation` facts -/

/-- A block-atomic admitted entry in declaration history:
- `.thm`: 1 constant (`[(t.name, t.constantInfo)]`), 0 equations (`[]`);
- `.defn`: 1 constant (`[(d.name, d.constantInfo)]`), 1 δ-equation (`[d.defEq]`);
- `.axm`: 1 constant (`[(a.name, a.constantInfo)]`), 0 equations (`[]`);
- `.induct` (with verified `v : VInductDecl`): `Spec.allConsts v` constants and
  `v.iotaRules ++ v.etaRules` equations. -/
structure AdmittedEntry where
  consts : List (Lean.Name × VConstant)
  defEqs : List VDefEq

namespace AdmittedEntry

def names (e : AdmittedEntry) : List Lean.Name :=
  e.consts.map Prod.fst

def ofVInduct (v : VInductDecl) : AdmittedEntry :=
  ⟨Mettapedia.Languages.Lean.Spec.allConsts v, v.iotaRules ++ v.etaRules⟩

/-- Admitted entry installed by Lean's canonical quotient declaration (`VEnv.addQuot`):
the four constants `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` and the single computation rule
`quotDefEq`. -/
def ofQuot : AdmittedEntry :=
  ⟨[(``Quot, quotConst), (``Quot.mk, quotMkConst),
    (``Quot.lift, quotLiftConst), (``Quot.ind, quotIndConst)],
   [quotDefEq]⟩

def ofDeclWithBlocks (vOf : BlockMap) : ArenaDecl → Option AdmittedEntry
  | .thm t => some ⟨[(t.name, t.constantInfo)], []⟩
  | .defn d => some ⟨[(d.name, d.constantInfo)], if d.isOpaque then [] else [d.defEq]⟩
  | .axm a => some ⟨[(a.name, a.constantInfo)], []⟩
  | .induct b => (vOf b.primaryName).map ofVInduct
  | .quot _ => some ofQuot

def ofDecl : ArenaDecl → AdmittedEntry
  | .thm t => ⟨[(t.name, t.constantInfo)], []⟩
  | .defn d => ⟨[(d.name, d.constantInfo)], if d.isOpaque then [] else [d.defEq]⟩
  | .axm a => ⟨[(a.name, a.constantInfo)], []⟩
  | .induct _ => ⟨[], []⟩
  | .quot _ => ofQuot

/-- Ordered MM0 world hypotheses contributed by an admitted entry:
all `has` facts for `e.consts`, followed by all `equation` facts for `e.defEqs`. -/
def facts (e : AdmittedEntry) : List Term :=
  e.consts.map (fun p => worldHas p.1 p.2) ++ e.defEqs.map equationApart

def defEqBinderBound (df : VDefEq) : Nat :=
  max (binderCount df.lhs) (max (binderCount df.rhs) (binderCount df.type))

/-- Binder budget covering every expression inside `e.facts`. -/
def binderBound (e : AdmittedEntry) : Nat :=
  let cMax := e.consts.foldl (fun acc p => max acc (binderCount p.2.type)) 0
  e.defEqs.foldl (fun acc df => max acc (defEqBinderBound df)) cMax

/-- Constants directly referenced in `e`'s constant types and equations. -/
def depRefs (e : AdmittedEntry) : List Lean.Name :=
  e.consts.flatMap (fun p => constRefs p.2.type) ++
    e.defEqs.flatMap (fun df => constRefs df.lhs ++ constRefs df.rhs ++ constRefs df.type)

private theorem foldl_max_ge {α : Type _} (f : α → Nat) (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons _ xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_mem {α : Type _} (f : α → Nat) {xs : List α} {init : Nat} {x : α}
    (hx : x ∈ xs) : f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge f ys _)
    · exact ih htl

theorem binderCount_const_le_binderBound {e : AdmittedEntry} {c : Lean.Name} {ci : VConstant}
    (h : (c, ci) ∈ e.consts) : binderCount ci.type ≤ e.binderBound := by
  unfold binderBound
  exact Nat.le_trans (foldl_max_mem (fun p : Lean.Name × VConstant => binderCount p.2.type) h)
    (foldl_max_ge defEqBinderBound e.defEqs _)

theorem defEqBinderBound_le_binderBound {e : AdmittedEntry} {df : VDefEq}
    (h : df ∈ e.defEqs) : defEqBinderBound df ≤ e.binderBound := by
  unfold binderBound
  exact foldl_max_mem defEqBinderBound h

end AdmittedEntry

theorem hasDuplicateNames_false_iff_nodup (xs : List Lean.Name) :
    hasDuplicateNames xs = false ↔ xs.Nodup := by
  induction xs with
  | nil => simp [hasDuplicateNames]
  | cons x xs ih =>
    simp only [hasDuplicateNames, Bool.or_eq_false_iff, List.nodup_cons, ih]
    constructor
    · rintro ⟨hnc, hnd⟩
      exact ⟨(fun hm => by rw [List.contains_iff_mem.mpr hm] at hnc; cases hnc), hnd⟩
    · rintro ⟨hnm, hnd⟩
      exact ⟨by simp [hnm], hnd⟩

/-- Decode an MM0 `num` term back into its natural number (`num` inverse). -/
def decodeNum? : Term → Option Nat
  | .term s => if s == Symbol.zero.ctorIdx then some 0 else none
  | .app (.term s) t =>
      if s == Symbol.next.ctorIdx then (decodeNum? t).map (· + 1) else none
  | _ => none

theorem decodeNum?_num (n : Nat) : decodeNum? (num n) = some n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [num, op, decodeNum?, ih]

theorem decodeNum?_some_iff (t : Term) (n : Nat) :
    decodeNum? t = some n ↔ num n = t := by
  constructor
  · intro h
    induction t generalizing n with
    | var _ => simp [decodeNum?] at h
    | term s =>
      simp only [decodeNum?] at h
      split at h
      · rename_i hs
        have hs' : s = Symbol.zero.ctorIdx := beq_iff_eq.mp hs
        cases h; subst hs'; rfl
      · cases h
    | app f a ihf iha =>
      cases f with
      | term s =>
        simp only [decodeNum?] at h
        split at h
        · rename_i hs
          have hs' : s = Symbol.next.ctorIdx := beq_iff_eq.mp hs
          cases hd : decodeNum? a with
          | none => simp [hd] at h
          | some m =>
            simp only [hd, Option.map_some, Option.some.injEq] at h
            subst h; subst hs'
            have hm := iha m hd
            simp [num, op, hm]
        · cases h
      | var _ => simp [decodeNum?] at h
      | app _ _ => simp [decodeNum?] at h
  · rintro rfl; exact decodeNum?_num n

/-- Decode an MM0 `level` term back into a well-scoped `VLevel` under `U` universe parameters. -/
def decodeLevel? (U : Nat) : Term → Option VLevel
  | .term s => if s == Symbol.base.ctorIdx then some .zero else none
  | .app (.term s) t =>
      if s == Symbol.param.ctorIdx then
        match decodeNum? t with
        | some i => if i < U then some (.param i) else none
        | none => none
      else if s == Symbol.succ.ctorIdx then
        (decodeLevel? U t).map .succ
      else none
  | .app (.app (.term s) l₁) l₂ =>
      if s == Symbol.join.ctorIdx then
        match decodeLevel? U l₁, decodeLevel? U l₂ with
        | some a, some b => some (.max a b)
        | _, _ => none
      else if s == Symbol.imax.ctorIdx then
        match decodeLevel? U l₁, decodeLevel? U l₂ with
        | some a, some b => some (.imax a b)
        | _, _ => none
      else none
  | _ => none

theorem decodeLevel?_level {U : Nat} {ℓ : VLevel} (hw : ℓ.WF U) :
    decodeLevel? U (level ℓ) = some ℓ := by
  induction ℓ with
  | zero => rfl
  | param i =>
    have hi : i < U := hw
    simp [level, op, decodeLevel?, decodeNum?_num, hi]
  | succ l ih =>
    simp [level, op, decodeLevel?, Symbol.ctorIdx, ih hw]
  | max a b iha ihb =>
    simp [level, op, decodeLevel?, Symbol.ctorIdx, iha hw.1, ihb hw.2]
  | imax a b iha ihb =>
    simp [level, op, decodeLevel?, Symbol.ctorIdx, iha hw.1, ihb hw.2]

theorem decodeLevel?_sound (U : Nat) (t : Term) :
    ∀ ℓ, decodeLevel? U t = some ℓ → ℓ.WF U ∧ level ℓ = t := by
  match t with
  | .var _ => intro _ h; simp [decodeLevel?] at h
  | .term s =>
    intro ℓ h
    simp only [decodeLevel?] at h
    split at h
    · rename_i hs
      have hs' : s = Symbol.base.ctorIdx := beq_iff_eq.mp hs
      cases h; subst hs'; exact ⟨trivial, rfl⟩
    · cases h
  | .app (.term s) a =>
    intro ℓ h
    simp only [decodeLevel?] at h
    split at h
    · rename_i hs
      have hs' : s = Symbol.param.ctorIdx := beq_iff_eq.mp hs
      cases hn : decodeNum? a with
      | none => simp [hn] at h
      | some i =>
        simp only [hn] at h
        split at h
        · rename_i hi
          cases h; subst hs'
          exact ⟨hi, by simp [level, op, (decodeNum?_some_iff a i).mp hn]⟩
        · cases h
    · split at h
      · rename_i hs
        have hs' : s = Symbol.succ.ctorIdx := beq_iff_eq.mp hs
        cases hl : decodeLevel? U a with
        | none => simp [hl] at h
        | some l =>
          simp only [hl, Option.map_some, Option.some.injEq] at h
          subst h; subst hs'
          obtain ⟨hwl, heql⟩ := decodeLevel?_sound U a l hl
          exact ⟨hwl, by simp [level, op, heql]⟩
      · cases h
  | .app (.app (.term s) b) a =>
    intro ℓ h
    simp only [decodeLevel?] at h
    split at h
    · rename_i hs
      have hs' : s = Symbol.join.ctorIdx := beq_iff_eq.mp hs
      cases h1 : decodeLevel? U b with
      | none => simp [h1] at h
      | some l1 =>
        cases h2 : decodeLevel? U a with
        | none => simp [h1, h2] at h
        | some l2 =>
          simp only [h1, h2, Option.some.injEq] at h
          subst h; subst hs'
          obtain ⟨hw1, heq1⟩ := decodeLevel?_sound U b l1 h1
          obtain ⟨hw2, heq2⟩ := decodeLevel?_sound U a l2 h2
          exact ⟨⟨hw1, hw2⟩, by simp [level, op, heq1, heq2]⟩
    · split at h
      · rename_i hs
        have hs' : s = Symbol.imax.ctorIdx := beq_iff_eq.mp hs
        cases h1 : decodeLevel? U b with
        | none => simp [h1] at h
        | some l1 =>
          cases h2 : decodeLevel? U a with
          | none => simp [h1, h2] at h
          | some l2 =>
            simp only [h1, h2, Option.some.injEq] at h
            subst h; subst hs'
            obtain ⟨hw1, heq1⟩ := decodeLevel?_sound U b l1 h1
            obtain ⟨hw2, heq2⟩ := decodeLevel?_sound U a l2 h2
            exact ⟨⟨hw1, hw2⟩, by simp [level, op, heq1, heq2]⟩
      · cases h
  | .app (.var _) _ | .app (.app (.var _) _) _ | .app (.app (.app _ _) _) _ =>
    intro _ h; simp [decodeLevel?] at h
termination_by sizeOf t

theorem decodeLevel?_some_iff (U : Nat) (t : Term) (ℓ : VLevel) :
    decodeLevel? U t = some ℓ ↔ ℓ.WF U ∧ level ℓ = t :=
  ⟨decodeLevel?_sound U t ℓ, fun ⟨hw, heq⟩ => heq ▸ decodeLevel?_level hw⟩

/-- Public formation claim `eq E k empty T T (univ ℓ)` for an `ArenaAxiom` at producer-chosen level `ℓ`. -/
def axiomFormation (a : ArenaAxiom) (ℓ : VLevel) : Term :=
  judgmentApart a.levelParams.length a.type a.type (.sort ℓ)

/-- Independent pattern check for an axiom's public MM0 formation claim:
matches `a.type` exactly on both sides and checks the type is `univ ℓ` for some well-scoped `ℓ`,
without ever inferring `ℓ` inside the statement generator. -/
def matchAxiomFormation? (a : ArenaAxiom) : Term → Option VLevel
  | .app (.app (.app (.app (.app (.app (.term sEq) w) uTerm) emp) lhs) rhs)
      (.app (.term sUniv) lvlTerm) =>
      if sEq == Symbol.eq.ctorIdx && sUniv == Symbol.univ.ctorIdx &&
         w == world && uTerm == num a.levelParams.length && emp == op .empty &&
         lhs == exprApart a.type && rhs == exprApart a.type then
        decodeLevel? a.levelParams.length lvlTerm
      else none
  | _ => none

theorem matchAxiomFormation?_some_iff (a : ArenaAxiom) (c : Term) (ℓ : VLevel) :
    matchAxiomFormation? a c = some ℓ ↔ ℓ.WF a.levelParams.length ∧ axiomFormation a ℓ = c := by
  constructor
  · intro h
    cases c with
    | var _ => simp [matchAxiomFormation?] at h
    | term _ => simp [matchAxiomFormation?] at h
    | app f sortT =>
      cases sortT with
      | var _ => simp [matchAxiomFormation?] at h
      | term _ => simp [matchAxiomFormation?] at h
      | app uFn lvlT =>
        cases uFn with
        | var _ => simp [matchAxiomFormation?] at h
        | app _ _ => simp [matchAxiomFormation?] at h
        | term sUniv =>
          cases f with
          | var _ => simp [matchAxiomFormation?] at h
          | term _ => simp [matchAxiomFormation?] at h
          | app f1 rhs =>
            cases f1 with
            | var _ => simp [matchAxiomFormation?] at h
            | term _ => simp [matchAxiomFormation?] at h
            | app f2 lhs =>
              cases f2 with
              | var _ => simp [matchAxiomFormation?] at h
              | term _ => simp [matchAxiomFormation?] at h
              | app f3 emp =>
                cases f3 with
                | var _ => simp [matchAxiomFormation?] at h
                | term _ => simp [matchAxiomFormation?] at h
                | app f4 uTerm =>
                  cases f4 with
                  | var _ => simp [matchAxiomFormation?] at h
                  | term _ => simp [matchAxiomFormation?] at h
                  | app f5 w =>
                    cases f5 with
                    | var _ => simp [matchAxiomFormation?] at h
                    | app _ _ => simp [matchAxiomFormation?] at h
                    | term sEq =>
                      simp only [matchAxiomFormation?] at h
                      split at h
                      · rename_i hcond
                        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                        obtain ⟨⟨⟨⟨⟨⟨hsEq, hsUniv⟩, hw⟩, hu⟩, hemp⟩, hlhs⟩, hrhs⟩ := hcond
                        obtain ⟨hwℓ, hlvl⟩ := (decodeLevel?_some_iff a.levelParams.length lvlT ℓ).mp h
                        refine ⟨hwℓ, ?_⟩
                        simp only [axiomFormation, judgmentApart, exprApart, apartTerm, op,
                          List.foldl_cons, List.foldl_nil, hsEq, hsUniv,
                          hw, hu, hemp, hlhs, hrhs, hlvl]
                      · cases h
  · rintro ⟨hw, rfl⟩
    simp [axiomFormation, judgmentApart, exprApart, apartTerm, op, matchAxiomFormation?,
      decodeLevel?_level hw]

theorem axiomFormation_meaning (a : ArenaAxiom) (ℓ : VLevel) :
    axiomFormation a ℓ =
      op .eq [world, num a.levelParams.length, op .empty,
              exprApart a.type, exprApart a.type, op .univ [level ℓ]] ∧
    Binding.Reads (Binding.ambient 0) (exprApart a.type) a.type ∧
    AlphaReads (exprApart a.type) (expr 0 a.type) :=
  ⟨rfl,
   exprApart_reads (Binding.ambient 0) a.typeClosed,
   exprApart_alphaReads a.typeClosed⟩

theorem axiomFormation_injective {a₁ a₂ : ArenaAxiom} {ℓ₁ ℓ₂ : VLevel}
    (h : axiomFormation a₁ ℓ₁ = axiomFormation a₂ ℓ₂) :
    a₁.levelParams.length = a₂.levelParams.length ∧
    a₁.type = a₂.type ∧ ℓ₁ = ℓ₂ := by
  have hargs := op_args_inj (s := .eq) (by rfl) h
  simp only [List.cons.injEq] at hargs
  obtain ⟨_, hU, _, hT, _, hS, _⟩ := hargs
  have hsEq : VExpr.sort ℓ₁ = VExpr.sort ℓ₂ :=
    exprApart_injective (e₁ := .sort ℓ₁) (e₂ := .sort ℓ₂) trivial trivial hS
  exact ⟨Universe.num_injective hU,
         exprApart_injective a₁.typeClosed a₂.typeClosed hT,
         VExpr.sort.inj hsEq⟩

/-- Independent conclusion specification of a top-level declaration:
- `.value c`: exact typing claim `eq E k empty v v T` (for `thm` and `def`);
- `.axiomSort a`: independent sort-pattern specification `eq E k empty T T (univ ℓ)`
  matching `a.type` exactly and `sort _` with `ℓ` chosen by the producer;
- `.inductBlock b v`: inductive block admitted via `Spec.Check.checkDecl` and compared
  field-for-field against `b` (`exportMatchesVInduct b v = true`); emits 0 MM0 theorems of its own
  while licensing `allConsts v` (`has`) and `v.iotaRules ++ v.etaRules` (`equation`) for later
  declarations. -/
inductive DeclClaim where
  | value (conclusion : Term)
  | axiomSort (ax : ArenaAxiom)
  | inductBlock (b : ArenaInductBlock) (v : VInductDecl)
  | quotBlock (q : ArenaQuot)

namespace DeclClaim

def isInductBlock : DeclClaim → Bool
  | .inductBlock _ _ => true
  | _ => false

def isQuotBlock : DeclClaim → Bool
  | .quotBlock _ => true
  | _ => false

def isAdmittedBlock : DeclClaim → Bool
  | .inductBlock _ _ => true
  | .quotBlock _ => true
  | _ => false

def resolveTotal (c : DeclClaim) (axLevels : Lean.Name → VLevel) : Term :=
  match c with
  | .value conc => conc
  | .axiomSort a => axiomFormation a (axLevels a.name)
  | .inductBlock _ _ => op .empty
  | .quotBlock _ => op .empty

def resolve? (c : DeclClaim) (axLevels : Lean.Name → Option VLevel) : Option Term :=
  match c with
  | .value conc => some conc
  | .axiomSort a =>
      match axLevels a.name with
      | some ℓ => if levelWF a.levelParams.length ℓ then some (axiomFormation a ℓ) else none
      | none => none
  | .inductBlock _ _ => none
  | .quotBlock _ => none

def matchPreterm? (c : DeclClaim) (t : Term) : Option (Option VLevel) :=
  match c with
  | .value conc => if t == conc then some none else none
  | .axiomSort a => (matchAxiomFormation? a t).map some
  | .inductBlock _ _ => none
  | .quotBlock _ => none

end DeclClaim

/-- Independent claim specification for a decoded `ArenaDecl` (never infers axiom levels). -/
def declClaimWithBlocks (vOf : BlockMap) : ArenaDecl → Option DeclClaim
  | .thm t => some (.value (judgmentApart t.levelParams.length t.value t.value t.type))
  | .defn d => some (.value (judgmentApart d.levelParams.length d.value d.value d.type))
  | .axm a => some (.axiomSort a)
  | .induct b => (vOf b.primaryName).map (.inductBlock b)
  | .quot q => some (.quotBlock q)

/-- Total claim specification for non-inductive declarations. -/
def declClaim : ArenaDecl → DeclClaim
  | .thm t => .value (judgmentApart t.levelParams.length t.value t.value t.type)
  | .defn d => .value (judgmentApart d.levelParams.length d.value d.value d.type)
  | .axm a => .axiomSort a
  | .induct b => .inductBlock b ⟨0, [], []⟩
  | .quot q => .quotBlock q

/-- Exact value typing conclusion for a declaration with a value (`thm` or `def`). -/
def declValueConclusion (d : ArenaDecl) (v : VExpr) : Term :=
  judgmentApart d.levelParams.length v v d.type

/-- Public Prop-formation conclusion `eq E n empty T T (univ base)` for a decoded `ArenaDecl`. -/
def declFormation (d : ArenaDecl) : Term :=
  judgmentApart d.levelParams.length d.type d.type (.sort .zero)

/-- Constants referenced in a declaration's type and (when present) value. -/
def declConstRefs (d : ArenaDecl) : List Lean.Name :=
  match d.value? with
  | some v => constRefs d.type ++ constRefs v
  | none => constRefs d.type

/-- Binder count base covering a declaration's type and (when present) value. -/
def declBinderBase (d : ArenaDecl) : Nat :=
  match d.value? with
  | some v => max (binderCount v) (binderCount d.type)
  | none => binderCount d.type

/-- Reverse-pass transitive closure over strictly earlier admitted entries, following all
constant types and equations in each block. Whenever any constant of an inductive block is needed,
the entire block (`types`, `ctors`, `recs`, `iotaRules`, `etaRules`) is cited atomically. -/
def collectCitedDeclRev (needed : List Lean.Name) :
    List AdmittedEntry → List AdmittedEntry
  | [] => []
  | e :: rest =>
    if e.consts.any (fun p => needed.contains p.1) then
      e :: collectCitedDeclRev (e.depRefs ++ needed) rest
    else
      collectCitedDeclRev needed rest

theorem collectCitedDeclRev_mem {needed : List Lean.Name}
    {xs : List AdmittedEntry} {e : AdmittedEntry}
    (h : e ∈ collectCitedDeclRev needed xs) : e ∈ xs := by
  induction xs generalizing needed with
  | nil => simp [collectCitedDeclRev] at h
  | cons hd tl ih =>
    unfold collectCitedDeclRev at h
    split at h
    · rcases List.mem_cons.mp h with rfl | htl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih htl)
    · exact List.mem_cons_of_mem _ (ih h)

/-- Strictly earlier admitted entries transitively referenced in `d.type` (source order). -/
def citedDeclTypeAdmitted (admitted : List AdmittedEntry) (d : ArenaDecl) : List AdmittedEntry :=
  (collectCitedDeclRev (constRefs d.type) admitted.reverse).reverse

theorem citedDeclTypeAdmitted_mem {admitted : List AdmittedEntry} {d : ArenaDecl}
    {e : AdmittedEntry} (h : e ∈ citedDeclTypeAdmitted admitted d) : e ∈ admitted :=
  List.mem_reverse.mp (collectCitedDeclRev_mem (List.mem_reverse.mp h))

/-- Strictly earlier admitted entries transitively referenced in `d.type` or `d.value?` (source order). -/
def citedDeclAdmitted (admitted : List AdmittedEntry) (d : ArenaDecl) : List AdmittedEntry :=
  (collectCitedDeclRev (declConstRefs d) admitted.reverse).reverse

theorem citedDeclAdmitted_mem {admitted : List AdmittedEntry} {d : ArenaDecl}
    {e : AdmittedEntry} (h : e ∈ citedDeclAdmitted admitted d) : e ∈ admitted :=
  List.mem_reverse.mp (collectCitedDeclRev_mem (List.mem_reverse.mp h))

/-- Constant names referenced in a binder context, value, and type of a `LetObligation`. -/
def letObConstRefs (ob : LetObligation) : List Lean.Name :=
  ob.ctx.flatMap constRefs ++ constRefs ob.val ++ constRefs ob.type

/-- Strictly earlier admitted entries transitively referenced in a `LetObligation` (source order). -/
def citedLetAdmitted (admitted : List AdmittedEntry) (ob : LetObligation) : List AdmittedEntry :=
  (collectCitedDeclRev (letObConstRefs ob) admitted.reverse).reverse

theorem citedLetAdmitted_mem {admitted : List AdmittedEntry} {ob : LetObligation}
    {e : AdmittedEntry} (h : e ∈ citedLetAdmitted admitted ob) : e ∈ admitted :=
  List.mem_reverse.mp (collectCitedDeclRev_mem (List.mem_reverse.mp h))

/-- Max binder bound across a cited list (number of world-hypothesis binder slots `H`). -/
def letFactsBound (cited : List AdmittedEntry) : Nat :=
  cited.foldl (fun acc e => max acc e.binderBound) 0

/-- Public scoped typing conclusion `eq E U (scopeApart H Γ) val val ty` for a `LetObligation`. -/
def letClaimConclusion (U H : Nat) (ob : LetObligation) : Term :=
  judgmentApartInScope U H ob.ctx ob.val ob.val ob.type

/-- Binder budget covering `1 .. H`, pushed scope vars, scope binders, and `(val, type)` binders. -/
def letClaimBound (H : Nat) (ob : LetObligation) : Nat :=
  scopeJudgmentBound H ob.ctx ob.val ob.val ob.type

/-- Public typing obligation emitted syntactically for a `letE` node inside a declaration. -/
structure LetClaim where
  label : String
  obligation : LetObligation
  cited : List AdmittedEntry
  facts : List Term
  factsBound : Nat
  conclusion : Term
  bound : Nat

def mkLetClaim (admitted : List AdmittedEntry) (U : Nat) (declLabel : String)
    (idx : Nat) (ob : LetObligation) : LetClaim :=
  let cited := citedLetAdmitted admitted ob
  let factsBound := letFactsBound cited
  { label := declLabel ++ "__let" ++ NameLabel.encodeNatDecStr idx
    obligation := ob
    cited := cited
    facts := cited.flatMap AdmittedEntry.facts
    factsBound := factsBound
    conclusion := letClaimConclusion U factsBound ob
    bound := letClaimBound factsBound ob }

/-- Public Prop-formation statement metadata attached to a theorem declaration. -/
structure FormationClaim where
  label : String
  cited : List AdmittedEntry
  facts : List Term
  conclusion : Term
  bound : Nat

/-- Independent public MM0 statement record for an `ArenaDecl`:
- Emits `<label>__let0`, `<label>__let1`, ... first for any `letE` obligations in `rawType`/`rawValue`;
- `.thm`: then emits `<label>__prop` (`formation? = some _`) then `<label>` (`claim = .value _`);
- `.defn`: then emits `<label>` (`formation? = none`, `claim = .value _`);
- `.axm`: then emits `<label>` (`formation? = none`, `claim = .axiomSort a`, level chosen by producer). -/
structure PublicDeclStatement where
  label : String
  decl : ArenaDecl
  letClaims : List LetClaim
  cited : List AdmittedEntry
  facts : List Term
  claim : DeclClaim
  bound : Nat
  formation? : Option FormationClaim

/-- All theorem labels introduced by a `PublicDeclStatement`. Empty for `.inductBlock`;
for `.thm`/`.defn`/`.axm`, primary `s.label` is at the head. -/
def PublicDeclStatement.allLabels (s : PublicDeclStatement) : List String :=
  match s.claim with
  | .inductBlock _ _ | .quotBlock _ => []
  | _ => s.label :: (s.formation?.map (fun fc => [fc.label]) |>.getD []) ++ s.letClaims.map (·.label)

def declStatementBound (cited : List AdmittedEntry) (d : ArenaDecl) : Nat :=
  cited.foldl (fun acc e => max acc e.binderBound) (declBinderBase d)

def declFormationBound (cited : List AdmittedEntry) (d : ArenaDecl) : Nat :=
  cited.foldl (fun acc e => max acc e.binderBound) (binderCount d.type)

def mkPublicDeclStatementWithBlocks (vOf : BlockMap) (admitted : List AdmittedEntry) (d : ArenaDecl) :
    Except StatementError PublicDeclStatement :=
  match d with
  | .induct b =>
    match vOf b.primaryName with
    | none =>
      .error (.declined s!"missing elaborated VInductDecl for inductive block '{b.primaryName}'")
    | some v =>
      if exportMatchesVInduct b v then
        .ok {
          label := ""
          decl := .induct b
          letClaims := []
          cited := []
          facts := []
          claim := .inductBlock b v
          bound := declBinderBase (.induct b)
          formation? := none
        }
      else
        .error (.rejected (exportMismatchReason b v |>.getD
          s!"exported inductive block '{b.primaryName}' disagrees with recomputed Block.blockInfos"))
  | .quot q =>
    if exportMatchesQuot q then
      .ok {
        label := ""
        decl := .quot q
        letClaims := []
        cited := []
        facts := []
        claim := .quotBlock q
        bound := declBinderBase (.quot q)
        formation? := none
      }
    else
      .error (.rejected "exported quotient declaration disagrees with canonical Spec.quotInfos")
  | .thm _ | .defn _ | .axm _ =>
    match mm0Label d.name with
    | .error e => .error e
    | .ok label =>
      let letClaims := d.letObligations.zipIdx.map fun (ob, i) =>
        mkLetClaim admitted d.levelParams.length label i ob
      let cited := citedDeclAdmitted admitted d
      let facts := cited.flatMap AdmittedEntry.facts
      let form? : Option FormationClaim :=
        match d with
        | .thm _ =>
          let fCited := citedDeclTypeAdmitted admitted d
          some {
            label := label ++ "__prop"
            cited := fCited
            facts := fCited.flatMap AdmittedEntry.facts
            conclusion := declFormation d
            bound := declFormationBound fCited d
          }
        | .defn _ | .axm _ | .induct _ | .quot _ => none
      .ok {
        label := label
        decl := d
        letClaims := letClaims
        cited := cited
        facts := facts
        claim := declClaim d
        bound := declStatementBound cited d
        formation? := form?
      }

def mkPublicDeclStatement (admitted : List AdmittedEntry) (d : ArenaDecl) :
    Except StatementError PublicDeclStatement :=
  mkPublicDeclStatementWithBlocks (fun _ => none) admitted d

/-- Build public MM0 statements for a mixed sequence of `thm`, safe non-mutual `def`, safe `axiom`,
and safe `inductive` declarations in source order, checking constant-name freshness/distinctness
across all admitted entries, exact `exportMatchesVInduct` for inductive blocks, and MM0 theorem
label freshness across `<label>`, `<label>__prop`, and `<label>__let<i>`. Never infers sort levels
for axioms. -/
def buildDeclStatementsWithBlocksAux (vOf : BlockMap) (admitted : List AdmittedEntry)
    (seenLabels : List String) :
    List ArenaDecl → Except StatementError (List PublicDeclStatement)
  | [] => .ok []
  | d :: ds =>
    match mkPublicDeclStatementWithBlocks vOf admitted d with
    | .error e => .error e
    | .ok stmt =>
      match AdmittedEntry.ofDeclWithBlocks vOf d with
      | none =>
        .error (.declined s!"missing elaborated VInductDecl for declaration '{d.name}'")
      | some entry =>
        let priorNames := admitted.flatMap AdmittedEntry.names
        if hasDuplicateNames entry.names then
          .error (.rejected s!"duplicate constant name inside declaration '{d.name}'")
        else if entry.names.any (priorNames.contains ·) then
          .error (.rejected s!"duplicate constant name in declaration '{d.name}'")
        else if stmt.allLabels.any (seenLabels.contains ·) then
          .error (.declined s!"MM0 theorem label collision '{stmt.label}'")
        else
          match buildDeclStatementsWithBlocksAux vOf (admitted ++ [entry])
              (stmt.allLabels ++ seenLabels) ds with
          | .error e => .error e
          | .ok rest => .ok (stmt :: rest)

def buildDeclStatementsWithBlocks (vOf : BlockMap) (decls : List ArenaDecl) :
    Except StatementError (List PublicDeclStatement) :=
  buildDeclStatementsWithBlocksAux vOf [] [] decls

def buildDeclStatementsAux (admitted : List AdmittedEntry) (seenLabels : List String)
    (decls : List ArenaDecl) : Except StatementError (List PublicDeclStatement) :=
  buildDeclStatementsWithBlocksAux (fun _ => none) admitted seenLabels decls

def buildDeclStatements (decls : List ArenaDecl) :
    Except StatementError (List PublicDeclStatement) :=
  buildDeclStatementsWithBlocks (fun _ => none) decls

/-- Count total public MM0 theorems emitted for `stmts`
(`#letObligations + (2 for thm, 1 for def/axiom, 0 for induct)` per declaration). -/
def countPublicDeclTheorems (stmts : List PublicDeclStatement) : Nat :=
  stmts.foldl (fun acc s =>
    acc + s.letClaims.length +
      match s.claim with
      | .inductBlock _ _ | .quotBlock _ => 0
      | _ => if s.formation?.isSome then 2 else 1) 0

/-- Render an `ArenaDecl`'s public MM0 statement(s), resolving axiom sort levels strictly from
the caller-supplied map `axLevels` (validating `levelWF` without inferring levels).
Inductive and quotient blocks emit 0 MM0 theorems (returning `""`). -/
def renderPublicDeclStatementWithLevels (axLevels : Lean.Name → Option VLevel)
    (s : PublicDeclStatement) : Except String String := do
  match s.claim with
  | .inductBlock _ _ | .quotBlock _ => return ""
  | _ =>
    let letBlks ← s.letClaims.mapM fun lc => renderTheoremBlock lc.label lc.bound lc.facts lc.conclusion
    let concl ← match s.claim.resolve? axLevels with
      | some c => .ok c
      | none => .error s!"missing or ill-scoped producer sort level for axiom '{s.decl.name}'"
    let valBlk ← renderTheoremBlock s.label s.bound s.facts concl
    let tailBlks ← match s.formation? with
      | some fc => do
        let formBlk ← renderTheoremBlock fc.label fc.bound fc.facts fc.conclusion
        pure [formBlk, valBlk]
      | none =>
        pure [valBlk]
    return String.intercalate "\n" (letBlks ++ tailBlks)

/-- Render an independent `.mm0` file for a decoded declaration sequence with caller-supplied
producer sort levels for any `axiom` declarations. -/
def renderDeclSpecFileWithLevels (importLine : String) (stmts : List PublicDeclStatement)
    (axLevels : Lean.Name → Option VLevel) : Except String String := do
  let blocks ← stmts.mapM (renderPublicDeclStatementWithLevels axLevels)
  let nonEmpty := blocks.filter fun b => !b.isEmpty
  let header := "-- Public statements generated independently from NDJSON export.\n" ++
    importLine ++ "\n\n"
  return header ++ String.intercalate "\n" nonEmpty

/-- Render an independent `.mm0` file for an axiom-free declaration sequence (`thm`/`def`). -/
def renderDeclSpecFile (importLine : String) (stmts : List PublicDeclStatement) :
    Except String String :=
  renderDeclSpecFileWithLevels importLine stmts (fun _ => none)

/-- Injectivity of the `equation` world-fact encoding on closed definitional equations. -/
theorem equationApart_injective {df₁ df₂ : VDefEq}
    (h₁ : df₁.lhs.ClosedN 0 ∧ df₁.rhs.ClosedN 0 ∧ df₁.type.ClosedN 0)
    (h₂ : df₂.lhs.ClosedN 0 ∧ df₂.rhs.ClosedN 0 ∧ df₂.type.ClosedN 0)
    (heq : equationApart df₁ = equationApart df₂) :
    df₁ = df₂ := by
  have hargs := op_args_inj (s := .equation) (by rfl) heq
  simp only [List.cons.injEq] at hargs
  obtain ⟨_, hu, hl, hr, ht, _⟩ := hargs
  have huv := Universe.num_injective hu
  have hle := exprApart_injective h₁.1 h₂.1 hl
  have hre := exprApart_injective h₁.2.1 h₂.2.1 hr
  have hte := exprApart_injective h₁.2.2 h₂.2.2 ht
  cases df₁; cases df₂
  simp only at huv hle hre hte
  subst huv hle hre hte
  rfl

theorem declConclusion_meaning {d : ArenaDecl} {v : VExpr} (hv : d.value? = some v) :
    declClaim d = .value (declValueConclusion d v) ∧
    declValueConclusion d v =
      op .eq [world, num d.levelParams.length, op .empty,
              exprApart v, exprApart v, exprApart d.type] ∧
    Binding.Reads (Binding.ambient 0) (exprApart v) v ∧
    Binding.Reads (Binding.ambient 0) (exprApart d.type) d.type ∧
    AlphaReads (exprApart v) (expr 0 v) ∧
    AlphaReads (exprApart d.type) (expr 0 d.type) := by
  have hcl : v.ClosedN 0 := d.valueClosed_of_some v hv
  have hclm : declClaim d = .value (declValueConclusion d v) := by
    cases d with
    | thm t => cases hv; rfl
    | defn df => cases hv; rfl
    | axm _ => cases hv
    | induct _ => cases hv
    | quot _ => cases hv
  exact ⟨hclm, rfl,
    exprApart_reads (Binding.ambient 0) hcl,
    exprApart_reads (Binding.ambient 0) d.typeClosed,
    exprApart_alphaReads hcl,
    exprApart_alphaReads d.typeClosed⟩

theorem declConclusion_injective {d₁ d₂ : ArenaDecl} {v₁ v₂ : VExpr}
    (hv₁ : d₁.value? = some v₁) (hv₂ : d₂.value? = some v₂)
    (h : declValueConclusion d₁ v₁ = declValueConclusion d₂ v₂) :
    d₁.levelParams.length = d₂.levelParams.length ∧
    v₁ = v₂ ∧
    d₁.type = d₂.type := by
  have hargs := op_args_inj (s := .eq) (by rfl) h
  simp only [List.cons.injEq] at hargs
  obtain ⟨_, hU, _, hv, _, hT, _⟩ := hargs
  exact ⟨Universe.num_injective hU,
         exprApart_injective (d₁.valueClosed_of_some v₁ hv₁) (d₂.valueClosed_of_some v₂ hv₂) hv,
         exprApart_injective d₁.typeClosed d₂.typeClosed hT⟩

private theorem foldl_max_entry_ge (xs : List AdmittedEntry) (init : Nat) :
    init ≤ xs.foldl (fun acc e => max acc e.binderBound) init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons _ xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_entry_mem {xs : List AdmittedEntry} {init : Nat} {e : AdmittedEntry}
    (hmem : e ∈ xs) :
    e.binderBound ≤ xs.foldl (fun acc e => max acc e.binderBound) init := by
  induction xs generalizing init with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_entry_ge ys _)
    · exact ih htail

private theorem map_zipIdx_fst {α β : Type _} (xs : List α) (f : α × Nat → β)
    (g : β → α) (h : ∀ p, g (f p) = p.1) :
    (xs.zipIdx.map f).map g = xs := by
  have haux : ∀ (ys : List α) (k : Nat), ((ys.zipIdx k).map f).map g = ys := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons y ys ih => intro k; simp [List.zipIdx_cons, h, ih]
  exact haux xs 0

/-- Specification theorem for `buildDeclStatementsWithBlocksAux` covering value/axiom/induct
claims, optional formation statements, all `letE` typing-obligation claims, and cited admitted
entries. -/
theorem buildDeclStatementsWithBlocksAux_spec {vOf : BlockMap} {admitted : List AdmittedEntry}
    {seen : List String} {decls : List ArenaDecl} {stmts : List PublicDeclStatement}
    (h : buildDeclStatementsWithBlocksAux vOf admitted seen decls = .ok stmts) :
    stmts.map (·.decl) = decls ∧
    ∀ s ∈ stmts,
      declClaimWithBlocks vOf s.decl = some s.claim ∧
      s.facts = s.cited.flatMap AdmittedEntry.facts ∧
      declBinderBase s.decl ≤ s.bound ∧
      (∀ e ∈ s.cited, e.binderBound ≤ s.bound) ∧
      (∀ e ∈ s.cited, e ∈ admitted ∨ ∃ d' ∈ decls, AdmittedEntry.ofDeclWithBlocks vOf d' = some e) ∧
      (∀ fc, s.formation? = some fc →
        fc.conclusion = declFormation s.decl ∧
        fc.facts = fc.cited.flatMap AdmittedEntry.facts ∧
        binderCount s.decl.type ≤ fc.bound ∧
        (∀ e ∈ fc.cited, e.binderBound ≤ fc.bound) ∧
        (∀ e ∈ fc.cited, e ∈ admitted ∨ ∃ d' ∈ decls, AdmittedEntry.ofDeclWithBlocks vOf d' = some e)) ∧
      (s.letClaims.map (·.obligation) = s.decl.letObligations ∧
        ∀ lc ∈ s.letClaims,
          lc.facts = lc.cited.flatMap AdmittedEntry.facts ∧
          lc.factsBound = letFactsBound lc.cited ∧
          lc.conclusion = letClaimConclusion s.decl.levelParams.length lc.factsBound lc.obligation ∧
          lc.bound = letClaimBound lc.factsBound lc.obligation ∧
          (∀ e ∈ lc.cited, e.binderBound ≤ lc.factsBound) ∧
          (∀ e ∈ lc.cited, e ∈ admitted ∨ ∃ d' ∈ decls, AdmittedEntry.ofDeclWithBlocks vOf d' = some e)) := by
  induction decls generalizing admitted seen stmts with
  | nil =>
    simp [buildDeclStatementsWithBlocksAux] at h
    subst stmts
    simp
  | cons d ds ih =>
    unfold buildDeclStatementsWithBlocksAux at h
    cases hmk : mkPublicDeclStatementWithBlocks vOf admitted d with
    | error e => simp [hmk] at h
    | ok stmt =>
      simp only [hmk] at h
      cases hent : AdmittedEntry.ofDeclWithBlocks vOf d with
      | none => simp [hent] at h
      | some entry =>
        simp only [hent] at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases hrest : buildDeclStatementsWithBlocksAux vOf (admitted ++ [entry])
                  (stmt.allLabels ++ seen) ds with
              | error e => simp [hrest] at h
              | ok rest =>
                simp only [hrest, Except.ok.injEq] at h
                subst stmts
                obtain ⟨hmap, hspec⟩ := ih hrest
                have hstmt_props :
                    stmt.decl = d ∧
                    declClaimWithBlocks vOf stmt.decl = some stmt.claim ∧
                    stmt.facts = stmt.cited.flatMap AdmittedEntry.facts ∧
                    declBinderBase stmt.decl ≤ stmt.bound ∧
                    (∀ e ∈ stmt.cited, e.binderBound ≤ stmt.bound) ∧
                    (∀ e ∈ stmt.cited, e ∈ admitted) ∧
                    (∀ fc, stmt.formation? = some fc →
                      fc.conclusion = declFormation stmt.decl ∧
                      fc.facts = fc.cited.flatMap AdmittedEntry.facts ∧
                      binderCount stmt.decl.type ≤ fc.bound ∧
                      (∀ e ∈ fc.cited, e.binderBound ≤ fc.bound) ∧
                      ∀ e ∈ fc.cited, e ∈ admitted) ∧
                    (stmt.letClaims.map (·.obligation) = stmt.decl.letObligations ∧
                      ∀ lc ∈ stmt.letClaims,
                        lc.facts = lc.cited.flatMap AdmittedEntry.facts ∧
                        lc.factsBound = letFactsBound lc.cited ∧
                        lc.conclusion = letClaimConclusion stmt.decl.levelParams.length lc.factsBound lc.obligation ∧
                        lc.bound = letClaimBound lc.factsBound lc.obligation ∧
                        (∀ e ∈ lc.cited, e.binderBound ≤ lc.factsBound) ∧
                        ∀ e ∈ lc.cited, e ∈ admitted) := by
                  unfold mkPublicDeclStatementWithBlocks at hmk
                  cases d with
                  | induct b =>
                    cases hv : vOf b.primaryName with
                    | none => simp [hv] at hmk
                    | some v =>
                      simp only [hv] at hmk
                      split at hmk
                      · simp only [Except.ok.injEq] at hmk
                        subst stmt
                        exact ⟨rfl, by simp [declClaimWithBlocks, hv], rfl, le_rfl,
                          (fun _ he => by cases he), (fun _ he => by cases he),
                          (fun _ hfc => by cases hfc), ⟨rfl, fun _ hlc => by cases hlc⟩⟩
                      · cases hmk
                  | quot q =>
                    dsimp only at hmk
                    split at hmk
                    · simp only [Except.ok.injEq] at hmk
                      subst stmt
                      exact ⟨rfl, rfl, rfl, le_rfl,
                        (fun _ he => by cases he), (fun _ he => by cases he),
                        (fun _ hfc => by cases hfc), ⟨rfl, fun _ hlc => by cases hlc⟩⟩
                    · cases hmk
                  | thm t =>
                    cases hl : mm0Label (ArenaDecl.thm t).name with
                    | error e => simp [hl] at hmk
                    | ok lbl =>
                      simp only [hl, Except.ok.injEq] at hmk
                      subst stmt
                      refine ⟨rfl, rfl, rfl, foldl_max_entry_ge _ _, fun _ he => foldl_max_entry_mem he,
                        fun _ he => citedDeclAdmitted_mem he, ?_, ?_⟩
                      · intro fc hfc
                        simp only [Option.some.injEq] at hfc
                        subst fc
                        exact ⟨rfl, rfl, foldl_max_entry_ge _ _, fun _ he => foldl_max_entry_mem he,
                          fun _ he => citedDeclTypeAdmitted_mem he⟩
                      · refine ⟨map_zipIdx_fst _ _ _ (fun _ => rfl), fun lc hlc => ?_⟩
                        obtain ⟨⟨ob, idx⟩, _, rfl⟩ := List.mem_map.mp hlc
                        exact ⟨rfl, rfl, rfl, rfl, fun _ he => foldl_max_entry_mem he,
                          fun _ he => citedLetAdmitted_mem he⟩
                  | defn dfn =>
                    cases hl : mm0Label (ArenaDecl.defn dfn).name with
                    | error e => simp [hl] at hmk
                    | ok lbl =>
                      simp only [hl, Except.ok.injEq] at hmk
                      subst stmt
                      refine ⟨rfl, rfl, rfl, foldl_max_entry_ge _ _, fun _ he => foldl_max_entry_mem he,
                        fun _ he => citedDeclAdmitted_mem he, (fun _ hfc => by cases hfc), ?_⟩
                      refine ⟨map_zipIdx_fst _ _ _ (fun _ => rfl), fun lc hlc => ?_⟩
                      obtain ⟨⟨ob, idx⟩, _, rfl⟩ := List.mem_map.mp hlc
                      exact ⟨rfl, rfl, rfl, rfl, fun _ he => foldl_max_entry_mem he,
                        fun _ he => citedLetAdmitted_mem he⟩
                  | axm a =>
                    cases hl : mm0Label (ArenaDecl.axm a).name with
                    | error e => simp [hl] at hmk
                    | ok lbl =>
                      simp only [hl, Except.ok.injEq] at hmk
                      subst stmt
                      refine ⟨rfl, rfl, rfl, foldl_max_entry_ge _ _, fun _ he => foldl_max_entry_mem he,
                        fun _ he => citedDeclAdmitted_mem he, (fun _ hfc => by cases hfc), ?_⟩
                      refine ⟨map_zipIdx_fst _ _ _ (fun _ => rfl), fun lc hlc => ?_⟩
                      obtain ⟨⟨ob, idx⟩, _, rfl⟩ := List.mem_map.mp hlc
                      exact ⟨rfl, rfl, rfl, rfl, fun _ he => foldl_max_entry_mem he,
                        fun _ he => citedLetAdmitted_mem he⟩
                refine ⟨by simp [hstmt_props.1, hmap], fun s hs => ?_⟩
                rcases List.mem_cons.mp hs with rfl | hmem
                · exact ⟨hstmt_props.2.1, hstmt_props.2.2.1, hstmt_props.2.2.2.1,
                    hstmt_props.2.2.2.2.1, fun e he => .inl (hstmt_props.2.2.2.2.2.1 e he),
                    fun fc hfc => by
                      have p := hstmt_props.2.2.2.2.2.2.1 fc hfc
                      exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, fun e he => .inl (p.2.2.2.2 e he)⟩,
                    ⟨hstmt_props.2.2.2.2.2.2.2.1, fun lc hlc => by
                      have p := hstmt_props.2.2.2.2.2.2.2.2 lc hlc
                      exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, fun e he => .inl (p.2.2.2.2.2 e he)⟩⟩⟩
                · obtain ⟨hc, hf, hbd, hcbd, hcite, hform, hlets⟩ := hspec s hmem
                  have hlift : ∀ {e}, (e ∈ admitted ++ [entry] ∨
                      ∃ d' ∈ ds, AdmittedEntry.ofDeclWithBlocks vOf d' = some e) →
                      e ∈ admitted ∨ ∃ d' ∈ d :: ds, AdmittedEntry.ofDeclWithBlocks vOf d' = some e := by
                    intro e he
                    rcases he with hadm | ⟨d', hd', heq⟩
                    · simp only [List.mem_append, List.mem_singleton] at hadm
                      rcases hadm with h1 | rfl
                      · exact .inl h1
                      · exact .inr ⟨d, List.mem_cons_self .., hent⟩
                    · exact .inr ⟨d', List.mem_cons_of_mem _ hd', heq⟩
                  exact ⟨hc, hf, hbd, hcbd, fun e he => hlift (hcite e he),
                    fun fc hfc => by
                      have p := hform fc hfc
                      exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, fun e he => hlift (p.2.2.2.2 e he)⟩,
                    ⟨hlets.1, fun lc hlc => by
                      have p := hlets.2 lc hlc
                      exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, fun e he => hlift (p.2.2.2.2.2 e he)⟩⟩⟩

/-- Specialization of `buildDeclStatementsWithBlocksAux_spec` to a full export starting from
empty history. -/
theorem buildDeclStatementsWithBlocks_spec {vOf : BlockMap} {decls : List ArenaDecl}
    {stmts : List PublicDeclStatement}
    (h : buildDeclStatementsWithBlocks vOf decls = .ok stmts) :
    stmts.map (·.decl) = decls ∧
    ∀ s ∈ stmts,
      declClaimWithBlocks vOf s.decl = some s.claim ∧
      s.facts = s.cited.flatMap AdmittedEntry.facts ∧
      declBinderBase s.decl ≤ s.bound ∧
      (∀ e ∈ s.cited, e.binderBound ≤ s.bound) ∧
      (∀ e ∈ s.cited, ∃ d' ∈ decls, AdmittedEntry.ofDeclWithBlocks vOf d' = some e) ∧
      (∀ fc, s.formation? = some fc →
        fc.conclusion = declFormation s.decl ∧
        fc.facts = fc.cited.flatMap AdmittedEntry.facts ∧
        binderCount s.decl.type ≤ fc.bound ∧
        (∀ e ∈ fc.cited, e.binderBound ≤ fc.bound) ∧
        (∀ e ∈ fc.cited, ∃ d' ∈ decls, AdmittedEntry.ofDeclWithBlocks vOf d' = some e)) ∧
      (s.letClaims.map (·.obligation) = s.decl.letObligations ∧
        ∀ lc ∈ s.letClaims,
          lc.facts = lc.cited.flatMap AdmittedEntry.facts ∧
          lc.factsBound = letFactsBound lc.cited ∧
          lc.conclusion = letClaimConclusion s.decl.levelParams.length lc.factsBound lc.obligation ∧
          lc.bound = letClaimBound lc.factsBound lc.obligation ∧
          (∀ e ∈ lc.cited, e.binderBound ≤ lc.factsBound) ∧
          (∀ e ∈ lc.cited, ∃ d' ∈ decls, AdmittedEntry.ofDeclWithBlocks vOf d' = some e)) := by
  obtain ⟨hmap, hspec⟩ := buildDeclStatementsWithBlocksAux_spec h
  refine ⟨hmap, fun s hs => ?_⟩
  obtain ⟨hc, hf, hbd, hcbd, hcite, hform, hlets⟩ := hspec s hs
  refine ⟨hc, hf, hbd, hcbd, fun e he => (hcite e he).elim (fun hn => nomatch hn) id,
    fun fc hfc => by
      have p := hform fc hfc
      exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, fun e he => (p.2.2.2.2 e he).elim (fun hn => nomatch hn) id⟩,
    ⟨hlets.1, fun lc hlc => by
      have p := hlets.2 lc hlc
      exact ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1,
        fun e he => (p.2.2.2.2.2 e he).elim (fun hn => nomatch hn) id⟩⟩⟩

theorem buildDeclStatements_spec {decls : List ArenaDecl} {stmts : List PublicDeclStatement}
    (h : buildDeclStatements decls = .ok stmts) :
    stmts.map (·.decl) = decls ∧
    ∀ s ∈ stmts,
      declClaimWithBlocks (fun _ => none) s.decl = some s.claim ∧
      s.facts = s.cited.flatMap AdmittedEntry.facts ∧
      declBinderBase s.decl ≤ s.bound ∧
      (∀ e ∈ s.cited, e.binderBound ≤ s.bound) ∧
      (∀ e ∈ s.cited, ∃ d' ∈ decls, AdmittedEntry.ofDeclWithBlocks (fun _ => none) d' = some e) ∧
      (∀ fc, s.formation? = some fc →
        fc.conclusion = declFormation s.decl ∧
        fc.facts = fc.cited.flatMap AdmittedEntry.facts ∧
        binderCount s.decl.type ≤ fc.bound ∧
        (∀ e ∈ fc.cited, e.binderBound ≤ fc.bound) ∧
        (∀ e ∈ fc.cited, ∃ d' ∈ decls, AdmittedEntry.ofDeclWithBlocks (fun _ => none) d' = some e)) ∧
      (s.letClaims.map (·.obligation) = s.decl.letObligations ∧
        ∀ lc ∈ s.letClaims,
          lc.facts = lc.cited.flatMap AdmittedEntry.facts ∧
          lc.factsBound = letFactsBound lc.cited ∧
          lc.conclusion = letClaimConclusion s.decl.levelParams.length lc.factsBound lc.obligation ∧
          lc.bound = letClaimBound lc.factsBound lc.obligation ∧
          (∀ e ∈ lc.cited, e.binderBound ≤ lc.factsBound) ∧
          (∀ e ∈ lc.cited, ∃ d' ∈ decls, AdmittedEntry.ofDeclWithBlocks (fun _ => none) d' = some e)) :=
  buildDeclStatementsWithBlocks_spec h

#print axioms equationApart_injective
#print axioms decodeNum?_some_iff
#print axioms decodeLevel?_some_iff
#print axioms matchAxiomFormation?_some_iff
#print axioms axiomFormation_meaning
#print axioms axiomFormation_injective
#print axioms declConclusion_meaning
#print axioms declConclusion_injective
#print axioms buildDeclStatements_spec

end Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
