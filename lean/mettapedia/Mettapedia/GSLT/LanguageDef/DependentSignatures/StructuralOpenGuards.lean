module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralOpenPrograms

/-! # Executing a fixed structural root rule on open inputs

After a successful telescope check, the condition returns just those
slot/depth values required by the result which the left pattern did
not bind. The fixed right pattern reconstructs all of its constructors.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralOpenGuards

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (appTerm symTerm inst_appTerm inst_symTerm)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (inst mem_vars_var inst_congr mem_vars_head mem_vars_tail equationsOf)
open RuleSyntax.Machines (rowRule row_of_singleton unknowns mem_unknowns vars_of_mem_unknowns)
open RuleSyntax.ComputedConditions
open StructuralOpenPrograms (left right lowerAt inst_lower transport)
abbrev Row := RuleSyntax.Presentation.Schematic.Tm

/-- List each still-needed unknown once, in the order specified by the
right pattern's traversal. -/
def needed (l r : Row) := (unknowns r).dedup.filter fun j => j ∉ unknowns l

def table : List Nat → Row
  | [] => symTerm 0
  | k::ks => appTerm (.var k) (table ks)

theorem table_mem {k : Nat} (ks : List Nat) (h : k ∈ ks) : k ∈ (table ks).freeVars := by
  induction ks with
  | nil => cases h
  | cons j js ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact mem_vars_head (mem_vars_var.mpr rfl)
    · exact mem_vars_tail (ih tail)

private theorem covered (l r : Row) : Executable.BoundBy [l,table (needed l r)] r := by
  intro k used
  by_cases fixed : k ∈ unknowns l
  · exact ⟨l,.head _,vars_of_mem_unknowns l fixed⟩
  · exact ⟨table (needed l r),by simp,table_mem (needed l r) (by simp [needed,mem_unknowns r used,fixed])⟩

def link (id : Nat) (l r : Row) : Condition Nat Row :=
  { name := id, arguments := [l], value := table (needed l r) }

def schema (id : Nat) (l r : Row) : Executable.Schema := ⟨l,[link id l r],r⟩

theorem ready (id : Nat) (l r : Row) : Executable.Ready r [l] (schema id l r).conditions := by
  constructor
  · simp [schema,link,RuleWithCondition.WellModedAfter]
  · exact covered l r

/-- The chosen substitution simultaneously matches the subject and the
transport answer before instantiating the result. -/
theorem match_iff (id : Nat) (l r : Row) (hooks : Executable.Builtins) (x y : Expr) :
    y ∈ (schema id l r).successors hooks x ↔
      ∃ θ, inst θ l = x ∧ inst θ (table (needed l r)) ∈ hooks id [x] ∧ inst θ r = y := by
  rw [Executable.mem_successors_iff _ _ (ready id l r)]
  constructor
  · rintro ⟨θ,rest,split,_,_,asked,made⟩
    have fired : inst θ l = x ∧ rest = 0 := by simpa [schema,Executable.Schema.rule,rowRule] using row_of_singleton split
    have answered := asked (link id l r) (.head _)
    change inst θ (table (needed l r)) ∈ hooks id [inst θ l] at answered
    exact ⟨θ,fired.1,fired.1 ▸ answered,by simpa [schema,Executable.Schema.rule,rowRule,fired.2] using made.symm⟩
  · rintro ⟨θ,read,accepted,result⟩
    refine ⟨θ,0,?_,?_,?_,?_,?_⟩
    · simp [schema,Executable.Schema.rule,rowRule,read]
    · simp [schema,Executable.Schema.rule,rowRule]
    · simp [schema,Executable.Schema.rule,rowRule,equationsOf]
    · intro c mem
      obtain rfl := List.mem_singleton.mp mem
      change inst θ (table (needed l r)) ∈ hooks id [inst θ l]
      rwa [read]
    · simp [schema,Executable.Schema.rule,rowRule,result]

/-- Once the source and all missing transported fields agree, the result is fixed. -/
theorem inst_eq_of_same_fields (l r : Row) (θ τ : Nat → Expr)
    (sameInput : inst θ l = inst τ l)
    (sameFields : inst θ (table (needed l r)) = inst τ (table (needed l r))) : inst θ r = inst τ r := by
  let pairs := [(l,inst τ l),(table (needed l r),inst τ (table (needed l r)))]
  have first : Executable.Satisfies pairs θ := by
    intro p hp
    rcases List.mem_cons.mp hp with eq | tail
    · cases eq; exact sameInput
    · obtain rfl := List.mem_singleton.mp tail
      exact sameFields
  have second : Executable.Satisfies pairs τ := by
    intro p hp
    rcases List.mem_cons.mp hp with eq | tail
    · cases eq; rfl
    · obtain rfl := List.mem_singleton.mp tail
      rfl
  exact Executable.inst_eq_of_bound first second (covered l r)

section Dependent
variable {H : Type} {n : Nat} {R : Rules H} (codec : KernelAuthority.Checker.PartialCodec H Pattern)
variable (scalars : PatternCodec.ScalarCodecs) (D : StructuralConversionCode.RootDecoder R.computation)
variable (P : List (Schema H)) (Γ : Ctx H n)
abbrev Supply := Nat → Expr → List (Receipts.Instance D P Γ)

def input (c : Receipts.Instance D P Γ) :=
  let s := P[c.index]
  (subst c.assignment s.leftType,subst c.assignment s.left)

def output (c : Receipts.Instance D P Γ) :=
  let s := P[c.index]
  (subst c.assignment s.leftType,subst c.assignment s.right)

abbrev enc (m : Nat) := InferredRootPrograms.typedEncoding (Hosting.termEncoding codec m scalars)

def fields (s : Schema H) := table (needed (left codec scalars s) (right codec scalars s))

def emitted := (List.finRange P.length).map fun (i : Fin P.length) =>
  schema i (left codec scalars P[i]) (right codec scalars P[i])

private theorem source_row (c : Receipts.Instance D P Γ) :
    inst (transport codec scalars c.assignment) (left codec scalars P[c.index]) =
      (enc codec scalars n).store (input D P Γ c) := by
  simp only [left,Compilation.RootRewritesOnTheStep.inst_appTerm,inst_lower,enc,InferredRootPrograms.typedEncoding,input]

private theorem target_row (c : Receipts.Instance D P Γ) :
    inst (transport codec scalars c.assignment) (right codec scalars P[c.index]) =
      (enc codec scalars n).store (output D P Γ c) := by
  simp only [right,Compilation.RootRewritesOnTheStep.inst_appTerm,inst_lower,enc,InferredRootPrograms.typedEncoding,output]

variable [DecidableEq H] [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
variable [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq]

/-- The condition knows only the query and the rule's requested fields.
Checking does not instantiate the result template. -/
def hooks (supply : Supply D P Γ) : Executable.Builtins
  | id,[x] => (supply id x).filterMap fun c =>
    if c.index.val == id && (enc codec scalars n).store (input D P Γ c) == x && c.arguments.check D then
      some (inst (transport codec scalars c.assignment) (fields codec scalars P[c.index]))
    else none
  | _,_ => []

private theorem mem_hooks (supply : Supply D P Γ) (i : Fin P.length) (x ans : Expr) :
    ans ∈ hooks codec scalars D P Γ supply i [x] ↔ ∃ c ∈ supply i x, c.index = i ∧
      c.arguments.check D = true ∧ (enc codec scalars n).store (input D P Γ c) = x ∧
      inst (transport codec scalars c.assignment) (fields codec scalars P[c.index]) = ans := by
  rw [hooks,List.mem_filterMap]
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  split
  next h =>
    obtain ⟨⟨hi,hs⟩,checked⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
    simp [beq_iff_eq.mp hs,checked,Fin.ext (beq_iff_eq.mp hi)]
  next h =>
    simp only [Bool.and_eq_true,beq_iff_eq,Fin.val_eq_val,and_assoc] at h
    simp only [reduceCtorEq,false_iff]
    tauto

theorem schema_exact (supply : Supply D P Γ) (i : Fin P.length) (x y : Expr) :
    y ∈ (schema i (left codec scalars P[i]) (right codec scalars P[i])).successors
      (hooks codec scalars D P Γ supply) x ↔
      ∃ c ∈ supply i x, c.index = i ∧ c.arguments.check D = true ∧
        (enc codec scalars n).store (input D P Γ c) = x ∧ (enc codec scalars n).store (output D P Γ c) = y := by
  rw [match_iff]
  constructor
  · rintro ⟨θ,read,hit,made⟩
    obtain ⟨c,offered,eq,ok,src,answer⟩ := (mem_hooks codec scalars D P Γ supply i x _).mp hit
    subst i
    have same := inst_eq_of_same_fields (left codec scalars P[c.index]) (right codec scalars P[c.index]) θ
      (transport codec scalars c.assignment) (read.trans ((source_row codec scalars D P Γ c).trans src).symm) answer.symm
    exact ⟨c,offered,rfl,ok,src,(target_row codec scalars D P Γ c).symm.trans (same.symm.trans made)⟩
  · rintro ⟨c,offered,eq,ok,src,dst⟩
    subst i
    exact ⟨transport codec scalars c.assignment,(source_row codec scalars D P Γ c).trans src,
      (mem_hooks codec scalars D P Γ supply c.index x _).mpr ⟨c,offered,rfl,ok,src,rfl⟩,
      (target_row codec scalars D P Γ c).trans dst⟩

/-- The finite program is independent of the ambient context, its size,
the source term and the certificate supply. Its answers are precisely
the validated root instances offered on this input. -/
theorem program_exact (supply : Supply D P Γ) (x y : Expr) :
    y ∈ Executable.successors (hooks codec scalars D P Γ supply) (emitted codec scalars P) x ↔
      ∃ i : Fin P.length, ∃ c ∈ supply i x, c.index = i ∧ c.arguments.check D = true ∧
        (enc codec scalars n).store (input D P Γ c) = x ∧ (enc codec scalars n).store (output D P Γ c) = y := by
  simp only [Executable.successors,emitted,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨i,_,rfl⟩,hit⟩
    exact ⟨i,(schema_exact codec scalars D P Γ supply i x y).mp hit⟩
  · rintro ⟨i,h⟩
    exact ⟨_,⟨i,List.mem_finRange i,rfl⟩,(schema_exact codec scalars D P Γ supply i x y).mpr h⟩

theorem transform_firing (supply : Supply D P Γ) (x y : Expr) :
    (∃ rule ∈ emitted codec scalars P, RelationStep (hooks codec scalars D P Γ supply).relates rule.rule {x} {y}) ↔
      ∃ i : Fin P.length, ∃ c ∈ supply i x, c.index = i ∧ c.arguments.check D = true ∧
        (enc codec scalars n).store (input D P Γ c) = x ∧ (enc codec scalars n).store (output D P Γ c) = y := by
  have modes : ∀ rule ∈ emitted codec scalars P, Executable.Ready rule.right [rule.left] rule.conditions := by
    intro rule h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ready i _ _
  exact (Executable.mem_program_successors _ _ modes x y).symm.trans (program_exact codec scalars D P Γ supply x y)

theorem reflects (supply : Supply D P Γ) (type s : Tm H n) (y : Expr)
    (hit : y ∈ Executable.successors (hooks codec scalars D P Γ supply) (emitted codec scalars P)
      ((enc codec scalars n).store (type,s))) :
    ∃ t, (enc codec scalars n).store (type,t) = y ∧ InstanceAt R {r | r ∈ P} Γ type s t := by
  obtain ⟨_,c,_,_,ok,src,dst⟩ := (program_exact codec scalars D P Γ supply _ _).mp hit
  obtain ⟨sortEq,termEq⟩ := Prod.mk.inj ((enc codec scalars n).injective src)
  exact ⟨_,by simpa only [output,sortEq] using dst,P[c.index],List.getElem_mem _,c.assignment,
    (c.arguments.sound D ok).2,termEq.symm,rfl,by rw [sortEq]; exact .refl _⟩

/-- Each well-typed assignment in a formed ambient context supplies
sufficient finite evidence for its principal displayed instance. -/
theorem complete_at_principal (formed : FormationSensitive.ContextFormation R Γ)
    (i : Fin P.length) (σ : Sub H P[i].arity n) (typed : FormationSensitive.CtxMor R P[i].telescope Γ σ) :
    ∃ supply : Supply D P Γ, (enc codec scalars n).store (subst σ P[i].leftType,subst σ P[i].right) ∈
      Executable.successors (hooks codec scalars D P Γ supply) (emitted codec scalars P)
        ((enc codec scalars n).store (subst σ P[i].leftType,subst σ P[i].left)) := by
  obtain ⟨request,checked⟩ := FormationSensitiveChecking.SubstitutionRequest.complete D formed typed
  let c : Receipts.Instance D P Γ := ⟨i,σ,request,.refl (subst σ P[i].leftType)⟩
  let supply : Supply D P Γ := fun _ _ => [c]
  exact ⟨supply,(program_exact codec scalars D P Γ supply _ _).mpr ⟨i,c,.head _,rfl,checked,rfl,rfl⟩⟩

/-- Source-directed discovery checks only the rule actually asking for
transported fields. Recovery strengthens occurrences that move out of
binders and checks the equality of repeated source occurrences. -/
def discover (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat) : Supply D P Γ :=
  fun index row => (do
    if ok : index < P.length then
      let i : Fin P.length := ⟨index,ok⟩
      let (sort,source) ← (enc codec scalars n).read row
      let σ ← Matching.recover P[i].left source
      if subst σ P[i].leftType = sort then Hosting.propose D P (Γ := Γ) sort choices fuel i σ else none
    else none).toList

omit [DecidableRel R.headTyping] [DecidablePred R.isUniverse] [∀ u v w, Decidable (R.join u v w)]
  [DecidableRel R.cumulative] [DecidableRel R.headEq] in
private theorem proposal_endpoints (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat)
    (i : Fin P.length) (σ : Sub H P[i].arity n) (c : Receipts.Instance D P Γ)
    (built : Hosting.propose D P (subst σ P[i].leftType) choices fuel i σ = some c) :
    c.index = i ∧ input D P Γ c = (subst σ P[i].leftType,subst σ P[i].left) ∧
      output D P Γ c = (subst σ P[i].leftType,subst σ P[i].right) := by
  simp only [Hosting.propose,Option.bind_eq_bind,Option.bind_eq_some_iff] at built
  obtain ⟨_,_,rest⟩ := built
  split at rest
  next =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨rfl,rfl,rfl⟩
  next => cases rest

/-- For an actual covered instance, recovery recovers the entire assignment.
When the finite proposal search produces a valid argument certificate, this
specific source-driven provider enables the same fixed program. -/
theorem discovered_instance (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat)
    (i : Fin P.length) (σ : Sub H P[i].arity n) (allSlots : Matching.covered P[i].left = true)
    (checked : (Hosting.propose D P (Γ := Γ) (subst σ P[i].leftType) choices fuel i σ).map
        (fun c => c.arguments.check D) = some true) :
    let type := subst σ P[i].leftType
    (enc codec scalars n).store (type,subst σ P[i].right) ∈ Executable.successors
      (hooks codec scalars D P Γ (discover codec scalars D P Γ choices fuel))
      (emitted codec scalars P) ((enc codec scalars n).store (type,subst σ P[i].left)) := by
  obtain ⟨c,built,valid⟩ := Option.map_eq_some_iff.mp checked
  obtain ⟨ids,src,dst⟩ := proposal_endpoints D P Γ choices fuel i σ c built
  apply (program_exact codec scalars D P Γ _ _ _).mpr
  refine ⟨i,c,?_,ids,valid,congrArg _ src,congrArg _ dst⟩
  simp [discover,i.isLt,(enc codec scalars n).read_store]
  change ((Matching.recover P[i].left (subst σ P[i].left)).bind fun a =>
    if subst a P[i].leftType = subst σ P[i].leftType then
      Hosting.propose D P (subst σ P[i].leftType) choices fuel i a else none) = some c
  rw [Matching.recover_instance _ allSlots σ]
  simpa using built

end Dependent
end Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralOpenGuards
