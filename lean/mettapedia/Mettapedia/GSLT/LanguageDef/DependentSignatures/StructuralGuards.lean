import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralClosedPrograms

/-! # Guarding fixed Transform patterns with dependent argument checking

A row number and encoded source determine a yes/no condition. Success
adds one ground token to the condition matches. The rule's schematic
right side constructs the target from its own matched subterms.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralGuards

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (inst toTerm inst_toTerm)
open RuleSyntax.ComputedConditions
private abbrev Row := RuleSyntax.Presentation.Schematic.Tm

private def token : Expr := .sym 0
private def condition (index : Nat) (left : Row) : Condition Nat Row :=
  { name := index, arguments := [left], value := toTerm token }

def guard (index : Nat) (l r : Row) : Executable.Schema := ⟨l,[condition index l],r⟩

def provider (permit : Nat → Expr → Bool) : Executable.Builtins
  | index, [input] => if permit index input then [token] else []
  | _, _ => []

/-- The gate can suppress a returned row or let it through. It cannot
change the returned row, even on input without a valid syntactic match. -/
theorem gate_successors (permit : Nat → Expr → Bool) (index : Nat) (l r : Row)
    (range : Executable.BoundBy [l] r) (input : Expr) :
    (guard index l r).successors (provider permit) input =
      if permit index input then (Executable.Schema.mk l [] r).successors (provider permit) input else [] := by
  unfold guard Executable.Schema.successors
  cases h : Executable.findAssignment [(l,input)] with
  | none =>
    cases permit index input <;> simp [Executable.returns,h]
  | some θ =>
    have sat := Executable.findAssignment_sound h
    have read := sat (l,input) (.head _)
    change inst θ l = input at read
    have extra : Executable.Satisfies [(l,input),(toTerm token,token)] θ := by
      intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · exact read
      · exact inst_toTerm _ _
    obtain ⟨τ,found⟩ := Executable.findAssignment_complete extra
    have onInput : Executable.Satisfies [(l,input)] τ := fun p hp =>
      Executable.findAssignment_sound found p (by
        obtain rfl := List.mem_singleton.mp hp
        exact .head _)
    have same := Executable.inst_eq_of_bound onInput sat (by simpa using range)
    cases decision : permit index input <;>
      simp [Executable.returns,h,condition,read,provider,decision,found,same]

theorem guard_ready (index : Nat) (l r : Row) (range : Executable.BoundBy [l] r) :
    Executable.Ready r [l] (guard index l r).conditions := by
  constructor
  · simp [guard,condition,RuleWithCondition.WellModedAfter]
  · intro x used
    obtain ⟨p,mem,h⟩ := range x used
    exact ⟨p,List.mem_append_left _ mem,h⟩

section Receipts
open StructuralClosedPrograms (left right lowerAt inst_lower)
variable {H : Type} {R : Rules H} (codec : KernelAuthority.Checker.PartialCodec H Pattern)
variable (scalars : PatternCodec.ScalarCodecs) (D : StructuralConversionCode.RootDecoder R.computation)
variable (P : List (Schema H)) (Γ : Ctx H 0)

private abbrev Receipt := Receipts.Instance D P Γ

/-- The supplied search may inspect its queried source. Its output is
checked again by the gate. -/
abbrev Supply := Nat → Expr → List (Receipt D P Γ)

def input (c : Receipt D P Γ) :=
  let s := P[c.index]
  (subst c.assignment s.leftType,subst c.assignment s.left)

def output (c : Receipt D P Γ) :=
  let s := P[c.index]
  (subst c.assignment s.leftType,subst c.assignment s.right)

private abbrev enc := InferredRootPrograms.typedEncoding (Hosting.termEncoding codec 0 scalars)

variable [DecidableEq H] [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
variable [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq]

/-- The gate reads the row index, input, context and argument proofs.
The source type is the schema's principal display, so reflexive conversion
suffices. Validation does not build or inspect the right-hand side. -/
def authorized (supply : Supply D P Γ) (index : Nat) (row : Expr) : Bool :=
  (supply index row).any fun c =>
    c.index.val == index && (enc codec scalars).store (input D P Γ c) == row && c.arguments.check D

private theorem authorized_iff (supply : Supply D P Γ) (i : Fin P.length) (row : Expr) :
    authorized codec scalars D P Γ supply i row = true ↔
      ∃ c ∈ supply i row, c.index = i ∧ (enc codec scalars).store (input D P Γ c) = row ∧
        c.arguments.check D = true := by
  simp only [authorized,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,Fin.val_eq_val, and_assoc]

def row (i : Fin P.length) : Executable.Schema :=
  guard i (left codec scalars P[i]) (right codec scalars P[i])

theorem row_exact (supply : Supply D P Γ) (i : Fin P.length)
    (range : Executable.BoundBy [left codec scalars P[i]] (right codec scalars P[i])) (x y : Expr) :
    y ∈ (row codec scalars P i).successors (provider (authorized codec scalars D P Γ supply)) x ↔
      ∃ c ∈ supply i x, c.index = i ∧ c.arguments.check D = true ∧
        (enc codec scalars).store (input D P Γ c) = x ∧ (enc codec scalars).store (output D P Γ c) = y := by
  rw [row,gate_successors _ _ _ _ range]
  let fires := authorized codec scalars D P Γ supply
  have once (c : Receipt D P Γ) (h : c.index = i) :
      (Executable.Schema.mk (left codec scalars P[i]) [] (right codec scalars P[i])).successors
        (provider fires) ((enc codec scalars).store (input D P Γ c)) =
      [(enc codec scalars).store (output D P Γ c)] := by
    subst i
    have replay := StructuralPrograms.plain_successors (provider fires) _ _ range
      (StructuralPrograms.assignment codec scalars c.assignment)
    simpa only [left,right,Compilation.RootRewritesOnTheStep.inst_appTerm,inst_lower,
      InferredRootPrograms.typedEncoding,enc,input,output] using replay
  constructor
  · intro hit
    split at hit
    next allow =>
      obtain ⟨c,mem,same,start,ok⟩ := (authorized_iff codec scalars D P Γ supply i x).mp allow
      refine ⟨c,mem,same,ok,start,?_⟩
      rw [← start,once c same] at hit
      exact (List.mem_singleton.mp hit).symm
    next => cases hit
  · rintro ⟨c,mem,same,ok,start,finish⟩
    have allow := (authorized_iff codec scalars D P Γ supply i x).mpr ⟨c,mem,same,start,ok⟩
    rw [if_pos allow,← start,once c same,← finish]
    exact .head _

/-- A fixed program with one proof-checking scalar condition per row. -/
def program := (List.finRange P.length).map (row codec scalars P)

/-- Exactness with respect to all successfully checked receipts offered
on that input. The matcher alone computes the output of each firing. -/
theorem program_exact (supply : Supply D P Γ)
    (ranged : ∀ i : Fin P.length, Executable.BoundBy [left codec scalars P[i]] (right codec scalars P[i]))
    (x y : Expr) :
    y ∈ Executable.successors (provider (authorized codec scalars D P Γ supply)) (program codec scalars P) x ↔
      ∃ i : Fin P.length, ∃ c ∈ supply i x, c.index = i ∧ c.arguments.check D = true ∧
        (enc codec scalars).store (input D P Γ c) = x ∧ (enc codec scalars).store (output D P Γ c) = y := by
  simp only [Executable.successors,program,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨r,⟨i,_,rfl⟩,h⟩
    exact ⟨i,(row_exact codec scalars D P Γ supply i (ranged i) x y).mp h⟩
  · rintro ⟨i,h⟩
    exact ⟨_,⟨i,List.mem_finRange i,rfl⟩,(row_exact codec scalars D P Γ supply i (ranged i) x y).mpr h⟩

/-- The exact answer criterion also governs one relational Transform
firing between the corresponding singleton bags. -/
theorem transform_firing (supply : Supply D P Γ)
    (ranged : ∀ i : Fin P.length, Executable.BoundBy [left codec scalars P[i]] (right codec scalars P[i]))
    (x y : Expr) :
    (∃ rule ∈ program codec scalars P, RelationStep (provider (authorized codec scalars D P Γ supply)).relates
        rule.rule {x} {y}) ↔
      ∃ i : Fin P.length, ∃ c ∈ supply i x, c.index = i ∧ c.arguments.check D = true ∧
        (enc codec scalars).store (input D P Γ c) = x ∧ (enc codec scalars).store (output D P Γ c) = y := by
  have ready : ∀ r ∈ program codec scalars P, Executable.Ready r.right [r.left] r.conditions := by
    intro r h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact guard_ready i _ _ (ranged i)
  exact (Executable.mem_program_successors _ _ ready x y).symm.trans
    (program_exact codec scalars D P Γ supply ranged x y)

/-- Typed source reflection of every answer on an encoded input. -/
theorem reflects (supply : Supply D P Γ)
    (ranged : ∀ i : Fin P.length, Executable.BoundBy [left codec scalars P[i]] (right codec scalars P[i]))
    (type s : Tm H 0) (y : Expr)
    (hit : y ∈ Executable.successors (provider (authorized codec scalars D P Γ supply)) (program codec scalars P)
      ((enc codec scalars).store (type,s))) :
    ∃ t, (enc codec scalars).store (type,t) = y ∧ InstanceAt R (fun r => r ∈ P) Γ type s t := by
  obtain ⟨_,c,_,_,ok,start,finish⟩ := (program_exact codec scalars D P Γ supply ranged _ _).mp hit
  obtain ⟨sortEq,termEq⟩ := Prod.mk.inj ((enc codec scalars).injective start)
  refine ⟨subst c.assignment P[c.index].right,?_,?_⟩
  · simpa only [output,sortEq] using finish
  · exact ⟨P[c.index],List.getElem_mem _,c.assignment,(c.arguments.sound D ok).2,termEq.symm,rfl,
      by rw [sortEq]; exact .refl _⟩

/-- Every typed instance at its own displayed source type can fire, with
a suitable finite supply of certificates. Neither the rules nor their
right sides depend on this supply. -/
theorem complete_at_principal (formed : FormationSensitive.ContextFormation R Γ)
    (ranged : ∀ i : Fin P.length, Executable.BoundBy [left codec scalars P[i]] (right codec scalars P[i]))
    (i : Fin P.length) (σ : Sub H P[i].arity 0) (typed : FormationSensitive.CtxMor R P[i].telescope Γ σ) :
    ∃ supply : Supply D P Γ,
      (enc codec scalars).store (subst σ P[i].leftType,subst σ P[i].right) ∈
        Executable.successors (provider (authorized codec scalars D P Γ supply)) (program codec scalars P)
          ((enc codec scalars).store (subst σ P[i].leftType,subst σ P[i].left)) := by
  obtain ⟨req,valid⟩ := FormationSensitiveChecking.SubstitutionRequest.complete D formed typed
  let c : Receipt D P Γ := ⟨i,σ,req,.refl (subst σ P[i].leftType)⟩
  let supply : Supply D P Γ := fun _ _ => [c]
  refine ⟨supply,(program_exact codec scalars D P Γ supply ranged _ _).mpr ?_⟩
  exact ⟨i,c,.head _,rfl,valid,rfl,rfl⟩

end Receipts

end Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralGuards
