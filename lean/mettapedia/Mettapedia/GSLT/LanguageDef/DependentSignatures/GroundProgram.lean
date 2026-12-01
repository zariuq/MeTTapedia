import Mettapedia.GSLT.LanguageDef.DependentSignatures.Hosting
import Mettapedia.GSLT.Compilation.Uniform.DemandTransformation

/-! # Materializing a verified finite supply as ground Transform rules

Each checked pair contributes a literal rule with an empty guard list.
An invalid receipt contributes no rule. The executable interpreter returns
the same outputs in the same order, including repeated outputs, as checking
the supply at query time.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.GroundProgram
open Mettapedia.GSLT.Compilation.OSLFReferenceOnTheStep (Encoding)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (toTerm inst_toTerm)
open RuleSyntax.ComputedConditions
open Executable (findAssignment Satisfies)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

def rule (l r : Expr) : Executable.Schema := ⟨toTerm l, [], toTerm r⟩

private theorem ground_matches (l : Expr) : ∃ θ, findAssignment [(toTerm l,l)] = some θ := by
  apply Executable.findAssignment_complete (assignment := fun _ => l)
  intro pair mem
  obtain rfl := List.mem_singleton.mp mem
  exact inst_toTerm _ _

theorem successors_rule (B : Executable.Builtins) (l r x : Expr) :
    (rule l r).successors B x = if x = l then [r] else [] := by
  by_cases same : x = l
  · subst x
    obtain ⟨θ, ok⟩ := ground_matches l
    simp [rule, Executable.Schema.successors, Executable.returns, ok, inst_toTerm]
  · have miss : findAssignment [(toTerm l,x)] = none := by
      cases h : findAssignment [(toTerm l,x)] with
      | none => rfl
      | some θ =>
        have hit := Executable.findAssignment_sound h (toTerm l,x) (.head _)
        exact (same (by simpa [inst_toTerm] using hit.symm)).elim
    simp [rule, Executable.Schema.successors, Executable.returns, miss, same]

variable {State Cert : Type}

def emit (E : Encoding State) (check : Cert → Option (State × State)) (pool : List Cert) : List Executable.Schema :=
  pool.filterMap fun c => (check c).map (fun p => rule (E.store p.1) (E.store p.2))

theorem same_successors [DecidableEq State] (E : Encoding State)
    (check : Cert → Option (State × State)) (pool : List Cert) (B : Executable.Builtins) (x : State) :
    Executable.successors B (emit E check pool) (E.store x) = (Hosting.frontier check pool x).map E.store := by
  induction pool with
  | nil => rfl
  | cons c cs ih =>
    cases h : check c with
    | none =>
      simpa [emit, Hosting.frontier, h, Executable.successors] using ih
    | some pair =>
      obtain ⟨l,r⟩ := pair
      change ((emit E check (c::cs)).flatMap (fun s => s.successors B (E.store x))) = _
      simp only [emit, List.filterMap_cons, h, Option.map_some, List.flatMap_cons, successors_rule]
      change (if E.store x = E.store l then [E.store r] else []) ++
        Executable.successors B (emit E check cs) (E.store x) = _
      rw [ih]
      by_cases same : x = l
      · subst l; simp [Hosting.frontier,h]
      · have ne : E.store x ≠ E.store l := fun eq => same (E.injective eq)
        simp [Hosting.frontier,h,same,ne]

theorem paths_iff [DecidableEq State] (E : Encoding State) (check : Cert → Option (State × State))
    (pool : List Cert) (B : Executable.Builtins) (x y : State) :
    (Hosting.listed check pool).MultiStep x y ↔
      Relation.ReflTransGen (fun s t => t ∈ Executable.successors B (emit E check pool) s)
        (E.store x) (E.store y) := by
  constructor
  · intro path
    refine @GSLT.MultiStep.rec (Hosting.listed check pool) (fun a b _ =>
      Relation.ReflTransGen (fun s t => t ∈ Executable.successors B (emit E check pool) s)
        (E.store a) (E.store b)) (fun _ => .refl) ?_ x y path
    intro a b c edge _ tail
    apply tail.head
    have h : E.store b ∈ (Hosting.frontier check pool a).map E.store :=
      List.mem_map.mpr ⟨b,(Hosting.mem_frontier check pool a b).mpr edge,rfl⟩
    exact (same_successors E check pool B a).symm ▸ h
  · intro path
    have decodePath {z : Expr} (p : Relation.ReflTransGen
        (fun s t => t ∈ Executable.successors B (emit E check pool) s) (E.store x) z) :
        ∃ w, E.store w = z ∧ (Hosting.listed check pool).MultiStep x w := by
      induction p with
      | refl => exact ⟨x,rfl,.refl _⟩
      | tail _ edge ih =>
        obtain ⟨u,rfl,first⟩ := ih
        rw [same_successors] at edge
        obtain ⟨v,mem,rfl⟩ := List.mem_map.mp edge
        have single : (Hosting.listed check pool).MultiStep u v :=
          .step ((Hosting.mem_frontier check pool u v).mp mem) (.refl _)
        exact ⟨v,rfl,Compilation.Uniform.DemandTransformation.multiStep_trans first single⟩
    obtain ⟨w,same,result⟩ := decodePath path
    exact E.injective same ▸ result

variable {H : Type} {R : Rules H} {n : Nat} [DecidableEq H] [DecidableRel R.headTyping]
variable [DecidablePred R.isUniverse] [∀ u v w, Decidable (R.join u v w)]
variable [DecidableRel R.cumulative] [DecidableRel R.headEq]

/-- Replaying a checked ground program at an encoded state is independent
of the runtime's builtin environment. Every source move has a finite such
program and each returned row reflects the particular original move. -/
theorem emitted_step_iff (D : StructuralConversionCode.RootDecoder R.computation)
    (E P : List (Schema H)) {Γ : Ctx H n} (formed : FormationSensitive.ContextFormation R Γ)
    (A x y : Tm H n) (encoding : Encoding (Tm H n)) (B : Executable.Builtins) :
    (modulo R (fun e => e ∈ E) (fun p => p ∈ P) Γ A).Step x y ↔
      ∃ pool : List (Receipts.Move D E P Γ), encoding.store y ∈ Executable.successors B
        (emit encoding (Receipts.Move.endpoints D A) pool) (encoding.store x) := by
  rw [Receipts.move_iff D E P formed]
  constructor
  · rintro ⟨c,h⟩
    refine ⟨[c],?_⟩
    rw [same_successors]
    exact List.mem_map.mpr ⟨y,(Hosting.mem_frontier _ _ _ _).mpr ⟨c,.head _,h⟩,rfl⟩
  · rintro ⟨cs,member⟩
    rw [same_successors] at member
    obtain ⟨z,listed,eq⟩ := List.mem_map.mp member
    obtain rfl := encoding.injective eq
    obtain ⟨c,_,ok⟩ := (Hosting.mem_frontier _ _ _ _).mp listed
    exact ⟨c,ok⟩

/-- A finite typed source run has a finite materialized Transform program.
Conversely, every path in any such program starting from an encoded term
decodes throughout and reflects a source run with the same endpoints. -/
theorem emitted_reach_iff (D : StructuralConversionCode.RootDecoder R.computation)
    (E P : List (Schema H)) {Γ : Ctx H n} (A : Tm H n) (formed : Formed R Γ A)
    (eqs : ∀ e ∈ E, e.Qualified R) (rules : ∀ p ∈ P, p.Qualified R)
    (encoding : Encoding (Tm H n)) (B : Executable.Builtins)
    (x y : (fiber R (fun e => e ∈ E) (fun p => p ∈ P) Γ A).Term) :
    (fiber R (fun e => e ∈ E) (fun p => p ∈ P) Γ A).MultiStep x y ↔
      ∃ pool : List (Receipts.Move D E P Γ),
        Relation.ReflTransGen (fun s t => t ∈ Executable.successors B
          (emit encoding (Receipts.Move.endpoints D A) pool) s) (encoding.store x.val) (encoding.store y.val) := by
  refine (fiber_reach_iff R (fun e => e ∈ E) (fun p => p ∈ P) Γ A eqs rules formed x y).trans ?_
  obtain ⟨_,_,formedType⟩ := formed
  refine (Hosting.finite_receipts (S := modulo R (fun e => e ∈ E) (fun p => p ∈ P) Γ A)
    (Receipts.Move.endpoints D A) (Receipts.move_iff D E P formedType.context A) x.val y.val).trans ?_
  exact exists_congr fun pool => paths_iff encoding (Receipts.Move.endpoints D A) pool B x.val y.val

end Mettapedia.GSLT.LanguageDef.DependentSignatures.GroundProgram
