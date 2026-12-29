module

public import Mettapedia.GSLT.Compilation.Correctness.Binding.ApplicationFormation
public import Mettapedia.GSLT.Compilation.Correctness.Binding.FormationDepth
public import Mettapedia.GSLT.Compilation.Correctness.DependentProposalReplay

/-!
# Formation of iterated unary applications

A closed constant and an endomorphism of its sort suffice for arbitrarily
long rows of an effective provider. No uniform bound on their depth is
needed. We derive the local bound from the term submitted for formation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentFormation.Standard (choices decoder)
open FormationSensitiveElaboration (synth check align)
open StructuralTypingReplay.TowerDecisions (headTarget)

structure Unary where
  sort : DeclName
  start : DeclName
  move : DeclName

namespace Unary

variable (u : Unary) {e : Entry}

def type : Term 0 := .const u.sort
def arrow : Term 0 := .pi (.const u.sort) (.const u.sort)

def term : Nat → Term 0
  | 0 => .const u.start
  | i+1 => .app (.const u.move) (term i)

def Registered (e : Entry) : Prop :=
  (rules e).constantType u.sort = some (.head (.sort Tower.zero)) ∧
  (rules e).constantType u.start = some u.type ∧
  (rules e).constantType u.move = some u.arrow

instance (e : Entry) : Decidable (u.Registered e) := by
  unfold Registered
  infer_instance

abbrev Code (n : Nat) := FormationSensitiveElaboration.Code Tower.Head decoder.Code n

abbrev base : Tower.Head := .sort Tower.zero
abbrev level := headTarget base
abbrev join : Tower.Head := .sort (.max Tower.zero Tower.zero)

def sortProof {n : Nat} : Code n := .const level .headType
def funProof : Code 0 := .const join (.piForm base base sortProof sortProof)

def proof : Nat → Code 0
  | 0 => .const base sortProof
  | i+1 => .appElim (.const u.sort) (.const u.sort) funProof (proof i)

theorem depth (i : Nat) : DependentFormation.depth (u.term i) = i+1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [term,DependentFormation.depth,ih,DependentFormation.depth]
    omega

private theorem normalize_const {n : Nat} (name : DeclName) (k : Nat) :
    choices.normalize k (.const name : Term n) = .const name := by
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

private theorem normalize_arrow (k : Nat) : choices.normalize k u.arrow = u.arrow := by
  cases k with
  | zero => rfl
  | succ k =>
    have h {n : Nat} := normalize_const (n := n) u.sort k
    unfold arrow
    change (StructuralConversionSearch.produce decoder.decode (fun _ => none) (k+1) _).term = _
    rw [StructuralConversionSearch.produce]
    simp only [choices] at h
    cases k <;> simp only [StructuralConversionSearch.finish,h]
    rfl

private theorem from_synth {i k : Nat} (enough : 0 < k)
    (yes : synth (rules e) choices k .nil (u.term i) = some ⟨u.type,u.proof i⟩) :
    check (rules e) choices (k+1) .nil (u.term i) u.type = some (u.proof i) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt enough)
  unfold type at *
  rw [check] <;> simp [normalize_const,yes,align]
  cases i <;> simp [term]

variable (h : u.Registered e)
include h

theorem synth_sort {n : Nat} (Γ : Context n) (k : Nat) :
    synth (rules e) choices (k+2) Γ (.const u.sort) = some ⟨.head base,sortProof⟩ := by
  rw [synth,h.1]
  simp only [bind,pure,Option.bind_some,synth]
  rfl

theorem synth_fun (k : Nat) :
    synth (rules e) choices (k+4) .nil (.const u.move) = some ⟨u.arrow,funProof⟩ := by
  rw [synth,h.2.2]
  simp only [bind,pure,Option.bind_some,arrow]
  rw [synth]
  simp only [u.synth_sort h]
  rfl

theorem synth_term (i k : Nat) (enough : 2*i+3 ≤ k) :
    synth (rules e) choices k .nil (u.term i) = some ⟨u.type,u.proof i⟩ := by
  induction i generalizing k with
  | zero =>
    obtain ⟨m,rfl⟩ : ∃ m, k = m+3 := ⟨k-3,by omega⟩
    rw [term,synth,h.2.1]
    simp only [bind,pure,Option.bind_some,type,u.synth_sort h]
    rfl
  | succ i ih =>
    obtain ⟨m,rfl⟩ : ∃ m, k = m+5 := ⟨k-5,by omega⟩
    have old := ih (m+3) (by omega)
    rw [term,synth,u.synth_fun h]
    case x_4 => simp
    simp only [bind,pure,Option.bind_some,normalize_arrow]
    have aligned : align (rules e) choices (m+4) .nil (.const u.move) u.arrow u.arrow funProof =
        some funProof := by rw [align] <;> simp [arrow]
    have arg := u.from_synth (by omega) old
    rw [aligned]
    unfold type at arg
    simp only [arrow,arg,Option.bind_some]
    rfl

theorem check_term (i k : Nat) (enough : 2*i+4 ≤ k) :
    check (rules e) choices k .nil (u.term i) u.type = some (u.proof i) := by
  obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
  exact u.from_synth (by omega) (u.synth_term h i m (by omega))

theorem verified (i : Nat) :
    Check.verify e (.field .nil (u.term i) u.type)
      (⟨.nil,u.proof i⟩ : DependentFormation.Standard.Evidence 0) := by
  induction i with
  | zero =>
    simp only [Check.verify,FormationSensitiveElaboration.replay,
      StructuralTypingReplay.checkJudgment,StructuralTypingReplay.checkContext,
      type,term,proof,sortProof,StructuralTypingReplay.check,h.2.1,h.1,
      liftClosed,rename,base,decide_true]
    rfl
  | succ i ih =>
    simp only [Check.verify,FormationSensitiveElaboration.replay,
      StructuralTypingReplay.checkJudgment,StructuralTypingReplay.checkContext,Bool.true_and] at *
    rw [term,proof,StructuralTypingReplay.check]
    unfold type at ih
    rw [ih]
    simp only [funProof,sortProof,StructuralTypingReplay.check,h.2.2,arrow,h.1,
      liftClosed,rename,base,type,inst0,subst,decide_true]
    rfl

theorem scope_typed (k : Nat) (enough : 2 ≤ k) :
    ∃ a, Check.propose e k (.scope (.snoc .nil u.type)) = some a ∧
      Check.verify e (.scope (.snoc .nil u.type)) a := by
  obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
  refine ⟨(StructuralTypingReplay.ContextCode.snoc .nil base sortProof : ScopeProof 1),?_,?_⟩
  · simp only [Check.propose,FormationSensitiveElaboration.context,type,u.synth_sort h]
    rfl
  · simp only [Check.verify,scopeCheck,StructuralTypingReplay.checkContext,
      type,sortProof,StructuralTypingReplay.check,h.1]
    rfl

theorem proposed (i k : Nat) (enough : 2*i+4 ≤ k) :
    ∃ a, Check.propose e k (.field .nil (u.term i) u.type) = some a ∧
      Check.verify e (.field .nil (u.term i) u.type) a ∧
      ApplicationFormation.field e k (.field .nil (u.term i) u.type) = some a := by
  have yes := u.check_term h i k enough
  refine ⟨(⟨.nil,u.proof i⟩ : DependentFormation.Standard.Evidence 0),?_,u.verified h i,?_⟩
  · have ok := u.verified h i
    simp only [Check.verify] at ok
    simp only [Check.propose,FormationSensitiveElaboration.elaborate,
      FormationSensitiveElaboration.context,yes,bind,Option.bind_some,ok,↓reduceIte]
    rfl
  · obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
    simp only [ApplicationFormation.field,ApplicationFormation.checkAt,yes]
    rfl

omit h in
theorem enough (i : Nat) (qs : List Check)
    (given : Check.field .nil (u.term i) u.type ∈ qs) :
    2*i+4 ≤ Motion.allowanceFor e qs := by
  have bound := Motion.includedDepth e given
  simp only [Motion.checkDepth,u.depth] at bound
  omega

/-- Only the three kinds of obligations generated at the empty context
in a chain of unary applications. -/
inductive Obligation : Check → Prop
  | empty : Obligation (.scope .nil)
  | carrier : Obligation (.scope (.snoc .nil u.type))
  | item (i : Nat) : Obligation (.field .nil (u.term i) u.type)

theorem supported (qs : List Check) (big : 2 ≤ Motion.allowanceFor e qs)
    (fits : ∀ q ∈ qs, u.Obligation q) :
    ∀ q ∈ qs, ∃ a, ApplicationFormation.field e (Motion.allowanceFor e qs) q = some a ∧
      Check.verify e q a := by
  intro q given
  cases fits q given with
  | empty => exact ⟨(StructuralTypingReplay.ContextCode.nil : ScopeProof 0),rfl,rfl⟩
  | carrier =>
    obtain ⟨p,hp,v⟩ := u.scope_typed h _ big
    exact ⟨p,hp,v⟩
  | item i =>
    obtain ⟨p,_,v,ok⟩ := u.proposed h i _ (u.enough i qs given)
    exact ⟨p,ok,v⟩

end Unary

/-- A list of successfully formed fields gives a single ordered formation
of the whole telescope. All positions, including repeated ones, are used. -/
theorem formation_of_fields {e : Entry} {k : Nat} {qs : List Check}
    (seen : ∀ q ∈ qs, ∃ a, ApplicationFormation.field e k q = some a ∧ Check.verify e q a) :
    ∃ p, ApplicationFormation.issue e k qs = some p ∧ replay e qs p := by
  suffices ready : ∃ p, ApplicationFormation.prepare e k qs = some p ∧
      ∀ i, Check.verify e (qs.get i) (p i) by
    obtain ⟨p,read,valid⟩ := ready
    have ok : replay e qs p := List.all_eq_true.mpr (fun i _ => valid i)
    refine ⟨p,?_,ok⟩
    simp [ApplicationFormation.issue,read,ok]
  induction qs with
  | nil => exact ⟨_,rfl,fun i => Fin.elim0 i⟩
  | cons q qs ih =>
    obtain ⟨x,yes,c⟩ := seen q List.mem_cons_self
    obtain ⟨xs,more,rest⟩ := ih (fun r pos => seen r (List.mem_cons_of_mem q pos))
    rw [ApplicationFormation.prepare,yes]
    simp only [bind,Option.bind_some,more,pure]
    refine ⟨_,rfl,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact c
    | succ i => exact rest i

#print axioms Unary.proposed
#print axioms formation_of_fields
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
