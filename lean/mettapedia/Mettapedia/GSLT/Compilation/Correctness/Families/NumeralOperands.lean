module

public import Mettapedia.GSLT.Compilation.Correctness.Binding.UnaryFormation
public import Mettapedia.GSLT.Compilation.Correctness.Families.EffectiveArrows

/-!
# Reading closed operands of a growing provider

A finite inspection of the selected theory finds the declarations used
by the table generator. Even when a constructor was re-exported its
application goes through the original telescope and the current name. A
constructor may not have the name of the evaluation operator.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.GrowingTable

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open DependentJudgments
open IndCompiler.Contextual

variable {ν : Names} {T : Motion.Theory}

/-- A constructor stands for itself in a pattern. -/
def plain (head : String) : Bool := Pattern.literalHead head = head ∧ head ≠ Pattern.evalHead

structure Vocabulary (ν : Names) (T : Motion.Theory) where
  a : DeclName
  z : ConstructorNames.Interpretation
  s : ConstructorNames.Interpretation
  nat : SourceOperands.sortName T ν.sort = some (.const a)
  zero : constructor T.entry ν.zero = some z
  succ : constructor T.entry ν.succ = some s
  plain₀ : plain ν.zero
  plain₁ : plain ν.succ
  scalar₀ : SourceOperands.carrier T ν.zero = none
  scalar₁ : SourceOperands.carrier T ν.succ = none
  empty : z.before.arity = 0
  single : s.before.arity = 1
  slot : slotTypeAt s.before.arguments 0 = some (.const a)
  registered : (Unary.mk a z.name s.name).Registered T.entry

def inspect (ν : Names) (t : Motion.Theory) : Option (Vocabulary ν t) :=
  match ty : SourceOperands.sortName t ν.sort, zf : constructor t.entry ν.zero,
      sf : constructor t.entry ν.succ with
  | some (.const a), some z, some s =>
    if h : (plain ν.zero ∧ plain ν.succ) ∧
        SourceOperands.carrier t ν.zero = none ∧ SourceOperands.carrier t ν.succ = none ∧
        z.before.arity = 0 ∧ s.before.arity = 1 ∧ slotTypeAt s.before.arguments 0 = some (.const a) ∧
        (Unary.mk a z.name s.name).Registered t.entry then
      some ⟨a,z,s,ty,zf,sf,h.1.1,h.1.2,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
        h.2.2.2.2.2.2⟩
    else none
  | _,_,_ => none

def pattern (ν : Names) : Nat → Pattern
  | 0 => .apply ν.zero []
  | i+1 => .apply ν.succ [pattern ν i]

theorem closed_at (i : Nat) : (pattern ν i).isGroundAt 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [pattern,Pattern.isGroundAt,Pattern.isGroundListAt] using ih

theorem scalar (i : Nat) : Blocks.width (pattern ν i) = none := by cases i <;> rfl

private theorem nullary {i : ConstructorNames.Interpretation} (empty : i.before.arity = 0) :
    ∃ σ : Assignment i.before.arity 0, DependentJudgments.vector i.before.arity [] = some σ ∧
      ConstructorNames.apply i σ = .const i.name ∧ slots i.before.arguments .nil σ = [.scope .nil] := by
  obtain ⟨x,n,⟨k,Γ,a⟩,⟨l,Δ,b⟩,d⟩ := i
  have len : k = l := Fin.equiv_iff_eq.mp ⟨d.slots⟩
  change k = 0 at empty
  subst k; subst l
  exact ⟨_,rfl,rfl,rfl⟩

private theorem unary {i : ConstructorNames.Interpretation} {a : DeclName} (single : i.before.arity = 1)
    (slot : slotTypeAt i.before.arguments 0 = some (.const a)) (v : Term 0) :
    ∃ σ : Assignment i.before.arity 0, DependentJudgments.vector i.before.arity [v] = some σ ∧
      ConstructorNames.apply i σ = .app (.const i.name) v ∧
      slots i.before.arguments .nil σ = [.scope .nil,.field .nil v (.const a)] := by
  obtain ⟨x,n,⟨k,Γ,A⟩,⟨l,Δ,b⟩,d⟩ := i
  have len : k = l := Fin.equiv_iff_eq.mp ⟨d.slots⟩
  change k = 1 at single
  subst k; subst l
  cases Γ with
  | snoc prior t =>
    cases prior
    have eq : t = .const a := Option.some.inj slot
    subst t
    let σ : Assignment 1 0 := fun _ => v
    exact ⟨σ,(DependentJudgments.vector_iff _ _).mpr rfl,rfl,rfl⟩

namespace Vocabulary

variable (b : Vocabulary ν T)

def u : Unary := ⟨b.a,b.z.name,b.s.name⟩
def fields : Nat → List Check
  | 0 => [.scope .nil]
  | i+1 => [.scope .nil,.field .nil (b.u.term i) b.u.type]

include b in
theorem quoted₀ : Pattern.literalHead ν.zero = ν.zero := (of_decide_eq_true b.plain₀).1

include b in
theorem quoted₁ : Pattern.literalHead ν.succ = ν.succ := (of_decide_eq_true b.plain₁).1

theorem head_zero : readHead T.entry ν.zero (n := 0) [] = some (b.u.term 0) := by
  obtain ⟨σ,w,app,_⟩ := nullary b.empty
  simp only [readHead,b.zero,w,bind,pure,Option.bind_some,app]
  rfl

theorem head_succ (i : Nat) : readHead T.entry ν.succ [b.u.term i] = some (b.u.term (i+1)) := by
  obtain ⟨σ,w,app,_⟩ := unary b.single b.slot (b.u.term i)
  simp only [readHead,b.succ,w,bind,pure,Option.bind_some,app]
  rfl

theorem operand (i : Nat) :
    SourceOperands.value T 0 [] (numeral ν i) = .ok (pattern ν i,b.u.term i) := by
  induction i with
  | zero =>
    rw [numeral,text,SourceOperands.value]
    simp only [SourceOperands.values,bind,pure,Except.bind,Except.pure,
      List.map_nil,List.any_nil,b.quoted₀,b.scalar₀,b.head_zero,pattern]
    rfl
  | succ i ih =>
    rw [numeral,text,SourceOperands.value]
    simp only [SourceOperands.values,ih,bind,pure,Except.bind,Except.pure,
      List.map_cons,List.map_nil,List.any_cons,List.any_nil,scalar,b.quoted₁,b.scalar₁,b.head_succ,
      pattern]
    rfl

theorem object (i : Nat) :
    Objects.read T.entry .nil (pattern ν i) b.u.type = some (b.u.term i,b.fields i) := by
  have z : (ν.zero = Pattern.evalHead) = False := eq_false (of_decide_eq_true b.plain₀).2
  have s : (ν.succ = Pattern.evalHead) = False := eq_false (of_decide_eq_true b.plain₁).2
  induction i with
  | zero =>
    obtain ⟨σ,w,app,checks⟩ := nullary b.empty
    simp only [pattern,Objects.read,Objects.head,z,ite_false,b.zero,Objects.application,readTelescope,
      w,bind,pure,Option.bind_some,app,checks]
    rfl
  | succ i ih =>
    have plain := Objects.same_value T.entry .nil (pattern ν i) b.u.type
    rw [ih] at plain
    have read : expression T.entry (fun _ => none) (pattern ν i) = some (b.u.term i) := by
      cases i <;> exact plain.symm
    obtain ⟨σ,w,app,checks⟩ := unary b.single b.slot (b.u.term i)
    simp only [pattern,Objects.read,Objects.head,s,ite_false,b.succ,Objects.application,
      readTelescope,expressionAt_of_none _ read,w,bind,pure,Option.bind_some,app,checks]
    rfl

/-- The selected sort, argument fields and result are formed together. -/
theorem admissible (i : Nat) :
    ∃ h, Objects.admitWith T.entry .nil (pattern ν i) b.u.type
      (fun qs => ApplicationFormation.issue T.entry (Motion.allowanceFor T.entry qs) qs) = some h ∧
      h.value = b.u.term i := by
  let qs := Objects.requirements .nil b.u.type (b.u.term i) (b.fields i)
  have last : Check.field .nil (b.u.term i) b.u.type ∈ qs := by
    simp [qs,Objects.requirements,Motion.Endpoint.requirements]
  have fits : ∀ q ∈ qs, b.u.Obligation q := by
    simp only [qs,Objects.requirements,Motion.Endpoint.requirements,List.mem_append,
      List.mem_cons,List.not_mem_nil,or_false]
    rintro q (arg|rfl|rfl)
    · cases i with
      | zero => cases List.mem_singleton.mp arg; exact .empty
      | succ i =>
        rcases List.mem_cons.mp arg with rfl | arg
        · exact .empty
        · cases List.mem_singleton.mp arg; exact .item i
    · exact .carrier
    · exact .item i
  have bound := b.u.enough (e := T.entry) i qs last
  obtain ⟨p,ready,checked⟩ :=
    formation_of_fields (b.u.supported b.registered qs (by omega) fits)
  unfold Objects.admitWith
  split
  · split
    · rename_i eq
      rw [b.object] at eq
      contradiction
    · rename_i y checks eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans (b.object i)))
      simp only [qs] at ready checked
      simp only [ready,bind,Option.bind_some,checked,↓reduceDIte]
      exact ⟨_,rfl,rfl⟩
  · exact False.elim (by apply_assumption; exact closed_at i)

theorem endpoint (i : Nat) :
    SourceOperands.endpoint T .nil [] b.u.type (numeral ν i) =
      .ok (pattern ν i,⟨b.u.type,b.u.term i⟩) := by
  obtain ⟨p,h,eq⟩ := b.admissible i
  simp only [SourceOperands.endpoint,b.operand,bind,Except.bind,h,eq,↓reduceIte]
  rfl

theorem tuple (i : Nat) :
    SourceInstallation.tuple T [b.u.type] (row ν i) = .ok [b.u.term i] := by
  simp [row,SourceInstallation.tuple,List.mapM_cons,b.endpoint,bind,pure,Except.bind,Except.pure]

theorem typed (i : Nat) :
    Service.wellTyped T.entry [b.u.type] [b.u.term i] := by
  let q := Check.field .nil (b.u.term i) b.u.type
  have bound := b.u.enough (e := T.entry) i [q] List.mem_cons_self
  obtain ⟨p,ok,seen,_⟩ := b.u.proposed b.registered i _ bound
  change (true && (propose T.entry (Motion.allowanceFor T.entry [q]) [q]).isSome) = true
  rw [propose_pointwise]
  simp only [q,List.all_cons,List.all_nil,ok,Option.any,seen,Bool.and_self]

#print axioms endpoint
#print axioms typed

end Vocabulary
end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.GrowingTable
