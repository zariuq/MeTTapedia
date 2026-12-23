module

public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Publication
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Environment

/-!
# The judgments a finite library supplies before universe instantiation

A schema lists its arity. An unfolding uses the formal levels of its
own constant, so the same instantiation works for an unfolding and a
registered equation. Permission and visibility are fixed before
discarding the source of the schema. Contextual inferences such as
projection and structure eta still require their own premises.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Revised

open Mettapedia.Languages.Lean.Spec
open Revision Revision.Theory
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)

inductive Schema where
  | declared (name : Name) (arity : Nat) (type : Expr)
  | equation (arity : Nat) (lhs rhs type : Expr)

/-- Compare names by their constructors so membership reduces in the kernel. -/
instance : DecidableEq Schema
  | .declared c n T,.declared d m A =>
    decidable_of_iff (nameEqB c d = true ∧ n = m ∧ T = A)
      (by rw [nameEqB_iff,Schema.declared.injEq])
  | .equation n l r T,.equation m x y A =>
    decidable_of_iff (n = m ∧ l = x ∧ r = y ∧ T = A) (by rw [Schema.equation.injEq])
  | .declared ..,.equation .. | .equation ..,.declared .. => isFalse (fun h => nomatch h)

namespace Library

def visible (lib : Library) (s : DefinitionSafety) : List ConstInfo :=
  (lib.entries.map ConstInfo.hideProof).filter fun ci =>
    decide (constAllowed s ci ∧ ci.type.LevelWF ci.uvars)

def delta (ci : ConstInfo) : Option Schema := do
  let v ← ci.deltaValue?
  guard (v.LevelWF ci.uvars)
  return .equation ci.uvars (.const ci.name (VLevel.params ci.uvars)) v ci.type

def exposed (lib : Library) (s : DefinitionSafety) : List Equation :=
  lib.laws.filter fun df => decide (eqAllowed s df ∧ df.lhs.LevelWF df.uvars ∧
    df.rhs.LevelWF df.uvars ∧ df.type.LevelWF df.uvars)

def schemas (lib : Library) (s : DefinitionSafety) : List Schema :=
  let cs := lib.visible s
  (cs.map fun c => .declared c.name c.uvars c.type) ++ cs.filterMap delta ++
    (lib.exposed s).map fun df => .equation df.uvars df.lhs df.rhs df.type

variable {p : AxiomPolicy} {t : Theory} {lib : Library} {ci : ConstInfo} {df : Equation}
  {c : Name} {s : DefinitionSafety} {U n : Nat} {l r A : Expr} {ls ms : List VLevel}
  {Γ : List LocalDecl}

theorem visible_iff (agree : lib.Exact t) (valid : Valid t) :
    ci ∈ lib.visible s ↔ t.visible.lookup ci.name = some ci ∧
      constAllowed s ci ∧ ci.type.LevelWF ci.uvars := by
  simp only [visible,List.mem_filter,List.mem_map,decide_eq_true_eq,
    Theory.visible,valid.revision,Revision.visible,Env.hideProofs,Option.map_eq_some_iff]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨entry,m,rfl⟩
    exact ⟨entry,agree.read.mpr ⟨m,by cases entry <;> rfl⟩,rfl⟩
  · rintro ⟨entry,h,rfl⟩
    exact ⟨entry,(agree.read.mp h).1,rfl⟩

theorem exposed_iff (agree : lib.Exact t) :
    df ∈ lib.exposed s ↔ t.equations df ∧ eqAllowed s df ∧ df.lhs.LevelWF df.uvars ∧
      df.rhs.LevelWF df.uvars ∧ df.type.LevelWF df.uvars := by
  simp only [exposed,List.mem_filter,decide_eq_true_eq,agree.enabled df]

theorem declared_iff :
    Schema.declared c n A ∈ lib.schemas s ↔
      ∃ ci ∈ lib.visible s, ci.name = c ∧ ci.uvars = n ∧ ci.type = A := by
  have none (x : ConstInfo) : delta x ≠ some (.declared c n A) := by
    unfold delta
    cases x.deltaValue? <;> simp [_root_.guard]
  simp [schemas,List.mem_filterMap,none]

theorem equation_iff :
    Schema.equation n l r A ∈ lib.schemas s ↔
      (∃ ci ∈ lib.visible s, ci.deltaValue? = some r ∧ r.LevelWF ci.uvars ∧
        ci.uvars = n ∧ Expr.const ci.name (VLevel.params ci.uvars) = l ∧ ci.type = A) ∨
      ∃ df ∈ lib.exposed s, df.uvars = n ∧ df.lhs = l ∧ df.rhs = r ∧ df.type = A := by
  have test (ci : ConstInfo) : delta ci = some (.equation n l r A) ↔
      ci.deltaValue? = some r ∧ r.LevelWF ci.uvars ∧
        ci.uvars = n ∧ Expr.const ci.name (VLevel.params ci.uvars) = l ∧ ci.type = A := by
    unfold delta
    cases ci.deltaValue? with
    | none => simp
    | some v =>
      by_cases good : v.LevelWF ci.uvars
      · simp [_root_.guard,good]
        constructor
        · rintro ⟨a,b,rfl,d⟩
          exact ⟨rfl,good,a,b,d⟩
        · rintro ⟨rfl,_,a,b,d⟩
          exact ⟨a,b,rfl,d⟩
      · simp [_root_.guard,good]
        rintro rfl
        exact fun h => absurd h good
  simp [schemas,List.mem_filterMap,test]

theorem declared_closed (built : Builds p t lib) (found : Schema.declared c n A ∈ lib.schemas s) :
    A.ClosedN 0 ∧ A.LevelWF n := by
  obtain ⟨history,agree⟩ := built.exact_library
  obtain ⟨ci,m,rfl,rfl,rfl⟩ := declared_iff.mp found
  obtain ⟨read,_,wf⟩ := (visible_iff agree history.valid).mp m
  exact ⟨history.valid.hidden.type_closed read,wf⟩

theorem equation_closed (built : Builds p t lib) (found : Schema.equation n l r A ∈ lib.schemas s) :
    l.ClosedN 0 ∧ r.ClosedN 0 ∧ A.ClosedN 0 ∧ l.LevelWF n ∧ r.LevelWF n ∧ A.LevelWF n := by
  obtain ⟨history,agree⟩ := built.exact_library
  have ok := history.valid
  rcases equation_iff.mp found with ⟨ci,m,v,w,rfl,rfl,rfl⟩ | ⟨df,m,rfl,rfl,rfl,rfl⟩
  · obtain ⟨read,_,wf⟩ := (visible_iff agree ok).mp m
    exact ⟨trivial,ok.hidden.value_closed read v,ok.hidden.type_closed read,
      fun _ h => VLevel.params_wf h,w,wf⟩
  · obtain ⟨law,_,levels⟩ := (exposed_iff agree).mp m
    obtain ⟨a,b,c⟩ := ok.hidden.eqn_closed law
    exact ⟨a,b,c,levels⟩

theorem constant_at (built : Builds p t lib) (found : Schema.declared c n A ∈ lib.schemas s)
    (left : ∀ l ∈ ls, l.WF U) (right : ∀ l ∈ ms, l.WF U)
    (arity : ls.length = n) (equal : List.Forall₂ (· ≈ ·) ls ms) :
    Revision.Derives t U s Γ (.const c ls) (.const c ms) (A.instL ls) := by
  obtain ⟨history,agree⟩ := built.exact_library
  obtain ⟨ci,m,rfl,rfl,rfl⟩ := declared_iff.mp found
  obtain ⟨read,allowed,wf⟩ := (visible_iff agree history.valid).mp m
  exact .constDF read allowed wf left right arity equal

theorem equation_at (built : Builds p t lib) (found : Schema.equation n l r A ∈ lib.schemas s)
    (levels : ∀ l ∈ ls, l.WF U) (arity : ls.length = n) :
    Revision.Derives t U s Γ (l.instL ls) (r.instL ls) (A.instL ls) := by
  obtain ⟨history,agree⟩ := built.exact_library
  rcases equation_iff.mp found with ⟨ci,m,v,w,rfl,rfl,rfl⟩ | ⟨df,m,rfl,rfl,rfl,rfl⟩
  · obtain ⟨read,allowed,wf⟩ := (visible_iff agree history.valid).mp m
    rw [Expr.instL,VLevel.inst_map_id arity]
    exact .delta read allowed v wf w levels arity
  · obtain ⟨law,allowed,a,b,c⟩ := (exposed_iff agree).mp m
    exact .extra law allowed a b c levels arity

open LeanExtendedLogicSource in
/-- The declarations before substitution supply the corresponding
inferences of the extended logic, including their level premises. -/
theorem constant_inference (built : Builds p t lib)
    (found : Schema.declared c n A ∈ lib.schemas s) (left : ls.length = n) (right : ms.length = n) :
    Added t.guard t.visible t.equations U s (List.zipWith levelJ ls ms)
      (eqJ (.const c ls) (.const c ms) (A.instL ls)) := by
  obtain ⟨history,agree⟩ := built.exact_library
  obtain ⟨ci,m,rfl,rfl,rfl⟩ := declared_iff.mp found
  obtain ⟨read,allowed,wf⟩ := (visible_iff agree history.valid).mp m
  exact .constant read allowed (history.valid.hidden.type_closed read) wf left right

open LeanExtendedLogicSource in
theorem equation_inference (built : Builds p t lib) (found : Schema.equation n l r A ∈ lib.schemas s)
    (arity : ls.length = n) :
    Added t.guard t.visible t.equations U s (ls.map fun u => levelJ u u)
      (eqJ (l.instL ls) (r.instL ls) (A.instL ls)) := by
  obtain ⟨history,agree⟩ := built.exact_library
  have closed := history.valid.hidden
  rcases equation_iff.mp found with ⟨ci,m,v,w,rfl,rfl,rfl⟩ | ⟨df,m,rfl,rfl,rfl,rfl⟩
  · obtain ⟨read,allowed,wf⟩ := (visible_iff agree history.valid).mp m
    rw [Expr.instL,VLevel.inst_map_id arity]
    exact .unfolding read allowed v (closed.type_closed read) (closed.value_closed read v) wf w arity
  · obtain ⟨law,allowed,a,b,c⟩ := (exposed_iff agree).mp m
    obtain ⟨x,y,z⟩ := closed.eqn_closed law
    exact .equation law allowed x y z a b c arity

end Library
end Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Revised
