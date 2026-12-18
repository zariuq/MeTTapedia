module

public import Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource
public import Mettapedia.Logic.TierZero.Adequacy.LeanHypotheticalSearch

/-!
# Executable search for the authored Lean logic

A goal determines both level lists of a constant comparison and both
arguments of a level comparison. An environment equation may have many
instances at the same goal. Search these fairly, alongside finite tables
for the authored rules. Every hit has a checked ordered call tree.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanLogicSearch

open Lean4Lean
open Mettapedia.TypeTheory.TelescopeJudgment
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open Mettapedia.OSLF.MeTTaIL.PatternEnumeration (initial covered)
open scoped Mettapedia.OSLF.MeTTaIL.PatternEnumeration
open LeanHypothetical LeanHypotheticalSearch.Candidates

attribute [local instance] LeanHypotheticalSearch.instEncodableValModel
  LeanHypotheticalSearch.instDecidableEqValModel

local instance : Encodable VLevel :=
  Encodable.ofLeftInverse universeTerm universeAt level_roundtrip

local instance : Encodable VExpr :=
  Encodable.ofLeftInverse term termAt term_roundtrip

local instance equationCode : Encodable VDefEq :=
  Encodable.ofLeftInverse (fun d => (d.uvars, d.lhs, d.rhs, d.type))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩) (fun _ => rfl)

abbrev Goal := InferenceSearch.Goal model leanDecls
abbrev InstanceAt (env : VEnv) (U : ℕ) (j : LJ) :=
  Σ o : EnvOp, {x : o.Data // o.Valid env U x j}

variable {env : VEnv} (closed : LeanCore.EnvClosed env) (U : ℕ)

def direct (j : LJ) : Option (InstanceAt env U j) :=
  match (j.2 : List LVal) with
  | [.level l, .level m] =>
    if h : l.WF U ∧ m.WF U ∧ l ≈ m ∧ j = levelJ l m then
      some ⟨.level, (l,m), h⟩
    else none
  | [.expr (.const c ls), .expr (.const _ ms), _] =>
    match hc : env.constants c with
    | none => none
    | some ci =>
      if h : ls.length = ci.uvars ∧ ms.length = ci.uvars ∧
          j = eqJ (.const c ls) (.const c ms) (ci.type.instL ls) then
        some ⟨.const c ci.uvars, (ci,ls,ms), hc, closed.constants c ci hc, rfl, h⟩
      else none
  | _ => none

abbrev EquationInstance := VDefEq × List VLevel

variable [DecidablePred env.defeqs]

def equation (j : LJ) (q : EquationInstance) : Option (InstanceAt env U j) :=
  let (d,ls) := q
  if h : env.defeqs d ∧ ls.length = d.uvars ∧
      j = eqJ (d.lhs.instL ls) (d.rhs.instL ls) (d.type.instL ls) then
    let cl := closed.defeqs d h.1
    some ⟨.defeq d.uvars, (d,ls), h.1, cl.1, cl.2.1, cl.2.2, rfl, h.2⟩
  else none

structure Hints where
  assignments : InferenceSearch.Propose model leanDecls := fun _ _ _ => []
  equations : Nat → Goal → List EquationInstance := fun _ _ => []

variable (hints : Hints)

def instances (n : ℕ) (p : Goal) : List (InstanceAt env U p.concl) :=
  (direct closed U p.concl).toList ++
    (hints.equations n p ++ initial EquationInstance n).filterMap (equation closed U p.concl)

include closed in
theorem offered (p : Goal) (r : InstanceAt env U p.concl) :
    ∃ n, ∀ b ≥ n, r ∈ instances closed U hints b p := by
  rcases p with ⟨vars,hyps,j⟩
  change InstanceAt env U j at r
  rcases r with ⟨o,x,h⟩
  cases o with
  | level =>
    obtain ⟨l,m⟩ := x
    obtain ⟨a,b,c,hj⟩ := h
    change j = _ at hj
    subst j
    refine ⟨0,fun _ _ => List.mem_append.mpr (.inl ?_)⟩
    simp [direct,levelJ,a,b,c]
    exact List.mem_singleton_self _
  | const c k =>
    obtain ⟨ci,ls,ms⟩ := x
    obtain ⟨hc,_,hk,hl,hm,hj⟩ := h
    change ci.uvars = k at hk
    change j = _ at hj
    subst hk hj
    refine ⟨0,fun _ _ => List.mem_append.mpr (.inl ?_)⟩
    simp only [direct,eqJ]
    split
    · rename_i hn; exact absurd (hn.symm.trans hc) (by simp)
    · rename_i ci' ho
      have he : ci' = ci := Option.some.inj (ho.symm.trans hc)
      subst he
      simp [hl,hm]
      exact List.mem_singleton_self _
  | defeq k =>
    obtain ⟨d,ls⟩ := x
    obtain ⟨hd,_,_,_,hk,hl,hj⟩ := h
    change d.uvars = k at hk
    change j = _ at hj
    subst hk hj
    refine ⟨Encodable.encode (d,ls),fun b le => List.mem_append.mpr (.inr ?_)⟩
    refine List.mem_filterMap.mpr ⟨(d,ls),List.mem_append.mpr (.inr (covered _ le)),?_⟩
    simp [equation,hd,hl]


variable (rules : List Inference)

abbrev callSignature (env : VEnv) (U : ℕ) (rules : List Inference) :=
  (LeanLogicSource.theory env U rules).signature weakening.wk

def layout (env : VEnv) (U : ℕ) (rules : List Inference) :=
  TelescopeCalls.layout weakening ((TelescopeCalls.Authored.order model leanDecls rules).sum
    (LeanHypotheticalCalls.envOrder env U))

def authored (p : Goal) :
    (InferenceSearch.source model leanDecls rules).Rule p → (callSignature env U rules).Rule p
  | .inl pos => .inl pos
  | .inr ⟨i,u⟩ => .inr ⟨.inl i,u⟩

def external (p : Goal) (v : InstanceAt env U p.concl) : (callSignature env U rules).Rule p :=
  .inr ⟨.inr v.1,v.2⟩

omit [DecidablePred env.defeqs] in
/-- The order on the authored part is unchanged when we add environment calls. -/
theorem questions (p : Goal) (r : (InferenceSearch.source model leanDecls rules).Rule p) :
    JudgmentSearch.questions (layout env U rules) (j := p) (authored U rules p r) =
    JudgmentSearch.questions (TelescopeCalls.Authored.compiled model leanDecls rules) (j := p) r := by
  rcases r with _ | ⟨i,u⟩ <;> rfl

def choices : JudgmentSearch.Choices (callSignature env U rules) :=
  fun n p =>
    let supplied := FiniteAssignments.supplement leanDecls hints.assignments
    (InferenceSearch.choose LeanHypotheticalSearch.tests leanDecls rules supplied n p).map
      (authored U rules p) ++ (instances closed U hints n p).map (external U rules p)

theorem covers : JudgmentSearch.CoversQuestions (layout env U rules) (choices closed U hints rules) := by
  intro p r
  have left (r : (InferenceSearch.source model leanDecls rules).Rule p) :
      ∃ s, JudgmentSearch.Offers (choices closed U hints rules) (j := p) s ∧
        JudgmentSearch.questions (layout env U rules) (j := p) s =
        JudgmentSearch.questions (layout env U rules) (j := p) (authored U rules p r) := by
    obtain ⟨s,⟨n,h⟩,eq⟩ := InferenceSearch.covers LeanHypotheticalSearch.tests leanDecls rules _
      (FiniteAssignments.supplement_enough LeanHypotheticalSearch.finitary leanDecls rules
        hints.assignments) p r
    refine ⟨authored U rules p s,⟨n,fun b hb => ?_⟩,?_⟩
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨s,h b hb,rfl⟩))
    · rw [questions,questions]
      exact eq
  rcases r with pos | ⟨i,u⟩
  · exact left (.inl pos)
  cases i with
  | inl i => exact left (.inr ⟨i,u⟩)
  | inr o =>
    obtain ⟨n,h⟩ := offered closed U hints p ⟨o,u⟩
    refine ⟨external U rules p ⟨o,u⟩,⟨n,fun b hb => ?_⟩,rfl⟩
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨⟨o,u⟩,h b hb,rfl⟩))


/-- The selected list is evaluated from the file. The proof prevents
an absent or ill-formed interface becoming an empty theory. -/
def sourceRules : List Inference :=
  (LeanLogicSource.rules? LeanLogicSource.source).get
    (by rw [LeanLogicSource.rules_read]; rfl)

theorem selected : LeanLogicSource.rules? LeanLogicSource.source = some sourceRules :=
  (Option.some_get _).symm

def trees (n : Nat) (p : Goal) :=
  JudgmentSearch.level (layout env U sourceRules) (choices closed U hints sourceRules) n p

theorem tree_sound {n : Nat} {p : Goal} {t} (mem : t ∈ trees closed U hints n p) :
    JudgmentCalls.returns (layout env U sourceRules) p t :=
  JudgmentSearch.sound (layout env U sourceRules) (choices closed U hints sourceRules) n p t mem

def search (p : Goal) : OpenTypingSearch.Test
    (LeanLogicSource.answers env U LeanLogicSource.source p) :=
  (JudgmentSearch.provable _ _ (covers closed U hints sourceRules) p).via (by
    rw [LeanLogicSource.answers_iff]
    constructor
    · exact fun d => ⟨_,selected,d⟩
    · rintro ⟨rs,h,d⟩
      rw [selected,Option.some.injEq] at h
      subst rs
      exact d)

/-- This computes finite approximations to typed equality. A miss at a
single budget has no negative interpretation. -/
def compare (Γ : List VExpr) (l r A : VExpr) : OpenTypingSearch.Test (env.IsDefEq U Γ l r A) :=
  (search closed U hints ⟨Γ.length,hyps Γ,eqJ l r A⟩).via
    (LeanLogicSource.transform_iff env U closed Γ l r A)

theorem found_iff (Γ : List VExpr) (l r A : VExpr) :
    (∃ n, (compare closed U hints Γ l r A).run n = true) ↔ env.IsDefEq U Γ l r A := by
  constructor
  · rintro ⟨n,h⟩
    exact (compare closed U hints Γ l r A).sound n h
  · intro h
    obtain ⟨n,ok⟩ := (compare closed U hints Γ l r A).complete h
    exact ⟨n,ok n le_rfl⟩

theorem eventually_iff (Γ : List VExpr) (l r A : VExpr) :
    (∃ n, ∀ b ≥ n, (compare closed U hints Γ l r A).run b = true) ↔ env.IsDefEq U Γ l r A := by
  constructor
  · rintro ⟨n,h⟩
    exact (compare closed U hints Γ l r A).sound n (h n le_rfl)
  · exact (compare closed U hints Γ l r A).complete

theorem no_free_lookup (depth : Nat) (x A : VExpr) (n : Nat) :
    (search closed U hints ⟨depth,[],lookupJ x A⟩).run n = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact LeanLogicSource.outside env U depth x A ((search closed U hints _).sound n h)

#print axioms tree_sound
#print axioms compare
#print axioms found_iff
#print axioms eventually_iff
#print axioms no_free_lookup

end Mettapedia.Logic.TierZero.Adequacy.LeanLogicSearch
