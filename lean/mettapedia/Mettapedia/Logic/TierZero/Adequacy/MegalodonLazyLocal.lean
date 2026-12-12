module

public import Mettapedia.Languages.Megalodon.RuleModuleLazyConv
public import Mettapedia.Logic.Derivation

/-! Local licensing for the eight `pf.lazy` rules of MegalodonKernel.module.
Each premise supplies its checked context and source-form proposition. The
nonrecursive part of a rule consists of the same typing, lookup, weak-head,
conversion, shift and instantiation judgments used by the rule module. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLazyLocal

open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv

structure Judgment where
  context : Ctx
  prop : Tm
  deriving DecidableEq, Repr

inductive Op where
  | hyp (index : UNat) | known (name : Name)
  | termApp (arg : Tm) | proofApp | termLam (domain : Tp)
  | proofLam (assumption : Tm) | typeApp (arg : Tp) | typeLam
  deriving DecidableEq, Repr

def split : Pf → Op × List Pf
  | .hyp i => (.hyp i, [])
  | .known n => (.known n, [])
  | .termApp e m => (.termApp m, [e])
  | .proofApp e f => (.proofApp, [e,f])
  | .termLam a e => (.termLam a, [e])
  | .proofLam p e => (.proofLam p, [e])
  | .typeApp e a => (.typeApp a, [e])
  | .typeLam e => (.typeLam, [e])

/-- No proof syntax occurs in this judgment. The ordered premise list comes
from the issuing store. In particular PROOF-APP tests conversion of the
actual second premise to the domain exposed by the first premise. -/
inductive Step (env : TermEnv) (kt : KnownTrie) : Op → List Judgment → Judgment → Prop
  | hyp : TmsNth hs i h → Step env kt (.hyp i) [] ⟨.ctx d ts hs,h⟩
  | known : KtGet kt n (.known p) → Step env kt (.known n) [] ⟨c,p⟩
  | termApp : WhnfHead env.tt pe (.all a b) → TmInferEnv env d ts m a → TmInst .z m b r →
      Step env kt (.termApp m) [⟨.ctx d ts hs,pe⟩] ⟨.ctx d ts hs,r⟩
  | proofApp : WhnfHead env.tt pe (.imp p q) → ConvLazy env.tt pf p .t →
      Step env kt .proofApp [⟨c,pe⟩,⟨c,pf⟩] ⟨c,q⟩
  | termLam : TpPlain d a .t → TmsShift1 hs hs2 →
      Step env kt (.termLam a) [⟨.ctx d (.cons a ts) hs2,b⟩] ⟨.ctx d ts hs,.all a b⟩
  | proofLam : TmInferEnv env d ts p .prop →
      Step env kt (.proofLam p) [⟨.ctx d ts (.cons p hs),q⟩] ⟨.ctx d ts hs,.imp p q⟩
  | typeApp : TpPlain d a .t → WhnfHead env.tt pe (.tall b) → TmTInst .z a b r →
      Step env kt (.typeApp a) [⟨.ctx d ts hs,pe⟩] ⟨.ctx d ts hs,r⟩
  | typeLam :
      Step env kt .typeLam [⟨.ctx (.s d) .nil .nil,q⟩] ⟨.ctx d .nil .nil,.typeAll q⟩

abbrev Represents (env : TermEnv) (kt : KnownTrie) (p : Pf) (j : Judgment) :=
  PfLazy env kt j.context p j.prop

private theorem exposes {env kt c p q} (issued : PfLazy env kt c p q) :
    ∃ parents, Step env kt (split p).1 parents ⟨c,q⟩ ∧
      List.Forall₂ (Represents env kt) (split p).2 parents := by
  cases issued with
  | hyp lookup => exact ⟨[], .hyp lookup, .nil⟩
  | known lookup => exact ⟨[], .known lookup, .nil⟩
  | termApp e head typed inst => exact ⟨_, .termApp head typed inst, .cons e .nil⟩
  | proofApp e head f conv => exact ⟨_, .proofApp head conv, .cons e (.cons f .nil)⟩
  | termLam plain shifted e => exact ⟨_, .termLam plain shifted, .cons e .nil⟩
  | proofLam typed e => exact ⟨_, .proofLam typed, .cons e .nil⟩
  | typeApp plain e head inst => exact ⟨_, .typeApp plain head inst, .cons e .nil⟩
  | typeLam e => exact ⟨_, .typeLam, .cons e .nil⟩

/-- Keeping the exact source proof as the observation makes the two
directions sensitive to binder scope, operand order and repeated occurrences. -/
theorem local_iff {env kt c p q} :
    PfLazy env kt c p q ↔ ∃ parents, Step env kt (split p).1 parents ⟨c,q⟩ ∧
      List.Forall₂ (Represents env kt) (split p).2 parents := by
  constructor
  · exact exposes
  · rintro ⟨parents,step,children⟩
    cases p <;> simp only [split] at step children <;> cases step
    all_goals try simp only [List.forall₂_cons] at children
    all_goals first
      | exact .hyp (by assumption)
      | exact .known (by assumption)
      | exact .termApp children.1 (by assumption) (by assumption) (by assumption)
      | exact .proofApp children.1 (by assumption) children.2.1 (by assumption)
      | exact .termLam (by assumption) (by assumption) children.1
      | exact .proofLam (by assumption) children.1
      | exact .typeApp (by assumption) children.1 (by assumption) (by assumption)
      | exact .typeLam children.1

abbrev Rule (env : TermEnv) (kt : KnownTrie) (parents : List Judgment) (j : Judgment) :=
  ∃ op, Step env kt op parents j

open Mettapedia.Logic

private theorem closeOne {env kt op a j}
    (step : Step env kt op [a] j) (parent : Derives (Rule env kt) a) : Derives (Rule env kt) j :=
  .node [a] j ⟨op,step⟩ (fun _ h => List.mem_singleton.mp h ▸ parent)

private theorem closeTwo {env kt op a b j} (step : Step env kt op [a,b] j)
    (left : Derives (Rule env kt) a) (right : Derives (Rule env kt) b) : Derives (Rule env kt) j :=
  .node [a,b] j ⟨op,step⟩ (by
    intro x h
    rcases List.mem_cons.mp h with same | tail
    · exact same ▸ left
    · exact List.mem_singleton.mp tail ▸ right)

private theorem compile {env kt c p q} (given : PfLazy env kt c p q) :
    Derives (Rule env kt) ⟨c,q⟩ := by
  induction given with
  | hyp h => exact .node [] _ ⟨_,.hyp h⟩ (by simp)
  | known h => exact .node [] _ ⟨_,.known h⟩ (by simp)
  | termApp _ head typed inst ih => exact closeOne (.termApp head typed inst) ih
  | proofApp _ head _ conv ihf iha => exact closeTwo (.proofApp head conv) ihf iha
  | termLam plain shift _ ih => exact closeOne (.termLam plain shift) ih
  | proofLam typed _ ih => exact closeOne (.proofLam typed) ih
  | typeApp plain _ head inst ih => exact closeOne (.typeApp plain head inst) ih
  | typeLam _ ih => exact closeOne .typeLam ih

private theorem compose {env kt op ps j} (step : Step env kt op ps j)
    (parents : ∀ a ∈ ps, ∃ p, Represents env kt p a) :
    ∃ p, Represents env kt p j := by
  cases step with
  | hyp h => exact ⟨_,.hyp h⟩
  | known k => exact ⟨_,.known k⟩
  | termApp head typed inst =>
    obtain ⟨p,h⟩ := parents _ (List.mem_cons_self ..)
    exact ⟨_,.termApp h head typed inst⟩
  | proofApp head conv =>
    obtain ⟨p,f⟩ := parents _ (List.mem_cons_self ..)
    obtain ⟨q,a⟩ := parents _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact ⟨_,.proofApp f head a conv⟩
  | termLam plain shift =>
    obtain ⟨p,h⟩ := parents _ (List.mem_cons_self ..)
    exact ⟨_,.termLam plain shift h⟩
  | proofLam typed =>
    obtain ⟨p,h⟩ := parents _ (List.mem_cons_self ..)
    exact ⟨_,.proofLam typed h⟩
  | typeApp plain head inst =>
    obtain ⟨p,h⟩ := parents _ (List.mem_cons_self ..)
    exact ⟨_,.typeApp plain h head inst⟩
  | typeLam =>
    obtain ⟨p,h⟩ := parents _ (List.mem_cons_self ..)
    exact ⟨_,.typeLam h⟩

/-- At fixed term and known environments, finite composition of the local
rules and the authored lazy proof system have the same derivable judgments. -/
theorem derives_iff_lazy (env : TermEnv) (kt : KnownTrie) (j : Judgment) :
    Derives (Rule env kt) j ↔ ∃ p, PfLazy env kt j.context p j.prop := by
  constructor
  · intro derived
    induction derived with
    | node ps j rule _ ih =>
      obtain ⟨op,step⟩ := rule
      exact compose step ih
  · rintro ⟨p,h⟩
    exact compile h

/-- Checking a closed theorem retains the claim and proof protection tests,
proposition formation, and conversion to the requested conclusion. Only the
recursive proof inference is factored through already-issued child judgments. -/
theorem closed_theorem_iff (env : TermEnv) (kt : KnownTrie) (claim : Tm) (proof : Pf) :
    ThmCheckLazy env kt claim proof ↔
      tmProt claim = true ∧ pfProt proof = true ∧ TmIsPropEnv env .z .nil claim ∧
      ∃ (q : Tm) (parents : List Judgment),
        Step env kt (split proof).1 parents ⟨.ctx .z .nil .nil,q⟩ ∧
        List.Forall₂ (Represents env kt) (split proof).2 parents ∧ ConvLazy env.tt q claim .t := by
  constructor
  · rintro ⟨safeClaim,safeProof,typed,q,tree,conversion⟩
    obtain ⟨parents,step,children⟩ := local_iff.mp tree
    exact ⟨safeClaim,safeProof,typed,q,parents,step,children,conversion⟩
  · rintro ⟨safeClaim,safeProof,typed,q,parents,step,children,conversion⟩
    exact ⟨safeClaim,safeProof,typed,q,local_iff.mpr ⟨parents,step,children⟩,conversion⟩


theorem current_hypothesis (env : TermEnv) (kt : KnownTrie) (p : Tm) :
    Derives (Rule env kt) ⟨.ctx .z .nil (.cons p .nil),p⟩ :=
  (derives_iff_lazy ..).2 ⟨.hyp .z,.hyp .z⟩

theorem absent_hypothesis (env : TermEnv) (kt : KnownTrie) (p : Tm) :
    ¬ Step env kt (.hyp .z) [] ⟨.ctx .z .nil .nil,p⟩ := by
  intro step
  cases step with | hyp lookup => cases lookup

theorem type_binder_requires_empty_locals {env kt d ts hs p parents}
    (used : Step env kt .typeLam parents ⟨.ctx d ts hs,.typeAll p⟩) :
    ts = .nil ∧ hs = .nil := by cases used; exact ⟨rfl,rfl⟩

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLazyLocal
