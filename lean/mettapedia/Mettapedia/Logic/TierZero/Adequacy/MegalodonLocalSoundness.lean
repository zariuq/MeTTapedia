module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLazyLocal
public import Mettapedia.Languages.Megalodon.KernelSemanticSoundness
public import Mettapedia.Languages.Megalodon.IndexedReachabilityGuard

/-! Connect finite composition of proof-free local instructions to model truth
in theories reachable by the repaired Megalodon admission relation. Protection
of source terms is checked at the instruction where each term enters. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLocalSoundness

open Mettapedia.Logic
open Mettapedia.Languages.Megalodon.IndexedReachabilityGuard (Checks negative_excludes_reach)
open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Languages.Megalodon.KernelModel
open Mettapedia.Languages.Megalodon.KernelSemanticSoundness
open MegalodonLazyLocal

def operandProtected : Op → Bool
  | .termApp m | .proofLam m => tmProt m
  | _ => true

def ProtectedRule (env : TermEnv) (kt : KnownTrie) (parents : List Judgment) (j : Judgment) : Prop :=
  ∃ op, operandProtected op = true ∧ Step env kt op parents j

private theorem unary {R : List Judgment → Judgment → Prop} {a j}
    (h : R [a] j) (parent : Derives R a) : Derives R j :=
  .node [a] j h (fun _ m => List.mem_singleton.mp m ▸ parent)

private theorem binary {R : List Judgment → Judgment → Prop} {a b j}
    (h : R [a,b] j) (one : Derives R a) (two : Derives R b) : Derives R j :=
  .node [a,b] j h (by
    intro x m
    rcases List.mem_cons.mp m with eq | tail
    · exact eq ▸ one
    · exact List.mem_singleton.mp tail ▸ two)

private theorem compile {env kt c p q} (tree : PfLazy env kt c p q) (safe : pfProt p = true) :
    Derives (ProtectedRule env kt) ⟨c,q⟩ := by
  induction tree with
  | hyp h => exact .node [] _ ⟨_,rfl,.hyp h⟩ (by simp)
  | known h => exact .node [] _ ⟨_,rfl,.known h⟩ (by simp)
  | termApp _ head typed inst ih =>
    obtain ⟨parent,arg⟩ := Bool.and_eq_true_iff.mp safe
    exact unary ⟨.termApp _,arg,.termApp head typed inst⟩ (ih parent)
  | proofApp _ head _ conv ihf iha =>
    obtain ⟨f,a⟩ := Bool.and_eq_true_iff.mp safe
    exact binary ⟨_,rfl,.proofApp head conv⟩ (ihf f) (iha a)
  | termLam plain shift _ ih => exact unary ⟨_,rfl,.termLam plain shift⟩ (ih safe)
  | proofLam typed _ ih =>
    obtain ⟨source,parent⟩ := Bool.and_eq_true_iff.mp safe
    exact unary ⟨.proofLam _,source,.proofLam typed⟩ (ih parent)
  | typeApp plain _ head inst ih => exact unary ⟨_,rfl,.typeApp plain head inst⟩ (ih safe)
  | typeLam _ ih => exact unary ⟨_,rfl,.typeLam⟩ (ih safe)

private theorem reconstruct {env kt j} (derived : Derives (ProtectedRule env kt) j) :
    ∃ p, pfProt p = true ∧ Represents env kt p j := by
  induction derived with
  | node ps j rule _ ih =>
    obtain ⟨op,guard,step⟩ := rule
    cases step with
    | hyp h => exact ⟨_,rfl,.hyp h⟩
    | known h => exact ⟨_,rfl,.known h⟩
    | termApp head typed inst =>
      obtain ⟨_,p,h⟩ := ih _ (List.mem_cons_self ..)
      exact ⟨.termApp _ _,Bool.and_eq_true_iff.mpr ⟨p,guard⟩,.termApp h head typed inst⟩
    | proofApp head conv =>
      obtain ⟨_,f,hf⟩ := ih _ (List.mem_cons_self ..)
      obtain ⟨_,a,ha⟩ := ih _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact ⟨.proofApp _ _,Bool.and_eq_true_iff.mpr ⟨f,a⟩,.proofApp hf head ha conv⟩
    | termLam plain shift =>
      obtain ⟨_,p,h⟩ := ih _ (List.mem_cons_self ..)
      exact ⟨.termLam _ _,p,.termLam plain shift h⟩
    | proofLam typed =>
      obtain ⟨_,p,h⟩ := ih _ (List.mem_cons_self ..)
      exact ⟨.proofLam _ _,Bool.and_eq_true_iff.mpr ⟨guard,p⟩,.proofLam typed h⟩
    | typeApp plain head inst =>
      obtain ⟨_,p,h⟩ := ih _ (List.mem_cons_self ..)
      exact ⟨.typeApp _ _,p,.typeApp plain h head inst⟩
    | typeLam =>
      obtain ⟨_,p,h⟩ := ih _ (List.mem_cons_self ..)
      exact ⟨.typeLam _,p,.typeLam h⟩

/-- Acceptance has no proof-tree input. The final claim is checked against
the closed local judgment under conversion in the receiving theory. -/
def Accepts (env : TermEnv) (kt : KnownTrie) (claim : Tm) : Prop :=
  tmProt claim = true ∧ TmIsPropEnv env .z .nil claim ∧
    ∃ q, Derives (ProtectedRule env kt) ⟨.ctx .z .nil .nil,q⟩ ∧ ConvLazy env.tt q claim .t

theorem accepts_iff (env : TermEnv) (kt : KnownTrie) (p : Tm) :
    Accepts env kt p ↔ ∃ e, ThmCheckLazy env kt p e := by
  constructor
  · rintro ⟨safe,typed,q,tree,conv⟩
    obtain ⟨e,good,valid⟩ := reconstruct tree
    exact ⟨e,safe,good,typed,q,valid,conv⟩
  · rintro ⟨e,safe,good,typed,q,tree,conv⟩
    exact ⟨safe,typed,q,compile tree good,conv⟩

universe w

theorem accepted_true {ps rs T} (prims : PrimsClosed ps) (history : FullReachableThy ps rs T)
    (I : EnvInterpretation.{w} T.te) {p : Tm} (ok : Accepts T.te T.kt.erase p) :
    let inv := fullReachableThy_invariants prims history
    let model := buildModel inv.1 inv.2.2.1 I
    AxiomsAndOpenHolesHold T.te inv.1 model T.kt → PropHolds T.te inv.1 model p ok.1 ok.2.1 := by
  obtain ⟨proof,checked⟩ := (accepts_iff ..).mp ok
  exact kernel_semantic_soundness prims history I checked

theorem false_unreachable {ps rs T} (prims : PrimsClosed ps) (history : FullReachableThy ps rs T)
    (sealedTheory : NoAxiomsOrOpenHoles T.kt) : ¬ Accepts T.te T.kt.erase falseStmt := by
  intro bad
  exact kernel_not_provable_falsity prims history sealedTheory ((accepts_iff ..).mp bad)

/-- Two local inference steps establish a closed identity without any grant.
This also applies when the antecedent is falsity. -/
theorem identity_from_local_steps (env : TermEnv) (kt : KnownTrie) (p : Tm)
    (safe : tmProt p = true) (typed : TmInferEnv env .z .nil p .prop) :
    Accepts env kt (.imp p p) := by
  have hyp : Derives (ProtectedRule env kt) ⟨.ctx .z .nil (.cons p .nil),p⟩ :=
    .node [] _ ⟨.hyp .z,rfl,.hyp .z⟩ (by simp)
  have same : TmEq (.imp p p) (.imp p p) .t := tmEq_iff.mpr (by simp)
  exact ⟨Bool.and_eq_true_iff.mpr ⟨safe,safe⟩,.imp (.imp typed typed),
    .imp p p, unary ⟨.proofLam p,safe,.proofLam typed⟩ hyp, .mk same .eq⟩

theorem false_implies_false (env : TermEnv) (kt : KnownTrie) :
    Accepts env kt (.imp falseStmt falseStmt) :=
  identity_from_local_steps _ _ _ rfl (.all .prop (.db .z))

/-- The state the indexed realization row returns, with the concrete trie
produced by its put premise. The known ledger is carried through. -/
def realizedState (T : FullIdxThy) (result : TermTrie) : FullIdxThy :=
  { T with te := { T.te with tt := result }, nseq := .s T.nseq }

/-- The indexed walk's negative result discharges the nonreachability
premise of model admission. Content identity is an additional receiver
restriction; logical consistency holds even without that restriction. -/
theorem checked_realization {T : FullIdxThy} {n : Name} {a : Tp} {b : Tm} {tt' : TermTrie}
    (parameter : TtGet T.te.tt n (.param a)) (wellType : TpPoly .z a .t)
    (protectedBody : tmProt b = true) (normal : TmNf b b) (typed : TmInferEnv T.te .z .nil b a)
    (checked : Checks T.te.tt n b .f) (put : TtPut T.te.tt n (.defn a b) T.nseq tt') :
    FullAdmitStep T (realizedState T tt') := by
  have found := (ttGet_iff.mp parameter).symm
  have used : ¬ FullFreshTerm T n := by
    intro fresh
    have impossible := found.symm.trans fresh.2
    contradiction
  rw [ttPut_iff.mp put]
  exact .admitDefRealizeAcyclic used found wellType protectedBody normal typed
    (negative_excludes_reach checked)

theorem false_unreachable_after_checked_realization {ps rs T n a b tt'}
    (prims : PrimsClosed ps) (history : FullReachableThy ps rs T) (clear : NoAxiomsOrOpenHoles T.kt)
    (parameter : TtGet T.te.tt n (.param a)) (wellType : TpPoly .z a .t)
    (protectedBody : tmProt b = true) (normal : TmNf b b) (typed : TmInferEnv T.te .z .nil b a)
    (checked : Checks T.te.tt n b .f) (put : TtPut T.te.tt n (.defn a b) T.nseq tt') :
    ¬ Accepts (realizedState T tt').te (realizedState T tt').kt.erase falseStmt :=
  false_unreachable prims (.step history (checked_realization parameter wellType protectedBody normal typed checked put)) clear


end Mettapedia.Logic.TierZero.Adequacy.MegalodonLocalSoundness
