module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.CoreReflection

/-! Exact local correspondence at a chosen node and its supplied child
addresses, including repeated citations and an existing checked prefix. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleCore

open Mettapedia.Logic Mettapedia.Logic.TierZero Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory

theorem Projects.one_walk {fr : Frame} {label : String} {ps : List Tm} {goal : Tm}
    (step : Projects fr label ps goal) (hs before : List Tm) (kids : List Kid)
    (read : kids.mapM (lookupT hs before) = some ps) :
    runT (articleEnv 4) fr hs before [(label,kids)] = some (before ++ [goal]) := by
  obtain ⟨args,h⟩ := step
  cases he : articleEnv 4 label with
  | none => simp [presOf,he] at h
  | some ru =>
    have yes : ru.instance fr args = some (ps,goal) := by simpa only [presOf,he] using h
    have solution := solve_instance fr (article_rules_determined label ru he) yes
    simp only [runT,nodeStep,read,he,ruleStep_of_solve solution,instance_concl yes]

theorem projects_iff_walk_one (fr : Frame) (hs before : List Tm) (label : String)
    (kids : List Kid) (ps : List Tm) (goal : Tm)
    (read : kids.mapM (lookupT hs before) = some ps) :
    Projects fr label ps goal ↔
      runT (articleEnv 4) fr hs before [(label,kids)] = some (before ++ [goal]) := by
  let env := articleEnv 4
  let m := matcherOf env fr article_rules_determined
  let P := presOf env fr
  have observed : kids.mapM (lookup (P:=P) hs before) = some ps := by
    simpa only [← lookupT_eq env fr] using read
  constructor
  · intro step
    exact step.one_walk hs before kids read
  · intro walked
    cases solved : m.solve label ps with
    | none =>
      rw [runT_eq_replayImplicit _ _ article_rules_determined] at walked
      change ProofReconstruction.replayImplicit m hs before [(label,kids)] = _ at walked
      simp only [ProofReconstruction.replayImplicit,observed,solved] at walked
      cases walked
    | some args =>
      obtain ⟨required,out,inst,inputs⟩ := m.sound label ps args solved
      have same : required = ps := by simpa only [judgmentPremises_presOf] using inputs
      subst required
      have reference : Projects fr label ps out := ⟨args,inst⟩
      have e : out = goal := by
        simpa using (reference.one_walk hs before kids read).symm.trans walked
      exact e ▸ reference


/-- At these child addresses the actual one-node walk and typed OpenTheory
    inference have the same verdict for the externally pinned return. -/
theorem Instruction.walk_reflects (i : Instruction) (s : Sets) (fr : Frame) (shape : i.layout s)
    (sig : ArticleSignature) (candidate : Theorem)
    (leftNames : DBOver sig i.output.sequent.concl.term) (rightNames : DBOver sig candidate.sequent.concl.term)
    (leftHyps : ∀ t ∈ i.output.sequent.hyp, DBOver sig t.term)
    (rightHyps : ∀ t ∈ candidate.sequent.hyp, DBOver sig t.term)
    (represented : EncSet s.result candidate.sequent.hyp) (support : candidate.axioms = i.output.axioms)
    (hs before : List Tm) (kids : List Kid)
    (read : kids.mapM (lookupT hs before) = some (i.children s)) :
    runT (articleEnv 4) fr hs before [(i.label,kids)] =
      some (before ++ [assertion s.result (encCT candidate.sequent.concl)]) ↔
      PrimitiveStep (.core i.request) candidate :=
  (projects_iff_walk_one _ _ _ _ _ _ _ read).symm.trans
    (i.reflects s fr shape sig candidate leftNames rightNames leftHyps rightHyps represented support)

/-- A receipt with an independently proposed theorem must match the hypothesis
    encoding and the grant ledger as well as the actual returned board atom. -/
theorem Instruction.receipt_iff (i : Instruction) (s : Sets) (fr : Frame) (shape : i.layout s)
    (sig : ArticleSignature) (t : Theorem)
    (lc : DBOver sig i.output.sequent.concl.term) (rc : DBOver sig t.sequent.concl.term)
    (lh : ∀ a ∈ i.output.sequent.hyp, DBOver sig a.term) (rh : ∀ a ∈ t.sequent.hyp, DBOver sig a.term)
    (hs before : List Tm) (kids : List Kid) (read : kids.mapM (lookupT hs before) = some (i.children s)) :
    (runT (articleEnv 4) fr hs before [(i.label,kids)] = some (before ++ [assertion s.result (encCT t.sequent.concl)]) ∧
      EncSet s.result t.sequent.hyp ∧ t.axioms = i.output.axioms) ↔ PrimitiveStep (.core i.request) t := by
  constructor
  · rintro ⟨step,rep,ledger⟩
    exact (i.walk_reflects s fr shape sig t lc rc lh rh rep ledger hs before kids read).1 step
  · intro step
    have same := Option.some.inj (((checkPrimitive_eq_some_iff _ _).2 step).symm.trans
      ((checkPrimitive_eq_some_iff _ _).2 i.source))
    subst t
    obtain ⟨rep,step⟩ := i.kernel s fr shape
    exact ⟨step.one_walk hs before kids read,rep,rfl⟩

/-- The nonbinding source inference always has sufficient auxiliary set atoms.
    Only discharge looks at name coherence, when comparing hypotheses from
    two potentially different parents. -/
theorem Instruction.layout_exists (i : Instruction) (sig : ArticleSignature)
    (parents : ∀ t ∈ (PrimitiveRequest.core i.request).premises,
      DBOver sig t.sequent.concl.term ∧ ∀ x ∈ t.sequent.hyp, DBOver sig x.term) :
    ∃ s : Sets, i.layout s := by
  let set (g : Finset CanonicalTerm) := Classical.choose (encSet_exists g)
  have rep (g : Finset CanonicalTerm) : EncSet (set g) g := Classical.choose_spec (encSet_exists g)
  let empty := setT []
  cases i with
  | reflexive => exact ⟨⟨empty,empty,empty,empty,empty⟩,rfl⟩
  | assumption p _ => exact ⟨⟨empty,empty,empty,empty,set {p}⟩,rep _⟩
  | application a b | elimination a b =>
    exact ⟨⟨set a.sequent.hyp,set b.sequent.hyp,empty,empty,set _⟩,rep _,rep _,rep _⟩
  | discharge a b ha hb =>
    have ca := parents a (by simp [Instruction.request,PrimitiveRequest.premises])
    have cb := parents b (by simp [Instruction.request,PrimitiveRequest.premises])
    exact ⟨⟨set a.sequent.hyp,set b.sequent.hyp,set _,set _,set _⟩,rep _,rep _,rep _,rep _,rep _,
      fun x hx => encCT_injectiveOn sig (ca.2 x hx) cb.1,
      fun x hx => encCT_injectiveOn sig (cb.2 x hx) ca.1⟩

/-- Every typed nonbinding source instruction can be issued by the real walk
    as a single named firing on its ordered operand block. -/
theorem Instruction.issue_one (i : Instruction) (sig : ArticleSignature) (fr : Frame)
    (parents : ∀ t ∈ (PrimitiveRequest.core i.request).premises,
      DBOver sig t.sequent.concl.term ∧ ∀ x ∈ t.sequent.hyp, DBOver sig x.term) :
    ∃ (s : Sets) (kids : List Kid), i.layout s ∧ EncSet s.result i.output.sequent.hyp ∧
      runT (articleEnv 4) fr (i.children s) [] [(i.label,kids)] =
        some [assertion s.result (encCT i.output.sequent.concl)] := by
  obtain ⟨s,shape⟩ := i.layout_exists sig parents
  obtain ⟨rep,step⟩ := i.kernel s fr shape
  let kids := (List.range (i.children s).length).map Kid.hyp
  have read : kids.mapM (lookupT (i.children s) []) = some (i.children s) := by cases i <;> rfl
  exact ⟨s,kids,shape,rep,step.one_walk _ [] kids read⟩

/-- A source primitive either imports a grant admitted by the receiver, or
    issues a single LogicalFramework atom using the matching nonbinding instruction. -/
inductive Publication (policy : AxiomPolicy) (fr : Frame) : CoreRequest → Theorem → Prop where
  | grant (sq : Sequent) (out : Theorem) (g : Tm) (permitted : policy sq) (support : out.axioms = {sq})
      (hyps : EncSet g out.sequent.hyp) (imported : lookupT [assertion g (encCT sq.concl)] [] (.hyp 0) =
        some (assertion g (encCT out.sequent.concl))) : Publication policy fr (.axiom sq) out
  | issue (i : Instruction) (s : Sets) (kids : List Kid) (layout : i.layout s)
      (hypotheses : EncSet s.result i.output.sequent.hyp)
      (issued : runT (articleEnv 4) fr (i.children s) [] [(i.label,kids)] =
        some [assertion s.result (encCT i.output.sequent.concl)]) : Publication policy fr i.request i.output

private theorem publication_of_instruction (i : Instruction) {out : Theorem} (fr : Frame) (sig : ArticleSignature)
    (p : AxiomPolicy) (source : PrimitiveStep (.core i.request) out)
    (names : ∀ t ∈ (PrimitiveRequest.core i.request).premises,
      DBOver sig t.sequent.concl.term ∧ ∀ x ∈ t.sequent.hyp, DBOver sig x.term) :
    Publication p fr i.request out := by
  have same := Option.some.inj (((checkPrimitive_eq_some_iff _ _).2 source).symm.trans
    ((checkPrimitive_eq_some_iff _ _).2 i.source))
  subst out
  obtain ⟨s,kids,layout,rep,issued⟩ := i.issue_one sig fr names
  exact .issue i s kids layout rep issued

/-- Compile a received policy-qualified OpenTheory CoreRequest. The witnesses
    for binding-free instructions come from the source derivation. No matcher
    solution, instruction decomposition or auxiliary set atoms are inputs. -/
theorem publication_of_source (req : CoreRequest) (out : Theorem) (fr : Frame) (sig : ArticleSignature)
    (policy : AxiomPolicy) (source : PolicyQualifiedPrimitiveStep policy (.core req) out)
    (derivations : ∀ t ∈ (PrimitiveRequest.core req).premises, Derives (PolicyPrimitiveRule policy) t)
    (names : ∀ t ∈ (PrimitiveRequest.core req).premises,
      DBOver sig t.sequent.concl.term ∧ ∀ x ∈ t.sequent.hyp, DBOver sig x.term) : Publication policy fr req out := by
  obtain ⟨allowed,step⟩ := source
  have core : CoreStep req out := by rcases step with ⟨e⟩; cases e with | core e => exact ⟨e⟩
  cases req with
  | «axiom» sq =>
    obtain ⟨_,ledger,hs,root⟩ := (axiomSemantics_iff_coreStep _ _).2 core
    obtain ⟨g,rep⟩ := encSet_exists sq.hyp
    exact .grant sq out g allowed ledger (hs ▸ rep) (by rw [root]; rfl)
  | «assume» t =>
    obtain ⟨hb,_⟩ := (assumeSemantics_iff_coreStep _ _).2 core
    exact publication_of_instruction (.assumption t hb) fr sig policy step names
  | refl t => exact publication_of_instruction (.reflexive t) fr sig policy step names
  | app a b =>
    obtain ⟨f,g,x,y,_,_,_,fg,xy,⟨dom,cod,ft,dt,_⟩,_⟩ := (appSemantics_iff_coreStep _ _ _).2 core
    have fn := Ty.eq_function_of_destFunction? ft
    exact publication_of_instruction (.application a b f g x y cod fg xy (dt ▸ fn)) fr sig policy step names
  | eqMp a b =>
    obtain ⟨left,q,view,rfl,_⟩ := (eqMpSemantics_iff_coreStep _ _ _).2 core
    have bBoolean := (derives_isBool (derivations b (by simp [PrimitiveRequest.premises]))).1
    exact publication_of_instruction (.elimination a b q view bBoolean) fr sig policy step names
  | deductAntisym a b =>
    have aBoolean := (derives_isBool (derivations a (by simp [PrimitiveRequest.premises]))).1
    have bBoolean := (derives_isBool (derivations b (by simp [PrimitiveRequest.premises]))).1
    exact publication_of_instruction (.discharge a b aBoolean bBoolean) fr sig policy step names

end Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleCore

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleCore.Controls

open Mettapedia.Logic Mettapedia.Logic.TierZero Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory

def p : CanonicalTerm := .free ⟨Name.global "p",Ty.bool⟩
def atom : Tm := encCT p
def one : Tm := setT [atom]
def zero : Tm := setT []
def fr : Frame := ⟨0,[]⟩
def dataAtoms : List Tm := [typing atom boolT, givenTm one, givenTm zero]

/-- The same theorem occurrence discharges both deductAntisym premises. The
    EQ_MP consumes the resulting equality and the still-resident assumption. -/
def firstSteps : List (String × List Kid) :=
  [("hol:ASSUME",[.hyp 0,.hyp 1]),
   ("hol:DEDUCT_ANTISYM_RULE",[.node 0,.node 0,.hyp 2,.hyp 2,.hyp 2])]

theorem repeated_parents_check :
    runT (articleEnv 4) fr dataAtoms [] (firstSteps ++ [("hol:EQ_MP",[.node 1,.node 0,.hyp 1])]) =
      some [assertion one atom,assertion zero (eqT boolT atom atom),assertion one atom] := by decide

theorem wrong_hypotheses_refused :
    runT (articleEnv 4) fr dataAtoms [] (firstSteps ++ [("hol:EQ_MP",[.node 1,.node 0,.hyp 2])]) = none := by decide

theorem wrong_premise_order_refused :
    runT (articleEnv 4) fr dataAtoms [] (firstSteps ++ [("hol:EQ_MP",[.node 0,.node 1,.hyp 1])]) = none := by decide

def assumption : Theorem := Theorem.emptyResult {p} p
def tag : Sequent := ⟨{p},p⟩
def marked : Theorem := Theorem.axiomResult tag ⟨rfl,by intro y hy; have same : y = p := Finset.mem_singleton.mp hy; subst y; rfl⟩

theorem identical_sequent_different_grant :
    assumption.sequent = marked.sequent ∧ PrimitiveStep (.core (.assume p)) assumption ∧
      ¬ PrimitiveStep (.core (.assume p)) marked := by
  refine ⟨rfl,(Instruction.assumption p rfl).source,?_⟩
  rintro ⟨h⟩
  cases h with
  | core h =>
    cases h with
    | «assume» _ h =>
      have bad : ({tag} : Finset Sequent) = ∅ := h.1
      simp at bad

/-- The issued atom really matches the registered theorem's sequent. Checking
    its independent grant ledger still refuses that candidate as an ASSUME. -/
theorem matching_atom_wrong_support_refused :
    runT (articleEnv 4) fr dataAtoms [] [("hol:ASSUME",[.hyp 0,.hyp 1])] =
      some [assertion one (encCT marked.sequent.concl)] ∧
    marked.axioms ≠ assumption.axioms := by
  constructor
  · decide
  · simp [marked,assumption,Theorem.axiomResult,Theorem.emptyResult]

theorem denied_grant_refused :
    ¬ PolicyQualifiedPrimitiveStep emptyAxiomPolicy (.core (.axiom tag)) marked :=
  fun allowed => allowed.1

end Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleCore.Controls
