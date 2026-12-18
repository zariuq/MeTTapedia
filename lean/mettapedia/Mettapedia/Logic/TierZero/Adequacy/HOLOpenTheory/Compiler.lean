module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.BindingGeneral
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Core
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Typing
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Meaning

/-! Composition of finite ordinary data citations, authorized source grants,
and the fixed logical rules of an owner-installed HOL table. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.Compilation
open Mettapedia.Logic.TierZero Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory

noncomputable def hypList (sq : Sequent) := sq.hyp.toList
noncomputable def hypValue (sq : Sequent) := setT ((hypList sq).map encCT)
noncomputable def grantAtom (sq : Sequent) := jd "hol.thm" [hypValue sq,encCT sq.concl]

theorem represents_list {xs : List CanonicalTerm} {H : Finset CanonicalTerm}
    (mem : ∀ t, t ∈ xs ↔ t ∈ H) : EncSet (setT (xs.map encCT)) H := by
  refine ⟨_,setMembers_setT _,?_⟩
  simp only [List.mem_map, mem, implies_true]

def Base (owner : Env String) (fr : Frame) (grants : List Sequent) (j : Tm) : Prop :=
  ∃ data : List Tm, Derivable (presOf owner fr) (grants.map grantAtom ++ data.map givenTm) j

theorem Base.literal (owner : Env String) (fr : Frame) (grants : List Sequent) (t : Tm) :
    Base owner fr grants (givenTm t) := ⟨[t],.hyp (by simp)⟩

theorem Base.grant {owner : Env String} {fr : Frame} {grants : List Sequent} {sq : Sequent}
    (h : sq ∈ grants) : Base owner fr grants (grantAtom sq) :=
  ⟨[],.hyp (List.mem_append_left _ (List.mem_map.mpr ⟨sq,h,rfl⟩))⟩

theorem Base.pool {owner : Env String} {fr : Frame} {grants : List Sequent} :
    ∀ js : List Tm, (∀ j ∈ js, Base owner fr grants j) →
      ∃ data : List Tm, ∀ j ∈ js, Derivable (presOf owner fr) (grants.map grantAtom ++ data.map givenTm) j
  | [],_ => ⟨[],by simp⟩
  | j :: js,h => by
    obtain ⟨first,hf⟩ := h j (by simp)
    obtain ⟨more,hm⟩ := Base.pool js (fun x hx => h x (by simp [hx]))
    refine ⟨first ++ more,?_⟩
    intro x hmem
    rcases List.mem_cons.mp hmem with rfl | m
    · apply ArticleTyping.mono _ hf
      intro x hx; simp only [List.map_append,List.mem_append] at hx ⊢; tauto
    · apply ArticleTyping.mono _ (hm x m)
      intro x hx; simp only [List.map_append,List.mem_append] at hx ⊢; tauto

theorem Base.issue {owner : Env String} {fr : Frame} {grants : List Sequent} {ru : Rule} {name : String}
    {args ps : List Tm} {j : Tm} (lookup : owner name = some ru)
    (instance_ok : ru.instance fr args = some (ps,j)) (inputs : ∀ x ∈ ps, Base owner fr grants x) :
    Base owner fr grants j := by
  obtain ⟨data,ready⟩ := Base.pool ps inputs
  exact ⟨data,.rule (r := name) (a := args) (by simpa only [presOf,lookup] using instance_ok)
    (fun x h _ => ready x h)⟩

/-- Only names in the fixed HOL basis are shared with the article prototype.
Owner-specific formation can be stricter than its historical table. -/
def HasBasis (owner : Env String) := ∀ n r, envOf holRules n = some r → owner n = some r

theorem Base.project {owner : Env String} {fr : Frame} {grants : List Sequent} {ru : Rule}
    {name : String} {ps : List Tm} {j : Tm} (basis : HasBasis owner) (mem : envOf holRules name = some ru)
    (registered : articleEnv 4 name = some ru) (h : ArticleCore.Projects fr name ps j)
    (ready : ∀ x ∈ ps, Base owner fr grants x) : Base owner fr grants j := by
  obtain ⟨args,h⟩ := h
  have actual : ru.instance fr args = some (ps,j) := by simpa only [presOf,registered] using h
  exact Base.issue (basis name ru mem) actual ready

/-- The locally smaller lists carried between primitive steps always consist
of original source hypotheses; a later ABS or substitution can reuse them. -/
def Result (owner : Env String) (fr : Frame) (grants : List Sequent) (out : Theorem) : Prop :=
  ∃ hs : List CanonicalTerm, (∀ t, t ∈ hs ↔ t ∈ out.sequent.hyp) ∧
    Base owner fr grants (jd "hol.thm" [setT (hs.map encCT),encCT out.sequent.concl])

theorem runs_eq_on {src dst : Env String} (fr : Frame) (hs : List Tm) :
    ∀ (instructions : List (String × List Kid)) (acc : List Tm),
      (∀ r ∈ instructions, src r.1 = dst r.1) → runT src fr hs acc instructions = runT dst fr hs acc instructions
  | [],_,_ => rfl
  | (n,ks) :: instructions,acc,agree => by
    have eq : src n = dst n := agree (n,ks) (by simp)
    have equal : nodeStep src fr (lookupT hs acc) n ks = nodeStep dst fr (lookupT hs acc) n ks := by simp [nodeStep,eq]
    simp only [runT,equal]
    cases nodeStep dst fr (lookupT hs acc) n ks with
    | none => rfl
    | some j => exact runs_eq_on fr hs instructions _ (fun r hr => agree r (by simp [hr]))

theorem replaceHyps {P : Presentation} {hs ks : List P.J} {j : P.J}
    (d : Derivable P hs j) (ready : ∀ x ∈ hs, Derivable P ks x) : Derivable P ks j := by
  induction d with
  | hyp h => exact ready _ h
  | rule h _ ih => exact .rule h ih

/-- Discharge a fixed local proof from checked instructions using ordinary data
and derived operands. Only the names occurring in those instructions are compared. -/
theorem Base.block {owner : Env String} (det : EnvDetermined owner) {fr : Frame} {grants : List Sequent}
    {ps : List Tm} {goal : Tm} (instructions : List (String × List Kid)) (root : Kid)
    (reads : ∀ r ∈ instructions, articleEnv 4 r.1 = owner r.1)
    (proof : ProofReconstruction.checkImplicit (matcherOf (articleEnv 4) fr article_rules_determined) ps instructions root goal = true)
    (inputs : ∀ x ∈ ps, Base owner fr grants x) : Base owner fr grants goal := by
  rw [Claim.checkImplicit_eq_runT] at proof
  rw [runs_eq_on fr ps instructions [] reads] at proof
  have hp : ProofReconstruction.checkImplicit (matcherOf owner fr det) ps instructions root goal = true := by
    rw [Claim.checkImplicit_eq_runT]
    exact proof
  have deriv := ProofReconstruction.checkImplicit_sound _ hp
  obtain ⟨data,ready⟩ := Base.pool ps inputs
  exact ⟨data,replaceHyps deriv ready⟩

theorem Result.walk {owner : Env String} {fr : Frame} {grants : List Sequent} {out : Theorem}
    (det : EnvDetermined owner) (res : Result owner fr grants out) :
    ∃ (hs : List CanonicalTerm) (data : List Tm) (instructions : List (String × List Kid)) (root : Kid) (done : List Tm),
      (∀ t, t ∈ hs ↔ t ∈ out.sequent.hyp) ∧
      runT owner fr (grants.map grantAtom ++ data.map givenTm) [] instructions = some done ∧
      lookupT (grants.map grantAtom ++ data.map givenTm) done root =
        some (jd "hol.thm" [setT (hs.map encCT),encCT out.sequent.concl]) := by
  obtain ⟨hs,hm,data,d⟩ := res
  obtain ⟨instructions,root,accepted⟩ := (accepts_iff_derivable _ _ det _ _).mpr d
  rw [Claim.checkImplicit_eq_runT] at accepted
  cases h : runT owner fr (grants.map grantAtom ++ data.map givenTm) [] instructions with
  | none => simp [h] at accepted
  | some done => exact ⟨hs,data,instructions,root,done,hm,h,by simpa [h] using accepted⟩

end Mettapedia.Logic.TierZero.Adequacy.HOL.Compilation

/-! Local compilation of the six OpenTheory core requests. The owner supplies
formation for input terms on the declared syntax fragment. Sets introduced
by a logical rule are ordinary data. -/
namespace Mettapedia.Logic.TierZero.Adequacy.HOL.Compilation
open Mettapedia.Logic.TierZero Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory
open ArticleCore (assertion typing)

def ClosedSequent (sig : ArticleSignature) (s : Sequent) : Prop :=
  DBOver sig s.concl.term ∧ ∀ x ∈ s.hyp, DBOver sig x.term

/-- Only deduction's two membership erasures use reflection at existing
hypotheses and thus need faithful opened names in the core fragment. -/
def CoreOperands (sig : ArticleSignature) (tmOK : CanonicalTerm → Prop) : CoreRequest → Prop
  | .axiom _ | .app .. | .eqMp .. => True
  | .assume t | .refl t => tmOK t
  | .deductAntisym a b => ClosedSequent sig a.sequent ∧ ClosedSequent sig b.sequent

private theorem asCore {r : CoreRequest} {out : Theorem}
    (h : PrimitiveStep (.core r) out) : CoreStep r out := by
  obtain ⟨e⟩ := h; cases e with | core e => exact ⟨e⟩

private theorem list_rep (H : Finset CanonicalTerm) : EncSet (setT (H.toList.map encCT)) H :=
  represents_list (by simp)

theorem core_compile {owner : Env String} (basis : HasBasis owner) (sig : ArticleSignature)
    (fr : Frame) (grants : List Sequent) (tmOK : CanonicalTerm → Prop)
    (form : ∀ t, tmOK t → Base owner fr grants (typing (encCT t) (encTy t.ty)))
    {r : CoreRequest} {out : Theorem}
    (step : PrimitiveStep (.core r) out) (terms : CoreOperands sig tmOK r)
    (authority : (PrimitiveRequest.core r).InputAxiomsAllowed (· ∈ grants))
    (parents : ∀ t ∈ (PrimitiveRequest.core r).premises, Result owner fr grants t ∧ t.sequent.IsBool) :
    Result owner fr grants out := by
  classical
  cases r with
  | «axiom» sq =>
    obtain ⟨_,parts⟩ := (axiomSemantics_iff_coreStep sq out).mpr (asCore step)
    refine ⟨sq.hyp.toList,by simp [parts.2.1],?_⟩
    rw [parts.2.2]
    exact Base.grant authority
  | refl t =>
    obtain ⟨_,empty,st⟩ := ArticleCore.refl fr step
    refine ⟨[],by simp [empty],?_⟩
    apply Base.project (ru := reflRule) basis rfl rfl st
    simpa using form t terms
  | «assume» t =>
    obtain ⟨bool,parts⟩ := (assumeSemantics_iff_coreStep t out).mpr (asCore step)
    let g := setT [encCT t]
    have rep : EncSet g {t} := represents_list (xs := [t]) (by simp)
    obtain ⟨_,_,st⟩ := ArticleCore.assumeRule_projects fr g step rep
    refine ⟨[t],by simp [parts.2.1],?_⟩
    apply Base.project (ru := assumeRule) basis rfl rfl st
    have formed := form t terms
    rw [bool,encTy_bool] at formed
    simpa using And.intro formed (Base.literal owner fr grants g)
  | app a b =>
    obtain ⟨⟨xs,hx,ax⟩,_⟩ := parents a (by simp [PrimitiveRequest.premises])
    obtain ⟨⟨ys,hy,byy⟩,_⟩ := parents b (by simp [PrimitiveRequest.premises])
    let H := a.sequent.hyp ∪ b.sequent.hyp
    let u := setT (H.toList.map encCT)
    obtain ⟨_,aout,st⟩ := ArticleCore.app fr _ _ u step (represents_list hx) (represents_list hy) (list_rep H)
    obtain ⟨e⟩ := asCore step
    cases e with | app _ _ _ _ _ _ _ _ _ _ _ _ parts =>
      refine ⟨H.toList,by simp [parts.2.1,H],?_⟩
      apply Base.project (ru := mkCombRule) basis rfl rfl st
      simpa [ArticleCore.assertion] using And.intro ax (And.intro byy (Base.literal owner fr grants u))
  | eqMp a b =>
    obtain ⟨⟨xs,hx,ax⟩,_⟩ := parents a (by simp [PrimitiveRequest.premises])
    obtain ⟨⟨ys,hy,byy⟩,hb⟩ := parents b (by simp [PrimitiveRequest.premises])
    let H := a.sequent.hyp ∪ b.sequent.hyp
    let u := setT (H.toList.map encCT)
    obtain ⟨_,_,st⟩ := ArticleCore.eqMp fr _ _ u step hb.1 (represents_list hx) (represents_list hy) (list_rep H)
    obtain ⟨_,_,_,_,parts⟩ := (eqMpSemantics_iff_coreStep a b out).mpr (asCore step)
    refine ⟨H.toList,by simp [parts.2.1,H],?_⟩
    apply Base.project (ru := eqMpRule) basis rfl rfl st
    simpa [ArticleCore.assertion] using And.intro ax (And.intro byy (Base.literal owner fr grants u))
  | deductAntisym a b =>
    obtain ⟨⟨xs,hx,ax⟩,ha⟩ := parents a (by simp [PrimitiveRequest.premises])
    obtain ⟨⟨ys,hy,byy⟩,_⟩ := parents b (by simp [PrimitiveRequest.premises])
    let H₁ := a.sequent.hyp.erase b.sequent.concl
    let H₂ := b.sequent.hyp.erase a.sequent.concl
    let r := setT (H₁.toList.map encCT)
    let s := setT (H₂.toList.map encCT)
    let u := setT ((H₁ ∪ H₂).toList.map encCT)
    obtain ⟨_,_,st⟩ := ArticleCore.deduct fr _ _ r s u step ha.1 (represents_list hx) (represents_list hy)
      (fun y m e => encCT_injectiveOn sig (terms.1.2 y m) terms.2.1 e)
      (fun y m e => encCT_injectiveOn sig (terms.2.2 y m) terms.1.1 e)
      (list_rep H₁) (list_rep H₂) (list_rep (H₁ ∪ H₂))
    obtain ⟨_,_,parts⟩ := (deductAntisymSemantics_iff_coreStep a b out).mpr (asCore step)
    refine ⟨(H₁ ∪ H₂).toList,by simp [parts.2.1,H₁,H₂],?_⟩
    apply Base.project (ru := deductAntisymRule) basis rfl rfl st
    simpa [ArticleCore.assertion] using And.intro ax (And.intro byy (And.intro (Base.literal owner fr grants r)
      (And.intro (Base.literal owner fr grants s) (Base.literal owner fr grants u))))

end Mettapedia.Logic.TierZero.Adequacy.HOL.Compilation
