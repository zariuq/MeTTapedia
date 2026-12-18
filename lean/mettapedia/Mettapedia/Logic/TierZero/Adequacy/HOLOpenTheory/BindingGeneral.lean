module

public import Std.Data.String.ToNat
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Binding
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Substitution
import all Init.Data.Repr
import all Init.Data.String.Basic

/-! The article reader expands general beta conversion into a variable BETA and
one simultaneous, capture-avoiding INST. Its fresh-name test uses typed
variables, including cases with a namesake at a different type. -/


@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleBinding

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.HOLLight.PrimitiveTransport
open OpenTheorySubstitution

private def single (v : SourceVar) (r : CheckedSourceTerm) : TermSubst := ⟨TypeSubst.empty,[(v,r)]⟩

private theorem single_free (v : SourceVar) (r : CheckedSourceTerm) :
    (single v r).applyDB (.free v) = r.canonical.term := by
  simp [single,TermSubst.applyDB,TypeSubst.applyVar,TermSubst.lookup,TermSubst.keySame]

private theorem untouched (v : SourceVar) (r : CheckedSourceTerm) :
    ∀ t : DBTerm, ¬ DBTerm.FreeOccurrence v t → (single v r).applyDB t = t
  | .const .., _ => by simp [single]
  | .bound _, _ => by simp [single]
  | .free x, h => by
    have ne : v ≠ x := fun e => h (e ▸ DBTerm.FreeOccurrence.here)
    simp [single,TermSubst.applyDB,TypeSubst.applyVar,TermSubst.lookup,TermSubst.keySame,ne]
  | .app f x, h => by
    simp only [TermSubst.applyDB_app]
    rw [untouched v r f (fun k => h k.appFunction), untouched v r x (fun k => h k.appArgument)]
  | .abs ty b, h => by
    simp only [TermSubst.applyDB_abs,show (single v r).types = TypeSubst.empty from rfl,TypeSubst.apply_empty]
    rw [untouched v r b (fun k => h k.absBody)]

private theorem substitute_open (v : SourceVar) (r : CheckedSourceTerm) :
    ∀ (t : DBTerm) (depth : Nat), ¬ DBTerm.FreeOccurrence v t →
      (single v r).applyDB (DBTerm.instantiateAt (.free v) depth t) =
        DBTerm.instantiateAt r.canonical.term depth t
  | .const .., _, _ => by simp [DBTerm.instantiateAt,single]
  | .free _, _, h => by simpa only [DBTerm.instantiateAt] using untouched v r _ h
  | .bound i, d, _ => by by_cases h : i = d <;> simp [DBTerm.instantiateAt,h,single_free]
  | .app f x, d, h => by
    simp only [DBTerm.instantiateAt,TermSubst.applyDB_app]
    rw [substitute_open v r f d (fun k => h k.appFunction),substitute_open v r x d (fun k => h k.appArgument)]
  | .abs ty b, d, h => by
    simp only [DBTerm.instantiateAt,TermSubst.applyDB_abs,
      show (single v r).types = TypeSubst.empty from rfl,TypeSubst.apply_empty]
    rw [substitute_open v r b (d+1) (fun k => h k.absBody)]

private theorem empty_types (op : String → TypeOp) :
    ∀ t : DBTerm, FreeOverSig op t → PostVars op TypeSubst.empty t
  | .const .., _ | .bound _, _ => trivial
  | .free x, h => by cases x; simpa [PostVars,FreeOverSig,TypeSubst.applyVar] using h
  | .app f x, h => ⟨empty_types op f h.1,empty_types op x h.2⟩
  | .abs _ b, h => empty_types op b h

private theorem opened_sig (op : String → TypeOp) (v : SourceVar) (hv : VarOverSig op v) :
    ∀ (b : DBTerm) (d : Nat), FreeOverSig op b → FreeOverSig op (DBTerm.instantiateAt (.free v) d b)
  | .const .., _, _ => by simp only [DBTerm.instantiateAt, FreeOverSig]
  | .free x, _, h => by simpa only [DBTerm.instantiateAt] using h
  | .bound i, d, _ => by by_cases h : i = d <;> simp [DBTerm.instantiateAt,h, FreeOverSig,hv]
  | .app f x, d, h => by
    simpa only [DBTerm.instantiateAt,FreeOverSig] using
      And.intro (opened_sig op v hv f d h.1) (opened_sig op v hv x d h.2)
  | .abs _ b, d, h => by simpa only [DBTerm.instantiateAt,FreeOverSig] using opened_sig op v hv b (d+1) h

private theorem empty_apply (t : DBTerm) :
    (TermSubst.mk TypeSubst.empty []).applyDB t = t := by
  induction t <;> simp_all [TermSubst.applyDB,TypeSubst.applyVar,TermSubst.lookup]

def variableTerm (v : SourceVar) : CanonicalTerm := ⟨.free v,v.ty,by simp⟩

/-- The ordinary OpenTheory beta theorem at a typed redex. -/
def betaTheorem (a b : Ty) (body : DBTerm) (checked : body.inferType [a] = some b)
    (arg : CanonicalTerm) (ht : arg.ty = a) : Theorem :=
  Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType (betaRedex a body b checked arg ht)
    (betaReduced a body b checked arg ht) rfl)

theorem betaTheorem_step (a b : Ty) (body : DBTerm) (checked : body.inferType [a] = some b)
    (arg : CanonicalTerm) (ht : arg.ty = a) :
    PrimitiveStep (.binding (.betaConv (betaRedex a body b checked arg ht)))
      (betaTheorem a b body checked arg ht) :=
  ⟨.binding (.betaConv (betaReduced a body b checked arg ht) _ ⟨a, body, arg, rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl⟩)⟩

private theorem actual_term_subst (v : SourceVar) (b : Ty) (body : DBTerm)
    (checked : body.inferType [v.ty] = some b) (arg : CanonicalTerm) (ht : arg.ty = v.ty)
    (op : String → TypeOp) (hv : VarOverSig op v) (hb : FreeOverSig op body)
    (fresh : ¬ DBTerm.FreeOccurrence v body) :
    let i := (betaTheorem v.ty b body checked (variableTerm v) rfl).sequent.concl
    let o := (betaTheorem v.ty b body checked arg ht).sequent.concl
    substT [(encVar v,encCT arg)] (encCT i) = encCT o := by
  dsimp only
  let r := checkedSource arg
  let S := single v r
  let i := (betaTheorem v.ty b body checked (variableTerm v) rfl).sequent.concl
  have hr : r.canonical = arg := checkedSource_exact arg
  have keys : KeysOver op S.entries := by
    intro e he
    change e ∈ [(v,r)] at he
    obtain rfl := List.mem_singleton.mp he
    exact hv
  have domain : FreeOverSig op i.term := by
    change ((True ∧ (FreeOverSig op body ∧ VarOverSig op v)) ∧ _)
    exact ⟨⟨trivial,hb,hv⟩,opened_sig op v hv body 0 hb⟩
  have action := termPhase op S keys i.term 0 (empty_types op i.term domain)
  change substAt (termPairs [(v,r)]) 0 (encDB ((TermSubst.mk TypeSubst.empty []).applyDB i.term)) =
    encDB (S.applyDB i.term) at action
  rw [empty_apply] at action
  simp only [termPairs,List.map_cons,List.map_nil,hr] at action
  apply action.trans
  apply congrArg encDB
  change (single v r).applyDB (CanonicalTerm.equalityDB b (.app (.abs v.ty body) (.free v))
    (DBTerm.instantiateAt (.free v) 0 body)) =
    CanonicalTerm.equalityDB b (.app (.abs v.ty body) arg.term) (DBTerm.instantiateAt arg.term 0 body)
  simp only [CanonicalTerm.equalityDB,TermSubst.applyDB_app,TermSubst.applyDB_const,TermSubst.applyDB_abs,
    show (single v r).types = TypeSubst.empty from rfl, TypeSubst.apply_empty, untouched v r body fresh,
    single_free, substitute_open v r body 0 fresh,hr]

/-- The nonlogical literals cited by the reader's compound-beta block. -/
def betaData (v : SourceVar) (arg : CanonicalTerm) : List Tm :=
  [givenTm (str v.name.component), givenTm (pairsValue [(encVar v,encCT arg)]), givenTm (setT [])]

/-- Every checked compound argument is handled by the actual BETA and INST
rules. Input judgments type the domain, abstraction and argument. The only
extra library entries are the string, literal singleton map and empty set. -/
theorem beta_via_inst {fr : Frame} {lib : List Tm} (op : String → TypeOp)
    (v : SourceVar) (b : Ty) (body : DBTerm) (checked : body.inferType [v.ty] = some b)
    (arg : CanonicalTerm) (ht : arg.ty = v.ty)
    (hv : VarOverSig op v) (hb : FreeOverSig op body) (fresh : ¬ DBTerm.FreeOccurrence v body)
    (data : ∀ t ∈ betaData v arg, t ∈ lib)
    (domain : ArticleDerives fr lib (jd "hol.ty" [encTy v.ty]))
    (function : ArticleDerives fr lib (jd "hol.tm" [bnd (encTy v.ty) (encDB body),
      funT (encTy v.ty) (encTy b)]))
    (argument : ArticleDerives fr lib (jd "hol.tm" [encCT arg,encTy v.ty]))
    {out : Theorem}
    (pinned : PrimitiveStep (.binding (.betaConv (betaRedex v.ty body b checked arg ht))) out) :
    ArticleDerives fr lib (jd "hol.thm" [setT [],encCT out.sequent.concl]) ∧
      out.sequent.hyp = ∅ ∧ out.axioms = ∅ := by
  obtain rfl := (betaTheorem_step v.ty b body checked arg ht).deterministic pinned
  let i := (betaTheorem v.ty b body checked (variableTerm v) rfl).sequent.concl
  let o := (betaTheorem v.ty b body checked arg ht).sequent.concl
  let ps := [(encVar v,encCT arg)]
  have name : ArticleDerives fr lib (givenTm (str v.name.component)) :=
    .hyp (data _ (by simp [betaData]))
  have var : ArticleDerives fr lib (jd "hol.tm" [encVar v,encTy v.ty]) := by
    apply derive_instance (name := "hol:tm.var") (ru := tmVarRule)
      (args := [str v.name.component,encTy v.ty]) rfl (ps :=
        [givenTm (str v.name.component), jd "hol.ty" [encTy v.ty]]) rfl
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · exact name
    · exact domain
  have redex : ArticleDerives fr lib (jd "hol.tm"
      [encCT (betaRedex v.ty body b checked (variableTerm v) rfl),encTy b]) := by
    apply derive_instance (name := "hol:tm.comb") (ru := tmCombRule)
      (args := [bnd (encTy v.ty) (encDB body),encVar v,encTy v.ty,encTy b]) rfl
      (ps := [jd "hol.tm" [bnd (encTy v.ty) (encDB body), funT (encTy v.ty) (encTy b)],
        jd "hol.tm" [encVar v,encTy v.ty]]) rfl
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · exact function
    · exact var
  have interim : ArticleDerives fr lib (jd "hol.thm" [setT [],encCT i]) :=
    (beta_variable v body rfl (betaTheorem_step v.ty b body checked (variableTerm v) rfl) redex).1
  have pair : ArticleDerives fr lib (jd "hol.inst-pair" [pairNode (encVar v,encCT arg)]) := by
    apply derive_instance (name := "hol:inst-pair") (ru := instPairRule)
      (args := [str v.name.component,encTy v.ty,encCT arg]) rfl
      (ps := [jd "hol.tm" [encVar v,encTy v.ty],jd "hol.tm" [encCT arg,encTy v.ty]]) rfl
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · exact var
    · exact argument
  have closed : pairsClosed ps = true := by
    simp [ps,pairsClosed,encVar_supported,encCT_supported]
  have hi : imageOfOk (setT []) (pairsValue ps) (setT []) = true :=
    image_on_list ps closed [] (by simp)
  have hc : substVal (pairsValue ps) (encCT i) = some (encCT o) := by
    simp only [substVal,decode_pairsValue,closed,encCT_supported,Bool.and_self,ite_true]
    exact congrArg some (actual_term_subst v b body checked arg ht op hv hb fresh)
  refine ⟨?_,rfl,rfl⟩
  apply derive_instance (name := "hol:INST") (ru := instRule) rfl (term_instance_of_checks fr ps _ _ _ _ hi hc)
  intro j hj
  change j ∈ [jd "hol.thm" [setT [],encCT i], givenTm (pairsValue ps),
    jd "hol.inst-pair" [pairNode (encVar v,encCT arg)], givenTm (setT [])] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · exact interim
  · exact .hyp (data _ (by simp [betaData,ps]))
  · exact pair
  · exact .hyp (data _ (by simp [betaData]))

/-- The article reader tries the global strings %0, %1, and so on. -/
def readerVariable (a : Ty) (n : Nat) : SourceVar := ⟨Name.global ("%" ++ n.repr),a⟩

private theorem name_mem {v : SourceVar} {t : DBTerm} (h : DBTerm.FreeOccurrence v t) :
    v.name ∈ freeNames t := by
  induction h with
  | here => simp [freeNames]
  | appFunction _ ih => simp [freeNames,ih]
  | appArgument _ ih => simp [freeNames,ih]
  | absBody _ ih => simpa [freeNames] using ih

/-- Starting at any reader counter, a first available typed name exists, and
every skipped counter has an actual occurrence in the encoded redex. -/
theorem first_reader_variable (start : Nat) (a : Ty) (op : String → TypeOp)
    (ht : TyOverSig op a) (redex : DBTerm) (hs : FreeOverSig op redex) :
    ∃ n, start ≤ n ∧ occursIn (encVar (readerVariable a n)) (encDB redex) = false ∧
      ∀ j, start ≤ j → j < n → occursIn (encVar (readerVariable a j)) (encDB redex) = true := by
  classical
  let f := fun n => (readerVariable a n).name
  have inj : Function.Injective f := by
    intro m n e
    exact Nat.repr_injective ((String.append_right_inj "%").mp (congrArg Name.component e))
  let names := (freeNames redex).toFinset
  have fin : (f ⁻¹' (names : Set Name)).Finite := Set.Finite.preimage inj.injOn names.finite_toSet
  obtain ⟨k,hk⟩ := (fin.union (Set.finite_lt_nat start)).exists_notMem
  have cand : ∃ k, start ≤ k ∧ occursIn (encVar (readerVariable a k)) (encDB redex) = false := by
    refine ⟨k, Nat.le_of_not_gt (fun h => hk (Or.inr h)), Bool.eq_false_iff.mpr ?_⟩
    intro occ
    have occ' := (occursAt_encDB_iff op (readerVariable a k) ⟨rfl,ht⟩ redex 0 hs).mp occ
    apply hk
    exact Or.inl (List.mem_toFinset.mpr (name_mem occ'))
  refine ⟨Nat.find cand,(Nat.find_spec cand).1,(Nat.find_spec cand).2,?_⟩
  intro j hj l
  exact Bool.eq_true_of_not_eq_false (fun h => Nat.find_min cand l ⟨hj,h⟩)

private theorem add_literals {P : Presentation} (extra : List P.J) {lib : List P.J} {j : P.J}
    (h : Derivable P lib j) : Derivable P (extra ++ lib) j := by
  induction h with
  | hyp h => exact .hyp (List.mem_append_right _ h)
  | rule hi _ ih => exact .rule hi ih

/-- A final pinned OpenTheory step at any well-typed argument can be obtained
from the three input formation derivations. The program itself selects the
first usable counter name and adds three data literals to its claim. -/
theorem beta_from_counter {fr : Frame} {lib : List Tm} (start : Nat) (op : String → TypeOp)
    (a b : Ty) (body : DBTerm) (checked : body.inferType [a] = some b)
    (arg : CanonicalTerm) (ht : arg.ty = a) (domainSig : TyOverSig op a)
    (bodySig : FreeOverSig op body) (argSig : FreeOverSig op arg.term)
    (domain : ArticleDerives fr lib (jd "hol.ty" [encTy a]))
    (function : ArticleDerives fr lib (jd "hol.tm" [bnd (encTy a) (encDB body),funT (encTy a) (encTy b)]))
    (argument : ArticleDerives fr lib (jd "hol.tm" [encCT arg,encTy a]))
    {out : Theorem} (step : PrimitiveStep (.binding (.betaConv (betaRedex a body b checked arg ht))) out) :
    ∃ n, start ≤ n ∧
      (∀ j, start ≤ j → j < n → occursIn (encVar (readerVariable a j))
        (encCT (betaRedex a body b checked arg ht)) = true) ∧
      occursIn (encVar (readerVariable a n)) (encCT (betaRedex a body b checked arg ht)) = false ∧
      (∃ proof root, ProofReconstruction.checkImplicit (matcherOf (articleEnv 4) fr article_rules_determined)
        (betaData (readerVariable a n) arg ++ lib) proof root
        (jd "hol.thm" [setT [],encCT out.sequent.concl]) = true) ∧ out.sequent.hyp = ∅ ∧ out.axioms = ∅ := by
  let red := betaRedex a body b checked arg ht
  have sig : FreeOverSig op red.term := ⟨bodySig,argSig⟩
  obtain ⟨n,hn,absent,skipped⟩ := first_reader_variable start a op domainSig red.term sig
  let v := readerVariable a n
  have hv : VarOverSig op v := ⟨rfl,domainSig⟩
  have fresh : ¬ DBTerm.FreeOccurrence v body := by
    intro h
    have occ := (occursAt_encDB_iff op v hv red.term 0 sig).mpr
      (DBTerm.FreeOccurrence.appFunction (DBTerm.FreeOccurrence.absBody h))
    exact Bool.eq_false_iff.mp absent occ
  obtain ⟨proof,hyp,axioms⟩ := beta_via_inst op v b body checked arg ht hv bodySig fresh
    (lib := betaData v arg ++ lib) (fun _ h => List.mem_append_left _ h)
    (add_literals _ domain) (add_literals _ function) (add_literals _ argument) step
  exact ⟨n,hn,skipped,absent,
    (accepts_iff_derivable _ _ article_rules_determined _ _).mpr proof,hyp,axioms⟩

private theorem discharge_mapped (fr : Frame) (f : Kid → Option Tm) :
    ∀ (kids : List Kid) (ps : List Tm), kids.mapM f = some ps →
      discharge (P := presOf (articleEnv 4) fr) f ps kids = true
  | [], ps, h => by simp at h; subst ps; rfl
  | k :: ks, ps, h => by
    cases hk : f k with
    | none => simp [List.mapM_cons,hk] at h
    | some v =>
      cases hks : ks.mapM f with
      | none => simp [List.mapM_cons,hk,hks] at h
      | some vs =>
        simp [List.mapM_cons,hk,hks] at h
        subst ps
        simp [discharge,presOf,hk,discharge_mapped fr f ks vs hks]

private theorem read_atom {fr : Frame} {name : String} {ru : Rule} {args ps : List Tm}
    {c : Tm} {lib done : List Tm} {kids : List Kid}
    {rest : List (ProofReconstruction.ImplicitNode (presOf (articleEnv 4) fr))}
    (he : articleEnv 4 name = some ru) (hinst : ru.instance fr args = some (ps,c))
    (reads : kids.mapM (lookup (P := presOf (articleEnv 4) fr) lib done) = some ps) :
    ProofReconstruction.replayImplicit (matcherOf (articleEnv 4) fr article_rules_determined) lib done ((name,kids) :: rest) =
    ProofReconstruction.replayImplicit (matcherOf (articleEnv 4) fr article_rules_determined) lib (done ++ [c]) rest := by
  have solved := solve_instance fr (article_rules_determined _ _ he) hinst
  have ok := discharge_mapped fr _ _ _ reads
  simp only [ProofReconstruction.replayImplicit,reads,matcherOf,solveEnv,he,solved,presOf,hinst,ok,ite_true]

/-- With the three formation handles addressable, these three proof instructions
are the reader's compound-beta block. The lookup indices retain child order. -/
def betaProgram (fr : Frame) : List (ProofReconstruction.ImplicitNode (presOf (articleEnv 4) fr)) :=
  [("hol:BETA",[.hyp 0]), ("hol:inst-pair",[.hyp 1,.hyp 2]),
   ("hol:INST",[.node 0,.hyp 3,.node 1,.hyp 4])]

def betaChildren (v : SourceVar) (b : Ty) (body : DBTerm) (arg : CanonicalTerm) :=
  [jd "hol.tm" [combT (bnd (encTy v.ty) (encDB body)) (encVar v),encTy b],
   jd "hol.tm" [encVar v,encTy v.ty], jd "hol.tm" [encCT arg,encTy v.ty],
   givenTm (pairsValue [(encVar v,encCT arg)]), givenTm (setT [])]

/-- Exact execution and refusal for the concrete instruction suffix. For any
claimed conclusion this particular walk succeeds iff it is the pinned one. -/
theorem beta_program_iff (fr : Frame) (op : String → TypeOp) (v : SourceVar) (b : Ty)
    (body : DBTerm) (checked : body.inferType [v.ty] = some b)
    (arg : CanonicalTerm) (ht : arg.ty = v.ty)
    (hv : VarOverSig op v) (hb : FreeOverSig op body) (fresh : ¬ DBTerm.FreeOccurrence v body)
    {out : Theorem} (pinned : PrimitiveStep (.binding (.betaConv (betaRedex v.ty body b checked arg ht))) out)
    (claim : Tm) :
    ProofReconstruction.checkImplicit (matcherOf (articleEnv 4) fr article_rules_determined)
      (betaChildren v b body arg) (betaProgram fr) (.node 2) claim = true ↔
      claim = jd "hol.thm" [setT [],encCT out.sequent.concl] := by
  obtain rfl := (betaTheorem_step v.ty b body checked arg ht).deterministic pinned
  let i := (betaTheorem v.ty b body checked (variableTerm v) rfl).sequent.concl
  let o := (betaTheorem v.ty b body checked arg ht).sequent.concl
  let ps := [(encVar v,encCT arg)]
  let vk := jd "hol.tm" [encVar v,encTy v.ty]
  let ak := jd "hol.tm" [encCT arg,encTy v.ty]
  let zk := jd "hol.tm" [combT (bnd (encTy v.ty) (encDB body)) (encVar v),encTy b]
  let eq := jd "hol.thm" [setT [],encCT i]
  let pair := jd "hol.inst-pair" [pairNode (encVar v,encCT arg)]
  let j := jd "hol.thm" [setT [],encCT o]
  let u := encDB (DBTerm.instantiateAt (.free v) 0 body)
  let a := encTy v.ty
  have sup : Term.supportedAt 1 (encDB body) = true := encDB_supported body [v.ty] b checked
  have hopen : openVal (encDB body) (encVar v) = some u := by
    simp only [openVal,sup,encVar_supported,Bool.and_self,ite_true]
    exact congrArg some (openT_encDB body (.free v) sup (encVar_supported v 0))
  have bi : betaRule.instance fr [a,encDB body,str v.name.component,encTy b,u] = some ([zk],eq) := by
    have e : encCT i = eqT (encTy b) (combT (bnd a (encDB body)) (encVar v)) u :=
      encDB_equalityDB b _ _
    simpa only [eq,e,zk,a,encVar] using beta_instance fr a (encTy b) v.name.component (encDB body) u hopen
  have pi : instPairRule.instance fr [str v.name.component,a,encCT arg] = some ([vk,ak],pair) := rfl
  have closed : pairsClosed ps = true := by simp [ps,pairsClosed,encVar_supported,encCT_supported]
  have hi : imageOfOk (setT []) (pairsValue ps) (setT []) = true := image_on_list ps closed [] (by simp)
  have hc : substVal (pairsValue ps) (encCT i) = some (encCT o) := by
    simp only [substVal,decode_pairsValue,closed,encCT_supported,Bool.and_self,ite_true]
    exact congrArg some (actual_term_subst v b body checked arg ht op hv hb fresh)
  have si := term_instance_of_checks fr ps _ _ _ _ hi hc
  change instRule.instance fr _ = some ([eq,givenTm (pairsValue ps),pair,givenTm (setT [])],j) at si
  unfold ProofReconstruction.checkImplicit betaProgram
  rw [read_atom (name := "hol:BETA") rfl bi (by rfl)]
  rw [read_atom (name := "hol:inst-pair") rfl pi (by rfl)]
  rw [read_atom (name := "hol:INST") rfl si (by rfl)]
  change decide (some j = some claim) = true ↔ claim = j
  simp [eq_comm]

/-- The actual ABS instruction at the premise and variable handles returns
exactly the pinned source sequent for any ordering and repetition of hypotheses. -/
theorem abs_instruction_iff (fr : Frame) (op : String → TypeOp) {v : SourceVar} {p out : Theorem}
    (hv : VarOverSig op v) (sig : FreeOverSig op p.sequent.concl.term)
    (hyps : List CanonicalTerm) (members : ∀ t, t ∈ hyps ↔ t ∈ p.sequent.hyp)
    (hypSig : ∀ t ∈ hyps, FreeOverSig op t.term)
    (pinned : PrimitiveStep (.binding (.abs v p)) out) (claim : Tm) :
    ProofReconstruction.checkImplicit (matcherOf (articleEnv 4) fr article_rules_determined)
      [jd "hol.thm" [setT (hyps.map encCT),encCT p.sequent.concl], jd "hol.tm" [encVar v,encTy v.ty]]
      [("hol:ABS",[.hyp 0,.hyp 1])] (.node 0) claim = true ↔
      claim = jd "hol.thm" [setT (hyps.map encCT),encCT out.sequent.concl] := by
  obtain ⟨⟨args,h⟩,_,_⟩ := abs_instance_of_source (fr := fr) op hv sig hyps members hypSig pinned
  unfold ProofReconstruction.checkImplicit
  rw [read_atom (name := "hol:ABS") rfl h (by rfl)]
  change decide (some (jd "hol.thm" [setT (hyps.map encCT),encCT out.sequent.concl]) = some claim) = true ↔ _
  simp [eq_comm]

namespace Controls

/-- A reader counter is skipped when its typed variable occurs below a binder. -/
theorem first_candidate_collision :
    occursIn (encVar (readerVariable Ty.bool 0))
      (encDB (.abs Ty.bool (.free (readerVariable Ty.bool 0)))) = true ∧
    occursIn (encVar (readerVariable Ty.bool 1))
      (encDB (.abs Ty.bool (.free (readerVariable Ty.bool 0)))) = false := by decide +kernel

/-- A printed namesake at a different type remains a valid choice. -/
theorem different_typed_namesake_allowed :
    occursIn (encVar (readerVariable Ty.bool 0))
      (encDB (.free (readerVariable (Ty.function Ty.bool Ty.bool) 0))) = false := by decide +kernel

def x : SourceVar := ⟨Name.global "x",Ty.bool⟩
def xt : CanonicalTerm := variableTerm x
def reflexive (t : CanonicalTerm) := CanonicalTerm.equalityOfSameType t t rfl
def sourceRefl := Theorem.emptyResult ∅ (reflexive xt)
def sourceAbs := Theorem.emptyResult ∅ (reflexive (xt.abstractFree x))

private theorem absStep : PrimitiveStep (.binding (.abs x sourceRefl)) sourceAbs :=
  ⟨.binding (.abs (by rintro ⟨t,ht,_⟩; change t ∈ (∅ : Finset CanonicalTerm) at ht; simp at ht)
    xt xt (xt.abstractFree x) (xt.abstractFree x) _ ⟨rfl,rfl⟩ rfl rfl ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl⟩)⟩

/-- The receiving checker and LogicalFramework recognize abstraction of a reflexivity
theorem. The walk constructs its premise and the variable type itself. -/
theorem abs_both_checkers :
    checkPrimitive (.binding (.abs x sourceRefl)) = some sourceAbs ∧
    ProofReconstruction.checkImplicit (matcherOf (articleEnv 4) ⟨0,[]⟩ article_rules_determined) [givenTm (str "x")]
      [("hol:ty.bool",[]),("hol:tm.var",[.hyp 0,.node 0]),("hol:REFL",[.node 1]),
       ("hol:ABS",[.node 2,.node 1])] (.node 3)
      (jd "hol.thm" [setT [],encCT sourceAbs.sequent.concl]) = true :=
  ⟨(checkPrimitive_eq_some_iff _ _).mpr absStep, by decide +kernel⟩

noncomputable def withHyp := Theorem.emptyResult {xt} (reflexive xt)

/-- Adding x as a hypothesis makes both checkers refuse abstraction at x. -/
theorem abs_both_refuse :
    checkPrimitive (.binding (.abs x withHyp)) = none ∧
    absRule.solve ⟨0,[]⟩ [jd "hol.thm" [setT [encCT xt],encCT withHyp.sequent.concl],
      jd "hol.tm" [encVar x,boolT]] = none := by
  constructor
  · have free : FreeInHypotheses x withHyp.sequent.hyp := ⟨xt,by simp [withHyp,Theorem.emptyResult],
      DBTerm.FreeOccurrence.here⟩
    simp [checkPrimitive,checkBinding,checkAbs,(hasFreeInHypothesesB_eq_true_iff _ _).mpr free]
  · decide +kernel

end Controls
end Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleBinding
