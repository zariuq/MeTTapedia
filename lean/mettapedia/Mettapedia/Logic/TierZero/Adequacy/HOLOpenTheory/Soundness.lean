module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Meaning
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.CoreReflection
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Owner
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Compiler
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.FormationMeaning
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.BindingReflection

/-! Reconstruction of nonbinding source derivations from the actual rule
instances and the independent source meanings of their child atoms. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleCore

open Mettapedia.Logic Mettapedia.Logic.TierZero Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory

private theorem length_of_instance {ru : Rule} {fr : Frame} {args ps : List Tm} {j : Tm}
    (h : ru.instance fr args = some (ps,j)) : args.length = ru.nformals := by
  unfold Rule.instance at h
  split at h
  · assumption
  · contradiction

private theorem guard_matched {α : Type} {ok : Bool} {a b : α}
    (h : (if ok then some a else none) = some b) : ok = true ∧ a=b := by
  cases ok <;> simp_all

private theorem arguments {n : Nat} {xs : List Tm} (arity : xs.length = n) :
    ∃ f : Fin n → Tm, xs = List.ofFn f := by
  subst n
  exact ⟨_,List.ofFn_getElem.symm⟩

private theorem arguments2 {args : List Tm} (arity : args.length = 2) :
    ∃ a b, args = [a, b] := by
  obtain ⟨f,rfl⟩ := arguments arity
  exact ⟨_,_,rfl⟩

private theorem arguments5 {args : List Tm} (arity : args.length = 5) :
    ∃ a b c d e, args = [a, b, c, d, e] := by
  obtain ⟨f,rfl⟩ := arguments arity
  exact ⟨_,_,_,_,_,rfl⟩

private theorem arguments7 {args : List Tm} (arity : args.length = 7) :
    ∃ a b c d e f g, args = [a, b, c, d, e, f, g] := by
  obtain ⟨f,rfl⟩ := arguments arity
  exact ⟨_,_,_,_,_,_,_,rfl⟩

private theorem arguments9 {args : List Tm} (arity : args.length = 9) :
    ∃ a b c d e f g h i, args = [a, b, c, d, e, f, g, h, i] := by
  obtain ⟨f,rfl⟩ := arguments arity
  exact ⟨_,_,_,_,_,_,_,_,_,rfl⟩

private theorem bool_over {sig : ArticleSignature} (logical : LogicalHeads sig) :
    TyOverSig sig.operator Ty.bool := ⟨logical.boolType.symm,trivial⟩

private theorem fun_over {sig : ArticleSignature} (logical : LogicalHeads sig) {a b : Ty}
    (ha : TyOverSig sig.operator a) (hb : TyOverSig sig.operator b) :
    TyOverSig sig.operator (.function a b) := ⟨logical.functionType.symm,ha,hb,trivial⟩

private theorem equality_over {sig : ArticleSignature} (logical : LogicalHeads sig)
    {a : Ty} {x y : DBTerm} (ha : TyOverSig sig.operator a) (hx : DBOver sig x) (hy : DBOver sig y) :
    DBOver sig (CanonicalTerm.equalityDB a x y) :=
  ⟨⟨⟨logical.equality.symm,fun_over logical ha (fun_over logical ha (bool_over logical))⟩,hx⟩,hy⟩

private theorem both_over {sig : ArticleSignature} {g d : Finset CanonicalTerm}
    (hg : ∀ t ∈ g, DBOver sig t.term) (hd : ∀ t ∈ d, DBOver sig t.term) :
    ∀ t ∈ g ∪ d, DBOver sig t.term := fun t h => (Finset.mem_union.mp h).elim (hg t) (hd t)

private theorem emit {sig : ArticleSignature} {policy : AxiomPolicy} {g j : Tm} {t : Theorem}
    (derived : Derives (PolicyPrimitiveRule policy) t) (hs : EncSet g t.sequent.hyp)
    (clean : DBOver sig t.sequent.concl.term) (hyps : ∀ a ∈ t.sequent.hyp, DBOver sig a.term)
    (returned : encCT t.sequent.concl = j) : SourceAtom sig policy (assertion g j) :=
  returned ▸ SourceAtom.thm g t derived hs clean hyps

theorem refl_preserves (sig : ArticleSignature) (logical : LogicalHeads sig) (policy : AxiomPolicy) :
    PreservesAtoms sig policy reflRule := by
  intro fr args kids j call kidsOk
  obtain ⟨t, a, rfl⟩ := arguments2 (length_of_instance call)
  rw [refl_instance] at call
  cases call
  obtain ⟨src,rfl,rfl,sc,ty⟩ := (kidsOk _ (List.mem_cons_self ..)).tm_inv
  let i := Instruction.reflexive src
  apply emit (t:=i.output) (i.derives policy (by simp [i,Instruction.request,PrimitiveRequest.premises]))
  · exact ⟨[],setMembers_setT _,by simp [i,Instruction.output,Theorem.emptyResult]⟩
  · exact equality_over logical ty sc sc
  · simp [i,Instruction.output,Theorem.emptyResult]
  · change encDB (CanonicalTerm.equalityDB _ _ _) = _
    rw [encDB_equalityDB]; rfl

theorem assume_preserves (sig : ArticleSignature) (logical : LogicalHeads sig) (policy : AxiomPolicy) :
    PreservesAtoms sig policy assumeRule := by
  intro fr args kids j call kidsOk
  obtain ⟨p, g, rfl⟩ := arguments2 (length_of_instance call)
  rw [assume_instance] at call
  obtain ⟨ok,same⟩ := guard_matched call
  cases same
  obtain ⟨src,rfl,hBool,hTerm,ty⟩ := (kidsOk _ (List.mem_cons_self ..)).tm_inv
  have b : src.IsBool := encTy_inj sig.operator ty (bool_over logical) (hBool.trans encTy_bool.symm)
  let i := Instruction.assumption src b
  apply emit (t:=i.output) (i.derives policy (by simp [i,Instruction.request,PrimitiveRequest.premises]))
  · exact (encSet_singleton_iff g src).1 ok
  · exact hTerm
  · simpa only [i,Instruction.output,Theorem.emptyResult,Finset.mem_singleton,forall_eq] using hTerm
  · rfl

private theorem binary_derives (i : Instruction) (p : AxiomPolicy) {a b : Theorem}
    (da : Derives (PolicyPrimitiveRule p) a) (db : Derives (PolicyPrimitiveRule p) b)
    (ps : (PrimitiveRequest.core i.request).premises = [a,b]) :
    Derives (PolicyPrimitiveRule p) i.output := by
  apply i.derives
  intro t ht
  simp only [ps,List.mem_cons,List.mem_nil_iff,or_false] at ht
  exact ht.elim (fun h => h ▸ da) (fun h => h ▸ db)

theorem eqMp_preserves (sig : ArticleSignature) (logical : LogicalHeads sig) (policy : AxiomPolicy) :
    PreservesAtoms sig policy eqMpRule := by
  intro fr args kids j call kidsOk
  obtain ⟨g, p, q, d, u, rfl⟩ := arguments5 (length_of_instance call)
  rw [eqMp_instance] at call
  obtain ⟨ok,same⟩ := guard_matched call
  cases same
  obtain ⟨a,da,ae,ag,ac,ah⟩ := (kidsOk _ (List.mem_cons_self ..)).thm_inv
  obtain ⟨b,db,be,bd,bc,bh⟩ := (kidsOk _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).thm_inv
  obtain ⟨l,r,view,_,le,re,lc,rc,_⟩ := reflect_equality_shape sig logical _ _ _ _ ac ae
  have align := encCT_injectiveOn sig lc bc (le.trans be.symm)
  subst l
  let i := Instruction.elimination a b r view (derives_isBool db).1
  apply emit (t:=i.output) (binary_derives i policy da db rfl)
  · exact (encSet_union_iff ag bd u).1 ok
  · exact rc
  · exact both_over ah bh
  · exact re

theorem deduct_preserves (sig : ArticleSignature) (logical : LogicalHeads sig) (policy : AxiomPolicy) :
    PreservesAtoms sig policy deductAntisymRule := by
  intro fr args kids j call kidsOk
  obtain ⟨g, p, d, q, r, t, u, rfl⟩ := arguments7 (length_of_instance call)
  rw [deduct_instance] at call
  obtain ⟨ok,same⟩ := guard_matched call
  cases same
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨remA,remB⟩,un⟩ := ok
  obtain ⟨a,da,rfl,ag,ac,ah⟩ := (kidsOk _ (List.mem_cons_self ..)).thm_inv
  obtain ⟨b,db,rfl,bd,bc,bh⟩ := (kidsOk _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).thm_inv
  have ra := (encSet_remove_iff ag b.sequent.concl
    (fun y hy same => encCT_injectiveOn sig (ah y hy) bc same) r).1 remA
  have rb := (encSet_remove_iff bd a.sequent.concl
    (fun y hy same => encCT_injectiveOn sig (bh y hy) ac same) t).1 remB
  have ba := (derives_isBool da).1
  have bb := (derives_isBool db).1
  let i := Instruction.discharge a b ba bb
  apply emit (t:=i.output) (binary_derives i policy da db rfl)
  · exact (encSet_union_iff ra rb u).1 un
  · apply equality_over logical _ ac bc
    rw [ba]; exact bool_over logical
  · exact both_over (fun x hx => ah x (Finset.mem_of_mem_erase hx))
                    (fun x hx => bh x (Finset.mem_of_mem_erase hx))
  · change encDB (CanonicalTerm.equalityDB _ _ _) = _
    rw [encDB_equalityDB,ba,encTy_bool]; rfl

private theorem reflect_fun (sig : ArticleSignature) (logical : LogicalHeads sig) (ty : Ty)
    (clean : TyOverSig sig.operator ty) (a b : Tm) (shape : encTy ty = funT a b) :
    ∃ A B, ty = .function A B ∧ encTy A = a ∧ encTy B = b ∧ TyOverSig sig.operator A ∧ TyOverSig sig.operator B := by
  cases ty with
  | var n => simp [encTy,tyvarT,funT,tyappT,ex,flds,sym,str] at shape
  | op op args =>
    cases args with
    | nil => simp [encTy,encTys,funT,tyappT,ex,flds,sym,str] at shape
    | cons A rest =>
      cases rest with
      | nil => simp [encTy,encTys,funT,tyappT,ex,flds,sym,str] at shape
      | cons B rest =>
        cases rest with
        | cons h t => simp [encTy,encTys,funT,tyappT,ex,flds,sym,str] at shape
        | nil =>
          have parts : opName op = "fun" ∧ encTy A = a ∧ encTy B = b := by
            simpa [encTy,encTys,funT,tyappT,ex,flds,sym,str] using shape
          have origin := clean.1.trans ((congrArg sig.operator parts.1).trans logical.functionType)
          exact ⟨A,B,by rw [origin]; rfl,parts.2.1,parts.2.2,clean.2.1,clean.2.2.1⟩

theorem app_preserves (sig : ArticleSignature) (logical : LogicalHeads sig) (policy : AxiomPolicy) :
    PreservesAtoms sig policy mkCombRule := by
  intro fr args kids j call kidsOk
  obtain ⟨g, dom, cod, f, f', d, x, y, u, rfl⟩ := arguments9 (length_of_instance call)
  rw [app_instance] at call
  obtain ⟨ok,same⟩ := guard_matched call
  cases same
  obtain ⟨left,dl,le,lg,lc,lh⟩ := (kidsOk _ (List.mem_cons_self ..)).thm_inv
  obtain ⟨right,dr,re,rd,rc,rh⟩ := (kidsOk _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).thm_inv
  obtain ⟨F,G,fg,arr,ff,gg,fc,gc,fty⟩ := reflect_equality_shape sig logical _ _ _ _ lc le
  obtain ⟨X,Y,xy,dt,xx,yy,xc,yc,xty⟩ := reflect_equality_shape sig logical _ _ _ _ rc re
  obtain ⟨A,B,fn,ad,bc,ac,Bc⟩ := reflect_fun sig logical _ fty _ _ arr
  have aligned := encTy_inj sig.operator ac xty (ad.trans dt.symm)
  subst A
  let i := Instruction.application left right F G X Y B fg xy fn
  apply emit (t:=i.output) (binary_derives i policy dl dr rfl)
  · exact (encSet_union_iff lg rd u).1 ok
  · exact equality_over logical Bc ⟨fc,xc⟩ ⟨gc,yc⟩
  · exact both_over lh rh
  · change encDB (CanonicalTerm.equalityDB B (.app F.term X.term) (.app G.term Y.term)) = _
    rw [encDB_equalityDB,bc]
    change eqT _ (combT (encCT F) (encCT X)) (combT (encCT G) (encCT Y)) = _
    rw [ff,xx,gg,yy]

theorem trans_preserves (sig : ArticleSignature) (logical : LogicalHeads sig) (policy : AxiomPolicy) :
    PreservesAtoms sig policy transRule := by
  intro fr args kids j call kidsOk
  obtain ⟨g, a, x, y, d, z, u, rfl⟩ := arguments7 (length_of_instance call)
  rw [trans_instance] at call
  obtain ⟨ok,same⟩ := guard_matched call
  cases same
  obtain ⟨left,dl,le,lg,lc,lh⟩ := (kidsOk _ (List.mem_cons_self ..)).thm_inv
  obtain ⟨right,dr,re,rd,rc,rh⟩ := (kidsOk _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).thm_inv
  obtain ⟨X,Y,xy,xt,xx,yy,xc,yc,xty⟩ := reflect_equality_shape sig logical _ _ _ _ lc le
  obtain ⟨M,Z,mz,_,mm,zz,mc,zc,_⟩ := reflect_equality_shape sig logical _ _ _ _ rc re
  have align := encCT_injectiveOn sig yc mc (yy.trans mm.symm)
  subst M
  have uni := (encSet_union_iff lg rd u).1 ok
  obtain ⟨out,proof,_,hyps,shape,_⟩ := trans_history policy dl dr xy.2 (by simpa only [xy.1] using mz.2)
    fr lg rd uni
  apply emit (t:=out) proof (hyps ▸ uni)
  · rw [shape]; exact equality_over logical xty xc zc
  · rw [hyps]; exact both_over lh rh
  · change encDB out.sequent.concl.term = _
    rw [shape,encDB_equalityDB,xt]
    change eqT _ (encCT X) (encCT Z) = _
    rw [xx,zz]

end Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleCore

/-! Whole-walk soundness of HOL as rule data over an immutable receiving
signature. All logical and formation instructions are covered by the table
dispatch below. Only initial input atoms need an interpretation. A source
theorem obtained in the conclusion has an actual derivation in the least
closure of the nine pinned primitives under the receiver's axiom policy. -/
namespace Mettapedia.Logic.TierZero.Adequacy.HOL
open Mettapedia.Languages.OpenTheory
open Mettapedia.Logic.TierZero.LogicalFramework Mettapedia.Logic.TierZero
open DeclaredFormation FormationMeaning ArticleCore ArticleBinding OpenTheorySubstitution

private theorem hol_preserves {sig p} (heads : LogicalHeads sig) :
    ∀ x ∈ holRules, PreservesAtoms sig p x.2 := by
  intro x mem
  simp only [holRules,baseTypes,baseConstants,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst x
  · exact typeVariable_preserves
  · exact typeOperator_preserves_atoms sig p "bool" 0 (by rw [heads.boolType]; rfl)
  · exact typeOperator_preserves_atoms sig p "fun" 2 (by rw [heads.functionType]; rfl)
  · exact freeVariable_preserves
  · exact application_preserves heads
  · exact abstraction_preserves heads
  · exact equality_preserves_atoms sig heads p
  · exact refl_preserves sig heads p
  · exact trans_preserves sig heads p
  · exact app_preserves sig heads p
  · exact abs_preserves_atoms sig heads p
  · exact beta_preserves_atoms sig heads p
  · exact assume_preserves sig heads p
  · exact eqMp_preserves sig heads p
  · exact deduct_preserves sig heads p
  · exact inst_preservesAtoms sig p
  · exact termPair_preservesAtoms sig p
  · exact instType_preservesAtoms sig p
  · exact typePair_preservesAtoms sig p

mutual
private theorem allSchemas {sig} (s : ArticleReceiver sig) : ∀ t, SchemaOver sig t
  | .tyvar _ => trivial
  | .tyapp op ts => ⟨s.operatorName op,allSchemaList s ts⟩
private theorem allSchemaList {sig} (s : ArticleReceiver sig) : ∀ ts, SchemasOver sig ts
  | [] => trivial
  | t::ts => ⟨allSchemas s t,allSchemaList s ts⟩
end

private theorem owner_preserves {sig ds p} (s : ArticleReceiver sig) (lic : OwnerLicensed sig ds) :
    ∀ n r, OwnerEnv ds n = some r → PreservesAtoms sig p r := by
  intro n r found
  have mem := lookup_mem found
  rcases List.mem_append.mp mem with base | extra
  · exact hol_preserves s.toLogicalHeads (n,r) base
  obtain ⟨d,mem,e⟩ := List.mem_map.mp extra
  have assigned := lic.assigned d mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  cases d with
  | operator o k => exact typeOperator_preserves_atoms sig p _ k (s.operatorName _)
  | undefinedConstant nm =>
    exact constantSchema_preserves_atoms sig p _ _ (s.constantName _) trivial
  | definedConstant c schema =>
    exact articleConstantSchema_preserves_atoms sig p _ _ (s.constantName _) (allSchemas s schema)

/-- Individual accepted roots are genuine source sequents. The represented
hypotheses need no prescribed order and may contain repetitions. -/
theorem owner_derivation_sound {sig ds p fr hs g c}
    (s : ArticleReceiver sig) (lic : OwnerLicensed sig ds)
    (start : ∀ j ∈ hs, SourceAtom sig p j)
    (d : Derivable (presOf (OwnerEnv ds) fr) hs (jd "hol.thm" [g,c])) :
    ∃ th, Mettapedia.Logic.Derives (PolicyPrimitiveRule p) th ∧
      encCT th.sequent.concl = c ∧ EncSet g th.sequent.hyp ∧
      DBOver sig th.sequent.concl.term ∧ ∀ t ∈ th.sequent.hyp, DBOver sig t.term :=
  (atom_of_derivable (owner_preserves s lic) start d).thm_inv

/-- The selected atom may be an earlier node or an imported hypothesis.
The final cache is the result of the actual chronological LogicalFramework walk. -/
theorem owner_walk_sound {sig ds p fr hs g c}
    (s : ArticleReceiver sig) (lic : OwnerLicensed sig ds) (det : EnvDetermined (OwnerEnv ds))
    (start : ∀ j ∈ hs, SourceAtom sig p j)
    {proof root done} (run : runT (OwnerEnv ds) fr hs [] proof = some done)
    (atRoot : lookupT hs done root = some (jd "hol.thm" [g,c])) :
    ∃ th, Mettapedia.Logic.Derives (PolicyPrimitiveRule p) th ∧
      encCT th.sequent.concl = c ∧ EncSet g th.sequent.hyp ∧
      DBOver sig th.sequent.concl.term ∧ ∀ t ∈ th.sequent.hyp, DBOver sig t.term := by
  apply owner_derivation_sound s lic start
  apply (accepts_iff_derivable _ fr det hs _).mp
  refine ⟨proof,root,?_⟩
  rw [Claim.checkImplicit_eq_runT,run]
  simpa only [lookupT_eq (OwnerEnv ds) fr,decide_eq_true_eq] using atRoot

/-- The receiving policy licenses each frozen axiom independently. All other
initial citations are inert data; neither typing nor theorem meaning of any
intermediate atom is assumed. The recovered sequent is exactly the submitted
one when its symbol identities are faithful to the receiver. -/
theorem owner_checked_sequent {sig ds p fr}
    (s : ArticleReceiver sig) (lic : OwnerLicensed sig ds) (determined : determinedOwner ds = true)
    (grants : List Sequent) (data : List Tm)
    (authorize : ∀ q ∈ grants, p q ∧ q.IsBool ∧ DBOver sig q.concl.term ∧
       ∀ h ∈ q.hyp, DBOver sig h.term)
    (target : Sequent) (visible : DBOver sig target.concl.term ∧ ∀ h ∈ target.hyp, DBOver sig h.term)
    (g : Tm) (rep : EncSet g target.hyp) {proof root done}
    (run : runT (OwnerEnv ds) fr (grants.map Compilation.grantAtom ++ data.map givenTm) [] proof = some done)
    (found : lookupT (grants.map Compilation.grantAtom ++ data.map givenTm) done root =
      some (jd "hol.thm" [g,encCT target.concl])) :
    ∃ th, Mettapedia.Logic.Derives (PolicyPrimitiveRule p) th ∧ th.sequent = target ∧
      ∀ a ∈ th.axioms, p a := by
  have start : ∀ j ∈ (grants.map Compilation.grantAtom ++ data.map givenTm), SourceAtom sig p j := by
    intro j member
    rcases List.mem_append.mp member with grant | literal
    · obtain ⟨q,m,rfl⟩ := List.mem_map.mp grant
      obtain ⟨permitted,boolean,clean,hyps⟩ := authorize q m
      let th := Theorem.axiomResult q boolean
      have proved : Mettapedia.Logic.Derives (PolicyPrimitiveRule p) th := by
        apply derives_of_nullary_check (request:=.core (.axiom q)) (nullary:=rfl) (inputsAllowed:=permitted)
        change checkAxiom q = some th
        apply (checkAxiom_eq_some_iff _ _).mpr
        exact ⟨boolean,(theorem_axiomResult_eq_iff_hasParts q boolean th).mp rfl⟩
      exact SourceAtom.thm _ th proved
        (Compilation.represents_list (xs:=Compilation.hypList q) (by simp [Compilation.hypList,th,Theorem.axiomResult])) clean hyps
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp literal; exact .given t
  obtain ⟨th,d,ce,hs,co,ho⟩ := owner_walk_sound s lic (owner_determined determined) start run found
  exact ⟨th,d,Sequent.ext (encSet_reflects sig ho visible.2 hs rep)
    (encCT_injectiveOn sig co visible.1 ce),derives_only_authorized_axioms p d⟩

end Mettapedia.Logic.TierZero.Adequacy.HOL

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleNames
open Mettapedia.Logic Mettapedia.Logic.TierZero.LogicalFramework Mettapedia.Languages.OpenTheory

/-- The receiving vocabulary for the full, escaped source-name presentation. -/
abbrev nameReceiver : ArticleSignature :=
  ⟨normalizedOperator,fun n => .mk (.global n) .undefined⟩

theorem normDB_over (t : DBTerm) : DBOver nameReceiver (normDB t) := by
  induction t with
  | const c a => cases c; exact ⟨rfl,normTy_over a⟩
  | free v => exact ⟨rfl,normTy_over v.ty⟩
  | bound => trivial
  | app _ _ f x => exact ⟨f,x⟩
  | abs a _ body => exact ⟨normTy_over a,body⟩

def normSequent (q : Sequent) : Sequent := ⟨q.hyp.image normChecked,normChecked q.concl⟩

private theorem normChecked_inj (s : Signature) {x y : CanonicalTerm}
    (hx : TermOver s x.term) (hy : TermOver s y.term) (h : normChecked x = normChecked y) : x = y := by
  apply CanonicalTerm.ext_term
  apply term_inj s hx hy
  simpa only [normChecked_encoding] using congrArg encCT h

/-- Within one source signature the complete relabelled sequent identifies
the original conclusion, all of its hypotheses, and every symbol origin. -/
theorem normSequent_inj (s : Signature) {q r : Sequent}
    (qc : TermOver s q.concl.term) (qh : ∀ t ∈ q.hyp, TermOver s t.term)
    (rc : TermOver s r.concl.term) (rh : ∀ t ∈ r.hyp, TermOver s t.term)
    (eq : normSequent q = normSequent r) : q = r := by
  apply Sequent.ext
  · have he := congrArg Sequent.hyp eq
    change q.hyp.image normChecked = r.hyp.image normChecked at he
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,h⟩ := Finset.mem_image.mp (he ▸ (Finset.mem_image_of_mem normChecked hx))
      exact normChecked_inj s (rh y hy) (qh x hx) h ▸ hy
    · intro hx
      obtain ⟨y,hy,h⟩ := Finset.mem_image.mp (he.symm ▸ (Finset.mem_image_of_mem normChecked hx))
      exact normChecked_inj s (qh y hy) (rh x hx) h ▸ hy
  · exact normChecked_inj s qc rc (congrArg Sequent.concl eq)

private theorem normSequent_bool {q : Sequent} (h : q.IsBool) : (normSequent q).IsBool := by
  refine ⟨(congrArg normTy h.1).trans normTy_bool,?_⟩
  intro t ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  exact (congrArg normTy (h.2 x hx)).trans normTy_bool

/-- A root expressed directly with full source-name encodings yields the
corresponding sequent in the relabelled OpenTheory vocabulary. The receiving
policy authorizes each relabelled grant independently. Transport of a package's
definition journal back to its original declaration objects is separate. -/
theorem qualified_walk_sound {ds p fr}
    (lic : OwnerLicensed nameReceiver ds) (det : determinedOwner ds = true)
    (grants : List Sequent) (data : List Tm)
    (authorized : ∀ q ∈ grants, p (normSequent q) ∧ q.IsBool)
    (target : Sequent) (hs : List CanonicalTerm) (members : ∀ x, x ∈ hs ↔ x ∈ target.hyp)
    {proof root done}
    (run : runT (OwnerEnv ds) fr ((grants.map normSequent).map Compilation.grantAtom ++ data.map givenTm) [] proof = some done)
    (found : lookupT ((grants.map normSequent).map Compilation.grantAtom ++ data.map givenTm) done root =
      some (jd "hol.thm" [setT (hs.map fun t => term t.term),term target.concl.term])) :
    ∃ th, Derives (PolicyPrimitiveRule p) th ∧ th.sequent = normSequent target ∧
      ∀ a ∈ th.axioms, p a := by
  apply owner_checked_sequent standardReceiver lic det (grants.map normSequent) data _ (normSequent target) _ _ _ run
  · simpa only [normSequent,normChecked_encoding] using found
  · intro q hq
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hq
    obtain ⟨perm,boolean⟩ := authorized g hg
    refine ⟨perm,normSequent_bool boolean,normDB_over _,?_⟩
    intro x hx
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
    exact normDB_over t.term
  · refine ⟨normDB_over _,?_⟩
    intro x hx
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
    exact normDB_over t.term
  · have eq : (hs.map normChecked).map encCT = hs.map (fun x => term x.term) := by
      simp only [List.map_map,Function.comp_def,normChecked_encoding]
    rw [← eq]
    apply Compilation.represents_list
    intro x
    simp [normSequent,List.mem_map,Finset.mem_image,members]

end Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleNames
