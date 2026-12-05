import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.SubstitutionReader
import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.SubstitutionReflection

/-! Discriminators for raw article list order, post-type keys, binders, and
name components. The checked source and kernel computations run separately. -/

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.OpenTheorySubstitution.Controls

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Logic.TierZero.Kernel2
open Mettapedia.Languages.OpenTheory

private def v (n : String) (ty : Ty := Ty.bool) : SourceVar := ⟨Name.global n,ty⟩
private def atom (n : String) (ty : Ty := Ty.bool) := CheckedSourceTerm.ofVariable (v n ty)
private def A := Ty.var (Name.global "A")
private def B := Ty.var (Name.global "B")
private def C := Ty.var (Name.global "C")

private def rawTermList : Entries := [(v "p", atom "q"),(v "p", atom "r")]
private def sourceMap : TermSubst := TermSubst.ofList TypeSubst.empty rawTermList
private def subst : TypeCorrectTermSubstitution := ⟨sourceMap, TermSubst.typeCorrectB_eq_true_iff _ |>.mp (by decide_cbv)⟩
private def p := (atom "p").canonical
private def q := (atom "q").canonical
private def r := (atom "r").canonical
private def src := Theorem.emptyResult {p} p

/-- Two well-typed entries, no namespaces: the article-order term list and
the normalized source primitive produce distinct claims. -/
theorem repeated_term_key :
    substT (termPairs rawTermList) (encCT p) = encCT q ∧
    (checkPrimitive (.subst subst src)).map (fun th => encCT th.sequent.concl) = some (encCT r) ∧
    encCT q ≠ encCT r := by decide_cbv

private def rawTypes : List (Name × Ty) := [(Name.global "A",B),(Name.global "A",C)]

theorem repeated_type_key :
    substT (encTypeSubst ⟨rawTypes⟩) (encTy A) = encTy B ∧
    encTy ((TypeSubst.ofList rawTypes).apply A) = encTy C ∧ encTy B ≠ encTy C := by decide_cbv

/-- A final exact identity cancels a previous entry in the source map. -/
theorem final_identity :
    let xs := [(v "p",atom "q"),(v "p",atom "p")]
    substT (termPairs xs) (encCT p) = encCT q ∧
      (TermSubst.ofList TypeSubst.empty xs).lookup (v "p") = none := by decide_cbv

/-- The replacement for the instantiated variable enters under a binder
as a free variable. Using the pre-instantiation key gives a different body. -/
theorem post_type_key_under_binder :
    let τ := TypeSubst.ofList [(Name.global "A",Ty.bool)]
    let t := encDB (.abs Ty.bool (.free (v "p" A)))
    let m := substT (encTypeSubst τ) t
    substT (termPairs [(v "p", atom "q")]) m = encDB (.abs Ty.bool (.free (v "q"))) ∧
    substT (termPairs [(v "p" A, atom "q" A)]) m = encDB (.abs Ty.bool (.free (v "p"))) ∧
    encVar (v "p") ≠ encVar (v "q") := by decide_cbv

/-- An encoding by component cannot reflect identity across namespaces. -/
theorem namespace_collision :
    let a : SourceVar := ⟨⟨["left"],"p"⟩,Ty.bool⟩
    let b : SourceVar := ⟨⟨["right"],"p"⟩,Ty.bool⟩
    encVar a = encVar b ∧ sourceVarSame a b = false := by decide_cbv

/-- The selected maplet changes both uses of the assumption. The old
hypothesis set and the old conclusion are rejected independently. -/
theorem article_substitution_controls :
    let fr : Frame := ⟨0,[]⟩
    let ps := Reader.lastWins (termPairs rawTermList)
    let g := setT [encCT p]
    let g' := setT [encCT r]
    instRule.instance fr [g,encCT p,pairsValue ps,g',encCT r] =
      some (requests "hol.inst-pair" [(encCT p,encCT r)] g (encCT p) g', jd "hol.thm" [g',encCT r]) ∧
    instRule.instance fr [g,encCT p,pairsValue ps,g,encCT r] = none ∧
    instRule.instance fr [g,encCT p,pairsValue ps,g',encCT q] = none := by decide_cbv

/-- Stable survivor order includes a final identity maplet and an unused key. -/
theorem article_pair_order :
    let xs := [(v "p",atom "q"),(v "q",atom "r"),(v "p",atom "r"),(v "w",atom "w")]
    Reader.lastWins (termPairs xs) = termPairs [(v "q",atom "r"),(v "p",atom "r"),(v "w",atom "w")] := by
  decide_cbv

/-- Pair-checking children and the theorem premise use distinct judgment
heads. The exact image of the input set accepts any order and repetition;
omitting a surviving hypothesis, or adding another one, fails. -/
theorem arbitrary_output_set_checks :
    let fr : Frame := ⟨0,[]⟩
    let ps := [(encCT p,encCT r)]
    let g := setT [encCT p,encCT q,encCT p]
    let g' := setT [encCT q,encCT r,encCT q]
    instRule.instance fr [g,encCT p,pairsValue ps,g',encCT r] =
      some (requests "hol.inst-pair" ps g (encCT p) g', jd "hol.thm" [g',encCT r]) ∧
    instRule.instance fr [g,encCT p,pairsValue ps,setT [encCT r],encCT r] = none ∧
    instRule.instance fr [g,encCT p,pairsValue ps,setT [encCT q,encCT r,encCT p],encCT r] = none := by
  decide_cbv

private def receiver : ArticleSignature :=
  ⟨fun n => .mk (Name.global n) .undefined, fun n => .mk (Name.global n) .undefined⟩

private theorem boolVarOver (n : String) : VarOverSig receiver.operator (v n) := by
  refine ⟨rfl, ?_⟩
  exact ⟨rfl,trivial⟩

private theorem atomOver (n : String) : DBOver receiver (atom n).canonical.term := by
  change DBOver receiver ((SourceTerm.var _ _).toDB [])
  simp only [SourceTerm.toDB,boundIndex]
  exact boolVarOver n

private def pairPR : Reflection.TermEntry receiver :=
  ⟨v "p",atom "r",boolVarOver _,atomOver _,rfl⟩

/-- Only the hypothesis set and primitive grant history of the input are
available. Raw accepted children recover a source primitive on the permuted,
duplicate-containing representation. -/
theorem recovered_from_raw_children :
    let g' := setT [encCT q,encCT r,encCT q]
    let input := Theorem.emptyResult {p,q} p
    ∃ (s : TypeCorrectTermSubstitution) (out : Theorem),
      checkPrimitive (.subst s input) = some out ∧ Reflection.Represents receiver g' (encCT r) out ∧
      out.axioms = ∅ := by
  let g := setT [encCT p,encCT q,encCT p]
  let g' := setT [encCT q,encCT r,encCT q]
  let input := Theorem.emptyResult {p,q} p
  let ps := [(encCT p,encCT r)]
  let args := [g, encCT p, pairsValue ps, g', encCT r]
  let kids := requests "hol.inst-pair" ps g (encCT p) g'
  have parent : Reflection.Represents receiver g (encCT p) input := by
    refine ⟨rfl,?_,atomOver _,?_⟩
    · refine ⟨_,setMembers_setT _,?_⟩
      intro x
      change x ∈ [encCT p,encCT q,encCT p] ↔ ∃ z ∈ ({p,q} : Finset CanonicalTerm), encCT z = x
      simp only [List.mem_cons,List.mem_nil_iff,Finset.mem_insert,Finset.mem_singleton,
        or_false]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨p,Or.inl rfl,rfl⟩
        · exact ⟨q,Or.inr rfl,rfl⟩
        · exact ⟨p,Or.inl rfl,rfl⟩
      · rintro ⟨_,rfl | rfl,rfl⟩ <;> simp
    · intro t h
      change t ∈ ({p,q} : Finset CanonicalTerm) at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> exact atomOver _
  obtain ⟨raw,es,out,_,checked,_,result,support,_⟩ :=
    Reflection.reflect_instance receiver false ⟨0,[]⟩ args kids (jd "hol.thm" [g',encCT r])
      input (fun _ => False) (by simp [input,Theorem.emptyResult])
      arbitrary_output_set_checks.1 (by
        intro h c mem
        change jd "hol.thm" [h,c] ∈ [jd "hol.thm" [g,encCT p],givenTm (pairsValue ps),
          jd "hol.inst-pair" [pairNode (encCT p,encCT r)],givenTm g'] at mem
        simp [jd,ex,givenTm,flds,sym] at mem
        obtain ⟨rfl,rfl⟩ := mem
        exact parent) (by
        intro n mem
        change jd "hol.inst-pair" [n] ∈ [jd "hol.thm" [g,encCT p],givenTm (pairsValue ps),
          jd "hol.inst-pair" [pairNode (encCT p,encCT r)],givenTm g'] at mem
        simp [jd,ex,givenTm,flds,sym] at mem
        exact ⟨pairPR, by rw [mem]; decide_cbv⟩)
  have eq := raw.conclusion
  simp only [jd,ex,flds,Term.node.injEq,Fields.cons.injEq,and_true,true_and] at eq
  refine ⟨_,out,checked,?_,support⟩
  change Reflection.Represents receiver g' (encCT r) out
  exact (congrArg₂ (fun g p => Reflection.Represents receiver g p out) eq.1 eq.2).mpr result

end Mettapedia.Logic.TierZero.Adequacy.HOL.OpenTheorySubstitution.Controls

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.OpenTheorySubstitution.Controls
open Mettapedia.Logic.TierZero.Kernel2 Mettapedia.Languages.OpenTheory

private def namedLambda (binder body : String) : SourceTerm :=
  .abs (.global binder) Ty.bool (.var (.global body) Ty.bool)

private def encodedLambda (binder body : String) : Tm :=
  encDB ((namedLambda binder body).toDB [])

private def lambdaEquation (f : Tm) := eqT (funT boolT boolT) f f

private def changeX : TypeCorrectTermSubstitution :=
  ⟨TermSubst.ofList TypeSubst.empty [(v "x",atom "y")],
    (TermSubst.typeCorrectB_eq_true_iff _).mp (by decide_cbv)⟩

private def constantFunction : CanonicalTerm :=
  ⟨.abs Ty.bool (.free (v "x")),Ty.function Ty.bool Ty.bool,by simp [DBTerm.inferType,v]⟩

private def substitutedSource := do
  let before ← checkPrimitive (.core (.refl constantFunction))
  let after ← checkPrimitive (.subst changeX before)
  return encCT after.sequent.concl

private def substitutedKernel :=
  let initial := [givenTm (str "x"),givenTm (str "y"),
    givenTm (pairsValue [(varT "x" boolT,varT "y" boolT)]),givenTm (setT [])]
  let proof := [("hol:ty.bool",[]),("hol:tm.var",[Kid.hyp 0,.node 0]),
    ("hol:tm.var",[.hyp 1,.node 0]),("hol:tm.abs",[.node 2,.node 1]),
    ("hol:REFL",[.node 3]),("hol:inst-pair",[.node 1,.node 2]),
    ("hol:INST",[.node 4,.hyp 2,.node 5,.hyp 3])]
  (runT (envOf holRules) ⟨0,[]⟩ initial [] proof).bind fun done => lookupT initial done (.node 6)

private theorem source_result : substitutedSource = some (lambdaEquation (encodedLambda "z" "y")) := by decide +kernel

private theorem kernel_result :
    substitutedKernel = some (jd "hol.thm" [setT [],lambdaEquation (encodedLambda "z" "y")]) := by decide +kernel

/-- Substituting y for free x in λy.x leaves y free. Two distinct choices
of fresh binder give one canonical atom. Both computations distinguish the
captured result λy.y from the actual outcome of this proof. -/
theorem named_capture_control :
    (namedLambda "z" "y" ≠ namedLambda "w" "y") ∧
    encodedLambda "z" "y" = encodedLambda "w" "y" ∧
    substitutedSource = some (lambdaEquation (encodedLambda "z" "y")) ∧
    substitutedKernel = some (jd "hol.thm" [setT [],lambdaEquation (encodedLambda "w" "y")]) ∧
    substitutedSource ≠ some (lambdaEquation (encodedLambda "y" "y")) ∧
    substitutedKernel ≠ some (jd "hol.thm" [setT [],lambdaEquation (encodedLambda "y" "y")]) := by
  constructor
  · intro eq
    have same := congrArg (fun t => match t with | SourceTerm.abs n _ _ => n.component | _ => "") eq
    exact (by decide : ("z" : String) ≠ "w") same
  · rw [source_result,kernel_result]
    decide +kernel

end Mettapedia.Logic.TierZero.Adequacy.HOL.OpenTheorySubstitution.Controls

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.OpenTheorySubstitution.Controls
open Mettapedia.Logic.TierZero.Kernel2 Mettapedia.Languages.OpenTheory

private def identityFunction : CheckedSourceTerm :=
  ⟨namedLambda "x" "x",Ty.function Ty.bool Ty.bool,by simp [namedLambda,SourceTerm.inferType]⟩

/-- The stock raw substitution for {x} ⊢ x may include w:bool ↦ λx.x.
The reader drops this unused key, and the term-level source substitution
leaves x unchanged. The same key at an observed w is retained, where the
kernel refuses the mismatched pair. -/
theorem unused_wrong_type :
    let x := (atom "x").canonical
    let entries : Entries := [(v "w",identityFunction)]
    let table := TermSubst.ofList TypeSubst.empty entries
    let pairs := Reader.lastWins (termPairs entries)
    table.typeCorrectB = false ∧ table.applyDB x.term = x.term ∧
    Reader.usedPairs pairs [encCT x,encCT x] = [] ∧
    Reader.usedPairs pairs [encVar (v "w")] = pairs ∧
    instPairRule.solve ⟨0,[]⟩ [jd "hol.tm" [encVar (v "w"),boolT],
      jd "hol.tm" [encCT identityFunction.canonical,funT boolT boolT]] = none := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide_cbv
  · apply (DBTerm.same_eq_true_iff _ _).mp
    decide_cbv
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Mettapedia.Logic.TierZero.Adequacy.HOL.OpenTheorySubstitution.Controls
