module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessTypeScope

/-! # Exact reverse operation for source HOL type instantiation -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph HOLNativeInference Compiler
open HOLNativeInference.TypeInstantiation HOLNativeTypeTotal

private def Acts (v : Vocabulary) (g out : Graph) (ss : List (Ty × Ty)) (i j : Id) :=
  ∀ t : CanonicalTerm, Address v g i t → Address v out j ((SourceSubstitution.typeOnlySubstitution ss).apply t)

private theorem acted (h : Healthy out) (ordered : TypeOrder out) (e : Extends g out)
    (maps : TypeMaplets v g es ss) (trace : TermTrace g es out i j) (physical : RootTypeImage g out es i j) :
    Acts v g out ss i j := by
  intro t input
  obtain ⟨x⟩ := input
  obtain ⟨old,new,ro,rn,ty,need⟩ := physical
  obtain ⟨k,d,n⟩ := new
  have eq := Option.some.inj (ro.symm.trans x.closed.row)
  have oldTy := congrArg TermNode.ty eq
  have zero : n = 0 := need.trans (congrArg TermNode.need eq)
  subst n
  let target := (SourceSubstitution.typeOnlySubstitution ss).apply t
  have src : Reads v out [] j (mapDB (SourceSubstitution.typeAction ss) t.term) :=
    traced_readback h ordered e maps trace .nil x.source
  have valid : TypeAt v out d (SourceSubstitution.typeAction ss t.ty) :=
    typeImage_exact ordered e maps ty (type_live (h.rows _ _ rn)) (oldTy.symm ▸ x.typed)
  have resultTy : target.ty = SourceSubstitution.typeAction ss t.ty := SourceSubstitution.apply_type ss t.ty
  exact ⟨⟨d,⟨k,rn⟩,resultTy.symm ▸ valid,by
    change Reads v out [] j ((SourceSubstitution.typeOnlySubstitution ss).raw.applyDB t.term)
    rwa [← mapDB_exact]⟩⟩

private theorem combine {A B : Type} {P Q R : A → B → Prop} {xs ys} (p : List.Forall₂ P xs ys)
    (q : List.Forall₂ Q xs ys) (f : ∀ a b, P a b → Q a b → R a b) : List.Forall₂ R xs ys := by
  induction p with
  | nil => exact .nil
  | cons hd tl ih => cases q with | cons rh rt => exact .cons (f _ _ hd rh) (ih rt)

private theorem idAction (t : CanonicalTerm) : (SourceSubstitution.typeOnlySubstitution []).apply t = t := by
  apply CanonicalTerm.ext_term
  change (SourceSubstitution.typeOnlySubstitution []).raw.applyDB t.term = _
  rw [← mapDB_exact]
  generalize t.term = raw
  induction raw with
  | free x => cases x; simp [mapDB,SourceSubstitution.typeAction_nil]
  | _ => simp_all [mapDB,SourceSubstitution.typeAction_nil]

private theorem same_inputs (g : Graph) (v : Vocabulary) (roots : List Id) : List.Forall₂ (Acts v g g []) roots roots := by
  induction roots with
  | nil => exact .nil
  | cons i is ih => exact .cons (fun t yes => by simpa [idAction] using yes) ih

private theorem hypothesized {hs roots : List Id} {ys : Finset CanonicalTerm}
    (paired : List.Forall₂ (Acts v g out ss) hs roots) (source : Correspond (Address v g) hs ys) :
    Correspond (Address v out) roots (ys.image (SourceSubstitution.typeOnlySubstitution ss).apply) := by
  constructor
  · intro j hj
    obtain ⟨i,hi,act⟩ : ∃ i ∈ hs, Acts v g out ss i j := by
      clear source
      induction paired with
      | nil => simp at hj
      | cons hd tl ih =>
        rcases List.mem_cons.mp hj with rfl | m
        · exact ⟨_,List.mem_cons_self,hd⟩
        · obtain ⟨a,ma,entry⟩ := ih m
          exact ⟨a,List.mem_cons_of_mem _ ma,entry⟩
    obtain ⟨t,mt,old⟩ := source.1 i hi
    exact ⟨_,Finset.mem_image_of_mem _ mt,act t old⟩
  · intro t mt
    obtain ⟨t0,member,eq⟩ := Finset.mem_image.mp mt
    subst t
    obtain ⟨i,hi,old⟩ := source.2 t0 member
    obtain ⟨j,hj,act⟩ : ∃ j ∈ roots, Acts v g out ss i j := by
      clear source
      induction paired with
      | nil => simp at hi
      | cons hd tl ih =>
        rcases List.mem_cons.mp hi with rfl | m
        · exact ⟨_,List.mem_cons_self,hd⟩
        · obtain ⟨a,ma,entry⟩ := ih m
          exact ⟨a,List.mem_cons_of_mem _ ma,entry⟩
    exact ⟨_,hj,act t0 old⟩

theorem instType_complete {v g p ms gs es ss} {a c : Theorem} (h : Healthy g) (keys : checkTypeKeys g = true)
    (maps : TypeMaplets v g es ss) (input : Exact v g ms p a)
    (source : (InferenceRequest.instType ss a).check = some c) :
    ∃ out r, fireWith graphBinding gs g (.instType es) [p] = some (out,r) ∧ Healthy out ∧
      Extends g out ∧ checkTypeKeys out = true ∧ Exact v out ms r c := by
  have good : (p.conclusion :: p.hypotheses).all (closedB g) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    rcases List.mem_cons.mp hi with rfl | m
    · obtain ⟨x⟩ := input.conclusion
      simp [closedB,x.closed.row]
    · obtain ⟨_,_,⟨x⟩⟩ := input.hypotheses.1 i m
      simp [closedB,x.closed.row]
  obtain ⟨out,rs,run,growth,healthy,outKeys,images⟩ := substituteTypes_total_of_healthy h keys good maps.valid
  have actions : List.Forall₂ (Acts v g out ss) (p.conclusion :: p.hypotheses) rs := by
    by_cases empty : es = []
    · subst es; cases maps
      have eq : (g,p.conclusion :: p.hypotheses) = (out,rs) := by simpa [substituteTypes,good,validTypeMap,guard] using run
      cases eq; exact same_inputs _ _ _
    · have tr := (substituteTypes_trace empty run).2
      exact combine tr images (fun _ _ => acted healthy (checkTypeKeys_order outKeys) growth.grows maps)
  cases actions with | cons root hs =>
    have ret := Option.some.inj source
    change substituteTheorem (SourceSubstitution.typeOnlySubstitution ss) a = c at ret
    subst c
    exact ⟨out,_,Option.bind_eq_some_iff.mpr ⟨_,run,rfl⟩,healthy,growth.grows,outKeys,root _ input.conclusion,
      hypothesized hs input.hypotheses,input.support⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
