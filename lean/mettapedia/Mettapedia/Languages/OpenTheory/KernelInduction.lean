module

public import Mettapedia.Languages.OpenTheory.BinderRenaming
public import Mettapedia.Languages.OpenTheory.Definitions
public import Mettapedia.Languages.OpenTheory.DerivedRulesConnectives

/-!
# Induction over provable sequents

`KernelProvable.least`: what holds of the axioms and is kept by the kernel's rules holds of every provable sequent. Its
cases speak of hypotheses, types and terms; the requests and the evidence of the kernel are taken apart in the proof.

Two consequences: the axioms can be exchanged for others that prove them (`KernelProvable.of_axioms`), and hypotheses
that are provable can be cut, all at once (`KernelProvable.cut`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.OpenTheory

open Mettapedia.Logic
open CanonicalTerm (equalityDB)

/-- The parts of an application: the function goes from the type of the argument to the type of the result. -/
theorem CanonicalTerm.ApplicationSemantics.parts {f x y : CanonicalTerm}
    (h : CanonicalTerm.ApplicationSemantics f x y) :
    f.ty = .function x.ty y.ty ∧ y.term = .app f.term x.term := by
  obtain ⟨_, c, dest, rfl, same⟩ := h
  have function : f.ty = .function x.ty c := Ty.eq_function_of_destFunction? dest
  have checked := y.checked
  rw [same] at checked
  have result : y.ty = c := DBTerm.inferType_unique checked (DBTerm.inferType_app_of (function ▸ f.checked) x.checked)
  exact ⟨function.trans (by rw [result]), same⟩

namespace KernelProvable

/-- **Induction over provable sequents**: what holds of the axioms and is kept by the rules holds of every provable
sequent. -/
theorem least {policy : AxiomPolicy} (P : Finset CanonicalTerm → DBTerm → Prop)
    (axioms : ∀ s : Sequent, policy s → s.IsBool → P s.hyp s.concl.term)
    (assume : ∀ t : CanonicalTerm, t.IsBool → P {t} t.term)
    (refl : ∀ {t : DBTerm} {ty : Ty}, t.inferType [] = some ty → P ∅ (equalityDB ty t t))
    (mkComb : ∀ {A B : Finset CanonicalTerm} {a b : Ty} {f g x y : DBTerm}, P A (equalityDB (.function a b) f g) →
      P B (equalityDB a x y) → P (A ∪ B) (equalityDB b (.app f x) (.app g y)))
    (deductAntisym : ∀ {A B : Finset CanonicalTerm} (p q : CanonicalTerm), P A p.term → P B q.term →
      P (A.erase q ∪ B.erase p) (equalityDB .bool p.term q.term))
    (eqMp : ∀ {A B : Finset CanonicalTerm} {p q : DBTerm}, P A (equalityDB .bool p q) → P B p → P (A ∪ B) q)
    (abs : ∀ {A : Finset CanonicalTerm} {ty : Ty} {l r : DBTerm} (v : SourceVar), P A (equalityDB ty l r) →
      ¬ FreeInHypotheses v A → P A (equalityDB (.function v.ty ty) (.abs v.ty (DBTerm.closeFreeAt v 0 l))
        (.abs v.ty (DBTerm.closeFreeAt v 0 r))))
    (betaConv : ∀ {a ty : Ty} {t x : DBTerm}, (DBTerm.app (.abs a t) x).inferType [] = some ty →
      P ∅ (equalityDB ty (.app (.abs a t) x) (DBTerm.instantiateAt x 0 t)))
    (subst : ∀ {A : Finset CanonicalTerm} {p : DBTerm} (S : TypeCorrectTermSubstitution), P A p →
      P (S.applyHypotheses A) (S.raw.applyDB p))
    {hyp : Finset CanonicalTerm} {concl : DBTerm} (proved : KernelProvable policy hyp concl) : P hyp concl := by
  obtain ⟨out, derived, rfl, rfl⟩ := proved
  induction derived with
  | node premises out rule subs ih =>
      obtain ⟨request, rfl, allowed, ⟨evidence⟩⟩ := rule
      cases evidence with
      | core evidence =>
          cases evidence with
          | «axiom» boolean parts =>
              rw [parts.2.1, parts.2.2]
              exact axioms _ allowed boolean
          | «assume» boolean parts =>
              rw [parts.2.1, parts.2.2]
              exact assume _ boolean
          | refl _ construction parts =>
              rw [parts.2.1, parts.2.2, construction.2]
              exact refl (CanonicalTerm.checked _)
          | app _ _ _ _ _ _ _ viewF viewX left right construction parts =>
              have first := ih _ (by simp only [PrimitiveRequest.premises]; exact List.mem_cons_self)
              have second := ih _ (by
                simp only [PrimitiveRequest.premises]; exact List.mem_cons_of_mem _ List.mem_cons_self)
              rw [viewF.2, left.parts.1] at first
              rw [viewX.2] at second
              rw [parts.2.1, parts.2.2, construction.2, left.parts.2, right.parts.2]
              exact mkComb first second
          | deductAntisym _ construction parts =>
              have first := ih _ (by simp only [PrimitiveRequest.premises]; exact List.mem_cons_self)
              have second := ih _ (by
                simp only [PrimitiveRequest.premises]; exact List.mem_cons_of_mem _ List.mem_cons_self)
              have boolean := (derives_isBool (subs _ (by
                simp only [PrimitiveRequest.premises]; exact List.mem_cons_self))).1
              rw [parts.2.1, parts.2.2, construction.2, boolean]
              exact deductAntisym _ _ first second
          | eqMp _ _ view same parts =>
              have first := ih _ (by simp only [PrimitiveRequest.premises]; exact List.mem_cons_self)
              have second := ih _ (by
                simp only [PrimitiveRequest.premises]; exact List.mem_cons_of_mem _ List.mem_cons_self)
              have boolean := (derives_isBool (subs _ (by
                simp only [PrimitiveRequest.premises]; exact List.mem_cons_of_mem _ List.mem_cons_self))).1
              rw [view.2, same, boolean] at first
              rw [parts.2.1, parts.2.2]
              exact eqMp first second
      | binding evidence =>
          cases evidence with
          | abs fresh _ _ _ _ _ view left right construction parts =>
              have input := ih _ (by simp only [PrimitiveRequest.premises]; exact List.mem_cons_self)
              rw [view.2] at input
              obtain rfl := (CanonicalTerm.abstractFree_eq_iff _ _ _).mpr left
              obtain rfl := (CanonicalTerm.abstractFree_eq_iff _ _ _).mpr right
              rw [parts.2.1, parts.2.2, construction.2]
              exact abs _ input fresh
          | betaConv _ _ reduction construction parts =>
              obtain ⟨domain, body, argument, whole, result⟩ := reduction
              rw [parts.2.1, parts.2.2, construction.2, whole, result]
              exact betaConv (whole ▸ CanonicalTerm.checked _)
      | subst image =>
          have input := ih _ (by simp only [PrimitiveRequest.premises]; exact List.mem_cons_self)
          rw [image.2.1.unique (applyHypotheses_semantics _ _), image.2.2]
          exact subst _ input

/-- **The axioms can be exchanged** for others that prove them. -/
theorem of_axioms {policy policy' : AxiomPolicy} {hyp : Finset CanonicalTerm} {concl : DBTerm}
    (proved : KernelProvable policy hyp concl)
    (axioms : ∀ s : Sequent, policy s → s.IsBool → KernelProvable policy' s.hyp s.concl.term) :
    KernelProvable policy' hyp concl :=
  least (KernelProvable policy') axioms assume refl mkComb deductAntisym eqMp abs betaConv subst proved

/-- **Cut**, for all hypotheses at once. -/
theorem cut {policy : AxiomPolicy} {hyp hyp' : Finset CanonicalTerm} {concl : DBTerm}
    (proved : KernelProvable policy hyp concl) (given : ∀ t ∈ hyp, KernelProvable policy hyp' t.term)
    (boolean : ∀ t ∈ hyp', t.IsBool) : KernelProvable policy hyp' concl := by
  suffices all : ∀ s : Finset CanonicalTerm, (∀ t ∈ s, t.IsBool) → (∀ t ∈ s, KernelProvable policy hyp' t.term) →
      KernelProvable policy (s ∪ hyp') concl → KernelProvable policy hyp' concl from
    all hyp proved.hyp_isBool given (proved.weaken Finset.subset_union_left fun t mem =>
      (Finset.mem_union.mp mem).elim (proved.hyp_isBool t) (boolean t))
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ _ h => h.congr_hyp (Finset.empty_union hyp')
  | insert a s _ ih =>
      intro booleans given h
      refine ih (fun t mem => booleans t (Finset.mem_insert_of_mem mem))
        (fun t mem => given t (Finset.mem_insert_of_mem mem))
        ((proveHyp a (given a (Finset.mem_insert_self a s)) h).weaken ?_ fun t mem =>
          (Finset.mem_union.mp mem).elim (fun mem => booleans t (Finset.mem_insert_of_mem mem)) (boolean t))
      intro t mem
      rw [Finset.mem_union, Finset.mem_erase, Finset.mem_union, Finset.mem_insert] at mem
      rw [Finset.mem_union]
      tauto

end KernelProvable

end Mettapedia.Languages.OpenTheory
