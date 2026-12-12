module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.SubstitutionReflection
public import Mettapedia.Languages.OpenTheory.TheoryClosure
public import Mettapedia.Languages.HOLLight.PrimitiveTransport

/-! Interpretation of atoms on the article board. A theorem carries a
derivation in the least policy-qualified OpenTheory closure. Ordinary data
citations authorize no judgment. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL
open Mettapedia.Languages.OpenTheory
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open OpenTheorySubstitution
open OpenTheorySubstitution.Reflection

inductive SourceAtom (sig : ArticleSignature) (p : AxiomPolicy) : Tm → Prop
  | given (t : Tm) : SourceAtom sig p (givenTm t)
  | ty (a : Ty) (inSig : TyOverSig sig.operator a) : SourceAtom sig p (jd "hol.ty" [encTy a])
  | tm (z : CanonicalTerm) (inSig : DBOver sig z.term) (typeOver : TyOverSig sig.operator z.ty) :
      SourceAtom sig p (jd "hol.tm" [encCT z,encTy z.ty])
  | thm (g : Tm) (out : Theorem) (derivation : Mettapedia.Logic.Derives (PolicyPrimitiveRule p) out)
      (hyp : EncSet g out.sequent.hyp) (clean : DBOver sig out.sequent.concl.term)
      (hyps : ∀ t ∈ out.sequent.hyp, DBOver sig t.term) :
      SourceAtom sig p (jd "hol.thm" [g,encCT out.sequent.concl])
  | typePair (e : Entry sig true) :
      SourceAtom sig p (jd (pairTag true) [pairNode (encoded true e)])
  | termPair (e : Entry sig false) :
      SourceAtom sig p (jd (pairTag false) [pairNode (encoded false e)])

private theorem jd_eq {s t : String} {xs ys : List Tm} :
    jd s xs = jd t ys ↔ s = t ∧ xs = ys := by
  constructor
  · intro h
    change Term.node Head.expr (.cons 0 (sym s) (flds xs)) = Term.node Head.expr (.cons 0 (sym t) (flds ys)) at h
    simp only [Term.node.injEq,Fields.cons.injEq,true_and,sym,Head.sym.injEq,and_true] at h
    exact ⟨h.1,flds_inj h.2⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem SourceAtom.ty_inv {s p t} (h : SourceAtom s p (jd "hol.ty" [t])) :
    ∃ a, encTy a = t ∧ TyOverSig s.operator a := by
  generalize eq : jd "hol.ty" [t] = raw at h
  cases h <;> simp [givenTm,pairTag,jd_eq] at eq
  exact ⟨_,eq.symm,by assumption⟩

theorem SourceAtom.tm_inv {s p t a} (h : SourceAtom s p (jd "hol.tm" [t,a])) :
    ∃ z : CanonicalTerm, encCT z = t ∧ encTy z.ty = a ∧ DBOver s z.term ∧ TyOverSig s.operator z.ty := by
  generalize eq : jd "hol.tm" [t,a] = raw at h
  cases h <;> simp [givenTm,pairTag,jd_eq] at eq
  exact ⟨_,eq.1.symm,eq.2.symm,by assumption,by assumption⟩

theorem SourceAtom.thm_inv {s p g t} (h : SourceAtom s p (jd "hol.thm" [g,t])) :
    ∃ out : Theorem, Mettapedia.Logic.Derives (PolicyPrimitiveRule p) out ∧
      encCT out.sequent.concl = t ∧ EncSet g out.sequent.hyp ∧ DBOver s out.sequent.concl.term ∧
      ∀ x ∈ out.sequent.hyp, DBOver s x.term := by
  generalize eq : jd "hol.thm" [g,t] = raw at h
  cases h <;> simp [givenTm,pairTag,jd_eq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨_,by assumption,rfl,by assumption,by assumption,by assumption⟩

theorem SourceAtom.pair_inv {s p n} (b : Bool) (h : SourceAtom s p (jd (pairTag b) [n])) :
    ∃ e : Entry s b, pairNode (encoded b e) = n := by
  generalize eq : jd (pairTag b) [n] = raw at h
  cases b <;> cases h <;> simp [givenTm,pairTag,jd_eq] at eq <;> exact ⟨_,eq.symm⟩

def PreservesAtoms (sig : ArticleSignature) (policy : AxiomPolicy) (r : Rule) :=
  ∀ (fr : Frame) (args kids : List Tm) (j : Tm), r.instance fr args = some (kids,j) →
    (∀ k ∈ kids, SourceAtom sig policy k) → SourceAtom sig policy j

/-- Runs in an installed rule table preserve source meaning if every installed
schema does. The concrete article table discharges these per-rule obligations. -/
theorem atom_of_derivable {sig : ArticleSignature} {p : AxiomPolicy} {env : Env String}
    {fr : Frame} {hs : List Tm} {j : Tm}
    (rules : ∀ n r, env n = some r → PreservesAtoms sig p r)
    (start : ∀ h ∈ hs, SourceAtom sig p h) (d : Derivable (presOf env fr) hs j) :
    SourceAtom sig p j := by
  refine Derivable.rec (P := presOf env fr) (hyps := hs)
    (motive := fun j _ => SourceAtom sig p j) (fun mem => start _ mem) ?_ d
  intro n args kids j call _ ih
  cases reg : env n with
  | none => simp [presOf,reg] at call
  | some r =>
    apply rules n r reg fr args kids j (by simpa [presOf,reg] using call)
    exact fun k mem => ih k mem rfl

end Mettapedia.Logic.TierZero.Adequacy.HOL

/-! Policy-qualified interpretation of the four installed substitution
rules. The source theorem is built from the interpreted theorem child.
Both pair-rule cases consume the receiver's actual typing evidence. -/
namespace Mettapedia.Logic.TierZero.Adequacy.HOL.OpenTheorySubstitution

open Mettapedia.Languages.OpenTheory
open Mettapedia.Logic
open Mettapedia.Logic.TierZero.LogicalFramework
open Reflection

theorem typePair_preservesAtoms (sig : ArticleSignature) (p : AxiomPolicy) :
    PreservesAtoms sig p typePairRule := by
  intro fr args kids j accepted ready
  obtain ⟨e,rfl⟩ := type_pair_of_formation sig fr args kids j accepted
    (fun t ht => (ready _ ht).ty_inv)
  exact .typePair e

theorem termPair_preservesAtoms (sig : ArticleSignature) (p : AxiomPolicy) :
    PreservesAtoms sig p instPairRule := by
  intro fr args kids j accepted ready
  obtain ⟨e,rfl⟩ := term_pair_of_formation sig fr args kids j accepted (by
    intro t a ht
    obtain ⟨z,hz,ha,zOver,aOver⟩ := (ready _ ht).tm_inv
    obtain ⟨source,_,same⟩ := Mettapedia.Languages.HOLLight.PrimitiveTransport.checkedSource?_complete z
    cases same
    exact ⟨source,hz,ha,zOver,aOver⟩)
  exact .termPair e

theorem phase_preservesAtoms (sig : ArticleSignature) (p : AxiomPolicy) (b : Bool) :
    PreservesAtoms sig p (phaseRule b) := by
  intro fr args kids j accepted ready
  obtain ⟨r⟩ := raw_instance accepted
  have th := ready _ ((r.theorem_child r.inputSet r.inputConcl).mpr ⟨rfl,rfl⟩)
  obtain ⟨input,built,same,reps,conclOver,hypsOver⟩ := th.thm_inv
  have allowed := derives_only_authorized_axioms p built
  have parentRep : Represents sig r.inputSet r.inputConcl input :=
    ⟨same,reps,conclOver,hypsOver⟩
  obtain ⟨next,es,out,_,checked,rep,_⟩ :=
    reflect_stock_instance sig b fr args kids j input p allowed accepted (by
      intro g c hc
      obtain ⟨rfl,rfl⟩ := (r.theorem_child g c).mp hc
      exact parentRep) (fun n hn => SourceAtom.pair_inv b (ready _ hn))
  let request : PrimitiveRequest := .subst (Reader.articleSubst (readSubst b es)) input
  have sourceRule : PolicyPrimitiveRule p [input] out := rule_of_checkPrimitive p request out allowed checked
  have outBuilt : Derives (PolicyPrimitiveRule p) out :=
    .node [input] out sourceRule (by intro x hx; cases List.mem_singleton.mp hx; exact built)
  have outAtom := SourceAtom.thm next.outputSet out outBuilt rep.hypotheses rep.conclusionOver rep.hypothesesOver
  have shape := next.conclusion
  apply (congrArg (SourceAtom sig p) shape).mpr
  exact (congrArg (fun t => SourceAtom sig p (jd "hol.thm" [next.outputSet,t])) rep.conclusion).mp outAtom

theorem inst_preservesAtoms (sig : ArticleSignature) (p : AxiomPolicy) :
    PreservesAtoms sig p instRule := phase_preservesAtoms sig p false

theorem instType_preservesAtoms (sig : ArticleSignature) (p : AxiomPolicy) :
    PreservesAtoms sig p instTypeRule := phase_preservesAtoms sig p true

end Mettapedia.Logic.TierZero.Adequacy.HOL.OpenTheorySubstitution
