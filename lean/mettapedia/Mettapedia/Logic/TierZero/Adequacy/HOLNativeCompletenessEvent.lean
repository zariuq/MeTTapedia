module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessBinary
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessNamed
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessAbstraction
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessInstType
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeExactOrdinary

/-! # Exact reverse simulation of source HOL proof occurrences -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph HOLNativeInference Compiler

/-- The selected primitive has precisely the submitted source operands. The
binary clauses contain no graph or execution premises. -/
inductive Prepared (v : Vocabulary) (g : Graph) (ms : Array Sequent) (gs : Array Id) : Primitive → RuleRequest → Prop
  | refl {i t} (input : Resident v g i t) : Prepared v g ms gs (.refl i) (.inference (.refl t))
  | assume {i t} (input : Resident v g i t) : Prepared v g ms gs (.assume i) (.inference (.assume t))
  | inst {es ss p} (map : Ordinary.SourceMaplets v g es ss) : Prepared v g ms gs (.inst es) (.inference (.inst ss p))
  | instType {es ss p} (map : TypeMaplets v g es ss) : Prepared v g ms gs (.instType es) (.inference (.instType ss p))
  | abs {d b p} (type : TypeAt v g d b.ty) : Prepared v g ms gs (.abs b.name d) (.inference (.abs b p))
  | beta {i t} (input : NamedLayout v g i t.source) : Prepared v g ms gs (.beta i) (.inference (.beta t))
  | grant {k i s} (source : ms[k]? = some s) (slot : gs[k]? = some i) (input : Resident v g i s.concl) :
      Prepared v g ms gs (.axiom k) (.axiom s)
  | trans {p q} : Prepared v g ms gs .trans (.inference (.trans p q))
  | mkComb {p q} : Prepared v g ms gs .mkComb (.inference (.mkComb p q))
  | eqMp {p q} : Prepared v g ms gs .eqMp (.inference (.eqMp p q))
  | deduct {p q} : Prepared v g ms gs .deductAntisym (.inference (.deductAntisym p q))

private def NameCell.later {v g h i k t} (n : NameCell v g i k t) (e : Extends g h) (names : g.named = h.named) :
    NameCell v h i k t := ⟨n.id,names ▸ n.row,n.term,n.source,n.resident.later e⟩

theorem NamedLayout.later {v g h i t} (n : NamedLayout v g i t) (e : Extends g h) (names : g.named = h.named) :
    NamedLayout v h i t := by
  induction n with
  | var ty row => exact .var (ty.later e) (row.later e names)
  | const f ty row => exact .const f (ty.later e) (row.later e names)
  | app _ _ row l r => exact .app l r (row.later e names)
  | abs ty _ row b => exact .abs (ty.later e) b (row.later e names)

theorem Prepared.later {v g h ms gs op src} (p : Prepared v g ms gs op src) (e : Extends g h)
    (names : g.named = h.named) : Prepared v h ms gs op src := by
  cases p with
  | refl x => exact .refl (x.later e)
  | assume x => exact .assume (x.later e)
  | grant s slot x => exact .grant s slot (x.later e)
  | beta x => exact .beta (x.later e names)
  | abs ty => exact .abs (ty.later e)
  | instType m => exact .instType (m.later e)
  | inst m => exact .inst (m.later e)
  | trans => exact .trans
  | mkComb => exact .mkComb
  | eqMp => exact .eqMp
  | deduct => exact .deduct

private theorem eq_output {v g p q ms k} {a b c : Theorem} (x : Exact v g ms p a) (y : Exact v g ms q b)
    (concl : Address v g k c.sequent.concl) (ax : c.axioms = a.axioms ∪ b.axioms)
    (hs : c.sequent.hyp = a.sequent.hyp ∪ b.sequent.hyp) : Exact v g ms (binaryParts p q k) c :=
  ⟨concl, hs.symm ▸ x.hypotheses.union y.hypotheses, ax.symm ▸ x.support.union y.support⟩

private theorem two {A B : Type} {R : A → B → Prop} {a b : B} {xs : List A} (h : List.Forall₂ R xs [a,b]) :
    ∃ x y, xs = [x,y] ∧ R x a ∧ R y b := by
  cases h with | cons p tail =>
    cases tail with | cons q last =>
      cases last
      exact ⟨_,_,rfl,p,q⟩

theorem event_complete {v g ms gs op src} {ps : List Parts} {c : Theorem} {policy : AxiomPolicy}
    [DecidablePred policy] (h : Healthy g) (keys : checkTypeKeys g = true) (roles : Roles v g) (ready : Prepared v g ms gs op src)
    (parents : List.Forall₂ (Exact v g ms) ps src.premises) (source : src.check policy = some c) :
    ∃ out p, fireWith graphBinding gs g op ps = some (out,p) ∧ Healthy out ∧ Extends g out ∧ Exact v out ms p c := by
  cases ready with
  | @refl i t r =>
    cases parents
    obtain ⟨d,constructed,parts⟩ := (checkRefl_eq_some_iff ..).mp source
    obtain ⟨out,k,run,ext,health,_,rep⟩ := equal_source roles h r r rfl
    have same : c.sequent.concl = CanonicalTerm.equalityOfSameType t t rfl := parts.2.2.trans (CanonicalTerm.ext_term constructed.2)
    exact ⟨out,⟨[],k,[]⟩,by simp [fireWith,run],health,ext,same.symm ▸ rep,
      by simp [Correspond,parts.2.1],by simp [Correspond,parts.1]⟩
  | @assume i t r =>
    cases parents
    obtain ⟨bool,parts⟩ := (checkAssume_eq_some_iff ..).mp source
    exact ⟨g,⟨[i],i,[]⟩,by simp [fireWith,r.isBoolean roles bool],h,.refl _,
      parts.2.2.symm ▸ ⟨r⟩,by simpa [Correspond,parts.2.1,Address] using Nonempty.intro r,
      by simp [Correspond,parts.1]⟩
  | @grant k i s sel slot r =>
    cases parents
    obtain ⟨closed,_,boo,parts⟩ := (RuleRequest.check_eq_some_iff ..).mp source
    exact ⟨g,⟨[],i,[k]⟩,by simp [fireWith,slot,r.isBoolean roles boo.1],h,.refl _,
      parts.2.2.symm ▸ ⟨r⟩,by simp [Correspond,parts.2.1,closed],by simpa [Correspond,parts.1] using sel⟩
  | @inst es ss a map =>
    change List.Forall₂ _ ps [a] at parents
    cases parents with | cons exactParent tl =>
      cases tl
      exact Ordinary.exact_inst_complete graphBinding gs h map exactParent source
  | @instType es ss a map =>
    change List.Forall₂ _ ps [a] at parents
    cases parents with | cons exactParent tl =>
      cases tl
      obtain ⟨out,p,run,good,ext,_,meaning⟩ := instType_complete h keys map exactParent source
      exact ⟨out,p,run,good,ext,meaning⟩
  | @abs d b a ty =>
    change List.Forall₂ _ ps [a] at parents
    cases parents with | cons exactParent tl =>
      cases tl
      obtain ⟨out,k,run,good,ext,meaning⟩ := abs_complete h roles ty exactParent source gs
      exact ⟨out,_,run,good,ext,meaning⟩
  | @beta i t lay =>
    cases parents
    obtain ⟨out,k,run,health,ext,rep⟩ := beta_complete h roles lay source gs
    obtain ⟨_,_,_,_,_,parts⟩ := (checkSourceBeta_eq_some_iff ..).mp source
    exact ⟨out,⟨[],k,[]⟩,run,health,ext,rep,by simp [Correspond,parts.2.1],by simp [Correspond,parts.1]⟩
  | @trans a b =>
    obtain ⟨p,q,rfl,pr,qr⟩ := two (a := a) (b := b) parents
    obtain ⟨x⟩ := pr.conclusion; obtain ⟨y⟩ := qr.conclusion
    obtain ⟨out,k,run,health,ext,rep⟩ := trans_complete h roles x y source gs
    obtain ⟨_,_,_,_,_,_,_,_,_,parts⟩ := (checkTrans_eq_some_iff ..).mp source
    exact ⟨out,_,run,health,ext,eq_output (pr.later ext) (qr.later ext) rep parts.1 parts.2.1⟩
  | @mkComb a b =>
    obtain ⟨p,q,rfl,pr,qr⟩ := two (a := a) (b := b) parents
    obtain ⟨x⟩ := pr.conclusion; obtain ⟨y⟩ := qr.conclusion
    obtain ⟨out,k,run,health,ext,rep⟩ := mkComb_complete h roles x y source gs
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,parts⟩ := (checkApp_eq_some_iff ..).mp source
    exact ⟨out,_,run,health,ext,eq_output (pr.later ext) (qr.later ext) rep parts.1 parts.2.1⟩
  | @eqMp a b =>
    obtain ⟨p,q,rfl,pr,qr⟩ := two (a := a) (b := b) parents
    obtain ⟨x⟩ := pr.conclusion; obtain ⟨y⟩ := qr.conclusion
    obtain ⟨k,run,rep⟩ := eqMp_complete h roles x y source gs
    obtain ⟨_,_,_,_,parts⟩ := (checkEqMp_eq_some_iff ..).mp source
    exact ⟨g,_,run,h,.refl _,eq_output pr qr rep parts.1 parts.2.1⟩
  | @deduct a b =>
    obtain ⟨p,q,rfl,pr,qr⟩ := two (a := a) (b := b) parents
    obtain ⟨x⟩ := pr.conclusion; obtain ⟨y⟩ := qr.conclusion
    obtain ⟨out,k,run,health,ext,rep⟩ := deduct_complete h roles x y source gs
    obtain ⟨_,_,parts⟩ := (checkDeductAntisym_eq_some_iff ..).mp source
    have l := pr.hypotheses.erase (fun _ _ rc => Address.iff h rc qr.conclusion)
    have r := qr.hypotheses.erase (fun _ _ rc => Address.iff h rc pr.conclusion)
    have neq (k : Id) : (fun i : Id => i != k) = (fun i => decide (i ≠ k)) := by
      funext i; by_cases eq : i = k <;> simp [eq]
    exact ⟨out,_,run,health,ext,rep,by
      simpa [unionParts,parts.2.1,neq] using
        (l.union r).map (S := Address v out) (fun _ _ rc => rc.elim fun old => Nonempty.intro (old.later ext)),
      parts.1.symm ▸ pr.support.union qr.support⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
