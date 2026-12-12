module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceRules
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceMachine
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphNamedMeaning

/-! Binding guards and native result construction, with no tree in the
executable path. In particular a shadowing same-type source binder cannot
be substituted for the name checked by HOL Light's primitive BETA. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph

def children : TermKey → List Id
  | .app f x => [f,x]
  | .lam _ b => [b]
  | _ => []

def EarlierTerms (g : Graph) := ∀ i node, g.terms[i]? = some node → ∀ j ∈ children node.key, j < i

private def EarlierAnswers (w : Symbols) (g : Graph) (name : Name) (ty : Id) (bits : Array Bool) : Prop :=
  ∀ i, i < bits.size → ∀ ctx t, Located w.type w.constant g ctx i t →
    bits[i]? = some (DBTerm.hasFree ⟨name,w.type ty⟩ t)

private theorem free_decision {g : Graph} {τ : Id → Ty} (faithful : FaithfulTypes g τ) {ty needle : Id}
    (lt : ty < g.types.size) (ln : needle < g.types.size) (name var : Name) :
    decide (var = name ∧ ty = needle) = sourceVarSame ⟨name,τ needle⟩ ⟨var,τ ty⟩ := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,sourceVarSame_eq_true_iff,Var.mk.injEq]
  exact ⟨fun ⟨n,t⟩ => ⟨n.symm,congrArg τ t.symm⟩,fun ⟨n,t⟩ => ⟨n.symm,faithful _ _ lt ln t.symm⟩⟩

private theorem nextOccurs {w : Symbols} {g : Graph} (faithful : FaithfulTypes g w.type)
    (earlier : EarlierTerms g) {name : Name} {ty : Id} (valid : ty < g.types.size)
    {bits : Array Bool} (old : EarlierAnswers w g name ty bits) {row : TermNode}
    (atRow : g.terms[bits.size]? = some row) :
    EarlierAnswers w g name ty (bits.push (occurrenceValue name ty bits row.key)) := by
  intro i lt ctx t located
  by_cases present : i < bits.size
  · rw [Array.getElem?_push_lt present]
    simpa [Array.getElem?_eq_getElem present] using old _ present _ _ located
  · have eq : i = bits.size := by simp at lt; omega
    subst i
    rw [Array.getElem?_push_size]
    have key : keyAt? g bits.size = some row.key := by simp [keyAt?,atRow]
    have prior := earlier _ _ atRow
    cases located with
    | const h _ => simp [Option.some.inj (key.symm.trans h),occurrenceValue,DBTerm.hasFree]
    | free h live =>
      have k := Option.some.inj (key.symm.trans h)
      simp only [k,occurrenceValue,DBTerm.hasFree,Option.some.injEq]
      exact free_decision faithful live valid _ _
    | bound h _ => simp [Option.some.inj (key.symm.trans h),occurrenceValue,DBTerm.hasFree]
    | @app _ f x _ a b h left right =>
      have k := Option.some.inj (key.symm.trans h)
      have fd := old f (prior f (by simp [k,children])) _ _ left
      have xd := old x (prior x (by simp [k,children])) _ _ right
      simp [k,occurrenceValue,DBTerm.hasFree,fd,xd]
    | @lam _ domain body _ _ h _ under =>
      have k := Option.some.inj (key.symm.trans h)
      have bd := old body (prior body (by simp [k,children])) _ _ under
      simp [k,occurrenceValue,DBTerm.hasFree,bd]

private theorem scan_correct {w : Symbols} {g : Graph} (faithful : FaithfulTypes g w.type)
    (earlier : EarlierTerms g) (name : Name) (ty : Id) (valid : ty < g.types.size)
    (ns : List TermNode) (bits : Array Bool) (start : EarlierAnswers w g name ty bits)
    (rows : ∀ i n, ns[i]? = some n → g.terms[bits.size+i]? = some n) :
    EarlierAnswers w g name ty (scanOccurrences name ty bits ns) ∧
      (scanOccurrences name ty bits ns).size = bits.size + ns.length := by
  induction ns generalizing bits with
  | nil => exact ⟨start,by simp [scanOccurrences]⟩
  | cons n rest ih =>
    let next := bits.push (occurrenceValue name ty bits n.key)
    have current : g.terms[bits.size]? = some n := by simpa using rows 0 n rfl
    have result := ih next (nextOccurs faithful earlier valid start current)
      (fun i r h => by simpa [next,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using rows (i+1) r h)
    refine ⟨result.1,?_⟩
    change (scanOccurrences name ty next rest).size = bits.size + (n::rest).length
    rw [result.2]; simp [next]; omega

theorem occurs_at {w : Symbols} {g : Graph} (faithful : FaithfulTypes g w.type) (earlier : EarlierTerms g)
    (name : Name) (ty : Id) (valid : ty < g.types.size) {i : Id} {ctx : List Id} {t : DBTerm}
    (located : Located w.type w.constant g ctx i t) :
    (occurrences g name ty)[i]? = some (DBTerm.hasFree ⟨name,w.type ty⟩ t) := by
  have full := scan_correct faithful earlier name ty valid g.terms.toList #[] (by intro i lt; simp at lt)
    (by intro i n h; simpa using h)
  have read : ∃ k, keyAt? g i = some k := by cases located <;> exact ⟨_,by assumption⟩
  obtain ⟨_,r⟩ := read
  obtain ⟨_,found,_⟩ := Option.map_eq_some_iff.mp r
  have bound := (Array.getElem?_eq_some_iff.mp found).1
  apply full.1 _ _ _ _ located
  simpa [full.2] using bound

theorem beta_refines {w : Symbols} {g out : Graph} {id : Id} {allowed : Array Id} {p : Parts}
    (names : NamedWF g w.type w.constant) (terms : ClosedOperands w g) (world : DecodesTypes w out)
    (ran : fireWith graphBinding allowed g (.beta id) [] = some (out,p)) :
    Extends g out ∧ ∃ (source : CheckedSourceTerm) (th : Theorem), NamedAt w.type w.constant g id source.source ∧
      checkSourceBeta source = some th ∧ Represents w out allowed p th := by
  obtain ⟨⟨g',red,body⟩,lookup,rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨a,b⟩,pair,endp⟩ := Option.bind_eq_some_iff.mp lookup
  cases Option.some.inj endp
  obtain ⟨⟨result,i⟩,built,shape⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj shape
  obtain ⟨n,ty,srcBody,atName,raw,contracted,subst⟩ := betaNamed_result names pair
  have bounds := nativeEq_valid_inputs built
  obtain ⟨redex,orig⟩ := terms red bounds.2.1
  obtain ⟨rhs,reduced⟩ := terms body bounds.2.2
  let src : SourceTerm := .app (.abs n ty srcBody) (.var n ty)
  have structureEq : redex.term = src.toDB [] := orig.term.unique raw
  have bodyEq := reduced.term.unique contracted
  have typed : src.inferType = some redex.ty := by
    have h := redex.checked
    rw [structureEq] at h
    exact (DBTerm.inferType_toDB [] src).symm.trans h
  let source : CheckedSourceTerm := ⟨src,redex.ty,typed⟩
  have canon : source.canonical = redex := CanonicalTerm.ext_term structureEq.symm
  have contraction : CanonicalTerm.BetaReductionSemantics redex rhs := by
    let x := CheckedSourceTerm.ofVariable ⟨n,ty⟩
    refine ⟨ty,srcBody.toDB [⟨n,ty⟩],x.canonical,?_,?_⟩
    · simp [structureEq,src,x,CheckedSourceTerm.canonical,CheckedSourceTerm.ofVariable,SourceTerm.toDB,boundIndex]
    · simpa [x,CheckedSourceTerm.canonical,CheckedSourceTerm.ofVariable,SourceTerm.toDB,boundIndex,subst] using bodyEq
  obtain ⟨ext,c,read,eq⟩ := eq_result built world orig reduced
  refine ⟨ext,source,Theorem.emptyResult ∅ c,atName,?_,read,by simp [Theorem.emptyResult],by simp [Theorem.emptyResult]⟩
  simp [checkSourceBeta,source,src,trivialBetaB, checkBetaConv,canon,
    (CanonicalTerm.betaReduce?_eq_some_iff ..).mpr contraction,eq]

theorem fresh_exact {w : Symbols} {g : Graph} {p : Parts} {a : Theorem} {allowed : Array Id}
    (faithful : FaithfulTypes g w.type) (earlier : EarlierTerms g) (name : Name) (ty : Id)
    (valid : ty < g.types.size) (represented : Represents w g allowed p a) (live : LiveParts w g allowed p)
    (located : ∀ i ∈ p.hypotheses, ∀ t, HasTerm w g i t → Located w.type w.constant g [] i t.term) :
    p.hypotheses.any (fun i => (occurrences g name ty)[i]?.getD true) =
      hasFreeInHypothesesB ⟨name,w.type ty⟩ a.sequent.hyp := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,hasFreeInHypothesesB_eq_true_iff]
  constructor
  · rintro ⟨i,mem,yes⟩
    obtain ⟨t,read⟩ := live.hypotheses i mem
    have result := occurs_at faithful earlier name ty valid (located i mem t read)
    exact ⟨t,(represented.hypotheses _).mpr ⟨i,mem,read⟩, (DBTerm.hasFree_eq_true_iff ..).mp (by simpa [result] using yes)⟩
  · rintro ⟨t,mem,free⟩
    obtain ⟨i,here,read⟩ := (represented.hypotheses _).mp mem
    have result := occurs_at faithful earlier name ty valid (located i here t read)
    exact ⟨i,here,by simp [result,(DBTerm.hasFree_eq_true_iff ..).mpr free]⟩

theorem abs_refines {w : Symbols} {g out : Graph} {p result : Parts} {a : Theorem} {allowed : Array Id}
    {name : Name} {ty : Id} (validTy : ty < g.types.size) (earlier : EarlierTerms g)
    (terms : ∀ h, Stage g (.abs name ty) [p] h → ClosedOperands w h)
    (faithful : ∀ h, Stage g (.abs name ty) [p] h → FaithfulTypes h w.type)
    (world : DecodesTypes w out) (rep : Represents w g allowed p a) (live : LiveParts w g allowed p)
    (located : ∀ i ∈ p.hypotheses, ∀ t, HasTerm w g i t → Located w.type w.constant g [] i t.term)
    (ran : fireWith graphBinding allowed g (.abs name ty) [p] = some (out,result)) :
    Extends g out ∧ ∃ th, checkAbs ⟨name,w.type ty⟩ a = some th ∧ Represents w out allowed result th := by
  obtain ⟨_,fresh,phaseEq⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨l,r⟩,dest,phaseL⟩ := Option.bind_eq_some_iff.mp phaseEq
  obtain ⟨⟨g1,u⟩,absL,phaseR⟩ := Option.bind_eq_some_iff.mp phaseL
  obtain ⟨⟨g2,v⟩,absR,phaseOut⟩ := Option.bind_eq_some_iff.mp phaseR
  obtain ⟨⟨h,c⟩,made,shape⟩ := Option.bind_eq_some_iff.mp phaseOut
  cases Option.some.inj shape
  have e1 := abstract_extends absL
  have e2 := abstract_extends absR
  have eqInput := nativeEq_valid_inputs made
  have to2 := e1.trans e2
  have from1 := e2.trans eqInput.1
  have all := e1.trans from1
  have fd := faithful g (.start ..)
  have original := terms g (.start ..)
  have clear := fresh_exact fd earlier name ty validTy rep live located
  have native : p.hypotheses.any (fun i => (occurrences g name ty)[i]?.getD true) = false := by
    simpa [guard] using congrArg Option.isSome fresh
  obtain ⟨spine⟩ := equality_spine dest
  obtain ⟨left,hl⟩ := original _ spine.leftClosed
  obtain ⟨right,hr⟩ := original _ spine.rightClosed
  have eq := destEq_refines (world.earlier all) rep.conclusion hl hr dest
  let binder : SourceVar := ⟨name,w.type ty⟩
  have lu : HasTerm w g2 u (left.abstractFree binder) := (abstract_correct absL fd hl.term).later e2
  have rv : HasTerm w g2 v (right.abstractFree binder) := abstract_correct absR (faithful _ (.abstractLeft dest absL)) (hr.term.later e1)
  have both := terms _ (.abstractions dest absL absR)
  obtain ⟨x,hx⟩ := both u eqInput.2.1
  obtain ⟨y,hy⟩ := both v eqInput.2.2
  have hleft := term_unique hx.term lu
  have hright := term_unique hy.term rv
  subst x; subst y
  obtain ⟨_,outEq,built,sourceEq⟩ := eq_result made world hx hy
  have done := rep.later live all
  refine ⟨all,Theorem.preserveAxiomsResult a a.sequent.hyp outEq,?_,built,done.hypotheses,done.support⟩
  have safe : hasFreeInHypothesesB binder a.sequent.hyp = false := clear.symm.trans native
  simp [checkAbs,eq,show (⟨name,w.type ty⟩ : SourceVar) = binder from rfl,safe,sourceEq]

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
