module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceBinding
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeInference
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermSubstMeaning

/-! # The ten address-only HOL primitives cross into the HOL Light rules

The premises here describe term banks, signature identities, and the incoming
proof cache. No premise asserts logical correctness of an inference output.
The result identifies the source rule and its operands, ordered earlier
theorems, complete hypothesis set, and authorized axiom support.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph

inductive SourceOf (w : Symbols) (g : Graph) (allowed : Array Id) : Primitive → RuleRequest → Prop where
  | refl {i t} : HasTerm w g i t → SourceOf w g allowed (.refl i) (.inference (.refl t))
  | assume {i t} : HasTerm w g i t → SourceOf w g allowed (.assume i) (.inference (.assume t))
  | axiom {i s} : GrantAt w g allowed i s → SourceOf w g allowed (.axiom i) (.axiom s)
  | trans (p q) : SourceOf w g allowed .trans (.inference (.trans p q))
  | mkComb (p q) : SourceOf w g allowed .mkComb (.inference (.mkComb p q))
  | eqMp (p q) : SourceOf w g allowed .eqMp (.inference (.eqMp p q))
  | deductAntisym (p q) : SourceOf w g allowed .deductAntisym (.inference (.deductAntisym p q))
  | abs (n ty p) : SourceOf w g allowed (.abs n ty) (.inference (.abs ⟨n,w.type ty⟩ p))
  | beta {i} (s : CheckedSourceTerm) : NamedAt w.type w.constant g i s.source →
      SourceOf w g allowed (.beta i) (.inference (.beta s))
  | instType (es p) : SourceOf w g allowed (.instType es)
      (.inference (.instType (TypeInstantiation.sourceEntries w.type es) p))
  | inst {es entries} (p) : TermInstantiation.MapletsAt g w.type w.constant es entries →
      SourceOf w g allowed (.inst es) (.inference (.inst entries p))

structure Input (w : Symbols) (g : Graph) (grants : Array Id) (p : Parts) (th : Theorem) : Prop where
  represents : Represents w g grants p th
  live : LiveParts w g grants p
  conclusionClosed : closedB g p.conclusion = true
  hypothesesClosed : ∀ i ∈ p.hypotheses, closedB g i = true
  grantsClosed : ∀ k ∈ p.grants, ∀ i, grants[k]? = some i → closedB g i = true

/-- Only graphs that the actual composite instruction reaches are included,
so this condition can be validated on its initial or intermediate banks. -/
structure CheckedStages (w : Symbols) (g : Graph) (op : Primitive) (ps : List Parts) (out : Graph) : Prop where
  stage : ∀ h, Stage g op ps h → ∃ summaries, checkTerms h = some summaries ∧ DecodesTypes w h
  final : DecodesTypes w out
  opIdentity : Function.Injective w.operator
  constIdentity : Function.Injective w.constant
  named : NamedWF g w.type w.constant
  earlier : EarlierTerms g

/-- The cold named validator supplies exactly the source-name agreement used
for primitive BETA. An incremental receiver can retain its semantic witness. -/
theorem CheckedStages.ofCold {w : Symbols} {g out : Graph} {p : Primitive} {ps : List Parts}
    (stage : ∀ h, Stage g p ps h → ∃ sums, checkTerms h = some sums ∧ DecodesTypes w h)
    (final : DecodesTypes w out) (ops : Function.Injective w.operator) (constants : Function.Injective w.constant)
    (named : checkNamed g = true) (older : EarlierTerms g) : CheckedStages w g p ps out := by
  obtain ⟨_,checked,initial⟩ := stage g (.start ..)
  have wf := checkTerms_spec checked
  exact ⟨stage,final,ops,constants,checkNamed_sound named (initial.model.injective_on_rows wf.1 wf.2.1 ops),older⟩

private theorem actual_operand {w : Symbols} {g : Graph} {summaries : Array Summary} {i : Id} {t : CanonicalTerm}
    (checked : checkTerms g = some summaries) (world : DecodesTypes w g) (closed : closedB g i = true)
    (raw : HasTerm w g i t) : Operand w g i t ∧ Located w.type w.constant g [] i t.term := by
  obtain ⟨c,rep,located⟩ := checked_operand checked world i closed
  have same := term_unique rep.term raw
  subst c; exact ⟨rep,located⟩

private theorem boolean_closed {g : Graph} {i : Id} (ok : isBoolean g i = true) : closedB g i = true := by
  cases r : g.terms[i]? with
  | none => simp [isBoolean,r] at ok
  | some n =>
    obtain ⟨key,ty,need⟩ := n
    cases need <;> simp_all [isBoolean,closedB]

private theorem absType_live {g out : Graph} {p q : Parts} {n : Name} {ty : Id} {gs : Array Id}
    (ok : fireWith graphBinding gs g (.abs n ty) [p] = some (out,q)) : ty < g.types.size := by
  obtain ⟨_,_,p1⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,_,p2⟩ := Option.bind_eq_some_iff.mp p1
  obtain ⟨_,call,_⟩ := Option.bind_eq_some_iff.mp p2
  obtain ⟨_,_,inner⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨_,closed,_⟩ := Option.bind_eq_some_iff.mp inner
  by_contra h
  simp [closeBody,h] at closed

/-- Every successful primitive constructs an independently licensed HOL Light
result. The source substitution maplets and binder-sensitive BETA spelling are
recovered from the graph; they are not supplied as purported conclusions. -/
theorem fire_refines {w : Symbols} {g out : Graph} {allowed : Array Id} {op : Primitive}
    {ps : List Parts} {logical : List Theorem} {p : Parts} (policy : AxiomPolicy) [DecidablePred policy]
    (stages : CheckedStages w g op ps out)
    (licensed : ∀ i s, GrantAt w g allowed i s → policy s)
    (premises : List.Forall₂ (Input w g allowed) ps logical)
    (ran : fireWith graphBinding allowed g op ps = some (out,p)) :
    Extends g out ∧ ∃ (req : RuleRequest) (th : Theorem), SourceOf w g allowed op req ∧
      req.premises = logical ∧ req.check policy = some th ∧ Represents w out allowed p th := by
  obtain ⟨s0,checked,initial⟩ := stages.stage g (.start ..)
  have terms := checkedOperands checked initial
  have checkedField := checkTerms_spec checked
  have faithful := initial.model.injective_on_rows checkedField.1 checkedField.2.1 stages.opIdentity
  cases premises with
  | nil =>
    cases op with
    | refl i =>
      obtain ⟨⟨_,_⟩,build,_⟩ := Option.bind_eq_some_iff.mp ran
      have ⟨_,closed,_⟩ := nativeEq_valid_inputs build
      obtain ⟨t,operand⟩ := terms i closed
      obtain ⟨ext,th,source,same⟩ := refl_refines graphBinding allowed operand ran stages.final
      exact ⟨ext,_,th,.refl operand.term,rfl,source,same⟩
    | assume i =>
      obtain ⟨_,good,done⟩ := Option.bind_eq_some_iff.mp ran
      have bool : isBoolean g i = true := by simpa [guard] using congrArg Option.isSome good
      obtain ⟨t,operand⟩ := terms i (boolean_closed bool)
      have rule := assume_refines initial operand graphBinding allowed
      have src : (checkAssume t).isSome := by rw [← rule.1,ran]; rfl
      obtain ⟨th,s⟩ := Option.isSome_iff_exists.mp src
      cases Option.some.inj done
      exact ⟨.refl _,_,th,.assume operand.term,rfl,s,rule.2 _ _ _ ran s⟩
    | «axiom» i =>
      obtain ⟨v,entry,p1⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨_,good,done⟩ := Option.bind_eq_some_iff.mp p1
      have bool : isBoolean g v = true := by simpa [guard] using congrArg Option.isSome good
      obtain ⟨t,operand⟩ := terms v (boolean_closed bool)
      have grant : GrantAt w g allowed i ⟨∅,t⟩ := ⟨rfl,v,entry,operand.term⟩
      have rule := axiom_refines initial graphBinding entry operand policy (licensed i _ grant)
      have src : ((RuleRequest.axiom ⟨∅,t⟩).check policy).isSome := by rw [← rule.1,ran]; rfl
      obtain ⟨th,s⟩ := Option.isSome_iff_exists.mp src
      cases Option.some.inj done
      exact ⟨.refl _,_,th,.axiom grant,rfl,s,rule.2 _ _ _ ran s⟩
    | beta i =>
      obtain ⟨ext,source,th,nm,step,same⟩ := beta_refines stages.named terms stages.final ran
      exact ⟨ext,_,th,.beta source nm,rfl,step,same⟩
    | _ => contradiction
  | @cons l a rows hs left more =>
    have rootL := actual_operand checked initial left.conclusionClosed left.represents.conclusion
    have hypoL := fun i m t (r : HasTerm w g i t) => (actual_operand checked initial (left.hypothesesClosed i m) r).2
    cases more with
    | nil =>
      cases op with
      | abs n ty =>
        obtain ⟨ext,th,source,same⟩ := abs_refines (absType_live ran) stages.earlier (fun h site => by
          obtain ⟨_,v,d⟩ := stages.stage h site; exact checkedOperands v d) (fun h site => by
          obtain ⟨_,v,d⟩ := stages.stage h site
          exact d.model.injective_on_rows (checkTerms_spec v).1 (checkTerms_spec v).2.1 stages.opIdentity)
          stages.final left.represents left.live hypoL ran
        exact ⟨ext,_,th,.abs n ty a,rfl,source,same⟩
      | inst es =>
        obtain ⟨entries,th,ms,source,ext,same⟩ := TermInstantiation.fire_inst_refines graphBinding allowed checked
          initial.model initial.fnName faithful left.grantsClosed left.represents ran
        exact ⟨ext,_,th,.inst a ms,rfl,source,same⟩
      | instType es =>
        obtain ⟨ext,th,source,same⟩ := instType_refines graphBinding stages.final left.represents left.live ran
        exact ⟨ext,_,th,.instType es a,rfl,source,same⟩
      | _ => contradiction
    | @cons r b tail rest right extra =>
      cases extra with
      | nil =>
        have rootR := actual_operand checked initial right.conclusionClosed right.represents.conclusion
        have hypoR := fun i m t (v : HasTerm w g i t) => (actual_operand checked initial (right.hypothesesClosed i m) v).2
        cases op with
        | eqMp =>
          obtain ⟨th,source,same⟩ := eqMp_refines initial terms graphBinding allowed left.represents right.represents ran
          obtain ⟨_,_,middle⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp middle
          cases Option.some.inj eq
          exact ⟨.refl _,_,th,.eqMp a b,rfl,source,same⟩
        | trans =>
          obtain ⟨ext,th,source,same⟩ := trans_refines initial stages.final terms graphBinding left.represents
            right.represents left.live right.live ran
          exact ⟨ext,_,th,.trans a b,rfl,source,same⟩
        | mkComb =>
          obtain ⟨ext,th,source,same⟩ := mkComb_refines graphBinding initial stages.final terms (fun h site i t closed term => by
            obtain ⟨_,valid,world⟩ := stages.stage h site; exact (actual_operand valid world closed term).1)
            left.represents right.represents left.live right.live ran
          exact ⟨ext,_,th,.mkComb a b,rfl,source,same⟩
        | deductAntisym =>
          obtain ⟨ext,th,source,same⟩ := deductAntisym_refines graphBinding stages.final checkedField.1 faithful
            stages.constIdentity left.represents right.represents left.live right.live rootL.1 rootR.1 rootL.2 rootR.2 (fun i m t v => by
              rcases List.mem_append.mp m with ml | mr
              · exact hypoL i ml t v
              · exact hypoR i mr t v) ran
          exact ⟨ext,_,th,.deductAntisym a b,rfl,source,same⟩
        | _ => contradiction
      | cons => cases op <;> contradiction

/-- Lift the primitive result through the actual sequent interner and theorem
publisher. The caller observes the new occurrence at the old proof count. -/
theorem step_refines {w : Symbols} {before after : State} {allowed : Array Id} {code : Instruction}
    {ps : List Parts} {logical : List Theorem} (policy : AxiomPolicy) [DecidablePred policy]
    (stages : CheckedStages w before.graph code.rule ps after.graph)
    (licensed : ∀ i s, GrantAt w before.graph allowed i s → policy s)
    (lookups : code.parents.mapM (view before) = some ps)
    (premises : List.Forall₂ (Input w before.graph allowed) ps logical)
    (accepted : step allowed before code = some after) :
    Extends before.graph after.graph ∧ after.proofs.size = before.proofs.size+1 ∧
    ∃ (req : RuleRequest) (th : Theorem) (row : Parts) (occurrence : ProofNode),
      SourceOf w before.graph allowed code.rule req ∧ req.premises = logical ∧
      req.check policy = some th ∧ view after before.proofs.size = some row ∧
      Represents w after.graph allowed row th ∧
      after.proofs[before.proofs.size]? = some occurrence ∧ occurrence.rule = code.rule ∧
      occurrence.parents = code.parents ∧ occurrence.origin = code.origin := by
  have issued := step_publishes graphBinding allowed accepted
  obtain ⟨selected,read,tail⟩ := Option.bind_eq_some_iff.mp accepted
  cases Option.some.inj (read.symm.trans lookups)
  obtain ⟨⟨g,out⟩,ran,shape⟩ := Option.bind_eq_some_iff.mp tail
  cases Option.some.inj shape
  obtain ⟨ext,req,th,source,same,primitive,obs⟩ := fire_refines policy stages licensed premises ran
  obtain ⟨row,published,observed⟩ := publish_represents code obs
  obtain ⟨event,atNode,kind,uses,origin⟩ := issued.2
  exact ⟨ext,issued.1,req,th,row,event,source,same,primitive,published,observed,atNode,kind,uses,origin⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
