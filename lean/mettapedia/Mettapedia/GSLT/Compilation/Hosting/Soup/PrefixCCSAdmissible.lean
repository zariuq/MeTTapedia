module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.PrefixCCS
public import Mettapedia.GSLT.Compilation.Hosting.Soup.DerivedHosting

/-!
# Prefix CCS through the admissibility theorem, and a rule that takes a bare unknown

* **Prefix CCS is admissible through the theorem** over its own signature (`Ccs.admissible_of_derive`): the
  signature is first-order (`Ccs.firstOrder`), the lexicon's formers have distinct names (`Ccs.lexicon_injective`),
  and every sort has a closed term (`Ccs.inhabited`). Over its term signature: `ccsPrefixTerm_admissible`.
* **A rule that takes a bare unknown** (`ccsAnyRule`, `{p, ...rest} ~> {p, ...rest}`) is accepted
  (`ccsAny_verdict`).
  * As read, the presentation is not admissible (`Ccs.derivedAny_not_admissible`, `ccsAnyRead_not_admissible`), and
    no weak correspondence hosts `0` at its initial state: `0` has no reaction, while the compiled rule fires at the
    unit forever (`Ccs.derivedAny_not_hosted`).
  * The derivation puts the bare unknown at each former of a member, `a.p`, `ā.p` and `τ.p`
    (`Ccs.anyDerived_reactions`). The derived presentation is admissible (`Ccs.anyDerived_admissible`,
    `ccsAnyTerm_admissible`) and has the soup semantics of the presentation as read (`Ccs.anyDerived_soupSource`),
    so its compiled program hosts that semantics (`Ccs.anyHosting`). Over the term signature the same holds by the
    general theorem (`ccsAnyTerm_soupSource`, `ccsAnyTermHosting`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Reflection (ReflectionProfile)
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting

/-- The shape the recognizer reads from prefix CCS with the rule that takes a bare unknown. -/
def ccsAnyShape : Shape :=
  { ccsPrefixShape with
    reactions := ccsPrefixShape.reactions ++ [⟨"Any", [.fvar "p"], [.fvar "p"], some "rest"⟩] }

/-- **The recognizer accepts the rule that takes a bare unknown.** -/
theorem ccsAny_verdict : verdict ccsAny = .accepted ccsAnyShape := by decide +kernel

/-! ## Over the term signature -/

/-- Prefix CCS with the rule that takes a bare unknown, derived over its term signature. -/
def ccsAnyTerm : Presentation (termSignature ccsAny ccsAnyShape) :=
  (derive (termLexicon ccsAny ccsAnyShape) ccsAny ReflectionProfile.empty (syntactic _)).get (by decide +kernel)

/-- **Positive**: with its bare taken unknown at each former of a member, it is admissible. -/
theorem ccsAnyTerm_admissible : ccsAnyTerm.Admissible :=
  termLexicon_admissible ccsAny ccsAnyShape ccsAny_verdict (Option.some_get _).symm

/-- The derived presentation takes no bare unknown. -/
theorem ccsAnyTerm_takes_no_bare : ccsAnyTerm.reactions.any (takesBare ccsAnyTerm.former) = false := by
  decide +kernel

/-- Prefix CCS with the rule that takes a bare unknown, as read over its term signature. -/
def ccsAnyRead : Presentation (termSignature ccsAny ccsAnyShape) :=
  (readPresentation (termLexicon ccsAny ccsAnyShape) ccsAny ReflectionProfile.empty (syntactic _)).get
    (by decide +kernel)

/-- **Negative**: as read, its rule takes a bare unknown, and it is not admissible. -/
theorem ccsAnyRead_not_admissible : ¬ ccsAnyRead.Admissible := by
  have takes : ccsAnyRead.reactions.any (takesBare ccsAnyRead.former) = true := by decide +kernel
  obtain ⟨x, member, takesX⟩ := List.any_eq_true.mp takes
  obtain ⟨t, taken, i, bare, e⟩ := takesBare_spec takesX
  exact ccsAnyRead.not_admissible_of_bare member taken bare e

/-- **Positive**: over the term signature, the derived presentation has the soup semantics of the presentation as
read, -/
theorem ccsAnyTerm_soupSource : soupSource ccsAnyTerm = soupSource ccsAnyRead :=
  termLexicon_soupSource ccsAny_verdict (Option.some_get _).symm (Option.some_get _).symm

/-- and its compiled program hosts that semantics. -/
noncomputable def ccsAnyTermHosting : WeakCorrespondence (soupSource ccsAnyRead) (soupTarget ccsAnyTerm) :=
  termHosting ccsAny_verdict (Option.some_get _).symm (Option.some_get _).symm

namespace Ccs

/-! ## Prefix CCS through the theorem -/

/-- **Prefix CCS is first-order.** -/
theorem firstOrder : ∀ (s : sig.Srt) (o : sig.Op s), ∀ a ∈ sig.arity o, a.1 = [] := by
  intro s o
  cases o <;> decide

/-- The name of a former of prefix CCS in the presentation. -/
def label : (Σ s : sig.Srt, sig.Op s) → String
  | ⟨_, .nil⟩ => "CNil"
  | ⟨_, .par⟩ => "CPar"
  | ⟨_, .act⟩ => "CAct"
  | ⟨_, .coact⟩ => "CCoAct"
  | ⟨_, .tau⟩ => "CTau"
  | ⟨_, .zero⟩ => "NZero"
  | ⟨_, .next⟩ => "NNext"
  | ⟨_, .lnil⟩ => "lnil"
  | ⟨_, .lcons⟩ => "lcons"

theorem label_former {c : String} {v : Σ s : sig.Srt, sig.Op s} (h : lexicon.former c = some v) : label v = c := by
  simp only [lexicon] at h
  split at h <;> cases h <;> rfl

/-- **The formers of the lexicon have distinct names.** -/
theorem lexicon_injective : ∀ c c' v, lexicon.former c = some v → lexicon.former c' = some v → c = c' :=
  fun _ _ _ first second => (label_former first).symm.trans (label_former second)

/-- **Prefix CCS is admissible through the theorem.** -/
theorem admissible_of_derive : derived.Admissible :=
  derive_admissible lexicon lexicon_injective firstOrder rfl inhabited ccsPrefix_accepted derives

/-! ## The rule that takes a bare unknown, as read -/

/-- The rule that takes a bare unknown has one unknown, at the soup sort. -/
def anySites : List (String × MetaArity sig) := [("p", ([], former.proc))]

/-- Its frame. -/
def anyArity : Fin 1 → MetaArity sig := fun i => (anySites.get i).2

/-- **The reaction that takes a bare unknown**: take `p`, make `p`. -/
abbrev any : Reaction sig former.proc where
  frame := ⟨Fin 1, anyArity⟩
  take := [generator anyArity 0]
  make := [generator anyArity 0]
  spelling i := (anySites.get i).1

/-- It is the derivation's reading of the rule. -/
theorem reads_any :
    (readFrom lexicon [] false former.proc ⟨"Any", [.fvar "p"], [.fvar "p"], some "rest"⟩).map
      ReadReaction.reaction = some any := rfl

/-- **Prefix CCS with the rule that takes a bare unknown, as read.** -/
abbrev derivedAny : Presentation sig where
  former := former
  reactions := [react, tau, any]
  similarity := syntactic sig

theorem readPresentation_any :
    readPresentation lexicon ccsAny ReflectionProfile.empty (syntactic sig) = some derivedAny := by
  rw [readPresentation, readAll, recognize_of_accepted ccsAny_verdict]
  rfl

/-- **Negative**: as read, it is not admissible. -/
theorem derivedAny_not_admissible : ¬ derivedAny.Admissible :=
  derivedAny.not_admissible_of_bare (x := any) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_singleton_self _))) (List.mem_singleton_self _) (i := 0) rfl rfl

/-- `0` has no reaction. -/
theorem derivedAny_terminates :
    Acc (fun after before => (soupSource derivedAny).Step before after) (derivedAny.stateOf former.unitT) :=
  derivedAny.terminal_of_soup_zero _ derivedAny.soup_unitT fun r member => by
    rcases List.mem_cons.mp member with rfl | member
    · exact List.cons_ne_nil _ _
    · rcases List.mem_cons.mp member with rfl | member
      · exact List.cons_ne_nil _ _
      · obtain rfl := List.mem_singleton.mp member
        exact List.cons_ne_nil _ _

/-- The unknown of the rule at the unit. -/
def atUnit : Grounding sig any.frame := fun i =>
  match i with
  | ⟨0, _⟩ => former.unitT

theorem instantiate_atUnit : instantiate atUnit (generator anyArity 0) = former.unitT :=
  instantiate_generator atUnit 0

/-- The program has a run from `0` that does not end: the rule fires at the unit. -/
theorem derivedAny_diverges :
    ¬ Acc (fun next state => (soupTarget derivedAny).Step state next) (initialState former former.unitT) :=
  derivedAny.diverges_of_recurrent {v | v = former.unitT} (by
    rintro v rfl
    exact ⟨any, atUnit, former.unitT,
      derivedAny.reaction_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))),
      congrArg (fun t => [t]) instantiate_atUnit, derivedAny.similar_refl _, former.unitT, rfl,
      (congrArg (fun t => former.unitT ∈ [t]) instantiate_atUnit).mpr (List.mem_singleton_self _)⟩) rfl

/-- **As read, the rule's compiled program is not hosted**: no weak correspondence hosts `0` at its initial
state. -/
theorem derivedAny_not_hosted (C : WeakCorrespondence (soupSource derivedAny) (soupTarget derivedAny)) :
    ¬ C.related (derivedAny.stateOf former.unitT) (initialState former former.unitT) :=
  derivedAny.not_hosted_of_diverges derivedAny_terminates derivedAny_diverges C

/-! ## The rule that takes a bare unknown, derived -/

theorem anyDerived_isSome : (derive lexicon ccsAny ReflectionProfile.empty (syntactic sig)).isSome = true := by
  decide +kernel

/-- **Prefix CCS with the rule that takes a bare unknown, derived**: the rule at `a.p`, `ā.p` and `τ.p`. -/
def anyDerived : Presentation sig :=
  (derive lexicon ccsAny ReflectionProfile.empty (syntactic sig)).get anyDerived_isSome

/-- Two reactions of prefix CCS and three for the rule that takes a bare unknown. -/
theorem anyDerived_reactions : anyDerived.reactions.length = 5 := by decide +kernel

/-- **Positive**: it is admissible. -/
theorem anyDerived_admissible : anyDerived.Admissible :=
  derive_admissible lexicon lexicon_injective firstOrder rfl inhabited ccsAny_verdict (Option.some_get _).symm

/-- The derived bag former is parallel composition and the null process. -/
theorem formerFrom_any : formerFrom lexicon ccsAnyShape = some former := rfl

/-- The formers of members: `a.p`, `ā.p` and `τ.p`. -/
theorem memberHeads_any : memberHeads lexicon ccsAny ccsAnyShape former.proc = [Op.act, Op.coact, Op.tau] := rfl

/-- **Every member is headed by a former of a member.** -/
theorem members_headed : ∀ B : BagFormer sig, formerFrom lexicon ccsAnyShape = some B →
    ∀ v : ClosedTerm sig B.proc, B.IsMember v →
      ∃ o ∈ memberHeads lexicon ccsAny ccsAnyShape B.proc, ∃ args,
        v = Term.op (S := signature sig (noUnknowns sig)) (.inl o) args := by
  intro B h
  rw [formerFrom_any] at h
  cases h
  rw [memberHeads_any]
  intro v member
  match v, member with
  | .var var, _ => nomatch var
  | .op (.inr op) _, _ => exact nomatch op.key
  | .op (.inl .act) args, _ => exact ⟨.act, List.mem_cons_self, args, rfl⟩
  | .op (.inl .coact) args, _ => exact ⟨.coact, List.mem_cons_of_mem _ List.mem_cons_self, args, rfl⟩
  | .op (.inl .tau) args, _ =>
      exact ⟨.tau, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), args, rfl⟩
  | .op (.inl .nil) .nil, member => exact absurd rfl member.1
  | .op (.inl .par) (.cons (.op (.inl .lnil) .nil) .nil), member => exact absurd rfl member.2.1
  | .op (.inl .par) (.cons (.op (.inl .lcons) (.cons p (.cons l .nil))) .nil), member =>
      exact absurd rfl (member.2.2 p l)
  | .op (.inl .par) (.cons (.var var) .nil), _ => nomatch var
  | .op (.inl .par) (.cons (.op (.inr op) _) .nil), _ => exact nomatch op.key

/-- **The derived presentation has the soup semantics of the presentation as read.** -/
theorem anyDerived_soupSource : soupSource anyDerived = soupSource derivedAny :=
  derive_soupSource lexicon ccsAny_verdict members_headed (Option.some_get _).symm readPresentation_any

/-- **The derived program hosts the soup semantics of the rule as read.** -/
noncomputable def anyHosting : WeakCorrespondence (soupSource derivedAny) (soupTarget anyDerived) :=
  anyDerived_soupSource ▸ soupHosting anyDerived anyDerived_admissible

end Ccs

#print axioms ccsAny_verdict
#print axioms ccsAnyTerm_admissible
#print axioms ccsAnyTerm_takes_no_bare
#print axioms ccsAnyRead_not_admissible
#print axioms ccsAnyTerm_soupSource
#print axioms ccsAnyTermHosting
#print axioms Ccs.firstOrder
#print axioms Ccs.lexicon_injective
#print axioms Ccs.admissible_of_derive
#print axioms Ccs.reads_any
#print axioms Ccs.readPresentation_any
#print axioms Ccs.derivedAny_not_admissible
#print axioms Ccs.derivedAny_not_hosted
#print axioms Ccs.anyDerived_reactions
#print axioms Ccs.anyDerived_admissible
#print axioms Ccs.members_headed
#print axioms Ccs.anyDerived_soupSource
#print axioms Ccs.anyHosting

end Mettapedia.GSLT.Compilation.Hosting.Soup
