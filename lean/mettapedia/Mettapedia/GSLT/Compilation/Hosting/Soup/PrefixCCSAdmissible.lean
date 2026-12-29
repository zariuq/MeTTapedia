module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.PrefixCCS
public import Mettapedia.GSLT.Compilation.Hosting.Soup.DerivedHosting

/-!
# Prefix CCS through the admissibility theorem, and a reaction that takes a bare unknown

* **Prefix CCS is admissible through the theorem** over its own signature (`Ccs.admissible_of_derive`): the
  signature is first-order (`Ccs.firstOrder`), the lexicon's formers have distinct names (`Ccs.lexicon_injective`),
  and every sort has a closed term (`Ccs.inhabited`). Over its term signature: `ccsPrefixTerm_admissible`.
* **A reaction that takes a bare unknown**, `{p, ...rest} ~> {p, ...rest}`. As a rewrite of a language definition it is
  refused (`ccsAny_refused`), because there `p` also stands for a whole composition. As a reaction on soups, where `p`
  stands for one member, the presentation is not admissible (`Ccs.derivedAny_not_admissible`), and no weak
  correspondence hosts `0` at its initial state: `0` has no reaction, while the compiled rule fires at the unit forever
  (`Ccs.derivedAny_not_hosted`).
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

/-- **Prefix CCS with the reaction that takes a bare unknown, as read.** -/
abbrev derivedAny : Presentation sig where
  former := former
  reactions := [react, tau, any]
  similarity := syntactic sig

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

end Ccs

#print axioms Ccs.firstOrder
#print axioms Ccs.lexicon_injective
#print axioms Ccs.admissible_of_derive
#print axioms Ccs.reads_any
#print axioms Ccs.derivedAny_not_admissible
#print axioms Ccs.derivedAny_not_hosted

end Mettapedia.GSLT.Compilation.Hosting.Soup
