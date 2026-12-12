module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.PrefixCCSPatterns
public import Mettapedia.GSLT.Compilation.Hosting.Soup.SourceBisimulation
public import Mettapedia.OSLF.Framework.TypeSynthesis

/-!
# Prefix CCS: the compiled program hosts the language's own semantics

The language definition of prefix CCS has its own semantics: the step of its rewrite rules on patterns, modulo the
equations its bag declares. The derived presentation has its soup semantics, which the compiled program hosts. This
module compares the two and carries the hosting to the language's own semantics.

* **The language's own semantics** (`Ccs.ownSource base`): classes of patterns under the equations of the language
  definition, with a step between two classes when members take a step of the language definition. Neither the
  presentation, nor its soups, nor the compiled program appears in it.
* **A soup step is a step of the language** (`Ccs.language_step_of_soup_step`), and **a step of the language from
  the pattern of a term is a soup step** (`Ccs.soup_step_of_language_step`). The second inverts the step of the
  language definition on process patterns (`Ccs.stepAt_inverts`): synchronization, the silent prefix and the
  congruence rule of the bag, by induction on the depth of the derivation.
* **Reading is a functional bisimulation** (`Ccs.readBack`) from the soup semantics to the language's own
  semantics. It is not injective: the equations of the language apply under a prefix, the bag laws of the soup
  semantics do not (`Ccs.arranged_one_class`, `Ccs.arranged_two_states`).
* **The compiled program hosts the language's own semantics** (`Ccs.hostingOfLanguage`; `Ccs.languageHosting` for
  the reference step under a relation environment). The hosted source states are exactly the classes of process
  patterns (`Ccs.hosts_every_process`, `Ccs.related_isProc`).
* One run (`Ccs.language_pair_steps`, `Ccs.language_run`): `{a.0, ā.0}` steps to the class of `0`, and the program
  answers by silent firings and one firing. Negative example: the class of `0` has no step
  (`Ccs.language_null_has_no_step`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational.Reducts (quotientTheory)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator Step StepAt engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.OSLF.Framework.TypeSynthesis (langGSLTUsing)
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence SilentStep)
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.BagNormalForm
open Mettapedia.GSLT.Compilation.BagRewritesOnTheStep (bag)
open LanguageSteps

namespace Ccs

/-! ## Bags of terms as patterns -/

theorem read_listOf (vs : List (ClosedTerm sig former.proc)) : read (former.listOf vs) = bag (vs.map read) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      have unfolded : read (former.listOf (v :: vs)) = bag (read v :: splice (read (former.listOf vs))) := rfl
      rw [unfolded, ih]
      rfl

/-- **The pattern of a bag of terms** is the bag of their patterns. -/
theorem read_bagOf (vs : List (ClosedTerm sig former.proc)) : read (former.bagOf vs) = bag (vs.map read) :=
  read_listOf vs

/-- The pattern of `a.0 | ā.0`. -/
theorem read_pair : read pair = bag [.apply "CAct" [.apply "NZero" [], .apply "CNil" []],
    .apply "CCoAct" [.apply "NZero" [], .apply "CNil" []]] := rfl

/-! ## Components of bags and prefixes -/

theorem components_bag_nil : components (bag []) = 0 := components_bag "CNil" []

theorem components_bag_cons (x : Pattern) (xs : List Pattern) :
    components (bag (x :: xs)) = components x + components (bag xs) :=
  (components_bag "CNil" (x :: xs)).trans
    (List.sum_cons.trans (congrArg (components x + ·) (components_bag "CNil" xs).symm))

theorem components_bag_append (xs ys : List Pattern) :
    components (bag (xs ++ ys)) = components (bag xs) + components (bag ys) := by
  induction xs with
  | nil => rw [List.nil_append, components_bag_nil, zero_add]
  | cons x xs ih => rw [List.cons_append, components_bag_cons, components_bag_cons, ih, add_assoc]

/-- The components of a bag do not depend on the arrangement of its elements. -/
theorem components_bag_perm {xs ys : List Pattern} (perm : xs.Perm ys) :
    components (bag xs) = components (bag ys) :=
  (components_bag "CNil" xs).trans (((perm.map _).sum_eq).trans (components_bag "CNil" ys).symm)

theorem components_of_normal {x y : Pattern} (same : normal x = normal y) : components x = components y :=
  components_congr "CNil" same

theorem components_act (a p : Pattern) :
    components (.apply "CAct" [a, p]) = {.apply "CAct" [normal a, normal p]} :=
  components_apply "CNil" (Or.inl (by decide))

theorem components_coact (a p : Pattern) :
    components (.apply "CCoAct" [a, p]) = {.apply "CCoAct" [normal a, normal p]} :=
  components_apply "CNil" (Or.inl (by decide))

theorem components_tau (p : Pattern) : components (.apply "CTau" [p]) = {.apply "CTau" [normal p]} :=
  components_apply "CNil" (Or.inl (by decide))

/-! ## Members and their normal forms -/

/-- The normal form of the pattern of a term. -/
def normalRead (v : ClosedTerm sig former.proc) : Pattern := normal (read v)

/-- The components of the pattern of a term are the normal forms of the patterns of its members. -/
theorem components_read_members (u : ClosedTerm sig former.proc) :
    components (read u) = (former.members u).map normalRead :=
  components_read u

theorem normalRead_actT (a : ClosedTerm sig Srt.name) (p : ClosedTerm sig former.proc) :
    normalRead (actT a p) = .apply "CAct" [read a, normalRead p] :=
  (normalForm_apply (some "CNil") "CAct" [read a, read p]).trans
    (congrArg (fun name : Pattern => Pattern.apply "CAct" [name, normalRead p]) (normal_of_isName (isName_read a)))

theorem normalRead_coactT (a : ClosedTerm sig Srt.name) (p : ClosedTerm sig former.proc) :
    normalRead (coactT a p) = .apply "CCoAct" [read a, normalRead p] :=
  (normalForm_apply (some "CNil") "CCoAct" [read a, read p]).trans
    (congrArg (fun name : Pattern => Pattern.apply "CCoAct" [name, normalRead p])
      (normal_of_isName (isName_read a)))

theorem normalRead_tauT (p : ClosedTerm sig former.proc) : normalRead (tauT p) = .apply "CTau" [normalRead p] :=
  normalForm_apply (some "CNil") "CTau" [read p]

theorem actT_isMember (a : ClosedTerm sig Srt.name) (p : ClosedTerm sig former.proc) :
    former.IsMember (actT a p) :=
  former.isMember_of_head (o := Op.act) (by intro same; cases same) (by intro same; cases same)

theorem coactT_isMember (a : ClosedTerm sig Srt.name) (p : ClosedTerm sig former.proc) :
    former.IsMember (coactT a p) :=
  former.isMember_of_head (o := Op.coact) (by intro same; cases same) (by intro same; cases same)

theorem tauT_isMember (p : ClosedTerm sig former.proc) : former.IsMember (tauT p) :=
  former.isMember_of_head (o := Op.tau) (by intro same; cases same) (by intro same; cases same)

/-- A member whose normal form is an action prefix is an action prefix. -/
theorem member_of_act {v : ClosedTerm sig former.proc} (isMember : former.IsMember v) {a p : Pattern}
    (shape : normalRead v = .apply "CAct" [a, p]) :
    ∃ a' p', v = actT a' p' ∧ read a' = a ∧ normalRead p' = p := by
  rcases member_shape isMember with ⟨a', p', rfl⟩ | ⟨a', p', rfl⟩ | ⟨p', rfl⟩
  · rw [normalRead_actT] at shape
    injection shape with _ arguments
    injection arguments with first tail
    injection tail with second _
    exact ⟨a', p', rfl, first, second⟩
  · rw [normalRead_coactT] at shape
    injection shape with labels _
    exact absurd labels (by decide)
  · rw [normalRead_tauT] at shape
    injection shape with labels _
    exact absurd labels (by decide)

/-- A member whose normal form is a coaction prefix is a coaction prefix. -/
theorem member_of_coact {v : ClosedTerm sig former.proc} (isMember : former.IsMember v) {a p : Pattern}
    (shape : normalRead v = .apply "CCoAct" [a, p]) :
    ∃ a' p', v = coactT a' p' ∧ read a' = a ∧ normalRead p' = p := by
  rcases member_shape isMember with ⟨a', p', rfl⟩ | ⟨a', p', rfl⟩ | ⟨p', rfl⟩
  · rw [normalRead_actT] at shape
    injection shape with labels _
    exact absurd labels (by decide)
  · rw [normalRead_coactT] at shape
    injection shape with _ arguments
    injection arguments with first tail
    injection tail with second _
    exact ⟨a', p', rfl, first, second⟩
  · rw [normalRead_tauT] at shape
    injection shape with labels _
    exact absurd labels (by decide)

/-- A member whose normal form is a silent prefix is a silent prefix. -/
theorem member_of_tau {v : ClosedTerm sig former.proc} (isMember : former.IsMember v) {p : Pattern}
    (shape : normalRead v = .apply "CTau" [p]) : ∃ p', v = tauT p' ∧ normalRead p' = p := by
  rcases member_shape isMember with ⟨a', p', rfl⟩ | ⟨a', p', rfl⟩ | ⟨p', rfl⟩
  · rw [normalRead_actT] at shape
    injection shape with labels _
    exact absurd labels (by decide)
  · rw [normalRead_coactT] at shape
    injection shape with labels _
    exact absurd labels (by decide)
  · rw [normalRead_tauT] at shape
    injection shape with _ arguments
    injection arguments with first _
    exact ⟨p', rfl, first⟩

/-- Terms with the same soup have patterns with the same components. -/
theorem components_of_soup_eq {u v : ClosedTerm sig former.proc} (same : derived.soup u = derived.soup v) :
    components (read u) = components (read v) :=
  (components_read_members u).trans
    ((derived.map_members_eq_of_soup_eq normalRead
      (fun _ _ similar => congrArg normalRead (derived.similar_eq syntactic_syntactic similar)) same).trans
      (components_read_members v).symm)

/-! ## The instances of the reactions -/

/-- Every instance of a taken member is a member. -/
theorem takesMembers : ∀ x ∈ derived.reactions, ∀ (h : Grounding sig x.frame), ∀ t ∈ x.take,
    derived.former.IsMember (instantiate h t) :=
  fun x member h t inside => (headed x member t inside).isMember h

/-- **The instances of synchronization**: it takes `a.p` and `ā.q` and makes `p` and `q`. -/
theorem react_instances (h : Grounding sig react.frame) :
    ∃ (a : ClosedTerm sig Srt.name) (p q : ClosedTerm sig former.proc),
      react.take.map (instantiate h) = [actT a p, coactT a q] ∧ react.make.map (instantiate h) = [p, q] := by
  have takeAct : instantiate h (actT (generator reactArity 0) (generator reactArity 1)) = actT (h 0) (h 1) :=
    congrArg₂ actT (instantiate_generator h 0) (instantiate_generator h 1)
  have takeCoact : instantiate h (coactT (generator reactArity 0) (generator reactArity 2)) =
      coactT (h 0) (h 2) :=
    congrArg₂ coactT (instantiate_generator h 0) (instantiate_generator h 2)
  have makeFirst : (instantiate h (generator reactArity 1) : ClosedTerm sig former.proc) = h 1 :=
    instantiate_generator h 1
  have makeSecond : (instantiate h (generator reactArity 2) : ClosedTerm sig former.proc) = h 2 :=
    instantiate_generator h 2
  exact ⟨h 0, h 1, h 2, congrArg₂ (fun first second => [first, second]) takeAct takeCoact,
    congrArg₂ (fun first second => [first, second]) makeFirst makeSecond⟩

/-- The instance of synchronization at a name and two continuations. -/
theorem reactGrounding_instances (a : ClosedTerm sig Srt.name) (p q : ClosedTerm sig former.proc) :
    react.take.map (instantiate (reactGrounding a p q)) = [actT a p, coactT a q] ∧
      react.make.map (instantiate (reactGrounding a p q)) = [p, q] := by
  have takeAct : instantiate (reactGrounding a p q) (actT (generator reactArity 0) (generator reactArity 1)) =
      actT a p :=
    congrArg₂ actT (instantiate_generator (reactGrounding a p q) 0) (instantiate_generator (reactGrounding a p q) 1)
  have takeCoact : instantiate (reactGrounding a p q) (coactT (generator reactArity 0) (generator reactArity 2)) =
      coactT a q :=
    congrArg₂ coactT (instantiate_generator (reactGrounding a p q) 0)
      (instantiate_generator (reactGrounding a p q) 2)
  have makeFirst : (instantiate (reactGrounding a p q) (generator reactArity 1) : ClosedTerm sig former.proc) = p :=
    instantiate_generator (reactGrounding a p q) 1
  have makeSecond : (instantiate (reactGrounding a p q) (generator reactArity 2) : ClosedTerm sig former.proc) = q :=
    instantiate_generator (reactGrounding a p q) 2
  exact ⟨congrArg₂ (fun first second => [first, second]) takeAct takeCoact,
    congrArg₂ (fun first second => [first, second]) makeFirst makeSecond⟩

/-- The grounding of the silent prefix by its continuation. -/
def tauGrounding (p : ClosedTerm sig former.proc) : Assignment tauArity (noUnknowns sig)
  | ⟨0, _⟩ => p
  | ⟨n + 1, h⟩ => absurd h (by omega)

/-- **The instances of the silent prefix**: it takes `τ.p` and makes `p`. -/
theorem tau_instances (h : Grounding sig tau.frame) :
    ∃ p : ClosedTerm sig former.proc, tau.take.map (instantiate h) = [tauT p] ∧
      tau.make.map (instantiate h) = [p] := by
  have take : instantiate h (tauT (generator tauArity 0)) = tauT (h 0) :=
    congrArg tauT (instantiate_generator h 0)
  have make : (instantiate h (generator tauArity 0) : ClosedTerm sig former.proc) = h 0 :=
    instantiate_generator h 0
  exact ⟨h 0, congrArg (fun first => [first]) take, congrArg (fun first => [first]) make⟩

/-- The instance of the silent prefix at a continuation. -/
theorem tauGrounding_instances (p : ClosedTerm sig former.proc) :
    tau.take.map (instantiate (tauGrounding p)) = [tauT p] ∧ tau.make.map (instantiate (tauGrounding p)) = [p] := by
  have take : instantiate (tauGrounding p) (tauT (generator tauArity 0)) = tauT p :=
    congrArg tauT (instantiate_generator (tauGrounding p) 0)
  have make : (instantiate (tauGrounding p) (generator tauArity 0) : ClosedTerm sig former.proc) = p :=
    instantiate_generator (tauGrounding p) 0
  exact ⟨congrArg (fun first => [first]) take, congrArg (fun first => [first]) make⟩

/-! ## The rules of the language definition -/

/-- The members synchronization takes, as the rule of the language definition writes them. -/
def reactTakes : List Pattern := [.apply "CAct" [.fvar "a", .fvar "p"], .apply "CCoAct" [.fvar "a", .fvar "q"]]

/-- The members synchronization makes. -/
def reactMakes : List Pattern := [.fvar "p", .fvar "q"]

/-- The member the silent prefix takes. -/
def tauTakes : List Pattern := [.apply "CTau" [.fvar "p"]]

/-- The member the silent prefix makes. -/
def tauMakes : List Pattern := [.fvar "p"]

theorem applyBindings_apply (σ : Bindings) (label : String) (arguments : List Pattern) :
    applyBindings σ (.apply label arguments) = .apply label (arguments.map (applyBindings σ)) := by
  rw [applyBindings]

theorem reactTakes_instance (σ : Bindings) : reactTakes.map (applyBindings σ) =
    [.apply "CAct" [applyBindings σ (.fvar "a"), applyBindings σ (.fvar "p")],
      .apply "CCoAct" [applyBindings σ (.fvar "a"), applyBindings σ (.fvar "q")]] := by
  simp only [reactTakes, List.map_cons, List.map_nil, applyBindings_apply]

theorem tauTakes_instance (σ : Bindings) :
    tauTakes.map (applyBindings σ) = [.apply "CTau" [applyBindings σ (.fvar "p")]] := by
  simp only [tauTakes, List.map_cons, List.map_nil, applyBindings_apply]

/-- The bindings of synchronization by a name and two continuations. -/
def reactBindings (a p q : Pattern) : Bindings := [("a", a), ("p", p), ("q", q)]

theorem reactBindings_values (a p q : Pattern) :
    applyBindings (reactBindings a p q) (.fvar "a") = a ∧ applyBindings (reactBindings a p q) (.fvar "p") = p ∧
      applyBindings (reactBindings a p q) (.fvar "q") = q := by
  simp [reactBindings, applyBindings]

/-- **Synchronization fires** at a bag that holds `a.p` and `ā.q`, and gives `p` and `q` beside an arrangement of
the others. -/
theorem react_fires (base : BasePremiseEvaluator) (a p q : Pattern) (others : List Pattern) :
    ∃ arranged, arranged.Perm others ∧ Step base ccsPrefix
      (bag ([.apply "CAct" [a, p], .apply "CCoAct" [a, q]] ++ others)) (bag ([p, q] ++ arranged)) := by
  obtain ⟨atA, atP, atQ⟩ := reactBindings_values a p q
  have takes : reactTakes.map (applyBindings (reactBindings a p q)) =
      [.apply "CAct" [a, p], .apply "CCoAct" [a, q]] := by
    rw [reactTakes_instance, atA, atP, atQ]
  have makes : reactMakes.map (applyBindings (reactBindings a p q)) = [p, q] :=
    congrArg₂ (fun first second => [first, second]) atP atQ
  obtain ⟨arranged, perm, fires⟩ := step_of_bagRewrite (base := base) (language := ccsPrefix) (rule := ccsReact)
    (takes := reactTakes) (makes := reactMakes) (rest := "rest") List.mem_cons_self rfl (by decide) rfl rfl
    (by decide) (by decide) (by simp [reactTakes, freeVars]) (by simp [reactTakes, reactMakes, freeVars])
    (reactBindings a p q) (others := others) (List.Perm.refl _)
  rw [takes, makes] at fires
  exact ⟨arranged, perm, fires⟩

/-- **The silent prefix fires** at a bag that holds `τ.p`, and gives `p` beside an arrangement of the others. -/
theorem tau_fires (base : BasePremiseEvaluator) (p : Pattern) (others : List Pattern) :
    ∃ arranged, arranged.Perm others ∧
      Step base ccsPrefix (bag ([.apply "CTau" [p]] ++ others)) (bag ([p] ++ arranged)) := by
  have atP : applyBindings [("p", p)] (.fvar "p") = p := by simp [applyBindings]
  have takes : tauTakes.map (applyBindings [("p", p)]) = [.apply "CTau" [p]] := by
    rw [tauTakes_instance, atP]
  have makes : tauMakes.map (applyBindings [("p", p)]) = [p] := congrArg (fun first => [first]) atP
  obtain ⟨arranged, perm, fires⟩ := step_of_bagRewrite (base := base) (language := ccsPrefix) (rule := ccsTau)
    (takes := tauTakes) (makes := tauMakes) (rest := "rest") (List.mem_cons_of_mem _ List.mem_cons_self) rfl
    (by decide) rfl rfl (by decide) (by decide) (by simp [tauTakes, freeVars])
    (by simp [tauTakes, tauMakes, freeVars]) [("p", p)] (others := others) (List.Perm.refl _)
  rw [takes, makes] at fires
  exact ⟨arranged, perm, fires⟩

/-! ## A step of the language, on components -/

/-- **A reaction of prefix CCS on normal components**: synchronization or the silent prefix, beside a rest. -/
inductive ReactsOn : Multiset Pattern → Multiset Pattern → Prop
  | react (a p q : Pattern) (R : Multiset Pattern) :
      ReactsOn (.apply "CAct" [normal a, normal p] ::ₘ .apply "CCoAct" [normal a, normal q] ::ₘ R)
        (components p + components q + R)
  | tau (p : Pattern) (R : Multiset Pattern) : ReactsOn (.apply "CTau" [normal p] ::ₘ R) (components p + R)

/-- A reaction on components stays one beside further components. -/
theorem ReactsOn.beside {before after : Multiset Pattern} (reacts : ReactsOn before after)
    (R : Multiset Pattern) : ReactsOn (before + R) (after + R) := by
  cases reacts with
  | react a p q R' =>
      have target := ReactsOn.react a p q (R' + R)
      rw [Multiset.cons_add, Multiset.cons_add, add_assoc]
      exact target
  | tau p R' =>
      have target := ReactsOn.tau p (R' + R)
      rw [Multiset.cons_add, add_assoc]
      exact target

/-- Synchronization on components: a bag of processes that divides into `a.p`, `ā.q` and a remainder. -/
theorem reactsOn_react {members remainder : List Pattern} {a p q : Pattern}
    (perm : ([Pattern.apply "CAct" [a, p], .apply "CCoAct" [a, q]] ++ remainder).Perm members)
    (all : ∀ element ∈ members, IsProc element) :
    IsProc (bag ([p, q] ++ remainder)) ∧
      ReactsOn (components (bag members)) (components (bag ([p, q] ++ remainder))) := by
  have inside : ∀ element ∈ [Pattern.apply "CAct" [a, p], .apply "CCoAct" [a, q]] ++ remainder,
      IsProc element := fun element found => all element (perm.mem_iff.mp found)
  have procP : IsProc p := (isProc_act_inv (inside (.apply "CAct" [a, p]) (by simp))).2
  have procQ : IsProc q := (isProc_coact_inv (inside (.apply "CCoAct" [a, q]) (by simp))).2
  refine ⟨IsProc.par fun element found => ?_, ?_⟩
  · rcases List.mem_append.mp found with front | back
    · rcases List.mem_cons.mp front with rfl | front
      · exact procP
      · obtain rfl := List.mem_singleton.mp front
        exact procQ
    · exact inside element (List.mem_append_right _ back)
  · have before : components (bag members) =
        .apply "CAct" [normal a, normal p] ::ₘ .apply "CCoAct" [normal a, normal q] ::ₘ
          components (bag remainder) := by
      rw [← components_bag_perm perm, components_bag_append, components_bag_cons, components_bag_cons,
        components_bag_nil, components_act, components_coact, add_zero, add_assoc, Multiset.singleton_add,
        Multiset.singleton_add]
    have after : components (bag ([p, q] ++ remainder)) =
        components p + components q + components (bag remainder) := by
      rw [components_bag_append, components_bag_cons, components_bag_cons, components_bag_nil, add_zero]
    rw [before, after]
    exact .react a p q _

/-- The silent prefix on components: a bag of processes that divides into `τ.p` and a remainder. -/
theorem reactsOn_tau {members remainder : List Pattern} {p : Pattern}
    (perm : ([Pattern.apply "CTau" [p]] ++ remainder).Perm members) (all : ∀ element ∈ members, IsProc element) :
    IsProc (bag ([p] ++ remainder)) ∧
      ReactsOn (components (bag members)) (components (bag ([p] ++ remainder))) := by
  have inside : ∀ element ∈ [Pattern.apply "CTau" [p]] ++ remainder, IsProc element :=
    fun element found => all element (perm.mem_iff.mp found)
  have procP : IsProc p := isProc_tau_inv (inside (.apply "CTau" [p]) (by simp))
  refine ⟨IsProc.par fun element found => ?_, ?_⟩
  · rcases List.mem_append.mp found with front | back
    · obtain rfl := List.mem_singleton.mp front
      exact procP
    · exact inside element (List.mem_append_right _ back)
  · have before : components (bag members) = .apply "CTau" [normal p] ::ₘ components (bag remainder) := by
      rw [← components_bag_perm perm, components_bag_append, components_bag_cons, components_bag_nil,
        components_tau, add_zero, Multiset.singleton_add]
    have after : components (bag ([p] ++ remainder)) = components p + components (bag remainder) := by
      rw [components_bag_append, components_bag_cons, components_bag_nil, add_zero]
    rw [before, after]
    exact .tau p _

/-- The congruence rule of the bag on components: one element reacts, the others stay. -/
theorem reactsOn_cong {members remainder : List Pattern} {element candidate : Pattern}
    (perm : (element :: remainder).Perm members) (all : ∀ x ∈ members, IsProc x)
    (inner : IsProc candidate ∧ ReactsOn (components element) (components candidate)) :
    IsProc (bag (candidate :: remainder)) ∧
      ReactsOn (components (bag members)) (components (bag (candidate :: remainder))) := by
  refine ⟨IsProc.par fun x found => ?_, ?_⟩
  · rcases List.mem_cons.mp found with rfl | later
    · exact inner.1
    · exact all x (perm.mem_iff.mp (List.mem_cons_of_mem _ later))
  · rw [← components_bag_perm perm, components_bag_cons, components_bag_cons]
    exact inner.2.beside _

/-- **A step of the language definition from a process, inverted**: the target is a process, and on normal
components the step is a reaction beside a rest. By induction on the depth of the derivation; the congruence rule of
the bag passes to the element that steps. -/
theorem stepAt_inverts (base : BasePremiseEvaluator) (fuel : ℕ) :
    ∀ {s t : Pattern}, StepAt base ccsPrefix fuel s t → IsProc s →
      IsProc t ∧ ReactsOn (components s) (components t) := by
  induction fuel with
  | zero =>
      intro s t step
      cases step
  | succ fuel ih =>
      intro s t step holds
      cases step with
      | rule member matched premises result =>
          have member' : _ ∈ [ccsReact, ccsTau, rhoParCongRewrite] := member
          rcases List.mem_cons.mp member' with rfl | member'
          · obtain ⟨members, tail, remainder, rfl, perm, rfl⟩ := bagRewrite_inverts (language := ccsPrefix)
              (rule := ccsReact) (takes := reactTakes) (makes := reactMakes) (rest := "rest") rfl (by decide) rfl
              rfl (by decide) matched premises result
            obtain ⟨-, rfl, all⟩ := isProc_collection_inv holds
            rw [reactTakes_instance] at perm
            exact reactsOn_react perm all
          · rcases List.mem_cons.mp member' with rfl | member'
            · obtain ⟨members, tail, remainder, rfl, perm, rfl⟩ := bagRewrite_inverts (language := ccsPrefix)
                (rule := ccsTau) (takes := tauTakes) (makes := tauMakes) (rest := "rest") rfl (by decide) rfl rfl
                (by decide) matched premises result
              obtain ⟨-, rfl, all⟩ := isProc_collection_inv holds
              rw [tauTakes_instance] at perm
              exact reactsOn_tau perm all
            · obtain rfl := List.mem_singleton.mp member'
              obtain ⟨members, tail, remainder, element, candidate, rfl, perm, inner, rfl⟩ :=
                parCong_inverts matched premises result
              obtain ⟨-, rfl, all⟩ := isProc_collection_inv holds
              exact reactsOn_cong perm all (ih inner (all element (perm.mem_iff.mp List.mem_cons_self)))

/-! ## The two directions -/

/-- **A soup step is a step of the language modulo its equations.** -/
theorem language_step_of_soup_step (base : BasePremiseEvaluator) {u w : ClosedTerm sig former.proc}
    (step : (soupSource derived).Step (derived.stateOf u) (derived.stateOf w)) :
    StepModuloEquations base ccsPrefix (read u) (read w) := by
  obtain ⟨r, member, h, rest, soupU, soupW⟩ := (derived.step_iff_rewrites takesMembers).mp step
  have restProc : ∀ element ∈ rest.map read, IsProc element := by
    intro element found
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp found
    exact isProc_read v
  rcases List.mem_cons.mp member with rfl | member
  · obtain ⟨a, p, q, takeEq, makeEq⟩ := react_instances h
    rw [takeEq] at soupU
    rw [makeEq] at soupW
    obtain ⟨arranged, perm, fires⟩ := react_fires base (read a) (read p) (read q) (rest.map read)
    have redexRead : read (former.bagOf ([actT a p, coactT a q] ++ rest)) =
        bag ([.apply "CAct" [read a, read p], .apply "CCoAct" [read a, read q]] ++ rest.map read) := by
      rw [read_bagOf, List.map_append]
      rfl
    have contractumProc : IsProc (bag ([read p, read q] ++ arranged)) := IsProc.par fun element found => by
      rcases List.mem_append.mp found with front | back
      · rcases List.mem_cons.mp front with rfl | front
        · exact isProc_read p
        · obtain rfl := List.mem_singleton.mp front
          exact isProc_read q
      · exact restProc element (perm.mem_iff.mp back)
    have contractumRead : components (bag ([read p, read q] ++ arranged)) =
        components (read (former.bagOf ([p, q] ++ rest))) := by
      rw [read_bagOf, List.map_append]
      exact components_bag_perm (List.Perm.append_left _ perm)
    refine ⟨_, _, ?_, fires, ?_⟩
    · rw [← redexRead]
      exact equiv_of_components base (isProc_read u) (isProc_read _) (components_of_soup_eq soupU)
    · exact equiv_of_components base contractumProc (isProc_read w)
        (contractumRead.trans (components_of_soup_eq soupW.symm))
  · obtain rfl := List.mem_singleton.mp member
    obtain ⟨p, takeEq, makeEq⟩ := tau_instances h
    rw [takeEq] at soupU
    rw [makeEq] at soupW
    obtain ⟨arranged, perm, fires⟩ := tau_fires base (read p) (rest.map read)
    have redexRead : read (former.bagOf ([tauT p] ++ rest)) =
        bag ([.apply "CTau" [read p]] ++ rest.map read) := by
      rw [read_bagOf, List.map_append]
      rfl
    have contractumProc : IsProc (bag ([read p] ++ arranged)) := IsProc.par fun element found => by
      rcases List.mem_append.mp found with front | back
      · obtain rfl := List.mem_singleton.mp front
        exact isProc_read p
      · exact restProc element (perm.mem_iff.mp back)
    have contractumRead : components (bag ([read p] ++ arranged)) =
        components (read (former.bagOf ([p] ++ rest))) := by
      rw [read_bagOf, List.map_append]
      exact components_bag_perm (List.Perm.append_left _ perm)
    refine ⟨_, _, ?_, fires, ?_⟩
    · rw [← redexRead]
      exact equiv_of_components base (isProc_read u) (isProc_read _) (components_of_soup_eq soupU)
    · exact equiv_of_components base contractumProc (isProc_read w)
        (contractumRead.trans (components_of_soup_eq soupW.symm))

/-- **A reaction on the components of the pattern of a term is a soup step**, to a term whose pattern has the
resulting components. The two taken prefixes carry the same name: no law of the bag applies inside a name. -/
theorem soup_step_of_reactsOn {u : ClosedTerm sig former.proc} {made : Multiset Pattern}
    (reacts : ReactsOn (components (read u)) made) :
    ∃ w, (soupSource derived).Step (derived.stateOf u) (derived.stateOf w) ∧ components (read w) = made := by
  generalize whole : components (read u) = taken at reacts
  rw [components_read_members] at whole
  cases reacts with
  | react a p q R =>
      have first : Pattern.apply "CAct" [normal a, normal p] ∈ (former.members u).map normalRead := by
        rw [whole]
        exact Multiset.mem_cons_self _ _
      obtain ⟨v₁, member₁, shape₁⟩ := Multiset.mem_map.mp first
      obtain ⟨a₁, p₁, rfl, name₁, body₁⟩ := member_of_act (former.isMember_of_mem_members member₁) shape₁
      obtain ⟨M₁, split₁⟩ := Multiset.exists_cons_of_mem member₁
      rw [split₁, Multiset.map_cons, shape₁] at whole
      have rest₁ := (Multiset.cons_inj_right _).mp whole
      have second : Pattern.apply "CCoAct" [normal a, normal q] ∈ M₁.map normalRead := by
        rw [rest₁]
        exact Multiset.mem_cons_self _ _
      obtain ⟨v₂, member₂, shape₂⟩ := Multiset.mem_map.mp second
      have inWhole₂ : v₂ ∈ former.members u := by
        rw [split₁]
        exact Multiset.mem_cons_of_mem member₂
      obtain ⟨a₂, q₂, rfl, name₂, body₂⟩ := member_of_coact (former.isMember_of_mem_members inWhole₂) shape₂
      obtain ⟨M, split₂⟩ := Multiset.exists_cons_of_mem member₂
      rw [split₂, Multiset.map_cons, shape₂] at rest₁
      have rest₂ : M.map normalRead = R := (Multiset.cons_inj_right _).mp rest₁
      have sameName : a₂ = a₁ := (read_name_injective a₁ a₂ (name₁.trans name₂.symm)).symm
      rw [sameName] at split₂
      have membersU : former.members u = actT a₁ p₁ ::ₘ coactT a₁ q₂ ::ₘ M :=
        split₁.trans (congrArg (Multiset.cons (actT a₁ p₁)) split₂)
      obtain ⟨takeEq, makeEq⟩ := reactGrounding_instances a₁ p₁ q₂
      have restMembers : ∀ v ∈ M.toList, former.IsMember v := by
        intro v found
        refine former.isMember_of_mem_members (v := u) ?_
        rw [membersU]
        exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_toList.mp found))
      have takenMembers : ∀ v ∈ [actT a₁ p₁, coactT a₁ q₂] ++ M.toList, former.IsMember v := by
        intro v found
        rcases List.mem_append.mp found with front | back
        · rcases List.mem_cons.mp front with rfl | front
          · exact actT_isMember a₁ p₁
          · obtain rfl := List.mem_singleton.mp front
            exact coactT_isMember a₁ q₂
        · exact restMembers v back
      have coerced : (([actT a₁ p₁, coactT a₁ q₂] ++ M.toList : List (ClosedTerm sig former.proc)) :
          Multiset (ClosedTerm sig former.proc)) = actT a₁ p₁ ::ₘ coactT a₁ q₂ ::ₘ M :=
        congrArg (fun m => actT a₁ p₁ ::ₘ coactT a₁ q₂ ::ₘ m) (Multiset.coe_toList M)
      have soupU : derived.soup u =
          derived.soup (former.bagOf (react.take.map (instantiate (reactGrounding a₁ p₁ q₂)) ++ M.toList)) := by
        rw [takeEq]
        exact congrArg (Multiset.map derived.classOf)
          (membersU.trans (coerced.symm.trans (former.members_bagOf_of_members takenMembers).symm))
      have soupW : derived.soup (former.bagOf ([p₁, q₂] ++ M.toList)) =
          derived.soup (former.bagOf (react.make.map (instantiate (reactGrounding a₁ p₁ q₂)) ++ M.toList)) := by
        rw [makeEq]
      have membersW : former.members (former.bagOf ([p₁, q₂] ++ M.toList)) =
          former.members p₁ + (former.members q₂ + M) := by
        have tail : former.members (former.bagOf M.toList) = M :=
          (former.members_bagOf_of_members restMembers).trans (Multiset.coe_toList M)
        rw [show [p₁, q₂] ++ M.toList = p₁ :: q₂ :: M.toList from rfl, former.members_bagOf_cons,
          former.members_bagOf_cons, tail]
      refine ⟨former.bagOf ([p₁, q₂] ++ M.toList), (derived.step_iff_rewrites takesMembers).mpr
        ⟨react, List.mem_cons_self, reactGrounding a₁ p₁ q₂, M.toList, soupU, soupW⟩, ?_⟩
      rw [components_read_members, membersW, Multiset.map_add, Multiset.map_add, rest₂,
        ← components_read_members, ← components_read_members, components_of_normal body₁,
        components_of_normal body₂, add_assoc]
  | tau p R =>
      have first : Pattern.apply "CTau" [normal p] ∈ (former.members u).map normalRead := by
        rw [whole]
        exact Multiset.mem_cons_self _ _
      obtain ⟨v₁, member₁, shape₁⟩ := Multiset.mem_map.mp first
      obtain ⟨p₁, rfl, body₁⟩ := member_of_tau (former.isMember_of_mem_members member₁) shape₁
      obtain ⟨M, split₁⟩ := Multiset.exists_cons_of_mem member₁
      rw [split₁, Multiset.map_cons, shape₁] at whole
      have rest₁ : M.map normalRead = R := (Multiset.cons_inj_right _).mp whole
      obtain ⟨takeEq, makeEq⟩ := tauGrounding_instances p₁
      have restMembers : ∀ v ∈ M.toList, former.IsMember v := by
        intro v found
        refine former.isMember_of_mem_members (v := u) ?_
        rw [split₁]
        exact Multiset.mem_cons_of_mem (Multiset.mem_toList.mp found)
      have takenMembers : ∀ v ∈ [tauT p₁] ++ M.toList, former.IsMember v := by
        intro v found
        rcases List.mem_append.mp found with front | back
        · obtain rfl := List.mem_singleton.mp front
          exact tauT_isMember p₁
        · exact restMembers v back
      have coerced : (([tauT p₁] ++ M.toList : List (ClosedTerm sig former.proc)) :
          Multiset (ClosedTerm sig former.proc)) = tauT p₁ ::ₘ M :=
        congrArg (fun m => tauT p₁ ::ₘ m) (Multiset.coe_toList M)
      have soupU : derived.soup u =
          derived.soup (former.bagOf (tau.take.map (instantiate (tauGrounding p₁)) ++ M.toList)) := by
        rw [takeEq]
        exact congrArg (Multiset.map derived.classOf)
          (split₁.trans (coerced.symm.trans (former.members_bagOf_of_members takenMembers).symm))
      have soupW : derived.soup (former.bagOf ([p₁] ++ M.toList)) =
          derived.soup (former.bagOf (tau.make.map (instantiate (tauGrounding p₁)) ++ M.toList)) := by
        rw [makeEq]
      have membersW : former.members (former.bagOf ([p₁] ++ M.toList)) = former.members p₁ + M := by
        have tail : former.members (former.bagOf M.toList) = M :=
          (former.members_bagOf_of_members restMembers).trans (Multiset.coe_toList M)
        rw [show [p₁] ++ M.toList = p₁ :: M.toList from rfl, former.members_bagOf_cons, tail]
      refine ⟨former.bagOf ([p₁] ++ M.toList), (derived.step_iff_rewrites takesMembers).mpr
        ⟨tau, List.mem_cons_of_mem _ List.mem_cons_self, tauGrounding p₁, M.toList, soupU, soupW⟩, ?_⟩
      rw [components_read_members, membersW, Multiset.map_add, rest₁, ← components_read_members,
        components_of_normal body₁]

/-! ## The language's own semantics -/

/-- **The language's own semantics of prefix CCS, modulo its equations**: the classes of patterns under the
equations of the language definition, with a step between two classes when members take a step of the language
definition. -/
abbrev ownSource (base : BasePremiseEvaluator) : GSLT := quotientTheory (gsltModuloEquations base ccsPrefix)

/-- The class of a pattern under the equations of the language definition. -/
abbrev classOfPattern (base : BasePremiseEvaluator) (pattern : Pattern) : (ownSource base).Term :=
  Quotient.mk (gsltModuloEquations base ccsPrefix).equations pattern

theorem classOfPattern_eq_iff (base : BasePremiseEvaluator) {x y : Pattern} :
    classOfPattern base x = classOfPattern base y ↔ EquationEquiv base ccsPrefix x y :=
  ⟨fun same => Quotient.exact same, fun same => Quotient.sound same⟩

/-- **A step of the language's own semantics**: members of the two classes are related by a step of the language
definition modulo its equations. -/
theorem ownSource_step_iff (base : BasePremiseEvaluator) {a b : (ownSource base).Term} :
    (ownSource base).Step a b ↔
      ∃ s t, classOfPattern base s = a ∧ classOfPattern base t = b ∧ StepModuloEquations base ccsPrefix s t :=
  Iff.rfl

/-- **A step of the language from the pattern of a term is a soup step**, to a term whose pattern is in the class
the step reaches. -/
theorem soup_step_of_language_step (base : BasePremiseEvaluator) {u : ClosedTerm sig former.proc}
    {b : (ownSource base).Term} (step : (ownSource base).Step (classOfPattern base (read u)) b) :
    ∃ w, (soupSource derived).Step (derived.stateOf u) (derived.stateOf w) ∧ classOfPattern base (read w) = b := by
  obtain ⟨s, t, sameS, rfl, redex, contractum, toRedex, ⟨fuel, fires⟩, fromContractum⟩ := step
  have readToRedex : EquationEquiv base ccsPrefix (read u) redex :=
    (equationSetoid base ccsPrefix).iseqv.trans
      ((equationSetoid base ccsPrefix).iseqv.symm ((classOfPattern_eq_iff base).mp sameS)) toRedex
  have redexProc : IsProc redex := (kinds_of_equiv readToRedex).1.mp (isProc_read u)
  obtain ⟨contractumProc, reacts⟩ := stepAt_inverts base fuel fires redexProc
  rw [← components_of_equiv readToRedex] at reacts
  obtain ⟨w, moved, same⟩ := soup_step_of_reactsOn reacts
  exact ⟨w, moved, (classOfPattern_eq_iff base).mpr ((equationSetoid base ccsPrefix).iseqv.trans
    (equiv_of_components base (isProc_read w) contractumProc same) fromContractum)⟩

/-- **Reading is a functional bisimulation** from the soup semantics of the derived presentation to the language's
own semantics: a state of the soup semantics is read as the class of the pattern of any of its terms. -/
def readBack (base : BasePremiseEvaluator) : SourceBisimulation (ownSource base) (soupSource derived) where
  rel a x := ∃ u : ClosedTerm sig former.proc, derived.stateOf u = x ∧ classOfPattern base (read u) = a
  functional := by
    rintro a b x ⟨u, rfl, rfl⟩ ⟨u', same, rfl⟩
    exact (classOfPattern_eq_iff base).mpr (equiv_of_components base (isProc_read u) (isProc_read u')
      (components_of_soup_eq ((derived.stateOf_eq_iff).mp same.symm)))
  forth := by
    rintro a x y ⟨u, rfl, rfl⟩ step
    obtain ⟨w, rfl⟩ : ∃ w, derived.stateOf w = y := Quotient.exists_rep y
    exact ⟨classOfPattern base (read w), ⟨read u, read w, rfl, rfl, language_step_of_soup_step base step⟩,
      w, rfl, rfl⟩
  back := by
    rintro a b x ⟨u, rfl, rfl⟩ step
    obtain ⟨w, moved, same⟩ := soup_step_of_language_step base step
    exact ⟨derived.stateOf w, moved, w, rfl, same⟩

/-! ## The hosting theorem -/

/-- **The compiled program of prefix CCS hosts the language's own semantics modulo its equations.** -/
noncomputable def hostingOfLanguage (base : BasePremiseEvaluator) :
    WeakCorrespondence (ownSource base) (soupTarget derived) :=
  alongBisimulation hosting (readBack base) derived.potential fun _ _ => rfl

/-- **The same, for the reference step under a relation environment.** -/
noncomputable def languageHosting (relEnv : RelationEnv) :
    WeakCorrespondence (quotientTheory (langGSLTUsing relEnv ccsPrefix)) (soupTarget derived) :=
  hostingOfLanguage (engineBasePremises relEnv)

/-- What the hosting relates: a class is hosted by the states that host a term whose pattern is in it. -/
theorem hostingOfLanguage_related (base : BasePremiseEvaluator) {a : (ownSource base).Term}
    {t : (soupTarget derived).Term} :
    (hostingOfLanguage base).related a t ↔
      ∃ u : ClosedTerm sig former.proc, classOfPattern base (read u) = a ∧ hosting.related (derived.stateOf u) t := by
  constructor
  · rintro ⟨x, ⟨u, rfl, rfl⟩, related⟩
    exact ⟨u, rfl, related⟩
  · rintro ⟨u, rfl, related⟩
    exact ⟨_, ⟨u, rfl, rfl⟩, related⟩

/-- **Every closed term is hosted at its initial state**, as the class of its pattern. -/
theorem hostingOfLanguage_initial (base : BasePremiseEvaluator) (u : ClosedTerm sig former.proc) :
    (hostingOfLanguage base).related (classOfPattern base (read u)) (initialState former u) :=
  ⟨derived.stateOf u, ⟨u, rfl, rfl⟩, soupHosting_initial derived admissible u⟩

/-! ## Every process pattern is hosted -/

/-- Every name pattern is the pattern of a closed name. -/
theorem exists_read_of_isName {a : Pattern} (named : IsName a) : ∃ a' : ClosedTerm sig Srt.name, read a' = a := by
  induction named with
  | zero => exact ⟨zeroT, rfl⟩
  | next _ inner =>
      obtain ⟨a', rfl⟩ := inner
      exact ⟨.op (.inl Op.next) (.cons a' .nil), rfl⟩

theorem exists_list_of_normal {elements : List Pattern}
    (each : ∀ element ∈ elements, ∃ u : ClosedTerm sig former.proc, normal (read u) = normal element) :
    ∃ us : List (ClosedTerm sig former.proc), components (bag (us.map read)) = components (bag elements) := by
  induction elements with
  | nil => exact ⟨[], rfl⟩
  | cons element elements ih =>
      obtain ⟨u, same⟩ := each element List.mem_cons_self
      obtain ⟨us, rest⟩ := ih fun x found => each x (List.mem_cons_of_mem _ found)
      refine ⟨u :: us, ?_⟩
      rw [List.map_cons, components_bag_cons, components_bag_cons, rest, components_of_normal same]

/-- **Every process pattern has the normal form of the pattern of a closed term.** -/
theorem exists_read_of_isProc {p : Pattern} (holds : IsProc p) :
    ∃ u : ClosedTerm sig former.proc, normal (read u) = normal p := by
  induction holds with
  | nil => exact ⟨former.unitT, rfl⟩
  | act named _ inner =>
      obtain ⟨a', rfl⟩ := exists_read_of_isName named
      obtain ⟨u, same⟩ := inner
      exact ⟨actT a' u, (normalForm_apply (some "CNil") "CAct" [read a', read u]).trans
        ((congrArg (fun body : Pattern => Pattern.apply "CAct" [normal (read a'), body]) same).trans
          (normalForm_apply (some "CNil") "CAct" [read a', _]).symm)⟩
  | coact named _ inner =>
      obtain ⟨a', rfl⟩ := exists_read_of_isName named
      obtain ⟨u, same⟩ := inner
      exact ⟨coactT a' u, (normalForm_apply (some "CNil") "CCoAct" [read a', read u]).trans
        ((congrArg (fun body : Pattern => Pattern.apply "CCoAct" [normal (read a'), body]) same).trans
          (normalForm_apply (some "CNil") "CCoAct" [read a', _]).symm)⟩
  | tau _ inner =>
      obtain ⟨u, same⟩ := inner
      exact ⟨tauT u, (normalForm_apply (some "CNil") "CTau" [read u]).trans
        ((congrArg (fun body : Pattern => Pattern.apply "CTau" [body]) same).trans
          (normalForm_apply (some "CNil") "CTau" [_]).symm)⟩
  | par _ inner =>
      obtain ⟨us, same⟩ := exists_list_of_normal inner
      exact ⟨former.bagOf us, (componentMultiset_eq_iff_normalForm_eq "CNil" _ _).mp (by
        rw [read_bagOf]
        exact same)⟩

/-- **Every process pattern is hosted**: its class is the class of the pattern of a closed term, and is hosted at
the initial state of that term. -/
theorem hosts_every_process (base : BasePremiseEvaluator) {p : Pattern} (holds : IsProc p) :
    ∃ u : ClosedTerm sig former.proc, classOfPattern base (read u) = classOfPattern base p ∧
      (hostingOfLanguage base).related (classOfPattern base p) (initialState former u) := by
  obtain ⟨u, same⟩ := exists_read_of_isProc holds
  have equal : classOfPattern base (read u) = classOfPattern base p :=
    (classOfPattern_eq_iff base).mpr (equiv_of_components base (isProc_read u) holds (components_of_normal same))
  exact ⟨u, equal, equal ▸ hostingOfLanguage_initial base u⟩

/-- **Only classes of process patterns are hosted.** -/
theorem related_isProc (base : BasePremiseEvaluator) {a : (ownSource base).Term} {t : (soupTarget derived).Term}
    (related : (hostingOfLanguage base).related a t) : ∃ p, IsProc p ∧ classOfPattern base p = a := by
  obtain ⟨x, ⟨u, -, rfl⟩, -⟩ := related
  exact ⟨read u, isProc_read u, rfl⟩

/-! ## One run, and controls -/

/-- **`{a.0, ā.0}` steps to the class of `0`** in the language's own semantics. -/
theorem language_pair_steps (base : BasePremiseEvaluator) :
    (ownSource base).Step (classOfPattern base (read pair)) (classOfPattern base (.apply "CNil" [])) :=
  ⟨read pair, read former.unitT, rfl, rfl, language_step_of_soup_step base pair_steps⟩

/-- **The run**: from the initial state of `a.0 | ā.0`, the program answers the step of the language by silent
firings and one firing, and reaches a state that hosts and shows the class of `0`. -/
theorem language_run (base : BasePremiseEvaluator) : ∃ t₁ t₂ : (soupTarget derived).Term,
    Relation.ReflTransGen (SilentStep (soupTarget derived) (hostingOfLanguage base).related
      (hostingOfLanguage base).potential (classOfPattern base (read pair))) (initialState former pair) t₁ ∧
    (soupTarget derived).Step t₁ t₂ ∧
    (hostingOfLanguage base).related (classOfPattern base (.apply "CNil" [])) t₂ ∧
    (hostingOfLanguage base).shows (classOfPattern base (.apply "CNil" [])) t₂ :=
  (hostingOfLanguage base).forward (hostingOfLanguage_initial base pair) (language_pair_steps base)

/-- **Negative: the class of `0` has no step** in the language's own semantics. -/
theorem language_null_has_no_step (base : BasePremiseEvaluator) (b : (ownSource base).Term) :
    ¬ (ownSource base).Step (classOfPattern base (.apply "CNil" [])) b := by
  intro step
  obtain ⟨w, moved, -⟩ := soup_step_of_language_step base (u := former.unitT) step
  exact null_has_no_step _ moved

/-- **Control**: the two arrangements of a bag under a prefix are one class of the language's own semantics. -/
theorem arranged_one_class (base : BasePremiseEvaluator) :
    classOfPattern base (read arrangedLeft) = classOfPattern base (read arrangedRight) :=
  (classOfPattern_eq_iff base).mpr (equiv_of_components base (isProc_read _) (isProc_read _)
    (components_of_normal arranged_normal))

/-- **Control**: and two states of the soup semantics. Reading is not injective. -/
theorem arranged_two_states : derived.stateOf arrangedLeft ≠ derived.stateOf arrangedRight := by
  intro same
  have congruent := (derived.soup_eq_iff_congruent
    (fun _ _ similar => derived.similar_eq syntactic_syntactic similar)).mp ((derived.stateOf_eq_iff).mp same)
  have equal := former.congruent_iff_members.mp congruent
  have left : former.IsMember arrangedLeft := actT_isMember _ _
  have right : former.IsMember arrangedRight := actT_isMember _ _
  rw [left.members_eq, right.members_eq] at equal
  exact arranged_distinct (Multiset.singleton_inj.mp equal)

#print axioms stepAt_inverts
#print axioms language_step_of_soup_step
#print axioms soup_step_of_language_step
#print axioms readBack
#print axioms hostingOfLanguage
#print axioms languageHosting
#print axioms hostingOfLanguage_initial
#print axioms hosts_every_process
#print axioms related_isProc
#print axioms language_pair_steps
#print axioms language_run
#print axioms language_null_has_no_step
#print axioms arranged_one_class
#print axioms arranged_two_states

end Ccs

end Mettapedia.GSLT.Compilation.Hosting.Soup
