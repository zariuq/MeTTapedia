module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Hosting.Alternatives.StepAlone
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.AnswerCounts

/-!
# Classes by words of sites: the bag of answers from the step of the bag of rules

The translation of a program is a bag of rules with one site per equation (`Hosting.schemas`), and a
firing names its site (`RuleSyntax.Firing.site`). A history of the step labelled by the sites its
firings used is a **class by sites** (`SiteFrom`); it is complete when one of its histories ends in
a state with no firing (`CompleteSiteClass`).

* `FiresAtSite`, `firesAtSite_iff`: a firing at a site is a firing by the site's rule, and every
  firing by that rule moves to the site. The relation sees rules; the count sees sites.
* `siteOfName`, `ruleNamed_eq`: **the names of `Named` are sites** of the translated program, and a
  name denotes the rule at its site. `siteOfName_injective`: two names of one site are one name,
  with no hypothesis on the program, where a rule can have two names (`RuleClasses.ruleNamed_injective`
  asks for pairwise distinct schemas).
* `firesNamed_iff_site`, `chain_sites`, `lift_site_chain`: a named history is the history of the
  sites its names denote, and every history of the step from the start of a query of the first
  fragment is a named one.
* **`bag_of_site_classes`**: for every program of the first fragment and every source run that ends,
  the complete classes by sites, each counted once, form a multiset, and the bag of answers is the
  answers of its finished classes. No hypothesis of distinct schemas: two equations of one schema
  are two sites, and their answers are counted twice (`duplicate_two_site_classes`).
* `bag_from_bag_step`: the same, with its right side written with the translated bag of rules, the
  start state and the identity of the query's row only. The bag of answers is a function of the bag
  of rules; it is not a function of the set of rules (`Answers.SameStart.bags_differ`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Hosting.Alternatives

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open SourceLanguage
open Classical

variable {S : Signature} {Γ : Ctx S} {star : S.Srt} (N : Nodes S Γ star)
variable {κ : Keys S}

/-! ## Firings at a site -/

section Sites

/-- **One firing at the site `i`**: an admitted firing of `Prog` at the site `i`, which takes the row
`o` and makes the row `o'`, with any extension and any opening. -/
def FiresAtSite (Prog : CProgram S) (i : Prog.Site) (s : HostState S) (o : ℕ) (s' : HostState S)
    (o' : ℕ) : Prop :=
  ∃ f : RuleSyntax.Firing ℕ (RuleSyntax.Contextual.declarations S) Prog s.frame,
    f.site = i ∧ f.Admits (Interface.Frames.contextual S) s ∧ f.selection.taken = [o] ∧
      f.selection.made = [o'] ∧ f.result (Interface.Frames.contextual S) s = s'

/-- **A firing at a site is a firing by the site's rule**, and every firing by that rule moves to the
site, keeping its admission and its result. -/
theorem firesAtSite_iff (Prog : CProgram S) (i : Prog.Site) (s : HostState S) (o : ℕ)
    (s' : HostState S) (o' : ℕ) :
    FiresAtSite Prog i s o s' o' ↔ FiresAt Prog (Prog.rule i) s o s' o' := by
  constructor
  · rintro ⟨f, rfl, admitted, taken, made, result⟩
    exact ⟨f, f.rule_site.symm, admitted, taken, made, result⟩
  · rintro ⟨f, same, admitted, taken, made, result⟩
    exact ⟨f.relocate ⟨i, same.symm⟩, rfl, admitted, taken, made, result⟩

/-- **A chain of sites is a chain of their rules.** -/
theorem chain_rules_of_sites {Prog : CProgram S} {s s' : HostState S} {o o' : ℕ} {word : List Prog.Site}
    (chain : Chain (FiresAtSite Prog) s o word s' o') :
    Chain (FiresAt Prog) s o (word.map Prog.rule) s' o' := by
  induction chain with
  | nil => exact .nil _ _
  | snoc _ last ih =>
      rw [List.map_append, List.map_singleton]
      exact .snoc ih ((firesAtSite_iff Prog _ _ _ _ _).mp last)

end Sites

/-! ## Names are sites -/

section Names

variable {Ty : Type} (P : SourceLanguage.Program κ Γ star Ty)

/-- **The site a name denotes** in the translated program: the four control rules of the first
fragment at their own sites, and an equation's schema at the site of the equation's position; a
position past the program's end denotes none. -/
def siteOfName : RuleName → Option (translate N P).Site
  | .ret => some (Sum.inl none)
  | .unmatched => some (Sum.inl (some none))
  | .left => some (Sum.inl (some (some none)))
  | .right => some (Sum.inl (some (some (some none))))
  | .eqn i => if small : i < (P.equations.map (schema N)).length then
      some (Sum.inr (RuleSyntax.Program.ofListSite _ ⟨i, small⟩)) else none

/-- **The name of a site**: the control rules of the first fragment by their tags, an equation's
schema by the equation's position; the two rules of `let` have none. -/
def nameOfSite : (translate N P).Site → Option RuleName
  | Sum.inl none => some .ret
  | Sum.inl (some none) => some .unmatched
  | Sum.inl (some (some none)) => some .left
  | Sum.inl (some (some (some none))) => some .right
  | Sum.inl (some (some (some (some _)))) => none
  | Sum.inr k => some (.eqn (RuleSyntax.Program.ofListIndex _ k))

/-- **A name denotes the rule at its site.** -/
theorem ruleNamed_eq (n : RuleName) :
    ruleNamed N P n = (siteOfName N P n).map (translate N P).rule := by
  cases n with
  | eqn i =>
      by_cases small : i < (P.equations.map (schema N)).length
      · have length : i < P.equations.length := by simpa using small
        simp only [siteOfName, dif_pos small, Option.map_some, ruleNamed]
        rw [List.getElem?_eq_getElem length, Option.map_some]
        exact congrArg some ((RuleSyntax.Program.rule_ofListSite _ ⟨i, small⟩).trans
          (List.getElem_map (schema N))).symm
      · have length : ¬ i < P.equations.length := by simpa using small
        simp only [siteOfName, dif_neg small, Option.map_none, ruleNamed]
        rw [List.getElem?_eq_none (Nat.le_of_not_lt length), Option.map_none]
  | _ => rfl

/-- The name of the site of a name is the name. -/
theorem nameOfSite_of_siteOfName {n : RuleName} {j : (translate N P).Site}
    (site : siteOfName N P n = some j) : nameOfSite N P j = some n := by
  cases n with
  | eqn i =>
      by_cases small : i < (P.equations.map (schema N)).length
      · simp only [siteOfName, dif_pos small, Option.some.injEq] at site
        subst site
        simp [nameOfSite]
      · have length : ¬ i < P.equations.length := by simpa using small
        simp [siteOfName, length] at site
  | _ =>
      simp only [siteOfName, Option.some.injEq] at site
      subst site
      rfl

/-- **Two names of one site are one name**, for every program. -/
theorem siteOfName_injective {n₁ n₂ : RuleName} {j : (translate N P).Site}
    (first : siteOfName N P n₁ = some j) (second : siteOfName N P n₂ = some j) : n₁ = n₂ :=
  Option.some.inj ((nameOfSite_of_siteOfName N P first).symm.trans (nameOfSite_of_siteOfName N P second))

/-- **Every site whose rule is not a rule of `let` has a name.** -/
theorem exists_name (j : (translate N P).Site) (notStart : (translate N P).rule j ≠ bindStartRule N)
    (notValue : (translate N P).rule j ≠ bindValueRule N) : ∃ n, siteOfName N P n = some j := by
  rcases j with c | k
  · rcases c with _ | _ | _ | _ | _ | u
    · exact ⟨.ret, rfl⟩
    · exact ⟨.unmatched, rfl⟩
    · exact ⟨.left, rfl⟩
    · exact ⟨.right, rfl⟩
    · exact absurd rfl notStart
    · exact absurd rfl notValue
  · refine ⟨.eqn (RuleSyntax.Program.ofListIndex _ k), ?_⟩
    have small := (RuleSyntax.Program.ofListIndex (P.equations.map (schema N)) k).isLt
    simp only [siteOfName, dif_pos small, Fin.eta, RuleSyntax.Program.ofListSite_ofListIndex]

/-- **A name with a rule has a site.** -/
theorem exists_site_of_ruleNamed {n : RuleName} {r : CRule S} (named : ruleNamed N P n = some r) :
    ∃ j, siteOfName N P n = some j := by
  rw [ruleNamed_eq N P n] at named
  obtain ⟨j, site, -⟩ := Option.map_eq_some_iff.mp named
  exact ⟨j, site⟩

/-- **A named firing is a firing at the site of its name.** -/
theorem firesNamed_iff_site {n : RuleName} {s s' : HostState S} {o o' : ℕ} :
    FiresNamed N P n s o s' o' ↔
      ∃ j, siteOfName N P n = some j ∧ FiresAtSite (translate N P) j s o s' o' := by
  unfold FiresNamed
  rw [ruleNamed_eq N P n]
  constructor
  · rintro ⟨r, named, fired⟩
    obtain ⟨j, site, rfl⟩ := Option.map_eq_some_iff.mp named
    exact ⟨j, site, (firesAtSite_iff _ j s o s' o').mpr fired⟩
  · rintro ⟨j, site, fired⟩
    exact ⟨(translate N P).rule j, by rw [site, Option.map_some], (firesAtSite_iff _ j s o s' o').mp fired⟩

/-- **The rules at the sites of names are the rules the names denote.** -/
theorem map_rule_siteForget (ν : List RuleName) :
    (ν.filterMap (siteOfName N P)).map (translate N P).rule = ν.filterMap (ruleNamed N P) := by
  rw [List.map_filterMap]
  exact congrArg (List.filterMap · ν) (funext fun n => (ruleNamed_eq N P n).symm)

/-- **Names to sites**: a named chain is a chain of the sites its names denote. -/
theorem chain_sites {s s' : HostState S} {o o' : ℕ} {word : List RuleName}
    (chain : Chain (FiresNamed N P) s o word s' o') :
    Chain (FiresAtSite (translate N P)) s o (word.filterMap (siteOfName N P)) s' o' := by
  induction chain with
  | nil => exact .nil _ _
  | snoc _ last ih =>
      obtain ⟨j, site, fired⟩ := (firesNamed_iff_site N P).mp last
      rw [List.filterMap_append, List.filterMap_cons_some site, List.filterMap_nil]
      exact .snoc ih fired

/-- **Forgetting names into sites is injective** on words of names that denote sites, for every
program. -/
theorem siteForget_injective :
    ∀ (ν₁ ν₂ : List RuleName), (∀ n ∈ ν₁, ∃ j, siteOfName N P n = some j) →
      (∀ n ∈ ν₂, ∃ j, siteOfName N P n = some j) →
      ν₁.filterMap (siteOfName N P) = ν₂.filterMap (siteOfName N P) → ν₁ = ν₂
  | [], [], _, _, _ => rfl
  | [], n :: _, _, valid, same => by
      obtain ⟨j, site⟩ := valid n List.mem_cons_self
      rw [List.filterMap_nil, List.filterMap_cons_some site] at same
      cases same
  | n :: _, [], valid, _, same => by
      obtain ⟨j, site⟩ := valid n List.mem_cons_self
      rw [List.filterMap_nil, List.filterMap_cons_some site] at same
      cases same
  | n₁ :: rest₁, n₂ :: rest₂, valid₁, valid₂, same => by
      obtain ⟨j₁, site₁⟩ := valid₁ n₁ List.mem_cons_self
      obtain ⟨j₂, site₂⟩ := valid₂ n₂ List.mem_cons_self
      rw [List.filterMap_cons_some site₁, List.filterMap_cons_some site₂, List.cons.injEq] at same
      obtain ⟨sameSite, sameRest⟩ := same
      subst sameSite
      rw [siteOfName_injective N P site₁ site₂,
        siteForget_injective rest₁ rest₂ (fun n member => valid₁ n (List.mem_cons_of_mem _ member))
          (fun n member => valid₂ n (List.mem_cons_of_mem _ member)) sameRest]

end Names

/-! ## Histories by sites are named histories -/

section Lift

variable {D : Discipline S Γ star} {P : SourceLanguage.Program κ Γ star D.Ty}
  {supply : ℕ → Term S Γ star}

/-- The names of a named history all denote sites. -/
theorem chain_valid_sites {s s' : HostState S} {o o' : ℕ} {word : List RuleName}
    (chain : Chain (FiresNamed N P) s o word s' o') : ∀ n ∈ word, ∃ j, siteOfName N P n = some j :=
  fun n member =>
    let ⟨_, named⟩ := chain_valid N chain n member
    exists_site_of_ruleNamed N P named

/-- **Every history of the step from the start of a query of the fragment is a named history** with
the same sites, and its last state represents an alternative of a configuration a source run
reaches. -/
theorem lift_site_chain (spaces : Term S Γ star → Multiset (Row κ Γ star)) (q : Comp κ Γ star D.Ty)
    (plainP : PlainProgram P) (plainQ : PlainComp q)
    (unopened : ∀ t ∈ q.data, ∀ x ∈ support t, x.scopes = []) {word : List (translate N P).Site}
    {s : HostState S} {a : ℕ}
    (chain : Chain (FiresAtSite (translate N P)) (start N P q) P.equations.length word s a) :
    ∃ names : List RuleName, names.filterMap (siteOfName N P) = word ∧ NamedFrom N P q names s a ∧
      ∃ (C : Config κ Γ star D.Ty) (b : Branch κ Γ star D.Ty), Runs D P supply (Config.initial spaces q) C ∧
        b ∈ C.branches ∧ Represents N P C.world.scope b s a ∧ PlainBranch b := by
  induction chain with
  | nil =>
      exact ⟨[], rfl, .nil _ _, _, initialBranch q, .refl, Multiset.mem_singleton_self _,
        start_represents N P q unopened, rfl, .inl ⟨q, rfl, plainQ⟩⟩
  | snoc _ last ih =>
      obtain ⟨names, forget, namedChain, C, b, runs, member, rep, plain⟩ := ih
      obtain ⟨f, rfl, admitted, taken, made, result⟩ := last
      obtain ⟨notStart, notValue⟩ := no_bind_firing N rep plain admitted
      obtain ⟨n, hn⟩ := exists_name N P f.site (fun same => notStart (f.rule_site.symm.trans same))
        (fun same => notValue (f.rule_site.symm.trans same))
      have fired : FiresNamed N P n _ _ _ _ :=
        (firesNamed_iff_site N P).mpr ⟨f.site, hn, f, rfl, admitted, taken, made, result⟩
      obtain ⟨w', b', move, rep', plain'⟩ := reflection_named N plainP rep plain fired
      obtain ⟨bs, sourceMove, child⟩ := move.toMove (supply := supply)
      obtain ⟨rest, split⟩ := Multiset.exists_cons_of_mem member
      refine ⟨names ++ [n], ?_, .snoc namedChain fired, ⟨w', bs + rest⟩, b', runs.tail ?_,
        Multiset.mem_add.mpr (.inl child), rep', plain'⟩
      · rw [List.filterMap_append, forget, List.filterMap_cons_some hn, List.filterMap_nil]
      · obtain ⟨world, branches⟩ := C
        simp only at split
        subst split
        exact .move world w' b rest bs (live_of_fires N rep (firesNamed_fires N fired)) sourceMove

/-- **The answer of a history is a function of its word of sites.** -/
theorem same_site_word_same_answer (q : Comp κ Γ star D.Ty) {word : List (translate N P).Site}
    {s₁ s₂ : HostState S} {a₁ a₂ : ℕ}
    (chain₁ : Chain (FiresAtSite (translate N P)) (start N P q) P.equations.length word s₁ a₁)
    (chain₂ : Chain (FiresAtSite (translate N P)) (start N P q) P.equations.length word s₂ a₂) :
    stateAnswer N s₁ a₁ = stateAnswer N s₂ a₂ ∧ (StateFinished N s₁ a₁ ↔ StateFinished N s₂ a₂) :=
  same_word_same_answer N q (chain_rules_of_sites chain₁) (chain_rules_of_sites chain₂)

end Lift

/-! ## The bag of answers from classes by sites -/

section SiteBag

variable {D : Discipline S Γ star} {P : SourceLanguage.Program κ Γ star D.Ty}
  {supply : ℕ → Term S Γ star}

variable (P) (q : Comp κ Γ star D.Ty)

/-- A history of the step from the start of the query, labelled by its sites. -/
abbrev SiteFrom (word : List (translate N P).Site) (s : HostState S) (a : ℕ) : Prop :=
  Chain (FiresAtSite (translate N P)) (start N P q) P.equations.length word s a

/-- **A complete class by sites.** -/
def CompleteSiteClass (word : List (translate N P).Site) : Prop :=
  ∃ s a, SiteFrom N P q word s a ∧ Terminal N P s

/-- **A finished class by sites.** -/
def FinishedSiteClass (word : List (translate N P).Site) : Prop :=
  ∃ s a, SiteFrom N P q word s a ∧ StateFinished N s a

/-- **The answer of a class by sites.** -/
def siteClassAnswer (word : List (translate N P).Site) : Set (Term S Γ star) :=
  {g | ∃ s a, SiteFrom N P q word s a ∧ g ∈ stateAnswer N s a}

variable {P q}

/-- **The bag of answers from the step of the bag of rules**: for every program and query of the first
fragment, a query whose names are unopened, and every source run that ends, the complete classes of
the translated program's histories by sites, each counted once, form a multiset `M`, and the bag of
answers is the answers of its finished classes. Two equations of one schema are two sites. -/
theorem bag_of_site_classes (spaces : Term S Γ star → Multiset (Row κ Γ star)) (q : Comp κ Γ star D.Ty)
    (plainP : PlainProgram P) (plainQ : PlainComp q)
    (unopened : ∀ t ∈ q.data, ∀ x ∈ support t, x.scopes = []) {C : Config κ Γ star D.Ty}
    (runs : Runs D P supply (Config.initial spaces q) C) (quiet : C.Quiescent P supply) :
    ∃ M : Multiset (List (translate N P).Site),
      (∀ word, M.count word = if CompleteSiteClass N P q word then 1 else 0) ∧
        C.answers (D := D) = (M.filter (FinishedSiteClass N P q)).map (siteClassAnswer N P q) := by
  obtain ⟨M, count, answers⟩ := bag_of_classes N spaces q plainP plainQ unopened runs quiet
  have complete : ∀ ν ∈ M, CompleteClass N P q ν := by
    intro ν member
    have one := count ν
    by_contra notComplete
    rw [if_neg notComplete] at one
    exact Multiset.count_eq_zero.mp one member
  have reachedOf : ∀ ν ∈ M, ∃ s a, NamedFrom N P q ν s a := fun ν member =>
    let ⟨s, a, reached, _⟩ := complete ν member
    ⟨s, a, reached⟩
  have validOf : ∀ ν ∈ M, ∀ n ∈ ν, ∃ j, siteOfName N P n = some j := fun ν member =>
    let ⟨_, _, reached⟩ := reachedOf ν member
    chain_valid_sites N reached
  have nodupM : M.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro ν
    rw [count ν]
    split <;> omega
  let forget : List RuleName → List (translate N P).Site := fun ν => ν.filterMap (siteOfName N P)
  have nodupImage : (M.map forget).Nodup :=
    Multiset.Nodup.map_on (fun ν₁ m₁ ν₂ m₂ same =>
      siteForget_injective N P ν₁ ν₂ (validOf ν₁ m₁) (validOf ν₂ m₂) same) nodupM
  have inImage : ∀ word, word ∈ M.map forget ↔ CompleteSiteClass N P q word := by
    intro word
    constructor
    · intro member
      obtain ⟨ν, νMember, rfl⟩ := Multiset.mem_map.mp member
      obtain ⟨s, a, reached, terminal⟩ := complete ν νMember
      exact ⟨s, a, chain_sites N P reached, terminal⟩
    · rintro ⟨s, a, reached, terminal⟩
      obtain ⟨names, forgotten, namedChain, _⟩ :=
        lift_site_chain N (supply := supply) spaces q plainP plainQ unopened reached
      have inM : names ∈ M := by
        have one := count names
        rw [if_pos ⟨s, a, namedChain, terminal⟩] at one
        exact Multiset.count_pos.mp (by omega)
      exact Multiset.mem_map.mpr ⟨names, inM, forgotten⟩
  refine ⟨M.map forget, ?_, ?_⟩
  · intro word
    by_cases inside : word ∈ M.map forget
    · rw [if_pos ((inImage word).mp inside)]
      exact Multiset.count_eq_one_of_mem nodupImage inside
    · rw [if_neg (fun c => inside ((inImage word).mpr c))]
      exact Multiset.count_eq_zero.mpr inside
  · have finishedIff : ∀ ν ∈ M, FinishedSiteClass N P q (forget ν) ↔ FinishedClass N P q ν := by
      intro ν member
      obtain ⟨s₀, a₀, reached₀⟩ := reachedOf ν member
      constructor
      · rintro ⟨s, a, reached, finished⟩
        have same := (same_site_word_same_answer N q reached (chain_sites N P reached₀)).2
        exact ⟨s₀, a₀, reached₀, same.mp finished⟩
      · rintro ⟨s, a, reached, finished⟩
        exact ⟨s, a, chain_sites N P reached, finished⟩
    have answerEq : ∀ ν ∈ M, siteClassAnswer N P q (forget ν) = classAnswer N P q ν := by
      intro ν member
      obtain ⟨s₀, a₀, reached₀⟩ := reachedOf ν member
      ext g
      constructor
      · rintro ⟨s, a, reached, shown⟩
        rw [(same_site_word_same_answer N q reached (chain_sites N P reached₀)).1] at shown
        exact ⟨s₀, a₀, reached₀, shown⟩
      · rintro ⟨s, a, reached, shown⟩
        exact ⟨s, a, chain_sites N P reached, shown⟩
    rw [answers, Multiset.filter_map, Multiset.map_map]
    have sameFilter : M.filter (FinishedSiteClass N P q ∘ forget) = M.filter (FinishedClass N P q) :=
      Multiset.filter_congr fun ν member => finishedIff ν member
    rw [sameFilter]
    apply Multiset.map_congr rfl
    intro ν member
    exact (answerEq ν (Multiset.mem_of_mem_filter member)).symm

end SiteBag

/-! ## The bag as a function of the bag of rules -/

section FromBag

open StepAlone (Stuck terminal_iff_stuck)

/-- A word of sites that some history from the start follows to a state with no firing. -/
def CompleteSiteWord (Prog : CProgram S) (s₀ : HostState S) (a₀ : ℕ) (word : List Prog.Site) : Prop :=
  ∃ s a, Chain (FiresAtSite Prog) s₀ a₀ word s a ∧ Stuck Prog s

/-- A word of sites that some history follows to a finished state. -/
def FinishedSiteWord (Prog : CProgram S) (s₀ : HostState S) (a₀ : ℕ) (word : List Prog.Site) : Prop :=
  ∃ s a, Chain (FiresAtSite Prog) s₀ a₀ word s a ∧ StateFinished N s a

/-- What the last states of the histories of a word of sites show. -/
def siteWordAnswer (Prog : CProgram S) (s₀ : HostState S) (a₀ : ℕ) (word : List Prog.Site) :
    Set (Term S Γ star) :=
  {g | ∃ s a, Chain (FiresAtSite Prog) s₀ a₀ word s a ∧ g ∈ stateAnswer N s a}

variable {D : Discipline S Γ star} {P : SourceLanguage.Program κ Γ star D.Ty}
  {supply : ℕ → Term S Γ star}

/-- **The bag of answers is a function of the bag of rules, the start state and the identity of the
query's row**: `bag_of_site_classes` with its right side written with the translated bag of rules
only. The hypotheses are those of `bag_of_site_classes`: the first fragment, a query whose names are
unopened, a source run that ends. -/
theorem bag_from_bag_step (spaces : Term S Γ star → Multiset (Row κ Γ star)) (q : Comp κ Γ star D.Ty)
    (plainP : PlainProgram P) (plainQ : PlainComp q)
    (unopened : ∀ t ∈ q.data, ∀ x ∈ support t, x.scopes = []) {C : Config κ Γ star D.Ty}
    (runs : Runs D P supply (Config.initial spaces q) C) (quiet : C.Quiescent P supply) :
    ∃ M : Multiset (List (translate N P).Site),
      (∀ word, M.count word =
        if CompleteSiteWord (translate N P) (start N P q) P.equations.length word then 1 else 0) ∧
        C.answers (D := D) =
          (M.filter (FinishedSiteWord N (translate N P) (start N P q) P.equations.length)).map
            (siteWordAnswer N (translate N P) (start N P q) P.equations.length) := by
  obtain ⟨M, count, answers⟩ := bag_of_site_classes N spaces q plainP plainQ unopened runs quiet
  refine ⟨M, fun word => ?_, answers⟩
  rw [count word]
  have same : CompleteSiteClass N P q word ↔
      CompleteSiteWord (translate N P) (start N P q) P.equations.length word :=
    ⟨fun ⟨s, a, reached, terminal⟩ => ⟨s, a, reached, (terminal_iff_stuck N s).mp terminal⟩,
      fun ⟨s, a, reached, stuck⟩ => ⟨s, a, reached, (terminal_iff_stuck N s).mpr stuck⟩⟩
  by_cases complete : CompleteSiteClass N P q word
  · rw [if_pos complete, if_pos (same.mp complete)]
  · rw [if_neg complete, if_neg fun c => complete (same.mpr c)]

end FromBag

/-! ## Duplicate equations are two sites -/

section Duplicate

open Controls (D dupP q3 dup_complete)

/-- The words of sites of the call by the `k`-th equation of `dupP`, then the return. -/
abbrev dupWord (k : ℕ) : List (translate Controls.N dupP).Site :=
  ([.eqn k, .ret] : List RuleName).filterMap (siteOfName Controls.N dupP)

/-- **Duplicate equations, counted**: the program with the equation `(= (f) one)` at two sites has two
complete classes by sites, with different words of sites and one word of rules; the bag theorem by
sites counts the answer twice, as the source does (`Controls.q3_source`). -/
theorem duplicate_two_site_classes :
    CompleteSiteClass (D := D) Controls.N dupP q3 (dupWord 0) ∧
      CompleteSiteClass (D := D) Controls.N dupP q3 (dupWord 1) ∧ dupWord 0 ≠ dupWord 1 ∧
      (dupWord 0).map (translate Controls.N dupP).rule = (dupWord 1).map (translate Controls.N dupP).rule := by
  have site : ∀ k < 2, ∀ n ∈ ([.eqn k, .ret] : List RuleName),
      ∃ j, siteOfName Controls.N dupP n = some j := by
    intro k small n member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨_, dif_pos (by simpa [dupP] using small)⟩
    · exact ⟨_, rfl⟩
  have complete : ∀ k site', dupP.equations[k]? = some (Controls.eqAt site') →
      CompleteSiteClass (D := D) Controls.N dupP q3 (dupWord k) := by
    intro k site' get
    obtain ⟨s, a, reached, terminal⟩ := dup_complete k site' get
    exact ⟨s, a, chain_sites Controls.N dupP reached, terminal⟩
  refine ⟨complete 0 [1] rfl, complete 1 [2] rfl, fun same => ?_, ?_⟩
  · have names := siteForget_injective Controls.N dupP _ _ (site 0 (by decide)) (site 1 (by decide)) same
    exact absurd names (by decide)
  · rw [dupWord, dupWord, map_rule_siteForget, map_rule_siteForget]
    rfl

end Duplicate

#print axioms firesAtSite_iff
#print axioms chain_rules_of_sites
#print axioms ruleNamed_eq
#print axioms siteOfName_injective
#print axioms exists_name
#print axioms map_rule_siteForget
#print axioms firesNamed_iff_site
#print axioms chain_sites
#print axioms siteForget_injective
#print axioms lift_site_chain
#print axioms same_site_word_same_answer
#print axioms bag_of_site_classes
#print axioms bag_from_bag_step
#print axioms duplicate_two_site_classes

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Hosting.Alternatives
