module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordSetStore
public import Mettapedia.Languages.Megalodon.AuthoredTheory
public import Mettapedia.Languages.Megalodon.ComparisonTextComplete
public import Mettapedia.Languages.Megalodon.ComparisonTextLaws

@[expose] public section

/-!
# The emitted text decides Megalodon's conversion

The text emitted for `MegalodonConversion.module` is a program of the transform step (`text`). A question of the
kernel is whether two terms are convertible under the definitions of a theory. A run on it starts with the atoms that
the generator puts after the rules (`asked`): the definitions, each with its place in the order of declaration, the
names that have none, and the two terms.

* **It says nothing false** (`store_true`), and **it finds every answer** of the comparison derived from the module
  (`text_decides`), after finitely many rounds (`finds_iff`).
* For two terms of one type, or two propositions, over closed acyclic definitions, **it says yes exactly of the
  convertible ones** (`finds_yes_iff`, `finds_yes_prop_iff`), **and no exactly of the others** (`finds_no_iff`,
  `finds_no_prop_iff`).
* **A yes has a proof** that the tier-0 checker accepts (`yes_has_proof`).
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.ComparisonText

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.GSLT.Control.Comparison (Frame Language)
open Mettapedia.GSLT.Compilation
open ProgramText
open ProgramText.Scope (clauses Fits Right)
open EvaluationLocalWords.Frames (substitute)
open EvaluationLocalWords.Publication (form)
open EvaluationLocalWords.PortRules (str)
open EvaluationLocalWords.Payload (raw)
open EvaluationComparison (Key Theory)
open Mettapedia.Languages.Megalodon.RuleModuleBindings (Name Tp Tm)
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.ConvLazyDefAcyclic (tmMentionedNames)
open AuthoredTerms
open AuthoredConversion (Places Reads Term Stack entries definitions)
open DerivedComparison (unfolding)
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Languages.Megalodon.PlainConversion
open Mettapedia.Languages.Megalodon.ConversionEvidence
open Mettapedia.Logic.TierZero (Node Kid check)
open Mettapedia.Logic.TierZero.ComputedConversion (conversion)
open EvaluationLocalWords.SetExecution (rounds finite_round_iff)

/-! ## What the store says is true -/

section Sound

variable {L : Language Pattern Key} {definitions : List (ℕ × Pattern × Pattern)} {left right : Pattern}

/-- A true atom with another head is the library's. -/
theorem fact_library {h : String} (other : h ∉ heads) {xs : List Atom}
    (fact : Fact L definitions left right (form h xs)) : Kept Fits Right (clauses id) (form h xs) := by
  generalize whole : form h xs = a at fact ⊢
  cases fact with
  | library kept => exact kept
  | _ => exact absurd (by rw [form_head whole]; decide) other

/-- The library's rules keep the facts. -/
theorem library_true {c : Clause} (member : c ∈ clauses id) {r : Rule} (rule : r ∈ c.rules)
    (value : String → Atom)
    (reads : ∀ a ∈ r.reads, Fact L definitions left right (substitute value a)) :
    ∀ a ∈ r.makes, Fact L definitions left right (substitute value a) := by
  have names : ∀ c ∈ clauses id, ∀ i ≤ c.goals.length, c.stageName i ∉ heads := by decide +kernel
  have kept : ∀ a ∈ r.reads, Kept Fits Right (clauses id) (substitute value a) := by
    intro a read
    have fact := reads a read
    have stage : ∀ i ≤ c.goals.length, Fact L definitions left right (substitute value (c.stage i)) →
        Kept Fits Right (clauses id) (substitute value (c.stage i)) := by
      intro i bound fact
      rw [substitute_stage] at fact ⊢
      exact fact_library (names c member i bound) fact
    simp only [Clause.rules, List.mem_cons, List.mem_flatMap, Prod.exists] at rule
    rcases rule with rfl | rfl | ⟨g, i, listed, rule⟩
    · obtain rfl := List.mem_singleton.mp read
      rw [substitute_ask] at fact ⊢
      exact fact_library (by decide) fact
    · obtain rfl := List.mem_singleton.mp read
      exact stage _ le_rfl fact
    · have inside : i < c.goals.length := (List.mem_zipIdx' listed).1
      simp only [Clause.goalRules, List.mem_cons, List.not_mem_nil, or_false] at rule
      rcases rule with rfl | rfl
      · obtain rfl := List.mem_singleton.mp read
        exact stage i inside.le fact
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at read
        rcases read with rfl | rfl
        · exact stage i inside.le fact
        · rw [substitute_reply] at fact ⊢
          exact fact_library (by decide) fact
  exact fun a made => .library (rules_keep library_readable (Scope.clauses_sound id) member rule value kept a made)

/-- The atoms of a run: those of the text, the definitions, the names that stay folded, and the question. -/
def seed (definitions : List (ℕ × Pattern × Pattern)) (folded : List Pattern) (left right : Pattern) :
    Finset Atom :=
  (text.facts ++
      definitions.map (fun d => holds (str "defined") (place d.1) (cell (raw d.2.1) (cell (raw d.2.2) nil))) ++
    folded.map (fun x => entry (raw (.apply "Named" [x])) none_) ++
      [question tm (raw left) (raw right), ComparisonText.compare tm (raw left) (raw right)]).toFinset

/-- **The store of the emitted program says nothing false.** -/
theorem store_true (laws : Laws L definitions) {folded : List Pattern}
    (apart_ : ∀ x ∈ folded, ∀ i t, (i, x, t) ∉ definitions) :
    ∀ a ∈ store text.rules (seed definitions folded left right), Fact L definitions left right a := by
  refine store_within (fun a first => ?_) fun r rule value checked reads => ?_
  · simp only [seed, text_facts, List.mem_toFinset, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at first
    rcases first with (((rfl | rfl | rfl) | ⟨d, member, rfl⟩) | ⟨x, member, rfl⟩) | rfl | rfl
    · exact .plain (by simp)
    · exact .plain (by simp)
    · exact .plain (by simp)
    · exact .holds member
    · exact .folded (laws.folded fun y same i t => by
        simp only [Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
        exact same ▸ apart_ x member i t)
    · exact .question
    · exact .compare left right
  · rcases (text_rules r).mp rule with listed | ⟨c, member, rule⟩
    · simp only [comparison, List.mem_append] at listed
      rcases listed with (((listed | listed) | listed) | listed) | listed
      · exact machine_true laws r listed value checked reads
      · exact parts_true laws r listed value checked reads
      · exact questions_true laws r listed value checked reads
      · exact etas_true laws r listed value checked reads
      · exact common_true laws r listed value checked reads
    · exact library_true member rule value reads

/-- What the verdict says. -/
theorem fact_verdict {r : Bool} (fact : Fact L definitions left right (verdict (bit r))) : L.Decides left right r := by
  generalize whole : verdict (bit r) = a at fact
  cases fact with
  | @verdict r' told =>
    obtain rfl : r = r' := by
      simp only [verdict, form, Atom.expression.injEq, List.cons.injEq, and_true, true_and] at whole
      cases r <;> cases r' <;> first | rfl | simp [bit, yes, no] at whole
    exact told
  | library kept => exact absurd (whole ▸ kept) (no_library (by decide) _)
  | _ => simp [state, ended, entry, ComparisonText.compare, compared, wait, waitLeft, waitRight, meet, pairs, spine,
      along, differ, ComparisonText.whole, plain, holds, question, verdict, form] at whole

/-! ## The store says all that is true -/

/-- **The emitted program answers as the comparison decides.** -/
theorem text_decides (laws : Laws L definitions) {folded : List Pattern} {Good : Pattern → Prop}
    {Runs : Pattern → List Around → Prop} (runs : Runnable L definitions folded Good Runs)
    (apart_ : ∀ x ∈ folded, ∀ i t, (i, x, t) ∉ definitions) (goodL : Good left) (goodR : Good right)
    {r : Bool} :
    verdict (bit r) ∈ store text.rules (seed definitions folded left right) ↔ L.Decides left right r := by
  constructor
  · exact fun found => fact_verdict (store_true laws apart_ _ found)
  · rintro ⟨n, gives⟩
    have installed : ∀ r ∈ comparison, r ∈ text.rules := fun r member => (text_rules r).mpr (.inl member)
    have library : ∀ c ∈ clauses id, ∀ r ∈ c.rules, r ∈ text.rules := fun c member r rule =>
      (text_rules r).mpr (.inr ⟨c, member, rule⟩)
    have first {a : Atom} (member : a ∈ seed definitions folded left right) :
        a ∈ store text.rules (seed definitions folded left right) := store_start member
    have started : Started definitions folded (store text.rules (seed definitions folded left right)) :=
      { plain := fun {c} member => first (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl <;> simp [seed, text_facts])
        holds := fun {i x t} member => first (by
          simp only [seed, List.mem_toFinset, List.mem_append, List.mem_map]
          exact .inl (.inl (.inr ⟨(i, x, t), member, rfl⟩)))
        folded := fun {x} member => first (by
          simp only [seed, List.mem_toFinset, List.mem_append, List.mem_map]
          exact .inl (.inr ⟨x, member, rfl⟩)) }
    have answered := (Mettapedia.GSLT.Control.Comparison.completes
      (held_closed installed library laws runs started apart_) n).terms (a := left) (b := right)
        ⟨goodL, goodR, first (by simp [seed])⟩ gives
    have asked : question tm (raw left) (raw right) ∈ store text.rules (seed definitions folded left right) :=
      first (by simp [seed])
    exact verdict_given installed asked answered

end Sound

/-! ## The names in a term -/

theorem names_shift (c k : ℕ) (t : Tm) : tmMentionedNames (tmShift c k t) = tmMentionedNames t := by
  induction t generalizing c <;> simp_all [tmShift, tmMentionedNames]

theorem names_tshift (c k : ℕ) (t : Tm) : tmMentionedNames (tmTShift c k t) = tmMentionedNames t := by
  induction t generalizing c <;> simp_all [tmTShift, tmMentionedNames]

theorem names_tinst (d : ℕ) (a : Tp) (t : Tm) : tmMentionedNames (tmTInst d a t) = tmMentionedNames t := by
  induction t generalizing d <;> simp_all [tmTInst, tmMentionedNames]

theorem names_inst {n : Name} (x t : Tm) : ∀ d, n ∈ tmMentionedNames (tmInst d x t) →
    n ∈ tmMentionedNames x ∨ n ∈ tmMentionedNames t := by
  induction t with
  | db i =>
    intro d inside
    simp only [tmInst] at inside
    split at inside
    · simp [tmMentionedNames] at inside
    · split at inside
      · rw [names_shift] at inside; exact .inl inside
      · simp [tmMentionedNames] at inside
  | named m => intro d inside; exact .inr inside
  | prim i => intro d inside; exact .inr inside
  | app f y first second =>
    intro d inside
    simp only [tmInst, tmMentionedNames, List.mem_append] at inside ⊢
    rcases inside with inside | inside
    · exact (first d inside).imp id .inl
    · exact (second d inside).imp id .inr
  | imp p q first second =>
    intro d inside
    simp only [tmInst, tmMentionedNames, List.mem_append] at inside ⊢
    rcases inside with inside | inside
    · exact (first d inside).imp id .inl
    · exact (second d inside).imp id .inr
  | lam _ _ inner | all _ _ inner => intro d inside; exact inner (d + 1) inside
  | typeApp _ _ inner | typeLam _ inner | typeAll _ inner => intro d inside; exact inner d inside

/-! ## The definitions of a theory -/

variable (s : Spelling)

/-- **The definitions of a theory**, each with its place, its name and its body. -/
def declared (tt : TermTrie) : List (ℕ × Pattern × Pattern) :=
  (entries tt).filterMap fun p => (unfolding p.2).map fun found => (found.1, .fvar (s.name p.1), termOf s id id found.2)

theorem atoms_declared (tt : TermTrie) : definitions s tt = atomsOf (declared s tt) := by
  simp [definitions, atomsOf, declared, List.map_filterMap, Function.comp_def]

theorem entries_once (tt : TermTrie) : ((entries tt).map Prod.fst).Nodup := by
  induction tt with
  | nil => simp [entries]
  | node e rank l r ihl ihr =>
    have names : (entries (.node e rank l r)).map Prod.fst =
        .nil :: (((entries l).map Prod.fst).map Name.o ++ ((entries r).map Prod.fst).map Name.i) := by
      simp [entries, Function.comp_def]
    rw [names, List.nodup_cons, List.nodup_append]
    refine ⟨by simp, ihl.map fun _ _ same => by cases same; rfl, ihr.map fun _ _ same => by cases same; rfl, ?_⟩
    rintro a first b second rfl
    simp only [List.mem_map] at first second
    obtain ⟨_, _, rfl⟩ := first
    obtain ⟨_, _, same⟩ := second
    cases same

/-- **Each name is defined once.** -/
theorem declared_once (tt : TermTrie) : ((declared s tt).map fun d => d.2.1).Nodup := by
  have names : ∀ ps : List (Name × TermRanked), (ps.filterMap fun p => (unfolding p.2).map fun found =>
      (found.1, Pattern.fvar (s.name p.1), termOf s id id found.2)).map (fun d => d.2.1) =
        ((ps.filter fun p => (unfolding p.2).isSome).map Prod.fst).map fun n => Pattern.fvar (s.name n) := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih => cases found : unfolding p.2 <;> simp_all
  rw [declared, names]
  refine List.Nodup.map (fun m n same => ?_) ((List.filter_sublist.map Prod.fst).nodup (entries_once tt))
  exact s.name_injective (by simpa using same)

theorem mem_declared {tt : TermTrie} {i : ℕ} {x t : Pattern} (member : (i, x, t) ∈ declared s tt) :
    ∃ (n : Name) (e : TermRanked) (u : Tm), (n, e) ∈ entries tt ∧ unfolding e = some (i, u) ∧
      x = .fvar (s.name n) ∧ t = termOf s id id u := by
  simp only [declared, List.mem_filterMap, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at member
  obtain ⟨n, e, inside, j, u, found, rfl, rfl, rfl⟩ := member
  exact ⟨n, e, u, inside, found, rfl, rfl⟩

theorem entry_get {tt : TermTrie} {n : Name} {e : TermRanked} (member : (n, e) ∈ entries tt) {c : ℕ × Tm}
    (found : unfolding e = some c) : unfolding (ttGetRankedFn tt n) = some c := by
  have first : ∀ ps : List (Name × TermRanked), (ps.map Prod.fst).Nodup → (n, e) ∈ ps →
      ps.findSome? (fun p => if p.1 = n then unfolding p.2 else none) = unfolding e := by
    intro ps
    induction ps with
    | nil => intro _ inside; cases inside
    | cons p ps ih =>
      intro once inside
      simp only [List.map_cons, List.nodup_cons] at once
      rcases List.mem_cons.mp inside with rfl | later
      · simp [found]
      · have ne : p.1 ≠ n := fun same => once.1 (List.mem_map.mpr ⟨(n, e), later, same.symm⟩)
        simp only [List.findSome?_cons, ne, ite_false]
        exact ih once.2 later
  rw [← AuthoredConversion.entries_find, first _ (entries_once tt) member, found]

/-! ## The terms of a run -/

section Runnable

variable {s} {tt : TermTrie} {folded : List Pattern}

/-- A name that is defined, or that stays folded. -/
def Known (s : Spelling) (tt : TermTrie) (folded : List Pattern) (n : Name) : Prop :=
  .fvar (s.name n) ∈ folded ∨ ∃ i t, (i, .fvar (s.name n), t) ∈ declared s tt

/-- All names of a term are known. -/
def AllKnown (s : Spelling) (tt : TermTrie) (folded : List Pattern) (t : Tm) : Prop :=
  ∀ n ∈ tmMentionedNames t, Known s tt folded n

/-- A term of the kernel, as it is written somewhere. -/
def Written (s : Spelling) (tt : TermTrie) (folded : List Pattern) (a : Pattern) : Prop :=
  ∃ (w : Places) (t : Tm), tmBindClosed t = true ∧ a = w.write s t ∧ AllKnown s tt folded t

/-- A term of the kernel under frames of the kernel. -/
def WrittenUnder (s : Spelling) (tt : TermTrie) (folded : List Pattern) (a : Pattern) (fs : List Around) : Prop :=
  ∃ (w : Places) (t : Tm) (gs : List (Frame Tm DerivedComparison.Key)), Term s w t a ∧
    List.Forall₂ (Stack s w) gs (frames fs) ∧ AllKnown s tt folded t ∧
      ∀ f ∈ gs, ∀ y ∈ f.2, AllKnown s tt folded y

/-- The names of a term under frames are those of the term and of the frames. -/
theorem known_plug {w : Places} {gs : List (Frame Tm DerivedComparison.Key)} {fs : List (Frame Pattern Key)}
    (stacked : List.Forall₂ (Stack s w) gs fs) : ∀ {t : Tm}, AllKnown s tt folded t →
      (∀ f ∈ gs, ∀ y ∈ f.2, AllKnown s tt folded y) → AllKnown s tt folded (DerivedComparison.plug t gs) := by
  induction stacked with
  | nil => exact fun known _ => known
  | @cons g f gs fs first rest ih =>
    intro t known others
    cases first with
    | @app x closed =>
      refine ih (t := .app t x) (fun n inside => ?_) fun h member => others h (by simp [member])
      simp only [tmMentionedNames, List.mem_append] at inside
      exact inside.elim (known n) (others (.app, [x]) List.mem_cons_self x (List.mem_singleton_self x) n)
    | @typeApp a => exact ih (t := .typeApp t a) known fun h member => others h (by simp [member])

/-- A frame of the machine is a frame of the kernel. -/
theorem stack_mem {w : Places} {gs : List (Frame Tm DerivedComparison.Key)} {fs : List (Frame Pattern Key)}
    (stacked : List.Forall₂ (Stack s w) gs fs) {f : Frame Pattern Key} (member : f ∈ fs) :
    ∃ g ∈ gs, Stack s w g f := by
  induction stacked with
  | nil => cases member
  | @cons g f' gs fs first rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨g, by simp, first⟩
    · obtain ⟨h, inside, found⟩ := ih later
      exact ⟨h, by simp [inside], found⟩

variable {S : Theory}

/-- **The terms of the kernel are terms a run can go on with.** -/
theorem runnable (closed : ClosedProtDefs tt)
    (bodies : ∀ n e, (n, e) ∈ entries tt → ∀ i u, unfolding e = some (i, u) → AllKnown s tt folded u) :
    Runnable S.language (declared s tt) folded (Written s tt folded) (WrittenUnder s tt folded) where
  start := by
    rintro a ⟨w, t, closedT, rfl, known⟩
    exact ⟨w, t, [], ⟨closedT, rfl⟩, .nil, known, by simp⟩
  shape := by
    rintro a fs ⟨w, t, gs, ⟨closedT, rfl⟩, stacked, known, others⟩
    cases t with
    | db i => exact .bound _
    | named n => exact .named _
    | prim i => exact .prim _
    | app f x => exact .app _ _
    | typeApp f a => exact .typeApp _ _
    | lam a b => exact .value (.lam _ _)
    | typeLam b => exact .value (.typeLam _)
    | imp p q => exact .value (.imp _ _)
    | all a b => exact .value (.all _ _)
    | typeAll b => exact .value (.typeAll _)
  app := by
    rintro f x fs ⟨w, t, gs, ⟨closedT, same⟩, stacked, known, others⟩
    cases t <;> simp [Places.write, termOf] at same
    rename_i f' x'
    obtain ⟨rfl, rfl⟩ := same
    simp only [tmBindClosed, Bool.and_eq_true] at closedT
    refine ⟨w, f', _, ⟨closedT.1, rfl⟩, .cons (.app closedT.2) stacked,
      fun n inside => known n (by simp [tmMentionedNames, inside]), ?_⟩
    intro g member y inside
    rcases List.mem_cons.mp member with rfl | later
    · obtain rfl := List.mem_singleton.mp inside
      exact fun n there => known n (by simp [tmMentionedNames, there])
    · exact others g later y inside
  typeApp := by
    rintro f x fs ⟨w, t, gs, ⟨closedT, same⟩, stacked, known, others⟩
    cases t <;> simp [Places.write, termOf] at same
    rename_i f' x'
    obtain ⟨rfl, rfl⟩ := same
    simp only [tmBindClosed] at closedT
    refine ⟨w, f', _, ⟨closedT, rfl⟩, .cons .typeApp stacked,
      fun n inside => known n (by simpa [tmMentionedNames] using inside), ?_⟩
    intro g member y inside
    rcases List.mem_cons.mp member with rfl | later
    · cases inside
    · exact others g later y inside
  beta := by
    rintro a b x fs ⟨w, t, gs, ⟨closedT, same⟩, stacked, known, others⟩
    cases t <;> simp [Places.write, termOf, Val.term] at same
    rename_i a' b'
    obtain ⟨rfl, rfl⟩ := same
    rw [show frames (.app x :: fs) = (AuthoredConversion.appKey, [x]) :: frames fs from rfl] at stacked
    cases stacked with
    | @cons g _ gs _ first rest =>
      generalize frame : (AuthoredConversion.appKey, [x]) = f at first
      cases first with
      | typeApp => simp at frame
      | @app x' closedX =>
        obtain rfl : x = w.write s x' := by simpa using frame
        refine ⟨w, tmInst 0 x' b', gs, ⟨tmBindClosed_inst closedX closedT, instantiate_term closedT⟩, rest, ?_,
          fun h member => others h (by simp [member])⟩
        intro n inside
        exact (names_inst x' b' 0 inside).elim
          (others (.app, [x']) List.mem_cons_self x' (List.mem_singleton_self x') n) (known n)
  typeBeta := by
    rintro a b fs ⟨w, t, gs, ⟨closedT, same⟩, stacked, known, others⟩
    cases t <;> simp [Places.write, termOf, Val.term] at same
    rename_i b'
    subst same
    simp only [tmBindClosed, Bool.and_eq_true] at closedT
    rw [show frames (.typeApp a :: fs) = (AuthoredConversion.typeAppKey a, []) :: frames fs from rfl] at stacked
    cases stacked with
    | @cons g _ gs _ first rest =>
      generalize frame : (AuthoredConversion.typeAppKey a, ([] : List Pattern)) = f at first
      cases first with
      | app _ => simp at frame
      | @typeApp a' =>
        obtain rfl : a = typeOf s w.types a' := by simpa [AuthoredConversion.typeAppKey] using frame
        refine ⟨w, tmTInst 0 a' b', gs,
          ⟨by rw [tmBindClosed_tinst]; exact closedT.2, instantiate_type a' b'⟩, rest, ?_,
          fun h member => others h (by simp [member])⟩
        intro n inside
        rw [names_tinst] at inside
        exact known n inside
  parts := by
    rintro v ⟨w, t, gs, ⟨closedT, same⟩, -, known, -⟩ p member
    cases v <;> cases t <;> simp [Places.write, termOf, Val.term] at same <;> simp only [Val.parts, List.mem_cons,
      List.not_mem_nil, or_false] at member <;> simp only [tmBindClosed, Bool.and_eq_true] at closedT
    · obtain ⟨rfl, rfl⟩ := same
      subst member
      exact ⟨w.underTerm, _, closedT, rfl, known⟩
    · subst same member
      exact ⟨w.underType, _, closedT.2, rfl, known⟩
    · obtain ⟨rfl, rfl⟩ := same
      rcases member with rfl | rfl
      · exact ⟨w, _, closedT.1, rfl, fun n inside => known n (by simp [tmMentionedNames, inside])⟩
      · exact ⟨w, _, closedT.2, rfl, fun n inside => known n (by simp [tmMentionedNames, inside])⟩
    · obtain ⟨rfl, rfl⟩ := same
      subst member
      exact ⟨w.underTerm, _, closedT, rfl, known⟩
    · subst same member
      exact ⟨w.underType, _, closedT.2, rfl, known⟩
  argument := by
    rintro t x fs ⟨w, u, gs, -, stacked, -, others⟩ member
    obtain ⟨g, inside, first⟩ := stack_mem stacked (List.mem_map_of_mem member)
    generalize frame : Around.frame (.app x) = f at first
    cases first with
    | @app x' closedX =>
      obtain rfl : x = w.write s x' := by simpa [Around.frame] using frame
      exact ⟨w, x', closedX, rfl, others _ inside x' (List.mem_singleton_self x')⟩
    | typeApp => simp [Around.frame] at frame
  eta := by
    rintro h fs ⟨w, u, gs, term, stacked, known, others⟩
    obtain ⟨closedP, same⟩ := AuthoredConversion.plug_written stacked term
    have names := known_plug stacked known others
    refine ⟨w.underTerm, .app (tmShift 0 1 (DerivedComparison.plug u gs)) (.db .z), ?_, ?_, ?_⟩
    · simp [tmBindClosed, tmBindClosed_shift closedP]
    · change Pattern.apply "App" [liftBVars 0 1 (EvaluationComparison.plug h (frames fs)), .bvar 0] = _
      rw [same]
      simp only [termOf, lift_term]
      rfl
    · intro n inside
      simp only [tmMentionedNames, List.append_nil, names_shift] at inside
      exact names n inside
  typeEta := by
    rintro h fs ⟨w, u, gs, term, stacked, known, others⟩
    obtain ⟨closedP, same⟩ := AuthoredConversion.plug_written stacked term
    have names := known_plug stacked known others
    refine ⟨w.underType, .typeApp (tmTShift 0 1 (DerivedComparison.plug u gs)) (.var .z), ?_, ?_, ?_⟩
    · simp [tmBindClosed, closedP]
    · change Pattern.apply "TypeApp" [liftBVars 0 1 (EvaluationComparison.plug h (frames fs)), .bvar 0] = _
      rw [same]
      simp only [termOf, lift_type]
      rfl
    · intro n inside
      simp only [tmMentionedNames, names_tshift] at inside
      exact names n inside
  named := by
    rintro x fs ⟨w, t, gs, ⟨closedT, same⟩, stacked, known, others⟩
    cases t <;> simp [Places.write, termOf] at same
    subst same
    exact known _ (by simp [tmMentionedNames])
  unfold := by
    rintro x u i fs ⟨w, t, gs, ⟨closedT, same⟩, stacked, known, others⟩ member
    cases t <;> simp [Places.write, termOf] at same
    rename_i n
    obtain ⟨m, e, v, inside, found, spelled, rfl⟩ := mem_declared s member
    obtain rfl : n = m := s.name_injective (by simpa using same.symm.trans spelled)
    have got := entry_get inside found
    cases entry : ttGetRankedFn tt n with
    | defn rank a b =>
      rw [entry] at got
      obtain ⟨-, rfl⟩ : rank.toNat = i ∧ b = v := by simpa [unfolding] using got
      have facts := closed n a b (ttGetRankedFn_def_imp_ttGetFn entry)
      exact ⟨w, b, gs, ⟨tmBindClosed_of_prot facts.2.2, termOf_closed facts.1 facts.2.1⟩, stacked,
        bodies n e inside i b found, others⟩
    | _ => rw [entry] at got; simp [unfolding] at got

/-! ## A question of the kernel -/

/-- The names that stay folded: those that the question or a definition mentions, and that no definition is for. -/
def stays (s : Spelling) (tt : TermTrie) (a b : Tm) : List Pattern :=
  ((tmMentionedNames a ++ tmMentionedNames b ++
      ((entries tt).filterMap fun p => unfolding p.2).flatMap fun d => tmMentionedNames d.2).filter
    fun n => (unfolding (ttGetRankedFn tt n)).isNone).map fun n => .fvar (s.name n)

/-- A name that is mentioned is defined, or it stays folded. -/
theorem known_of_mentioned {a b : Tm} {n : Name} (mentioned : n ∈ tmMentionedNames a ∨ n ∈ tmMentionedNames b ∨
    ∃ m e i u, (m, e) ∈ entries tt ∧ unfolding e = some (i, u) ∧ n ∈ tmMentionedNames u) :
    Known s tt (stays s tt a b) n := by
  cases found : unfolding (ttGetRankedFn tt n) with
  | none =>
    refine .inl (List.mem_map.mpr ⟨n, List.mem_filter.mpr ⟨?_, by simp [found]⟩, rfl⟩)
    simp only [List.mem_append, List.mem_flatMap, List.mem_filterMap, Prod.exists]
    rcases mentioned with here | here | ⟨m, e, i, u, inside, defines, here⟩
    · exact .inl (.inl here)
    · exact .inl (.inr here)
    · exact .inr ⟨i, u, ⟨m, e, inside, defines⟩, here⟩
  | some d =>
    obtain ⟨i, u⟩ := d
    rw [← AuthoredConversion.entries_find] at found
    obtain ⟨⟨m, e⟩, inside, same⟩ := List.exists_of_findSome?_eq_some found
    by_cases eq : m = n
    · subst eq
      simp only [ite_true] at same
      exact .inr ⟨i, termOf s id id u, List.mem_filterMap.mpr ⟨(m, e), inside, by simp [same]⟩⟩
    · simp [eq] at same

/-- No name that stays folded is defined. -/
theorem stays_apart (a b : Tm) : ∀ x ∈ stays s tt a b, ∀ i t, (i, x, t) ∉ declared s tt := by
  intro x member i t listed
  obtain ⟨n, inside, rfl⟩ := List.mem_map.mp member
  obtain ⟨m, e, u, entry, defines, same, -⟩ := mem_declared s listed
  obtain rfl : n = m := s.name_injective (by simpa using same)
  have := (List.mem_filter.mp inside).2
  simp [entry_get entry defines] at this

/-- **The atoms of a question**, whether `a` and `b` are convertible under the definitions `tt`: those the generator
puts after the rules. -/
def asked (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) : Finset Atom :=
  seed (declared s tt) (stays s tt a b) (w.write s a) (w.write s b)

/-- **The emitted program answers a question of the kernel as the comparison derived from the module decides it.** -/
theorem verdict_iff (reads : Reads S) (closed : ClosedProtDefs tt) (atoms : S.atoms "defined" = definitions s tt)
    (w : Places) {a b : Tm} (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true) {r : Bool} :
    verdict (bit r) ∈ store text.rules (asked s tt w a b) ↔ S.language.Decides (w.write s a) (w.write s b) r :=
  text_decides (laws_of_reads reads (atoms.trans (atoms_declared s tt)) (declared_once s tt))
    (runnable closed fun m e inside i u defines _ here =>
      known_of_mentioned (.inr (.inr ⟨m, e, i, u, inside, defines, here⟩)))
    (stays_apart a b) ⟨w, a, closedA, rfl, fun _ here => known_of_mentioned (.inl here)⟩
    ⟨w, b, closedB, rfl, fun _ here => known_of_mentioned (.inr (.inl here))⟩

/-- **A run of the emitted program on a question finds a verdict**, after finitely many rounds in which every rule fires
wherever it can. -/
def Finds (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) (r : Bool) : Prop :=
  ∃ n, verdict (bit r) ∈ rounds (consequence (rules := text.rules)) (asked s tt w a b) n

/-- **The emitted program finds what the comparison derived from the module decides.** -/
theorem finds_iff (closed : ClosedProtDefs tt) (w : Places) {a b : Tm} (closedA : tmBindClosed a = true)
    (closedB : tmBindClosed b = true) {r : Bool} :
    Finds s tt w a b r ↔
      (AuthoredConversion.authored (definitions s tt)).language.Decides (w.write s a) (w.write s b) r :=
  (finite_round_iff ..).trans (verdict_iff (AuthoredConversion.authored_reads _) closed rfl w closedA closedB)

section Typed

variable (s) {env : TermEnv} (typed : WellTypedEnv env) (acyclic : DefAcyclic env.tt) (w : Places) {ts : TpList}
  {a b : Tm} (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
include typed acyclic closedA closedB

/-- **The emitted program says yes exactly of the convertible terms**, for two terms of one type over closed acyclic
definitions. -/
theorem finds_yes_iff {ty : Tp} (hasA : TmPlainInfer env ts a ty) (hasB : TmPlainInfer env ts b ty) :
    Finds s env.tt w a b true ↔ BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) :=
  (finds_iff typed.closedProtDefs w closedA closedB).trans
    (AuthoredConversion.accepts_iff (AuthoredConversion.authored_reads _) rfl typed acyclic w closedA closedB hasA hasB)

/-- **It says no exactly of the others.** -/
theorem finds_no_iff {ty : Tp} (hasA : TmPlainInfer env ts a ty) (hasB : TmPlainInfer env ts b ty) :
    Finds s env.tt w a b false ↔ ¬ BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) := by
  rw [finds_iff typed.closedProtDefs w closedA closedB, ← AuthoredConversion.accepts_iff (s := s)
    (AuthoredConversion.authored_reads (definitions s env.tt)) rfl typed acyclic w closedA closedB hasA hasB]
  obtain ⟨r, decided⟩ := AuthoredConversion.answers (s := s)
    (AuthoredConversion.authored_reads (definitions s env.tt)) rfl typed acyclic w closedA closedB hasA hasB
  cases r with
  | true => exact ⟨fun no => absurd (no.unique decided) (by simp), fun other => absurd decided other⟩
  | false => exact ⟨fun _ yes => absurd (yes.unique decided) (by simp), fun _ => decided⟩

/-- The same for propositions: yes. -/
theorem finds_yes_prop_iff (propA : TmGenProp env ts a) (propB : TmGenProp env ts b) :
    Finds s env.tt w a b true ↔ BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) :=
  (finds_iff typed.closedProtDefs w closedA closedB).trans
    (AuthoredConversion.accepts_prop_iff (AuthoredConversion.authored_reads _) rfl typed acyclic w closedA closedB
      propA propB)

/-- The same for propositions: no. -/
theorem finds_no_prop_iff (propA : TmGenProp env ts a) (propB : TmGenProp env ts b) :
    Finds s env.tt w a b false ↔ ¬ BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) := by
  rw [finds_iff typed.closedProtDefs w closedA closedB, ← AuthoredConversion.accepts_prop_iff (s := s)
    (AuthoredConversion.authored_reads (definitions s env.tt)) rfl typed acyclic w closedA closedB propA propB]
  obtain ⟨r, decided⟩ := AuthoredConversion.answers_prop (s := s)
    (AuthoredConversion.authored_reads (definitions s env.tt)) rfl typed acyclic w closedA closedB propA propB
  cases r with
  | true => exact ⟨fun no => absurd (no.unique decided) (by simp), fun other => absurd decided other⟩
  | false => exact ⟨fun _ yes => absurd (yes.unique decided) (by simp), fun _ => decided⟩

end Typed

/-- **A yes of the emitted program has a proof** that the tier-0 checker accepts, over closed definitions. -/
theorem yes_has_proof (closed : ClosedProtDefs tt) (w : Places) {a b : Tm} (closedA : tmBindClosed a = true)
    (closedB : tmBindClosed b = true) (found : Finds s tt w a b true) :
    ∃ (proof : List (Node (conversion (megalodonComp (defsOfTermTrie tt))))) (root : Kid),
      check [] proof root (erase a, erase b) = true := by
  obtain ⟨n, gives⟩ := (finds_iff closed w closedA closedB).mp found
  obtain ⟨proof, root, checked, -⟩ :=
    AuthoredConversion.accepted_proof (AuthoredConversion.authored_reads _) closed rfl w closedA closedB gives
  exact ⟨proof, root, checked⟩

end Runnable

#print axioms finds_iff
#print axioms finds_yes_iff
#print axioms finds_no_iff
#print axioms finds_yes_prop_iff
#print axioms finds_no_prop_iff
#print axioms yes_has_proof

end Mettapedia.Languages.Megalodon.ComparisonText
