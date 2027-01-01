module

public import Mettapedia.GSLT.Coordination.InteractionLaws.LiveWords
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.CommutativeMatching

/-!
# Transforms that wait, as atoms of the store or in a second list

A transform that waits is an atom like any other: `(await p t)` takes one atom that fits `p`, makes `t` with what it
has learned, and is gone; `(whenever p t)` does so each time and stays. Here the atoms are written with words, code
and data alike, so the question of `LiveWords` can be asked: which words does such a store know?

* **One store** (`one_store_live_iff`): exactly the two words `await` and `whenever` are live, and every other word is
  the programmer's own. It doesn't matter whether the atom was put in from outside or made by another transform.
* **A second list** (`twoLists`): the transforms that wait are kept apart from the atoms, and only those of the list
  act. A machine is built like that easily, because it has to find them quickly, and because none of them should be
  taken for an atom that somebody waits for. But then **every word is dead when it is added** (`added_dead`), also
  `whenever`; what another transform makes lies dead too (`nobody_listed_nothing_happens`); and yet a `whenever` that is
  called works (`called_live`). So such a machine hides something, however it shows its list (`second_list_hides`).
* **The list as an index** (`filed_step_iff`): the same two lists are right if an atom is filed by what it is, and not
  by the way it came in, and if whoever looks for an atom looks in both. Then the machine makes the steps of the one
  store, and no others.
* **Who writes neither word doesn't notice them** (`unchanged_without_the_words`), whatever other rules a program has.

So a second list is an index of the one store, or else it is a store of its own beside which the atoms that are added
are dead.

## Definitions

* **A word that no entry of a definition mentions is dead** (`dead_of_unmentioned`), for entries that take, read and
  make atoms and ask that some are absent. So the live words of a definition can be listed, and a word that is
  announced and not on the list is no operation.
* That a word is mentioned is not enough (`Controls.mentioned_and_dead`): the entry can be one that says nothing new.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.LiveWords.InStores

open Interaction
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources.Commutative (Pat)

universe w

variable {W : Type w}

/-! ## Atoms and their words -/

/-- An atom: a variable, a word, or a word with two atoms. Patterns, templates and data are all of this kind. -/
abbrev Atom (W : Type w) := Pat ℕ W

/-- Put atoms for the variables. -/
def fill (σ : ℕ → Atom W) : Atom W → Atom W
  | .var n => σ n
  | .leaf a => .leaf a
  | .node f l r => .node f (fill σ l) (fill σ r)

/-- Write other words. -/
def rename (φ : W → W) : Atom W → Atom W
  | .var n => .var n
  | .leaf a => .leaf (φ a)
  | .node f l r => .node (φ f) (rename φ l) (rename φ r)

theorem rename_fill (φ : W → W) (σ : ℕ → Atom W) :
    ∀ a, rename φ (fill σ a) = fill (fun n => rename φ (σ n)) (rename φ a)
  | .var _ => rfl
  | .leaf _ => rfl
  | .node f l r => by simp only [fill, rename, rename_fill φ σ l, rename_fill φ σ r]

theorem rename_id : ∀ a : Atom W, rename id a = a
  | .var _ => rfl
  | .leaf _ => rfl
  | .node f l r => by simp only [rename, rename_id l, rename_id r, id]

theorem rename_rename (φ ψ : W → W) : ∀ a, rename φ (rename ψ a) = rename (φ ∘ ψ) a
  | .var _ => rfl
  | .leaf _ => rfl
  | .node f l r => by simp only [rename, rename_rename φ ψ l, rename_rename φ ψ r, Function.comp]

/-- What an exchange of words does to the atoms. -/
def act : Equiv.Perm W →* Equiv.Perm (Atom W) where
  toFun π :=
    { toFun := rename π
      invFun := rename ⇑π⁻¹
      left_inv := fun a => by
        rw [rename_rename, show ⇑π⁻¹ ∘ ⇑π = id from funext fun b => π.symm_apply_apply b, rename_id]
      right_inv := fun a => by
        rw [rename_rename, show ⇑π ∘ ⇑π⁻¹ = id from funext fun b => π.apply_symm_apply b, rename_id] }
  map_one' := Equiv.ext rename_id
  map_mul' π π' := Equiv.ext fun a => (rename_rename π π' a).symm

@[simp] theorem act_apply (π : Equiv.Perm W) (a : Atom W) : act π a = rename π a := rfl

/-! ## One store -/

section Store

variable (await whenever : W)

/-- **The transforms that wait are atoms of the store**, and the store does what they say. -/
inductive Acts : Rule (Atom W) → Prop
  | await (p t : Atom W) (σ : ℕ → Atom W) :
      Acts ⟨{.node await p t, fill σ p}, 0, {fill σ t}, fun _ => false⟩
  | whenever (p t : Atom W) (σ : ℕ → Atom W) :
      Acts ⟨{fill σ p}, {.node whenever p t}, {fill σ t}, fun _ => false⟩

variable {await whenever}

/-- Other words can be exchanged as one likes. -/
theorem acts_exchange {π : Equiv.Perm W} (once : π await = await) (always : π whenever = whenever)
    {ρ : Rule (Atom W)} (acts : Acts await whenever ρ) : Acts await whenever (exchange (act π) ρ) := by
  cases acts with
  | await p t σ =>
      have := Acts.await (whenever := whenever) (await := await) (rename π p) (rename π t) fun n => rename π (σ n)
      simpa [exchange, rename_fill, rename, once] using this
  | whenever p t σ =>
      have := Acts.whenever (whenever := whenever) (await := await) (rename π p) (rename π t) fun n => rename π (σ n)
      simpa [exchange, rename_fill, rename, always] using this

variable [DecidableEq W]

/-- The exchanges of words that nobody notices who puts atoms into the one store. -/
abbrev inOneStore (await whenever : W) : Subgroup (Equiv.Perm W) :=
  wordSymmetries act (ofRules (Acts await whenever)) (bag (Atom W))

theorem unnoticed_of_keeps {π : Equiv.Perm W} (once : π await = await) (always : π whenever = whenever) :
    π ∈ inOneStore await whenever := by
  refine mem_symmetries_ofRules.mpr fun ρ => ⟨acts_exchange once always, fun acts => ?_⟩
  have back := acts_exchange (π := π⁻¹) (by rw [Equiv.Perm.inv_eq_iff_eq, once]) (by rw [Equiv.Perm.inv_eq_iff_eq, always])
    acts
  rwa [map_inv, exchange_inv_exchange] at back

/-- The rule of `(whenever $0 b)`, for any word `b`: whatever atom comes, make a `b`. -/
theorem noticed_whenever {b : W} (other : b ≠ whenever) :
    Equiv.swap whenever b ∉ inOneStore await whenever := fun unnoticed => by
  have acts := (mem_symmetries_ofRules.mp unnoticed _).mp
    (Acts.whenever (await := await) (.var 0) (.leaf b) fun _ => .leaf await)
  have kept : (exchange (act (Equiv.swap whenever b))
      (⟨{fill (fun _ => .leaf await) (.var 0)}, {.node whenever (.var 0) (.leaf b)},
        {fill (fun _ => .leaf await) (.leaf b)}, fun _ => false⟩ : Rule (Atom W))).keep
      = {.node b (.var 0) (.leaf whenever)} := by simp [exchange, rename]
  generalize exchange (act (Equiv.swap whenever b)) _ = ρ at acts kept
  cases acts with
  | await p t σ => simp at kept
  | whenever p t σ =>
      have same := Multiset.singleton_inj.mp kept
      injection same with head
      exact other head.symm

theorem noticed_await {b : W} (other : b ≠ await) :
    Equiv.swap await b ∉ inOneStore await whenever := fun unnoticed => by
  have acts := (mem_symmetries_ofRules.mp unnoticed _).mp
    (Acts.await (whenever := whenever) (.leaf whenever) (.leaf whenever) fun _ => .leaf await)
  have taken : (exchange (act (Equiv.swap await b))
      (⟨{.node await (.leaf whenever) (.leaf whenever), fill (fun _ => .leaf await) (.leaf whenever)}, 0,
        {fill (fun _ => .leaf await) (.leaf whenever)}, fun _ => false⟩ : Rule (Atom W))).keep = 0 ∧
      (exchange (act (Equiv.swap await b))
      (⟨{.node await (.leaf whenever) (.leaf whenever), fill (fun _ => .leaf await) (.leaf whenever)}, 0,
        {fill (fun _ => .leaf await) (.leaf whenever)}, fun _ => false⟩ : Rule (Atom W))).take
      = {.node b (.leaf (Equiv.swap await b whenever)) (.leaf (Equiv.swap await b whenever)),
          .leaf (Equiv.swap await b whenever)} := by
    simp [exchange, rename, fill]
  generalize exchange (act (Equiv.swap await b)) _ = ρ at acts taken
  cases acts with
  | whenever p t σ => simp at taken
  | await p t σ =>
      have member : (.node await p t : Atom W) ∈
          ({.node b (.leaf (Equiv.swap await b whenever)) (.leaf (Equiv.swap await b whenever)),
            .leaf (Equiv.swap await b whenever)} : Multiset (Atom W)) := by
        rw [← taken.2]
        simp
      rcases Multiset.mem_cons.mp member with same | same
      · injection same with head
        exact other head.symm
      · exact absurd (Multiset.mem_singleton.mp same) (by simp)

/-- **The store knows exactly the two words**, and every other word is the programmer's own. -/
theorem one_store_live_iff [Infinite W] {a : W} :
    Live (inOneStore await whenever) a ↔ a = await ∨ a = whenever := by
  constructor
  · intro live
    by_contra neither
    push Not at neither
    refine live (dead_of_not_mem (known := {await, whenever}) (Set.toFinite _) (fun c d notC notD => ?_)
      (by simpa using neither))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at notC notD
    exact unnoticed_of_keeps (Equiv.swap_apply_of_ne_of_ne (Ne.symm notC.1) (Ne.symm notD.1))
      (Equiv.swap_apply_of_ne_of_ne (Ne.symm notC.2) (Ne.symm notD.2))
  · have many : ({await, whenever}ᶜ : Set W).Infinite := (Set.toFinite _).infinite_compl
    rintro (rfl | rfl)
    · refine live_of_infinite (many.mono fun b notB => ?_)
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at notB
      exact noticed_await notB.1
    · refine live_of_infinite (many.mono fun b notB => ?_)
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at notB
      exact noticed_whenever notB.2

/-- A data store, which does nothing by itself, knows no word at all. -/
theorem data_store_dead (a : W) : Dead (wordSymmetries act (ofRules fun _ => False) (bag (Atom W))) a :=
  Filter.Eventually.of_forall fun _ => mem_symmetries_ofRules.mpr fun _ => Iff.rfl

end Store

/-! ## A second list -/

/-- The atoms, and apart from them a list. -/
@[ext]
structure TwoLists (W : Type w) where
  atoms : Multiset (Atom W)
  list : Multiset (Atom W)

/-- The two ways of putting an atom in. -/
inductive Way where
  | add
  | call

section Lists

variable [DecidableEq W] (await whenever : W)

/-- **A machine with a second list.** Only the transforms of the list act. They look among the atoms, and what they make
is put among the atoms. Who asks what is there may be shown the list too (`shown`), or not. -/
def twoLists (shown : Bool) : Interaction (TwoLists W) (Atom W) where
  holds s := if shown then s.atoms + s.list else s.atoms
  Step s ρ t := ∃ p u σ, fill σ p ∈ s.atoms ∧ ρ = ⟨{fill σ p}, 0, {fill σ u}, fun _ => false⟩ ∧
    t.atoms = s.atoms - {fill σ p} + {fill σ u} ∧
    (.node whenever p u ∈ s.list ∧ t.list = s.list ∨ .node await p u ∈ s.list ∧ t.list = s.list - {.node await p u})

/-- Who adds an atom puts it among the atoms, and who calls a transform puts it into the list. -/
def twoWays : Entrance (TwoLists W) (Atom W) Way where
  start := ⟨0, 0⟩
  put
    | .add, y, s => ⟨y ::ₘ s.atoms, s.list⟩
    | .call, y, s => ⟨s.atoms, y ::ₘ s.list⟩

variable {await whenever} {shown : Bool}

/-- **While nobody is in the list, nothing happens**, whatever stands among the atoms and whoever put it there. -/
theorem nobody_listed_nothing_happens {s t : TwoLists W} {ρ : Rule (Atom W)} (nobody : s.list = 0) :
    ¬ (twoLists await whenever shown).Step s ρ t := by
  rintro ⟨p, u, σ, _, _, _, ⟨member, _⟩ | ⟨member, _⟩⟩ <;> simp [nobody] at member

/-- **Every word is dead when it is added**, also `await` and `whenever`. -/
theorem added_dead (a : W) :
    Dead (wordSymmetries act (twoLists await whenever shown) (twoWays.only .add)) a :=
  Filter.Eventually.of_forall fun b => by
    refine ⟨fun s s' => s.list = 0 ∧ s'.list = 0 ∧ s'.atoms = s.atoms.map (act (Equiv.swap a b)),
      ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro s s' ⟨nobody, nobody', same⟩
      simp [twoLists, nobody, nobody', same]
    · rintro s s' _ y ⟨nobody, nobody', same⟩
      exact ⟨nobody, nobody', by simp [Entrance.only, twoWays, same]⟩
    · rintro s s' t ρ ⟨nobody, _, _⟩ step
      exact absurd step (nobody_listed_nothing_happens nobody)
    · rintro s s' t' ρ ⟨_, nobody', _⟩ step
      exact absurd step (nobody_listed_nothing_happens nobody')

/-- **And yet a `whenever` that is called works**, so the word is live for whoever may also call. -/
theorem called_live [Infinite W] : Live (wordSymmetries act (twoLists await whenever shown) twoWays) whenever := by
  have many : ({await, whenever}ᶜ : Set W).Infinite := (Set.toFinite _).infinite_compl
  refine live_of_infinite (many.mono fun b notB => ?_)
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at notB
  rintro ⟨B, same⟩
  have related := same.put .add (.leaf await) (same.put .call (.node whenever (.var 0) (.var 0)) same.start)
  have step : (twoLists await whenever shown).Step
      (twoWays.put .add (.leaf await) (twoWays.put .call (.node whenever (.var 0) (.var 0)) twoWays.start))
      ⟨{.leaf await}, 0, {.leaf await}, fun _ => false⟩
      (twoWays.put .add (.leaf await) (twoWays.put .call (.node whenever (.var 0) (.var 0)) twoWays.start)) :=
    ⟨.var 0, .var 0, fun _ => .leaf await, by simp [twoWays, fill], by simp [fill], by simp [twoWays, fill],
      .inl ⟨by simp [twoWays], rfl⟩⟩
  obtain ⟨_, ⟨p, u, σ, _, _, _, member⟩, _⟩ := same.step related step
  rcases member with ⟨member, _⟩ | ⟨member, _⟩
  · have := Multiset.mem_singleton.mp (by simpa [twoWays, rename] using member :
      (.node whenever p u : Atom W) ∈ ({.node b (.var 0) (.var 0)} : Multiset (Atom W)))
    injection this with head
    exact notB.2 head.symm
  · have := Multiset.mem_singleton.mp (by simpa [twoWays, rename] using member :
      (.node await p u : Atom W) ∈ ({.node b (.var 0) (.var 0)} : Multiset (Atom W)))
    injection this with head
    exact notB.1 head.symm

/-- **So this machine hides something**, whether it shows its list or not: what is seen there doesn't decide what can
happen, or a transform that was called isn't seen. -/
theorem second_list_hides [Infinite W] :
    ¬ (Plain (twoLists await whenever shown) ∧ ∀ i, Shows (twoLists await whenever shown) twoWays i) :=
  fun ⟨plain, shows⟩ => plain.live_every_way shows called_live .add (added_dead whenever)

end Lists

/-! ## The list as an index -/

section Index

variable [DecidableEq W] (await whenever : W)

/-- The atom is a transform that waits. -/
def Waits : Atom W → Prop
  | .node f _ _ => f = await ∨ f = whenever
  | _ => False

instance : DecidablePred (Waits await whenever)
  | .var _ => isFalse id
  | .leaf _ => isFalse id
  | .node f _ _ => inferInstanceAs (Decidable (f = await ∨ f = whenever))

/-- The atoms of a bag in two lists, each filed by what it is. -/
def file (M : Multiset (Atom W)) : TwoLists W :=
  ⟨M.filter fun y => ¬ Waits await whenever y, M.filter (Waits await whenever)⟩

/-- **The list as an index.** Who looks for a transform that waits looks only in the list. Who looks for an atom looks
in both, and what is made is filed by what it is. -/
def filed : Interaction (TwoLists W) (Atom W) where
  holds s := s.atoms + s.list
  Step s ρ t := ∃ p u σ,
    (.node await p u ∈ s.list ∧ ρ = ⟨{.node await p u, fill σ p}, 0, {fill σ u}, fun _ => false⟩ ∨
      .node whenever p u ∈ s.list ∧ ρ = ⟨{fill σ p}, {.node whenever p u}, {fill σ u}, fun _ => false⟩) ∧
    ρ.redex ≤ s.atoms + s.list ∧
    t.atoms = s.atoms - (file await whenever ρ.take).atoms + (file await whenever ρ.make).atoms ∧
    t.list = s.list - (file await whenever ρ.take).list + (file await whenever ρ.make).list

variable {await whenever}

theorem file_all (M : Multiset (Atom W)) : (file await whenever M).atoms + (file await whenever M).list = M := by
  rw [add_comm]
  exact Multiset.filter_add_not _ M

/-- **The index makes the steps of the one store**, and no others, and leaves everything filed. -/
theorem filed_step_iff {M : Multiset (Atom W)} {ρ : Rule (Atom W)} {t : TwoLists W} :
    (filed await whenever).Step (file await whenever M) ρ t ↔
      ∃ N, t = file await whenever N ∧ (ofRules (Acts await whenever)).Step M ρ N := by
  have listed : ∀ {y : Atom W}, y ∈ (file await whenever M).list ↔ y ∈ M ∧ Waits await whenever y :=
    Multiset.mem_filter
  constructor
  · rintro ⟨p, u, σ, offered, there, atoms, list⟩
    rw [file_all] at there
    refine ⟨ρ.result M, ?_, ?_, ⟨there, ?_⟩, rfl⟩
    · ext1
      · rw [atoms]
        simp [file, Rule.result, Multiset.filter_add, Multiset.filter_sub]
      · rw [list]
        simp [file, Rule.result, Multiset.filter_add, Multiset.filter_sub]
    · rcases offered with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact .await p u σ
      · exact .whenever p u σ
    · rcases offered with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact fun _ _ => rfl
  · rintro ⟨_, rfl, acts, ⟨there, _⟩, rfl⟩
    have inside : ∀ y ∈ ρ.redex, y ∈ M := fun y member => Multiset.mem_of_le there member
    have result : (file await whenever (ρ.result M)).atoms = (file await whenever M).atoms -
        (file await whenever ρ.take).atoms + (file await whenever ρ.make).atoms ∧
        (file await whenever (ρ.result M)).list = (file await whenever M).list -
        (file await whenever ρ.take).list + (file await whenever ρ.make).list := by
      simp [file, Rule.result, Multiset.filter_add, Multiset.filter_sub]
    cases acts with
    | await p u σ =>
        exact ⟨p, u, σ, .inl ⟨listed.mpr ⟨inside _ (by simp [Rule.redex]), .inl rfl⟩, rfl⟩, by rwa [file_all], result⟩
    | whenever p u σ =>
        exact ⟨p, u, σ, .inr ⟨listed.mpr ⟨inside _ (by simp [Rule.redex]), .inr rfl⟩, rfl⟩, by rwa [file_all], result⟩

/-- **Who writes neither word doesn't notice them**, whatever the rules of the program are, as long as they don't make
a transform that waits. -/
theorem unchanged_without_the_words {old : Rule (Atom W) → Prop}
    (silent : ∀ ρ, old ρ → ∀ y ∈ ρ.make, ¬ Waits await whenever y) {s t : Multiset (Atom W)}
    {steps : List (Rule (Atom W))} (none : ∀ y ∈ s, ¬ Waits await whenever y) :
    (ofRules fun ρ => old ρ ∨ Acts await whenever ρ).Run s steps t ↔ (ofRules old).Run s steps t :=
  old_programs_unchanged (fun ρ acts => by
    cases acts with
    | await p u σ => exact ⟨.node await p u, by simp [Rule.redex], .inl rfl⟩
    | whenever p u σ => exact ⟨.node whenever p u, by simp [Rule.redex], .inr rfl⟩) silent none

end Index

/-! ## The words of a definition -/

section Definitions

/-- An entry of a definition: what a step takes, reads and makes, and what must not be there. -/
structure Entry (W : Type w) where
  take : Multiset (Atom W)
  read : Multiset (Atom W)
  make : Multiset (Atom W)
  absent : Multiset (Atom W)

/-- The words that are written in an atom. -/
def words : Atom W → Set W
  | .var _ => ∅
  | .leaf a => {a}
  | .node f l r => {f} ∪ (words l ∪ words r)

/-- The words that an entry mentions. -/
def Entry.words (e : Entry W) : Set W :=
  {a | ∃ y ∈ e.take + e.read + e.make + e.absent, a ∈ InStores.words y}

/-- The variable has its atom from what is taken or read. -/
def Entry.Binds [DecidableEq W] (e : Entry W) (n : ℕ) : Prop := ∃ y ∈ e.take + e.read, n ∈ y.vars

open Classical in
/-- The step that an entry allows when its variables are filled. In what must not be there, a variable that isn't bound
stands for any atom. -/
noncomputable def Entry.at [DecidableEq W] (e : Entry W) (σ : ℕ → Atom W) : Rule (Atom W) :=
  ⟨e.take.map (fill σ), e.read.map (fill σ), e.make.map (fill σ),
    fun y => decide (∃ a ∈ e.absent, ∃ τ : ℕ → Atom W, (∀ n, e.Binds n → τ n = σ n) ∧ fill τ a = y)⟩

variable [DecidableEq W]

/-- The steps of a definition. -/
def Defines (entries : Set (Entry W)) (ρ : Rule (Atom W)) : Prop := ∃ e ∈ entries, ∃ σ, ρ = e.at σ

omit [DecidableEq W] in
theorem rename_same {φ : W → W} : ∀ {y : Atom W}, (∀ a ∈ words y, φ a = a) → rename φ y = y
  | .var _, _ => rfl
  | .leaf a, same => congrArg _ (same a rfl)
  | .node f l r, same => by
      rw [rename, same f (.inl rfl), rename_same fun a member => same a (.inr (.inl member)),
        rename_same fun a member => same a (.inr (.inr member))]

theorem exchange_at {π : Equiv.Perm W} {e : Entry W} (same : ∀ a ∈ e.words, π a = a) (σ : ℕ → Atom W) :
    exchange (act π) (e.at σ) = e.at fun n => rename π (σ n) := by
  have fixed : ∀ {y}, y ∈ e.take + e.read + e.make + e.absent → rename π y = y := fun member =>
    rename_same fun a written => same a ⟨_, member, written⟩
  have part : ∀ {part : Multiset (Atom W)}, part ≤ e.take + e.read + e.make + e.absent →
      (part.map (fill σ)).map (act π) = part.map (fill fun n => rename π (σ n)) := fun inside => by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun y member => ?_
    simp only [Function.comp, act_apply]
    rw [rename_fill, fixed (Multiset.mem_of_le inside member)]
  have undo : ∀ y : Atom W, rename ⇑π⁻¹ (rename π y) = y := (act π).symm_apply_apply
  have redo : ∀ y : Atom W, rename π (rename ⇑π⁻¹ y) = y := (act π).apply_symm_apply
  have absent : ∀ {y}, y ∈ e.absent → rename π y = y := fun member => fixed (Multiset.mem_add.mpr (.inr member))
  simp only [exchange, Entry.at]
  congr 1
  · exact part (by simp only [add_assoc]; exact Multiset.le_add_right _ _)
  · exact part (by
      rw [add_comm e.take, add_assoc, add_assoc]
      exact Multiset.le_add_right _ _)
  · exact part (by
      rw [add_comm (e.take + e.read), add_assoc]
      exact Multiset.le_add_right _ _)
  · funext y
    refine decide_eq_decide.mpr ⟨?_, ?_⟩
    · rintro ⟨a, member, τ, bound, filled⟩
      refine ⟨a, member, fun n => rename π (τ n), fun n binds => congrArg _ (bound n binds), ?_⟩
      calc fill (fun n => rename π (τ n)) a = rename π (fill τ a) := by rw [rename_fill, absent member]
        _ = rename π ((act π).symm y) := by rw [filled]
        _ = y := (act π).apply_symm_apply y
    · rintro ⟨a, member, τ, bound, rfl⟩
      refine ⟨a, member, fun n => rename ⇑π⁻¹ (τ n), fun n binds => ?_, ?_⟩
      · change rename ⇑π⁻¹ (τ n) = σ n
        rw [bound n binds, undo]
      · refine (act π).injective ?_
        rw [Equiv.apply_symm_apply, act_apply, rename_fill, absent member]
        simp only [redo]

/-- **A word that no entry of a definition mentions is dead.** So the live words of a definition are among those that it
mentions, and a word that is announced and not mentioned is no operation. -/
theorem dead_of_unmentioned {entries : Set (Entry W)} (finite : (⋃ e ∈ entries, e.words).Finite) {a : W}
    (unmentioned : ∀ e ∈ entries, a ∉ e.words) :
    Dead (wordSymmetries act (ofRules (Defines entries)) (bag (Atom W))) a := by
  refine dead_of_not_mem finite (fun c d notC notD => ?_) (by simpa using unmentioned)
  simp only [Set.mem_iUnion, not_exists] at notC notD
  have keeps : ∀ e ∈ entries, ∀ b ∈ e.words, Equiv.swap c d b = b := fun e member b written =>
    Equiv.swap_apply_of_ne_of_ne (fun same => notC e member (same ▸ written)) fun same => notD e member (same ▸ written)
  have forth : ∀ ρ, Defines entries ρ → Defines entries (exchange (act (Equiv.swap c d)) ρ) := by
    rintro _ ⟨e, member, σ, rfl⟩
    exact ⟨e, member, _, exchange_at (keeps e member) σ⟩
  refine mem_symmetries_ofRules.mpr fun ρ => ⟨forth ρ, fun defined => ?_⟩
  have back := forth _ defined
  rwa [← exchange_mul, ← map_mul, Equiv.swap_mul_self, map_one, exchange_one] at back

end Definitions

/-! ## Controls -/

namespace Controls

/-- Take whatever there is, and make the atom `1`; and take the atom `0`, and make the atom `1`. -/
def twice : Set (Entry ℕ) := {⟨{.var 0}, 0, {.leaf 1}, 0⟩, ⟨{.leaf 0}, 0, {.leaf 1}, 0⟩}

/-- **A word may be mentioned and dead nevertheless**: the second entry says nothing that the first doesn't say. -/
theorem mentioned_and_dead : (∃ e ∈ twice, 0 ∈ e.words) ∧
    Dead (wordSymmetries act (ofRules (Defines twice)) (bag (Atom ℕ))) 0 := by
  refine ⟨⟨_, .inr rfl, .leaf 0, by simp, rfl⟩, ?_⟩
  have steps : ∀ ρ, Defines twice ρ ↔ ∃ y : Atom ℕ, ρ = ⟨{y}, 0, {.leaf 1}, fun _ => false⟩ := by
    intro ρ
    constructor
    · rintro ⟨_, rfl | rfl, σ, rfl⟩
      · exact ⟨σ 0, by simp [Entry.at, fill]⟩
      · exact ⟨.leaf 0, by simp [Entry.at, fill]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, .inl rfl, fun _ => y, by simp [Entry.at, fill]⟩
  have others : ∀ᶠ b in Filter.cofinite, b ≠ 1 := (Set.finite_singleton 1).compl_mem_cofinite
  filter_upwards [others] with b notOne
  have keeps : Equiv.swap 0 b 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by simp) (Ne.symm notOne)
  have forth : ∀ ρ, Defines twice ρ → Defines twice (exchange (act (Equiv.swap 0 b)) ρ) := fun ρ defined => by
    obtain ⟨y, rfl⟩ := (steps ρ).mp defined
    exact (steps _).mpr ⟨rename (Equiv.swap 0 b) y, by simp [exchange, rename, keeps]⟩
  refine mem_symmetries_ofRules.mpr fun ρ => ⟨forth ρ, fun defined => ?_⟩
  have back := forth _ defined
  rwa [← exchange_mul, ← map_mul, Equiv.swap_mul_self, map_one, exchange_one] at back

end Controls

#print axioms filed_step_iff
#print axioms unchanged_without_the_words
#print axioms dead_of_unmentioned
#print axioms Controls.mentioned_and_dead
#print axioms one_store_live_iff
#print axioms data_store_dead
#print axioms added_dead
#print axioms called_live
#print axioms second_list_hides

end Mettapedia.GSLT.Coordination.InteractionLaws.LiveWords.InStores
