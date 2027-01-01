module

public import Mettapedia.Languages.MeTTa.Relay.PartialInterpretation
public import Mettapedia.Languages.ProcessCalculi.Common.VisibleSolutions
public import Mettapedia.GSLT.Dynamics.MemoizationObserver

/-!
# Binding a dependent answer in a firing

A checked answer has a value and evidence indexed by that value.
Selecting the answer separately at every completion need not give
the same physical action. A binding can refine what the observer
knows even when it leaves every completion of the table possible.

The operational observer here asks for availability. An accepted
leaf of a study supplies a method. Other methods may give different
answers. Erasing the identity of the selected method needs its own law.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.DependentGuard

open Handler AllResults RetainedAnswers PartialInterpretation
open Mettapedia.Languages.ProcessCalculi

variable {Q : Type} {R : Q → Type} {w v : Known R}
  {A : World R → Type} {B : (u : World R) → A u → Type}

/-- An answer can itself be a function. Its evidence is computational data. -/
abbrev Reply (B : (u : World R) → A u → Type) (u : World R) :=
  Σ a, B u a

abbrev Method (B : (u : World R) → A u → Type) (w : Known R) :=
  (u : Region w) → Reply B u.val

/-- A partial table gives the answers allowed before the new binding.
Here all values in the old fibre are possible. -/
def before (w : Known R) (x : Σ u, A u) := Extends w x.1

def after (B : (u : World R) → A u → Type) (w : Known R) (x : Σ u, A u) :=
  Extends w x.1 ∧ Nonempty (B x.1 x.2)

variable {V : Type}

/-- The observer sees the table and a projection of the bound value. -/
def same (view : (u : World R) → A u → V) (x y : Σ u, A u) :=
  x.1 = y.1 ∧ view x.1 x.2 = view y.1 y.2

/-- Binding preserves all observations exactly when every previously
visible alternative has a checked representative at the same table. -/
theorem visibility (view : (u : World R) → A u → V) :
    VisibleSolutions.Preserves (same view) (before w) (after B w) ↔
      ∀ u : Region w, ∀ a : A u.val, ∃ y : Reply B u.val, view u.val y.1 = view u.val a := by
  constructor
  · intro preserve u a
    obtain ⟨⟨world,b⟩,⟨_,⟨e⟩⟩,eq,agrees⟩ := preserve ⟨u.val,a⟩ u.property
    change world = u.val at eq
    subst world
    exact ⟨⟨b,e⟩,agrees⟩
  · rintro available ⟨u,a⟩ ok
    obtain ⟨⟨b,e⟩,agrees⟩ := available ⟨u,ok⟩ a
    exact ⟨⟨u,b⟩,⟨ok,⟨e⟩⟩,rfl,agrees⟩

/-- A method extends every old table privately. The projection forgets
the slot but keeps the whole old assignment, including correlations. -/
theorem private_slot (choose : Method B w) :
    VisibleSolutions.Preserves (fun x y => x.1 = y.1) (before w) (after B w) := by
  rintro ⟨u,a⟩ ok
  let y := choose ⟨u,ok⟩
  exact ⟨⟨u,y.1⟩,⟨ok,⟨y.2⟩⟩,rfl⟩

/-- If the entire slot is visible, the same equation is conservative
only if it can justify each of the old values. -/
theorem shared_slot :
    VisibleSolutions.Preserves Eq (before w) (after B w) ↔
      ∀ u : Region w, ∀ a : A u.val, Nonempty (B u.val a) := by
  constructor
  · intro h u a
    obtain ⟨y,valid,rfl⟩ := h ⟨u.val,a⟩ u.property
    exact valid.2
  · rintro all ⟨u,a⟩ ok
    exact ⟨⟨u,a⟩,⟨ok,all ⟨u,ok⟩ a⟩,rfl⟩

section Questions

variable [DecidableEq Q] (t : Study (Reply B) w)

/-- Exact agreement between a retained observation and the answer of
the corresponding branch of the study, after any agreeing prefix. -/
theorem at_completion (u : Region w) (h : Extends v u.val) :
    complete u.val (run v t.program) = {t.observe u.val} := by
  unfold complete
  rw [t.resumed h]
  simp [ready]

/-- A method is recovered from the actual accepting leaves, without
choosing witnesses from an abstract statement of existence. -/
def extract (ok : Decided Set.univ w t.program .yes) : Method B w := by
  intro u
  apply t.prove u.val u.property
  have observed : t.observe u.val ∈
      {s | ∃ z ∈ (Set.univ : Set (World R)), Extends w z ∧ s ∈ complete z (run w t.program)} :=
    ⟨u.val,Set.mem_univ _,u.property,by rw [at_completion t u u.property]; simp⟩
  unfold Decided at ok
  rw [ok] at observed
  exact observed

/-- Completion of the search and existence of a world are separate
requirements. A failed search never proves a universal statement. -/
theorem decided (done : t.Finished) :
    Decided Set.univ w t.program .yes ↔
      Nonempty (Region w) ∧ ∀ u : Region w, Nonempty (Reply B u.val) := by
  constructor
  · intro ok
    have mem : Status.yes ∈
        {s | ∃ z ∈ (Set.univ : Set (World R)), Extends w z ∧ s ∈ complete z (run w t.program)} :=
      by rw [show _ = ({Status.yes} : Set Status) from ok]; simp
    obtain ⟨z,_,ext,_⟩ := mem
    exact ⟨⟨⟨z,ext⟩⟩,fun u => ⟨extract t ok u⟩⟩
  · rintro ⟨⟨u⟩,all⟩
    have result (z : Region w) : complete z.val (run w t.program) = {.yes} := by
      rw [at_completion t z z.property, (t.decides z.val z.property (done _ z.property)).mpr (all z)]
    ext a
    constructor
    · rintro ⟨z,_,h,mem⟩
      have eq := result ⟨z,h⟩
      change complete z (run w t.program) = {.yes} at eq
      simpa [eq] using mem
    · rintro (rfl : a = .yes)
      exact ⟨u.val,Set.mem_univ _,u.property,by rw [result]; simp⟩

/-- Recovering the binding from the search preserves exactly the old
visible table. This statement gives no permission to erase a receipt. -/
theorem private_of_run (ok : Decided Set.univ w t.program .yes) :
    VisibleSolutions.Preserves (fun x y => x.1 = y.1) (before w) (after B w) :=
  private_slot (extract t ok)

variable (choose : Method B w) (C : (u : World R) → Reply B u → Type)

/-- In the right-hand search the continuation sees just the selected
witness. Its obligation depends on the earlier answer. -/
abbrev Following (u : World R) := (h : Extends w u) → C u (choose ⟨u,h⟩)

/-- When may a completed availability query bind the first successful
method once, instead of trying every method through its continuation?
Only the selected method has to be at least as enabling as every other
one. This does not preserve counts or unfinished branches. -/
theorem first_iff
    (all : Study (fun u => Σ y, C u y) w)
    (one : Study (Following choose C) w) (a : all.Finished) (b : one.Finished) :
    (∀ u : Region w, all.observe u.val = one.observe u.val) ↔
      ∀ u : Region w, ∀ y, Nonempty (C u.val y) → Nonempty (C u.val (choose u)) := by
  have onOne (u : Region w) :
      Nonempty (Following choose C u.val) ↔ Nonempty (C u.val (choose u)) :=
    ⟨fun ⟨k⟩ => ⟨k u.property⟩, fun ⟨x⟩ => ⟨fun _ => x⟩⟩
  constructor
  · intro eq u y
    rintro ⟨x⟩
    have yes := (all.decides u.val u.property (a _ u.property)).mpr ⟨⟨y,x⟩⟩
    rw [eq u] at yes
    exact (onOne u).mp ((one.decides u.val u.property (b _ u.property)).mp yes)
  · intro enough u
    apply all.same_decision one a b _ u.property
    rw [onOne u]
    exact ⟨fun ⟨⟨y,c⟩⟩ => enough u y ⟨c⟩, fun ⟨c⟩ => ⟨⟨choose u,c⟩⟩⟩

end Questions

section Erasure
open Mettapedia.GSLT.Dynamics.MemoizationObserver
open scoped Classical

/-- Different evidence for one value can affect an observable action.
Exactly when every evidence choice gives the same observation, the
backend can share the continuation by the table and value alone. -/
theorem erase_iff (emit : (u : Region w) → Reply B u.val → V) :
    let key := fun x : (Σ u : Region w, Reply B u.val) =>
      (⟨x.1,x.2.1⟩ : Σ u : Region w, A u.val)
    let output := fun x : (Σ u : Region w, Reply B u.val) => emit x.1 x.2
    (∀ xs, (batch key output Table.empty xs).1 = xs.map output) ↔
      ∀ (u : Region w) (a : A u.val) (p q : B u.val a), emit u ⟨a,p⟩ = emit u ⟨a,q⟩ := by
  dsimp only
  rw [batch_iff]
  constructor
  · intro sound u a p q
    exact sound ⟨u,a,p⟩ ⟨u,a,q⟩ rfl
  · rintro sameFor ⟨u,a,p⟩ ⟨v,b,q⟩ eq
    change (⟨u,a⟩ : Σ u : Region w, A u.val) = ⟨v,b⟩ at eq
    cases eq
    exact sameFor u a p q

end Erasure

namespace Letters

abbrev Bit (_ : ℕ) := Bool
abbrev Table := World Bit

/-- The observer may read the entire routing function later. -/
def red (n : ℕ) (u : Table) (right : Bool) : Bool :=
  if right then !(u n) else u n

def plan (n : ℕ) (u : Table) : {side : Bool // red n u side = true} :=
  ⟨!(u n), by cases h : u n <;> simp [h,red]⟩

theorem unique (n : ℕ) (u : Table) (side : Bool) :
    red n u side = true ↔ side = (plan n u).val := by
  cases h : u n <;> cases side <;> simp [red,plan,h]

/-- At any partial table with a completion, a single side can be
promised to every remaining routing exactly when that bit is known. -/
theorem spend_iff {known : Known Bit} (live : Region known) (n : ℕ) (side : Bool) :
    (∀ u : Region known, red n u.val side = true) ↔ known n = some (!side) := by
  constructor
  · intro uniform
    cases h : known n with
    | none =>
      let u := withReply h side live.val live.property
      have entered : u.val n = side := ((fresh h _ _).mp u.property).1
      have yes := uniform ⟨u.val,((fresh h _ _).mp u.property).2⟩
      change red n u.val side = true at yes
      cases side <;> simp [red,entered] at yes
    | some b =>
      have entry := live.property n b h
      have yes := uniform live
      cases b <;> cases side <;> simp_all [red]
  · intro recorded u
    have hit := u.property n _ recorded
    cases side <;> simp_all [red]

end Letters

namespace Selectors

abbrev Switch := Bool → Bool
abbrev Selector := (f : Switch) → {b : Bool // f (f b) = b}

/-- Every map of the two-element set satisfies f³ = f, including both
constants. The proof splits on the images, without function equality. -/
theorem three (f : Switch) (b : Bool) : f (f (f b)) = f b := by
  cases a : f false <;> cases c : f true <;> cases b <;> simp [a,c]

def pick (seed : Bool) : Selector := fun f => ⟨f seed, three f seed⟩

theorem distinct : pick false ≠ pick true := by
  intro eq
  have h := congrArg (fun s : Selector => (s id).val) eq
  contradiction

abbrev Flag (_ : Bool) := Bool
abbrev Slot (_ : World Flag) := Bool
abbrev Evidence (_ : World Flag) (_ : Bool) := Selector
abbrev Seen (known : Known Flag) := Σ u : Region known, Reply Evidence u.val

def forget {known : Known Flag} (x : Seen known) := (x.1,x.2.1)
def take {known : Known Flag} (x : Seen known) := (x.2.2 x.1.val).val

/-- Seeing both rows of the table can license sharing for the resource
observer. Storing the selected method still distinguishes the calls. -/
theorem share_take_iff {known : Known Flag} :
    Mettapedia.GSLT.Dynamics.MemoizationObserver.SoundKey
      (forget (known := known)) take ↔
      ∀ u : Region known, u.val false = u.val true := by
  constructor
  · intro sound u
    exact sound ⟨u,false,pick false⟩ ⟨u,false,pick true⟩ rfl
  · intro equal x y eq
    have same := congrArg Prod.fst eq
    change x.1 = y.1 at same
    have const (u : Region known) (b : Bool) : u.val b = u.val true := by
      cases b
      · exact equal u
      · rfl
    have atKey (z : Seen known) : take z = z.1.val true :=
      (z.2.2 z.1.val).property.symm.trans (const z.1 _)
    rw [atKey x,atKey y,same]

theorem stored_method_matters {known : Known Flag} (u : Region known) :
    ¬ Mettapedia.GSLT.Dynamics.MemoizationObserver.SoundKey
      (forget (known := known)) (fun x => (take x, x.2.2)) := by
  intro same
  exact distinct (congrArg Prod.snd
    (same ⟨u,false,pick false⟩ ⟨u,false,pick true⟩ rfl))

end Selectors

end Mettapedia.Languages.MeTTa.Relay.DependentGuard
