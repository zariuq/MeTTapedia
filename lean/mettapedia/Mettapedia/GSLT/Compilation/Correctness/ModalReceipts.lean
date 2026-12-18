module

public import Mettapedia.GSLT.Core.CoveredObservations
public import Mettapedia.OSLF.Framework.HennessyMilnerNativeTypes

/-!
# Signed evidence for finite observations

A question is a Hennessy–Milner formula over the operational step. A
receipt retains one physical edge at an existential success and a complete
finite frontier with a negative child per row at an existential failure.
The dual universal is over outgoing steps. The adjoint box quantifies over
incoming steps and has no rule here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModalReceipts

open HennessyMilner (Formula)
open IndexedOperational (logic allNext)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.OSLF.Framework.HennessyMilnerNativeTypes

universe u v

abbrev Question (Atom : Type u) := Formula Atom Unit

variable {S : GSLT.{0}} {Atom : Type u}

def either (p q : Question Atom) : Question Atom := .neg (.conj (.neg p) (.neg q))

def every (p : Question Atom) : Question Atom := .neg (.dia () (.neg p))

theorem either_iff (V : Atom → EquationPredicate S) (p q : Question Atom) (x : S.Term) :
    (logic V).sat (either p q) x ↔ (logic V).sat p x ∨ (logic V).sat q x := by
  simp only [either,HennessyMilner.System.sat]
  tauto

theorem every_iff (V : Atom → EquationPredicate S) (p : Question Atom) (x : S.Term) :
    (logic V).sat (every p) x ↔ allNext (formulaPredicate (logic V) p) x := by
  change (¬ ∃ y, S.Step x y ∧ ¬ (logic V).sat p y) ↔ ∀ y, S.Step x y → (logic V).sat p y
  simp

/-- Both the point and the subject of a literal live in the state space.
The literal tests equality up to the operational theory's equations. -/
def point (S : GSLT.{0}) (a : S.Term) : EquationPredicate S where
  val x := S.Equiv x a
  property := fun {_ _} h =>
    ⟨S.equations.iseqv.trans (S.equations.iseqv.symm h),S.equations.iseqv.trans h⟩

/-- A partial source of already checked atomic and step evidence. No
completeness requirement is imposed on the source of a single receipt. -/
structure Readings (S : GSLT.{0}) (Atom : Type u) where
  valuation : Atom → EquationPredicate S
  Literal : Atom → S.Term → Bool → Type v
  valid : ∀ {a : Atom} {x : S.Term} {b : Bool}, Literal a x b → (valuation a x ↔ b = true)
  Edge : S.Term → Type v
  target : {x : S.Term} → Edge x → S.Term
  checked : ∀ {x} (e : Edge x), S.Step x (target e)

variable (R : Readings.{u,v} S Atom) {x : S.Term}

/-- The semantic condition on a finite list of checked rows. Each
continuation is invariant by `System.sat_resp`, including nested tests. -/
def Covers (rows : List (R.Edge x)) : Prop :=
  ∀ y, S.Step x y → ∃ e ∈ rows, S.Equiv y (R.target e)

/-- A complete frontier can be presented by different representatives.
The receiving proof must discharge every enumerated target. Checking
conversion to an already justified row is enough, even for nested tests. -/
theorem covers_iff_frontier {targets : List S.Term} {rows : List (R.Edge x)}
    (sound : ∀ y ∈ targets, S.Step x y)
    (complete : ∀ y, S.Step x y → ∃ z ∈ targets, S.Equiv y z) :
    Covers R rows ↔ ∀ z ∈ targets, ∃ e ∈ rows, S.Equiv z (R.target e) := by
  constructor
  · exact fun cover z hit => cover z (sound z hit)
  · intro matched y step
    obtain ⟨z,hit,yz⟩ := complete y step
    obtain ⟨e,inside,ze⟩ := matched z hit
    exact ⟨e,inside,S.equations.iseqv.trans yz ze⟩

/-- Matching the exact target multiset of a complete enumeration suffices.
The replaying derivations may differ from the enumerator's derivations. -/
theorem covers_of_targets {targets : List S.Term} {rows : List (R.Edge x)}
    (complete : ∀ y, S.Step x y → y ∈ targets)
    (aligned : (rows.map R.target).Perm targets) : Covers R rows := by
  intro y h
  obtain ⟨e,inside,rfl⟩ := List.mem_map.mp (aligned.mem_iff.mpr (complete y h))
  exact ⟨e,inside,S.equations.iseqv.refl _⟩

/-- Conversely even the atomic point tests detect an omitted class.
An unfinished prefix alone cannot justify either universal success or
existential failure uniformly over continuations. -/
theorem covers_iff_points (rows : List (R.Edge x)) :
    Covers R rows ↔ ∀ y, (logic (point S)).sat (.dia () (.atom y)) x →
      ∃ e ∈ rows, (logic (point S)).sat (.atom y) (R.target e) := by
  constructor
  · rintro h y ⟨t,step,same⟩
    obtain ⟨e,hit,eq⟩ := h t step
    exact ⟨e,hit,S.equations.iseqv.trans (S.equations.iseqv.symm eq) same⟩
  · intro h y step
    obtain ⟨e,hit,eq⟩ := h y ⟨y,step,S.equations.iseqv.refl _⟩
    exact ⟨e,hit,S.equations.iseqv.symm eq⟩

/-- Proof data for the signed branches. A pending sibling is immaterial
to a refutation of a conjunction or a witness to an existential. -/
inductive Receipt : Question Atom → S.Term → Bool → Type (max u v)
  | top {x : S.Term} : Receipt .top x true
  | atom {a : Atom} {x : S.Term} {b : Bool} (proof : R.Literal a x b) : Receipt (.atom a) x b
  | both {p q : Question Atom} {x : S.Term} (left : Receipt p x true) (right : Receipt q x true) :
      Receipt (.conj p q) x true
  | left {p q : Question Atom} {x : S.Term} (proof : Receipt p x false) : Receipt (.conj p q) x false
  | right {p q : Question Atom} {x : S.Term} (proof : Receipt q x false) : Receipt (.conj p q) x false
  | flip {p : Question Atom} {x : S.Term} {b : Bool} (proof : Receipt p x b) : Receipt (.neg p) x (!b)
  | witness {p : Question Atom} {x : S.Term} (e : R.Edge x) (child : Receipt p (R.target e) true) :
      Receipt (.dia () p) x true
  | coverage {p : Question Atom} {x : S.Term} (rows : List (R.Edge x)) (closed : Covers R rows)
      (children : ∀ e ∈ rows, Receipt p (R.target e) false) :
      Receipt (.dia () p) x false

variable {R} {p q : Question Atom} {b : Bool}

namespace Receipt

def fromLeft (h : Receipt R p x true) : Receipt R (either p q) x true :=
  .flip (.left (.flip h))

def fromRight (h : Receipt R q x true) : Receipt R (either p q) x true :=
  .flip (.right (.flip h))

def neither (l : Receipt R p x false) (r : Receipt R q x false) :
    Receipt R (either p q) x false :=
  .flip (.both (.flip l) (.flip r))

def counterexample (e : R.Edge x) (h : Receipt R p (R.target e) false) :
    Receipt R (every p) x false :=
  .flip (.witness e (.flip h))

def all (rows : List (R.Edge x)) (closed : Covers R rows)
    (children : ∀ e ∈ rows, Receipt R p (R.target e) true) :
    Receipt R (every p) x true :=
  .flip (.coverage rows closed (fun e hit => .flip (children e hit)))

theorem sound (h : Receipt R p x b) : (logic R.valuation).sat p x ↔ b = true := by
  induction h with
  | top => exact iff_of_true trivial rfl
  | atom proof => exact R.valid proof
  | both _ _ l r => exact iff_of_true ⟨l.mpr rfl,r.mpr rfl⟩ rfl
  | left _ ih => exact iff_of_false (fun h => nomatch ih.mp h.1) (by decide)
  | right _ ih => exact iff_of_false (fun h => nomatch ih.mp h.2) (by decide)
  | flip _ ih => simp only [HennessyMilner.System.sat,ih]; simp
  | witness e _ ih => exact iff_of_true ⟨_,R.checked e,ih.mpr rfl⟩ rfl
  | @coverage p x rows closed _ ih =>
    refine iff_of_false ?_ (by decide)
    rintro ⟨y,step,yes⟩
    obtain ⟨e,hit,same⟩ := closed y step
    have no := (ih e hit).mp (((logic R.valuation).sat_resp p same).mp yes)
    contradiction

theorem native (h : Receipt R p x b) :
    (gsltOSLF S).satisfies (S := ()) x (formulaNativeType (logic R.valuation) p).pred ↔ b = true :=
  (satisfies_formulaNativeType_iff ..).trans h.sound

theorem consistent (yes : Receipt R p x true) (no : Receipt R p x false) : False := by
  have := no.sound.mp (yes.sound.mpr rfl)
  contradiction

end Receipt

/-- Local evidence for atomic decisions and actual steps. This is
independent of whether finite lists can exhaust the outgoing edges. -/
structure Supplied (R : Readings.{u,v} S Atom) : Prop where
  literal : ∀ a x b, (R.valuation a x ↔ b = true) → Nonempty (R.Literal a x b)
  step : ∀ x y, S.Step x y → ∃ e : R.Edge x, R.target e = y

/-- A semantic cover may initially contain non-successors. Discard them
and obtain actual edges for the remaining representatives. -/
theorem finite_iff (s : Supplied R) :
    (logic R.valuation).ImageFiniteModulo ↔ ∀ x, ∃ rows : List (R.Edge x), Covers R rows := by
  classical
  constructor
  · intro finite x
    obtain ⟨reps,small,hit⟩ := finite () x
    let used := {y | y ∈ reps ∧ S.Step x y}
    have fin : used.Finite := small.subset (fun _ h => h.1)
    let ys := fin.toFinset.toList
    have mem (y) : y ∈ ys ↔ y ∈ used := by simp [ys]
    have realize (y : {t // t ∈ ys}) := s.step x y.val ((mem _).mp y.property).2
    refine ⟨ys.attach.map (fun y => (realize y).choose),?_⟩
    intro y step
    obtain ⟨z,inside,eq⟩ := hit step
    let r : {t // t ∈ ys} := ⟨z,(mem _).mpr ⟨inside,S.rewrites_resp_right step eq⟩⟩
    exact ⟨(realize r).choose,List.mem_map.mpr ⟨r,List.mem_attach ..,rfl⟩,
      (realize r).choose_spec.symm ▸ eq⟩
  · intro sRows _ x
    obtain ⟨rows,closed⟩ := sRows x
    refine ⟨{y | y ∈ rows.map R.target},List.finite_toSet _,?_⟩
    intro y h
    obtain ⟨e,inside,eq⟩ := closed y h
    exact ⟨_,List.mem_map.mpr ⟨e,inside,rfl⟩,eq⟩

/-- Logical completeness. The only place finite branching enters is
the negative possibility branch. -/
theorem exists_iff (s : Supplied R) (finite : (logic R.valuation).ImageFiniteModulo) :
    Nonempty (Receipt R p x b) ↔ ((logic R.valuation).sat p x ↔ b = true) := by
  refine ⟨fun ⟨r⟩ => r.sound,?_⟩
  induction p generalizing x b with
  | top =>
    intro h
    obtain rfl := h.mp trivial
    exact ⟨.top⟩
  | atom a =>
    intro h
    obtain ⟨l⟩ := s.literal a x b h
    exact ⟨.atom l⟩
  | neg p ih =>
    intro h
    obtain ⟨r⟩ := ih (x := x) (b := !b) (by
      cases b <;> simp [HennessyMilner.System.sat] at h ⊢ <;> exact h)
    exact ⟨by simpa using Receipt.flip r⟩
  | conj p q left right =>
    intro h
    cases b
    · by_cases yes : (logic R.valuation).sat p x
      · obtain ⟨r⟩ := right (x := x) (b := false)
          (iff_of_false (fun hq => nomatch h.mp ⟨yes,hq⟩) (by decide))
        exact ⟨.right r⟩
      · obtain ⟨l⟩ := left (iff_of_false yes (show false ≠ true by decide))
        exact ⟨.left l⟩
    · obtain ⟨hp,hq⟩ := h.mpr rfl
      obtain ⟨l⟩ := left (x := x) (b := true) (iff_of_true hp rfl)
      obtain ⟨r⟩ := right (x := x) (b := true) (iff_of_true hq rfl)
      exact ⟨.both l r⟩
  | dia label p ih =>
    cases label
    intro h
    cases b
    · obtain ⟨rows,closed⟩ := (finite_iff s).mp finite x
      refine ⟨.coverage rows closed (fun e _ => Classical.choice ?_)⟩
      exact ih (iff_of_false (fun he => nomatch h.mp ⟨_,R.checked e,he⟩) (by decide))
    · obtain ⟨y,step,hp⟩ := h.mpr rfl
      obtain ⟨e,rfl⟩ := s.step x y step
      obtain ⟨r⟩ := ih (x := R.target e) (b := true) (iff_of_true hp rfl)
      exact ⟨.witness e r⟩

/-- This receipt format needs a finite cover even for the uniformly
false continuation. A partial producer must be free to leave it pending. -/
theorem all_signs_iff_finite (s : Supplied R) :
    (∀ p x b, ((logic R.valuation).sat p x ↔ b = true) → Nonempty (Receipt R p x b)) ↔
      (logic R.valuation).ImageFiniteModulo := by
  refine ⟨fun h => (finite_iff s).mpr ?_,fun fin _ _ _ => (exists_iff s fin).mpr⟩
  intro x
  obtain ⟨r⟩ := h (.dia () (.neg .top)) x false (by simp [HennessyMilner.System.sat])
  cases r with
  | coverage rows cover _ => exact ⟨rows,cover⟩

#print axioms all_signs_iff_finite
#print axioms Receipt.native
#print axioms covers_iff_points
#print axioms covers_iff_frontier

end Mettapedia.GSLT.Compilation.Correctness.ModalReceipts
