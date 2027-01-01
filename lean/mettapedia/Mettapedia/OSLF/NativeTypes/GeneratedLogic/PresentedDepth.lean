module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.PresentedDescent

/-!
# A sufficient budget for local observations

One round per level of a finite spatial formula suffices whenever the
canonical forms list successors on the admitted domain. The proof uses
only those successors and the immediate presentations of a state. No
hypothesis about the size of the reachable process graph is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.PresentedDescent

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)

def each (eligible : Formula 0 → Bool) : Formulas 0 → Bool
  | .nil => true
  | .cons f fs => eligible f && each eligible fs

/-- Check the syntax independently of the state, including all arguments
of constructor tests at the same depth. -/
def eligible (domain : Pattern → Bool) (types : TypeExpr → Bool) (labels : StepLabel → Bool)
    (inner : Formula 0 → Bool) : Formula 0 → Bool
  | .top | .bot | .empty _ | .nonEmpty _ => true
  | .is t | .isNot t => domain t
  | .typed t | .untyped t => types t
  | .and f g | .or f g | .split _ f g | .everySplit _ f g => inner f && inner g
  | .single _ f | .everySingle _ f => inner f
  | .built _ fs | .everyBuilt _ fs => each inner fs
  | .possibly l f | .necessarily l f => l.admittedBy labels && inner f
  | _ => false

def within (domain : Pattern → Bool) (types : TypeExpr → Bool) (labels : StepLabel → Bool) :
    ℕ → Formula 0 → Bool
  | 0 => fun _ => false
  | n+1 => eligible domain types labels (within domain types labels n)

section Depth

variable (domain : Pattern → Bool) (types : TypeExpr → Bool) (labels : StepLabel → Bool)

mutual

/-- The sufficient budget, computed from syntax alone. Unsupported forms
are left to the other strategies, including closed-region search. -/
def depth? : Formula 0 → Option ℕ
  | .top | .bot | .empty _ | .nonEmpty _ => some 1
  | .is t | .isNot t => if domain t then some 1 else none
  | .typed t | .untyped t => if types t then some 1 else none
  | .and f g | .or f g | .split _ f g | .everySplit _ f g => do
      let a ← depth? f
      let b ← depth? g
      pure (max a b + 1)
  | .single _ f | .everySingle _ f => (depth? f).map Nat.succ
  | .built _ fs | .everyBuilt _ fs => (depths? fs).map Nat.succ
  | .possibly l f | .necessarily l f =>
      if l.admittedBy labels then (depth? f).map Nat.succ else none
  | _ => none

def depths? : Formulas 0 → Option ℕ
  | .nil => some 0
  | .cons f fs => do
    let a ← depth? f
    let b ← depths? fs
    pure (max a b)

end

private theorem all_iff (n : ℕ)
    (ih : ∀ f, within domain types labels n f = true ↔
      ∃ k, depth? domain types labels f = some k ∧ k ≤ n) :
    ∀ fs, each (within domain types labels n) fs = true ↔
      ∃ k, depths? domain types labels fs = some k ∧ k ≤ n
  | .nil => by simp [each,depths?]
  | .cons f fs => by
    rw [each, Bool.and_eq_true, ih, all_iff n ih fs, depths?]
    simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq]
    constructor
    · rintro ⟨⟨a,ha,la⟩,b,hb,lb⟩
      exact ⟨_,⟨a,ha,b,hb,rfl⟩,max_le la lb⟩
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,le⟩
      exact ⟨⟨a,ha,(max_le_iff.mp le).1⟩,b,hb,(max_le_iff.mp le).2⟩

theorem within_iff (n : ℕ) (f : Formula 0) :
    within domain types labels n f = true ↔
      ∃ k, depth? domain types labels f = some k ∧ k ≤ n := by
  induction n generalizing f with
  | zero =>
    cases f <;> simp [within,depth?,Option.bind_eq_some_iff,Option.map_eq_some_iff]
  | succ n ih =>
    cases f <;> simp only [within,eligible,Bool.and_eq_true,ih,all_iff domain types labels n ih,
      depth?,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.map_eq_some_iff,
      Option.some.injEq] <;> simp <;> grind

theorem within_mono {m n : ℕ} {f : Formula 0} (enough : within domain types labels m f = true)
    (more : m ≤ n) : within domain types labels n f = true := by
  obtain ⟨k,h,le⟩ := (within_iff domain types labels m f).mp enough
  exact (within_iff domain types labels n f).mpr ⟨k,h,le.trans more⟩

end Depth

namespace Test

variable {P Q : Prop} {α : Type}

def Settled (t : Test P) : Prop := ∃ b, t.result = some b

theorem transport_settled {t : Test P} {h : P ↔ Q} (done : t.Settled) :
    (t.transport h).Settled := done

theorem neg_settled {t : Test P} (done : t.Settled) : t.neg.Settled := by
  obtain ⟨b,h⟩ := done
  exact ⟨!b, by simp only [neg,h,Option.map_some]⟩

theorem both_settled {t : Test P} {u : Unit → Test Q} (left : t.Settled) (right : (u ()).Settled) :
    (t.both u).Settled := by
  obtain ⟨b,h⟩ := left
  cases b
  · exact ⟨false, by simp only [both,h]⟩
  · simpa only [Settled,both,h] using right

theorem either_settled {t : Test P} {u : Unit → Test Q} (left : t.Settled) (right : (u ()).Settled) :
    (t.either u).Settled :=
  transport_settled (neg_settled (both_settled (neg_settled left) (neg_settled right)))

theorem all_settled {T : α → Prop} {check : ∀ x, Test (T x)} {xs : List α}
    (done : ∀ x ∈ xs, (check x).Settled) : (Test.all T check xs).Settled := by
  induction xs with
  | nil => exact ⟨true,rfl⟩
  | cons x xs ih =>
    rw [Test.all]
    exact transport_settled (both_settled (done x (by simp)) (ih fun y h => done y (by simp [h])))

theorem some_settled {T : α → Prop} {check : ∀ x, Test (T x)} {xs : List α}
    (done : ∀ x ∈ xs, (check x).Settled) : (Test.someOf T check xs).Settled := by
  induction xs with
  | nil => exact ⟨false,rfl⟩
  | cons x xs ih =>
    rw [Test.someOf]
    exact transport_settled (either_settled (done x (by simp)) (ih fun y h => done y (by simp [h])))

end Test

variable {α : Type} {R T : α → Prop}

theorem Listing.exists_settled {l : Listing R T} {check : ∀ x, Test (T x)}
    (done : ∀ x ∈ l.items, (check x).Settled) : (l.existsTest check).Settled :=
  Test.transport_settled (Test.some_settled done)

theorem Listing.forall_settled {l : Listing R T} {check : ∀ x, Test (T x)}
    (done : ∀ x ∈ l.items, (check x).Settled) : (l.forallTest check).Settled :=
  Test.transport_settled (Test.all_settled done)

theorem anyOf_settled {xs : List (Option Bool)} (done : ∀ x ∈ xs, ∃ b, x = some b) :
    ∃ b, anyOf xs = some b := by
  unfold anyOf
  split
  · exact ⟨true,rfl⟩
  · rename_i negative
    have all : xs.all (· == some false) = true := by
      apply List.all_eq_true.mpr
      intro x mem
      obtain ⟨b,rfl⟩ := done x mem
      cases b
      · rfl
      · exact False.elim (negative (List.any_eq_true.mpr ⟨_,mem,by simp⟩))
    exact ⟨false,by rw [ite_eq_left all]⟩

theorem allOf_settled {xs : List (Option Bool)} (done : ∀ x ∈ xs, ∃ b, x = some b) :
    ∃ b, allOf xs = some b := by
  unfold allOf
  split
  · exact ⟨false,rfl⟩
  · rename_i negative
    have all : xs.all (· == some true) = true := by
      apply List.all_eq_true.mpr
      intro x mem
      obtain ⟨b,rfl⟩ := done x mem
      cases b
      · exact False.elim (negative (List.any_eq_true.mpr ⟨_,mem,by simp⟩))
      · rfl
    exact ⟨true,by rw [ite_eq_left all]⟩

variable {env : RelationEnv} {language : LanguageDef.Source} {reading : LanguageReading}
  {domain : Pattern → Bool} {test : Formula 0 → Bool}
  {d : Decider env language reading} {fuel : ℕ}

theorem arguments_settled (decides : ∀ {f t}, test f = true → domain t = true → (child d f t).Settled) :
    ∀ (fs : Formulas 0) (ps : List Pattern), each test fs = true → (∀ p ∈ ps, domain p = true) →
      (argsAll d fs ps).Settled ∧ (argsSome d fs ps).Settled
  | .nil, [], _, _ => ⟨⟨true,rfl⟩,⟨false,rfl⟩⟩
  | .nil, _ :: _, _, _ | .cons _ _, [], _, _ => ⟨⟨false,rfl⟩,⟨true,rfl⟩⟩
  | .cons f fs, p :: ps, admitted, good => by
    rw [each] at admitted
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp admitted
    have head := decides first (good p (by simp))
    have tail := arguments_settled decides fs ps rest (fun q mem => good q (by simp [mem]))
    rw [argsAll,argsSome]
    exact ⟨Test.both_settled head tail.1, Test.either_settled head tail.2⟩

variable (forms : CanonicalForms env language fuel)
    (rows : PresentationListing env language forms.canon forms.domain forms.reading)

/-- A finite successor listing, closed on the admitted domain at canonical
states. Soundness and completeness up to equations come from the forms. -/
def ListsSuccessors : Prop :=
  ∀ {l : StepLabel} {state : Pattern}, l.admittedBy forms.labels = true →
    forms.domain state = true → forms.canon state = state →
      ∃ next, (ownSuccessors forms).list l state = some next ∧ ∀ t ∈ next, forms.domain t = true

theorem atState_settled (lists : ListsSuccessors forms)
    {state : Pattern} (admitted : forms.domain state = true) (canonical : forms.canon state = state)
    {base : Decider env language forms.reading}
    (decides : ∀ {f t}, test f = true → forms.domain t = true → (child base f t).Settled)
    (formula : Formula 0) (supported : eligible forms.domain rows.types forms.labels test formula = true) :
    (atState forms.canonical rows admitted canonical (ownSuccessors forms) base formula).Settled := by
  have splitClosed {kind : CollType} {pair} (mem : pair ∈ rows.splits state kind) :
      forms.domain pair.1 = true ∧ forms.domain pair.2 = true := by
    obtain ⟨p,q,_,hp,hq,ep,eq⟩ := rows.sound admitted canonical mem
    rw [← ep, ← eq]
    exact ⟨forms.canonical.admitted_canon hp, forms.canonical.admitted_canon hq⟩
  have singleClosed {kind : CollType} {p} (mem : p ∈ rows.singles state kind) :
      forms.domain p = true := by
    obtain ⟨q,_,hq,rfl⟩ := rows.singles_sound admitted canonical mem
    exact forms.canonical.admitted_canon hq
  have builtClosed {head : String} {ps} (mem : ps ∈ rows.builds state head) :
      ∀ p ∈ ps, forms.domain p = true := by
    obtain ⟨xs,_,good,rfl⟩ := rows.builds_sound admitted canonical mem
    intro p listed
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp listed
    exact forms.canonical.admitted_canon (good x hx)
  cases formula <;> simp only [eligible, Bool.and_eq_true, Bool.false_eq_true] at supported <;>
    delta atState <;> dsimp only
  case top => exact ⟨true,rfl⟩
  case bot => exact ⟨false,rfl⟩
  case and =>
    exact Test.both_settled (decides supported.1 admitted) (decides supported.2 admitted)
  case or =>
    exact Test.either_settled (decides supported.1 admitted) (decides supported.2 admitted)
  case possibly l f =>
    obtain ⟨next,h,closed⟩ := lists supported.1 admitted canonical
    simp only [Test.Settled,modalEvalAt,h]
    apply anyOf_settled
    intro x hx
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hx
    exact decides supported.2 (closed t mem)
  case necessarily l f =>
    obtain ⟨next,h,closed⟩ := lists supported.1 admitted canonical
    simp only [Test.Settled,modalEvalAt,h]
    apply allOf_settled
    intro x hx
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hx
    exact decides supported.2 (closed t mem)
  case built head fs =>
    apply Listing.exists_settled
    intro ps mem
    exact (arguments_settled decides fs ps supported (builtClosed mem)).1
  case everyBuilt head fs =>
    apply Listing.forall_settled
    intro ps mem
    exact (arguments_settled decides fs ps supported (builtClosed mem)).2
  case split =>
    apply Test.transport_settled
    apply Listing.exists_settled
    intro pair mem
    have good := splitClosed mem
    exact Test.both_settled (decides supported.1 good.1) (decides supported.2 good.2)
  case everySplit =>
    apply Test.transport_settled
    apply Listing.forall_settled
    intro pair mem
    have good := splitClosed mem
    exact Test.either_settled (decides supported.1 good.1) (decides supported.2 good.2)
  case empty => exact ⟨_,rfl⟩
  case nonEmpty => exact ⟨_,rfl⟩
  case single =>
    apply Listing.exists_settled
    intro p mem
    exact decides supported (singleClosed mem)
  case everySingle =>
    apply Listing.forall_settled
    intro p mem
    exact decides supported (singleClosed mem)
  case typed =>
    erw [dite_eq_left supported]
    exact ⟨_,rfl⟩
  case untyped =>
    erw [dite_eq_left supported]
    exact ⟨_,rfl⟩
  case is =>
    simp only [Test.Settled,child,namedDecider,admitted,supported,Bool.and_self]
    exact ⟨_,rfl⟩
  case isNot =>
    simp only [Test.Settled,child,namedDecider,admitted,supported,Bool.and_self]
    exact ⟨_,rfl⟩

theorem bounded_settled (lists : ListsSuccessors forms) (budget : ℕ) {f : Formula 0} {state : Pattern}
    (supported : within forms.domain rows.types forms.labels budget f = true)
    (admitted : forms.domain state = true) :
    ∃ b, (bounded forms rows budget).decide f state = some b := by
  induction budget generalizing f state with
  | zero => contradiction
  | succ n ih =>
    rw [within] at supported
    simp only [bounded,layer,dite_eq_left admitted]
    exact atState_settled forms rows lists (forms.canonical.admitted_canon admitted)
      (forms.canonical.idempotent admitted) (fun support good => ih support good) f supported

/-- At every budget covering the formula, either truth or falsity is established. -/
theorem decider_complete (lists : ListsSuccessors forms) (budget : ℕ) {f : Formula 0} {state : Pattern}
    (supported : within forms.domain rows.types forms.labels budget f = true)
    (admitted : forms.domain state = true) :
    ∃ b, (decider forms rows budget).decide f state = some b ∧
      (holds env language forms.reading f state ↔ b = true) := by
  obtain ⟨b,h⟩ := bounded_settled forms rows lists budget supported admitted
  exact ⟨b,by simp only [decider, Decider.orElse,h,Option.orElse_some], (bounded forms rows budget).exact h⟩

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.PresentedDescent
