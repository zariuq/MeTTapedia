module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.LateArguments
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.CheckingAlgorithm

/-!
# Seeing a product without normalizing its fields

A function type may be hidden behind arguments, projections and local
definitions. Focus on the eliminator's subject. When a product appears
at the root, stop, retaining both written fields. The list of slots
opened on the way is an exact requirement under hiding.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ProductExposure

open Mettapedia.TypeTheory.UniverseLevel
open ScopedPrefix

variable {H : Type} {n m : Nat}

inductive Frame (H : Type) (n : Nat) where
  | apply : ATm H n → Frame H n
  | inspectedBy : ATm H n → Frame H n
  | first
  | second

abbrev Focus (H : Type) (n : Nat) := ATm H n × List (Frame H n)
abbrev Product (H : Type) (n : Nat) := ATm H n × ATm H (n+1)

def plug : ATm H n → List (Frame H n) → ATm H n
  | t, [] => t
  | t, .apply x :: fs => plug (.app t x) fs
  | t, .inspectedBy f :: fs => plug (.app f t) fs
  | t, .first :: fs => plug (.fst t) fs
  | t, .second :: fs => plug (.snd t) fs

/-- A presentation may focus another eliminator or fire its root rule.
It does not have access to the reader's local definition table. -/
abbrev Plan (H : Type) (n : Nat) := Focus H n → Option (Focus H n)

def source (p : Focus H n) := (plug p.1 p.2).erase

def Licensed (R : Rules H) (plan : Plan H n) :=
  ∀ p q, plan p = some q → source p = source q ∨
    StepCore R.computation R.headEq (source p) (source q)

variable {plan : Plan H n}

def inspect : Focus H n → Option (Product H n)
  | (.pi A B, []) => some (A,B)
  | _ => none

def reads : Focus H n → List (Fin n)
  | (.var i, _) => [i]
  | _ => []

def next (plan : Plan H n) (d : Table H n) : Focus H n → Option (Focus H n)
  | (.var i, fs) => (d i).map (·, fs)
  | (.app t x, fs) => some (t, .apply x :: fs)
  | (.fst t, fs) => some (t, .first :: fs)
  | (.snd t, fs) => some (t, .second :: fs)
  | (.lamBare b, .apply x :: fs) | (.lamTyped _ b, .apply x :: fs) =>
      some (ATm.inst0 x b, fs)
  | (.pair a _, .first :: fs) => some (a,fs)
  | (.pair _ b, .second :: fs) => some (b,fs)
  | p => plan p

def walk (plan : Plan H n) (d : Table H n) : Nat → Focus H n → Option (List (Fin n) × Product H n)
  | 0, _ => none
  | k+1, p =>
    match inspect p with
    | some ab => some ([],ab)
    | none => do
      let q ← next plan d p
      let (is,ab) ← walk plan d k q
      return (reads p ++ is,ab)

def expose (plan : Plan H n) (d : Table H n) (k : Nat) : LateArguments.Exposure H n :=
  fun T => (walk plan d k (T,[])).map Prod.snd

variable {d e : Table H n} {k : Nat} {p q : Focus H n} {is : List (Fin n)}
    {ab : Product H n}

theorem next_reads (h : next plan d p = some q) :
    ∀ i ∈ reads p, (d i).isSome := by
  obtain ⟨t,fs⟩ := p
  cases t <;> simp [reads]
  simp [next] at h
  obtain ⟨x,yes,_⟩ := h
  simp [yes]

theorem next_move (h : next plan d p = some q) (agree : Matches d e (reads p)) :
    next plan e p = some q := by
  obtain ⟨t,fs⟩ := p
  cases t <;> try exact h
  · rename_i i
    simp only [next, Option.map_eq_some_iff] at h
    obtain ⟨x,yes,rfl⟩ := h
    simp [next,agree i (by simp [reads]) x yes]
  all_goals
    cases fs with
    | nil => exact h
    | cons f _ => cases f <;> exact h

theorem walk_move (h : walk plan d k p = some (is,ab)) :
    (∀ i ∈ is, (d i).isSome) ∧
    ∀ {e}, Matches d e is → ∀ extra, walk plan e (k+extra) p = some (is,ab) := by
  induction k generalizing p is with
  | zero => simp [walk] at h
  | succ k ih =>
    rw [walk] at h
    cases done : inspect p with
    | some answer =>
      rw [done] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨by simp,fun _ _ => by simp [Nat.succ_add,walk,done]⟩
    | none =>
      simp only [done,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨q,hop,⟨js,cd⟩,rest,rfl,rfl⟩ := h
      obtain ⟨there,move⟩ := ih rest
      refine ⟨fun i hi => (List.mem_append.mp hi).elim (next_reads hop i) (there i), ?_⟩
      intro e same extra
      have step := next_move (e := e) hop fun i hi => same i (List.mem_append_left _ hi)
      have tail := move (e := e) (fun i hi => same i (List.mem_append_right _ hi)) extra
      simp [Nat.succ_add,walk,done,step,tail]

/-- No additional fuel or different proposed product can compensate
for an unavailable definition along this path. -/
theorem restrict_iff (h : walk plan d k p = some (is,ab)) (keep : Fin n → Bool) :
    (∃ j, (walk plan (restrict d keep) j p).isSome) ↔ ∀ i ∈ is, keep i = true := by
  constructor
  · rintro ⟨j,ok⟩
    obtain ⟨⟨js,cd⟩,done⟩ := Option.isSome_iff_exists.mp ok
    have old := (walk_move done).2 (e := d) (fun i _ z atSlot => by
      unfold restrict at atSlot
      split at atSlot <;> first | assumption | contradiction) k
    have more := (walk_move h).2 (e := d) (fun _ _ _ a => a) j
    rw [Nat.add_comm] at old
    have same := (Prod.mk.inj (Option.some.inj (old.symm.trans more))).1
    intro i hi
    have used := (walk_move done).1 i (same.symm ▸ hi)
    cases eq : keep i <;> simp [restrict,eq] at used ⊢
  · intro yes
    have all := (walk_move h).2 (e := restrict d keep)
      (fun i hi z atSlot => by simpa [restrict,yes i hi] using atSlot) 0
    exact ⟨_,Option.isSome_iff_exists.mpr ⟨_,all⟩⟩

variable {σ : Sub H n m} {R : Rules H} {a b : ATm H n}

theorem under_frames (fs : List (Frame H n))
    (red : StepCore R.computation R.headEq (subst σ a.erase) (subst σ b.erase)) :
    StepCore R.computation R.headEq (subst σ (plug a fs).erase)
      (subst σ (plug b fs).erase) := by
  induction fs generalizing a b with
  | nil => exact red
  | cons f fs ih =>
    cases f with
    | apply x => exact ih (a := .app a x) (b := .app b x) (.congAppFun red)
    | inspectedBy f => exact ih (a := .app f a) (b := .app f b) (.congAppArg red)
    | first => exact ih (a := .fst a) (b := .fst b) (.congFst red)
    | second => exact ih (a := .snd a) (b := .snd b) (.congSnd red)

theorem plug_eq (fs : List (Frame H n))
    (eq : subst σ a.erase = subst σ b.erase) :
    subst σ (plug a fs).erase = subst σ (plug b fs).erase := by
  induction fs generalizing a b with
  | nil => exact eq
  | cons f fs ih =>
    cases f with
    | apply x => exact ih (a := .app a x) (b := .app b x) (congrArg (Tm.app · _) eq)
    | inspectedBy f => exact ih (a := .app f a) (b := .app f b) (congrArg (Tm.app _) eq)
    | first => exact ih (a := .fst a) (b := .fst b) (congrArg Tm.fst eq)
    | second => exact ih (a := .snd a) (b := .snd b) (congrArg Tm.snd eq)

def meaning (σ : Sub H n m) (p : Focus H n) :=
  subst σ (plug p.1 p.2).erase

theorem next_sound (license : Licensed R plan) (h : next plan d p = some q) (env : Realizes d σ (reads p)) :
    Reduces R (meaning σ p) (meaning σ q) := by
  fun_cases next plan d p <;> simp [next] at h
  all_goals try subst q; exact .refl
  · rename_i i fs
    obtain ⟨x,yes,rfl⟩ := h
    have eq := plug_eq (a := .var i) (b := x) (σ := σ) fs
      (env i (by simp [reads]) x yes)
    simp only [meaning, eq]
    exact .refl
  case case9 =>
    rcases license _ _ h with eq | step
    · change Reduces R (subst σ (source _)) (subst σ (source _))
      rw [eq]
    · exact Relation.ReflTransGen.single (step.substitute σ)
  all_goals subst q
  · rename_i b x fs
    apply Relation.ReflTransGen.single
    apply under_frames (a := .app (.lamBare b) x) (b := ATm.inst0 x b) (σ := σ) fs
    rw [ATm.erase_inst0,subst_inst0]
    exact .betaPi _ _
  · rename_i A b x fs
    apply Relation.ReflTransGen.single
    apply under_frames (a := .app (.lamTyped A b) x) (b := ATm.inst0 x b) (σ := σ) fs
    rw [ATm.erase_inst0,subst_inst0]
    exact .betaPi _ _
  · rename_i a b fs
    exact Relation.ReflTransGen.single (under_frames
      (a := .fst (.pair a b)) (b := a) (σ := σ) fs (.betaSigmaFst _ _))
  · rename_i a b fs
    exact Relation.ReflTransGen.single (under_frames
      (a := .snd (.pair a b)) (b := b) (σ := σ) fs (.betaSigmaSnd _ _))

/-- Focusing on an argument or a projection changes no term.
Opening a slot changes no interpretation. Actual computation is a
typed calculus reduction, even underneath all pending eliminators. -/
theorem reduces (license : Licensed R plan) (h : walk plan d k p = some (is,ab)) (env : Realizes d σ is) :
    Reduces R (meaning σ p) (subst σ (ATm.pi ab.1 ab.2).erase) := by
  induction k generalizing p is with
  | zero => simp [walk] at h
  | succ k ih =>
    rw [walk] at h
    cases done : inspect p with
    | some answer =>
      rw [done] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      fun_cases inspect p <;> simp [inspect] at done
      subst answer
      exact .refl
    | none =>
      simp only [done,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨q,hop,⟨js,cd⟩,rest,rfl,rfl⟩ := h
      exact (next_sound license hop fun i hi => env i (List.mem_append_left _ hi)).trans
        (ih rest fun i hi => env i (List.mem_append_right _ hi))

theorem sound {L : Type} [LevelOrder L] {S : Setting H L} {Γ : Ctx H m}
    (facts : FormFacts S.R S.roles) (roots : RootPreserving S.R) (heads : HeadPreserving S.R)
    (formed : CtxFormed S.R Γ) (license : Licensed S.R plan)
    (env : ∀ i t, d i = some t → σ i = subst σ t.erase) :
    LateArguments.Exposes S.R Γ σ (expose plan d k) := by
  intro T A B peek well
  obtain ⟨⟨is,ab⟩,path,rfl⟩ := Option.map_eq_some_iff.mp peek
  apply Reduces.typeEq facts roots heads formed _ well
  exact reduces license path fun i _ => env i

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ProductExposure
