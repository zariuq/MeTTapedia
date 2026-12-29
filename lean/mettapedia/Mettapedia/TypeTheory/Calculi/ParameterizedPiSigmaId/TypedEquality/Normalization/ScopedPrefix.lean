module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.AppliedSpine

/-!
# A prefix in a partially transparent declaration context

Only a head needed for a requested beta step may open a slot. The
read list records occurrences in order. A set of available equations
is sufficient for the operational part exactly when it contains every
such slot. Admission of those equations is a separate obligation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ScopedPrefix

open WrittenPrefix (spine)
open Mettapedia.TypeTheory.UniverseLevel

variable {H : Type} {n m : Nat}

abbrev Table (H : Type) (n : Nat) := Fin n → Option (ATm H n)

inductive Open (d : Table H n) : ATm H n → List (Fin n) → ATm H (n+1) → Prop where
  | bare (b) : Open d (.lamBare b) [] b
  | written (A b) : Open d (.lamTyped A b) [] b
  | slot {i t is b} : d i = some t → Open d t is b → Open d (.var i) (i::is) b

inductive Run (d : Table H n) : ATm H n → List (ATm H n) →
    List (Fin n) → ATm H n → Prop where
  | stop (f) : Run d f [] [] f
  | use {f a xs b is js result} : Open d f is b →
      Run d (ATm.inst0 a b) xs js result → Run d f (a :: xs) (is ++ js) result

variable {d e : Table H n} {f t u v : ATm H n} {b c : ATm H (n+1)}
    {xs ys : List (ATm H n)} {is js : List (Fin n)}

theorem Open.unique (one : Open d f is b) (two : Open d f js c) :
    is = js ∧ b = c := by
  induction one generalizing js c with
  | bare => cases two; exact ⟨rfl,rfl⟩
  | written => cases two; exact ⟨rfl,rfl⟩
  | slot seen _ ih =>
    cases two with
    | slot second next =>
      obtain rfl := Option.some.inj (seen.symm.trans second)
      obtain ⟨rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl⟩

theorem Run.unique (one : Run d f xs is u) (two : Run d f xs js v) :
    is = js ∧ u = v := by
  induction one generalizing js v with
  | stop => cases two; exact ⟨rfl,rfl⟩
  | use step _ ih =>
    cases two with
    | use other next =>
      obtain ⟨rfl,rfl⟩ := step.unique other
      obtain ⟨rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl⟩

def Matches (d e : Table H n) (is : List (Fin n)) :=
  ∀ i ∈ is, ∀ rhs, d i = some rhs → e i = some rhs

theorem Open.move (step : Open d f is b) (agree : Matches d e is) :
    Open e f is b := by
  induction step with
  | bare => exact .bare _
  | written => exact .written _ _
  | slot seen _ ih =>
    exact .slot (agree _ List.mem_cons_self _ seen)
      (ih fun i hi => agree i (List.mem_cons_of_mem _ hi))

theorem Run.move (path : Run d f xs is u) (agree : Matches d e is) :
    Run e f xs is u := by
  induction path with
  | stop => exact .stop _
  | use step _ ih =>
    exact .use (step.move fun i hi => agree i (List.mem_append_left _ hi))
      (ih fun i hi => agree i (List.mem_append_right _ hi))

theorem Open.read (step : Open d f is b) : ∀ i ∈ is, (d i).isSome := by
  induction step with
  | bare | written => simp
  | slot seen _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | rest
    · simp [seen]
    exact ih i rest

theorem Run.read (path : Run d f xs is u) : ∀ i ∈ is, (d i).isSome := by
  induction path with
  | stop => simp
  | use step _ ih =>
    intro i hi
    exact (List.mem_append.mp hi).elim (step.read i) (ih i)

def restrict (d : Table H n) (keep : Fin n → Bool) : Table H n :=
  fun i => if keep i then d i else none

/-- This lower bound does not require the reader to care which
residual it receives. Under hiding, even finishing the cut requires
exactly the operations the unrestricted run actually consulted. -/
theorem Run.restrict_iff (path : Run d f xs is u) (keep : Fin n → Bool) :
    (∃ ks w, Run (restrict d keep) f xs ks w) ↔ ∀ i ∈ is, keep i = true := by
  constructor
  · rintro ⟨ks,w,other⟩
    have old : Run d f xs ks w := other.move (by
      intro i _ z atSlot
      unfold restrict at atSlot
      split at atSlot <;> first | assumption | contradiction)
    obtain ⟨rfl,rfl⟩ := path.unique old
    intro i hi
    have present := other.read i hi
    unfold restrict at present
    split at present
    · assumption
    contradiction
  intro enough
  exact ⟨_,_,path.move fun i hi z saved => by simpa [restrict,enough i hi] using saved⟩

theorem Run.append (one : Run d f xs is u) (two : Run d u ys js v) :
    Run d f (xs ++ ys) (is ++ js) v := by
  induction one with
  | stop => exact two
  | use step _ ih =>
    rw [List.append_assoc]
    exact .use step (ih two)

def Realizes (d : Table H n) (σ : Sub H n m) (is : List (Fin n)) :=
  ∀ i ∈ is, ∀ rhs, d i = some rhs → σ i = subst σ rhs.erase

theorem Open.realize {σ : Sub H n m} (step : Open d f is b)
    (env : Realizes d σ is) :
    subst σ f.erase = .lam (subst (liftSub σ) b.erase) := by
  induction step with
  | bare | written => rfl
  | slot seen _ ih =>
    exact (env _ List.mem_cons_self _ seen).trans
      (ih fun i hi => env i (List.mem_cons_of_mem _ hi))

/-- An alias chain resolves by the recipient's assignment, without
taking a beta step. An actual supplied argument takes one beta step,
including under all remaining applications. -/
theorem Open.beta {σ : Sub H n m} (step : Open d f is b)
    (env : Realizes d σ is) (R : Rules H) (a : ATm H n) :
    StepCore R.computation R.headEq (subst σ (ATm.app f a).erase)
        (subst σ (ATm.inst0 a b).erase) := by
  rw [ATm.erase, subst, step.realize env, ATm.erase_inst0, subst_inst0]
  exact .betaPi _ _

theorem under_suffix {R : Rules H} {σ : Sub H n m}
    (move : StepCore R.computation R.headEq (subst σ f.erase) (subst σ u.erase))
    (args : List (ATm H n)) :
    StepCore R.computation R.headEq (subst σ (spine f args).erase)
        (subst σ (spine u args).erase) := by
  induction args generalizing f u with
  | nil => exact move
  | cons a rest ih =>
    exact ih (f := .app f a) (u := .app u a) (.congAppFun move)

theorem Run.steps {σ : Sub H n m} (path : Run d f xs is u)
    (env : Realizes d σ is) (R : Rules H) (later : List (ATm H n)) :
    Reduces R (subst σ (spine f (xs ++ later)).erase)
      (subst σ (spine u later).erase) := by
  induction path with
  | stop => exact .refl
  | @use f a xs b first rest result step _ ih =>
    have now : Realizes d σ first := fun i hi => env i (List.mem_append_left _ hi)
    have next : Realizes d σ rest := fun i hi => env i (List.mem_append_right _ hi)
    have beta := under_suffix (R := R) (step.beta now R a) (xs ++ later)
    exact (Relation.ReflTransGen.single beta).trans (ih next)

theorem Run.typed {L : Type} [LevelOrder L] {S : Setting H L}
    (facts : FormFacts S.R S.roles) (roots : RootPreserving S.R) (heads : HeadPreserving S.R)
    {σ : Sub H n m} {Γ : Ctx H m} {T : Tm H m}
    (formed : CtxFormed S.R Γ) (path : Run d f xs is u) (env : Realizes d σ is)
    (source : Typed S.R Γ (subst σ (spine f (xs ++ ys)).erase) T) :
    Typed S.R Γ (subst σ (spine u ys).erase) T ∧
    Equal S.R Γ (subst σ (spine f (xs ++ ys)).erase)
      (subst σ (spine u ys).erase) T :=
  Reduces.preserve facts roots heads formed (path.steps env S.R ys) source

variable {ρ : Ren n m} {next : Table H m}

def Kept (d : Table H n) (next : Table H m) (ρ : Ren n m) (is : List (Fin n)) :=
  ∀ i ∈ is, ∀ rhs, d i = some rhs → next (ρ i) = some (ATm.rename ρ rhs)

theorem Open.rename (step : Open d f is b) (agree : Kept d next ρ is) :
    Open next (ATm.rename ρ f) (is.map ρ) (ATm.rename (liftRen ρ) b) := by
  induction step with
  | bare => exact .bare _
  | written => exact .written _ _
  | slot seen _ ih =>
    exact .slot (agree _ List.mem_cons_self _ seen)
      (ih fun i hi => agree i (List.mem_cons_of_mem _ hi))

theorem open_rename (ρ : Ren n m) (a : ATm H n) (b : ATm H (n+1)) :
    ATm.rename ρ (ATm.inst0 a b) =
      ATm.inst0 (ATm.rename ρ a) (ATm.rename (liftRen ρ) b) :=
  WrittenPrefix.rename ρ (.lamBare b) [a]

theorem Run.rename (path : Run d f xs is u) (agree : Kept d next ρ is) :
    Run next (ATm.rename ρ f) (xs.map (ATm.rename ρ))
      (is.map ρ) (ATm.rename ρ u) := by
  induction path with
  | stop => exact .stop _
  | @use f a xs b first rest result step _ ih =>
    have later := ih fun i hi => agree i (List.mem_append_right _ hi)
    rw [open_rename] at later
    rw [List.map_cons, List.map_append]
    exact .use (step.rename fun i hi => agree i (List.mem_append_left _ hi)) later

/-- The suffix is not consulted. The operator already computed by
the prefix may itself become the next name to open. -/
theorem Run.split (path : Run d f (xs ++ ys) is u) :
    ∃ h left right, is = left ++ right ∧ Run d f xs left h ∧ Run d h ys right u := by
  induction xs generalizing f is with
  | nil => exact ⟨f,[],is,rfl,.stop f,path⟩
  | cons a xs ih =>
    cases path with
    | @use _ _ _ _ seen rest _ step more =>
      obtain ⟨h,left,right,rfl,earlier,later⟩ := ih more
      exact ⟨h,_,_,List.append_assoc .. |>.symm,.use step earlier,later⟩

theorem Run.prefix (first : Run d f xs is u) (both : Run d f (xs ++ ys) js v) :
    ∃ later, js = is ++ later ∧ Run d u ys later v := by
  obtain ⟨h,a,b,cut,early,late⟩ := both.split
  obtain ⟨rfl,rfl⟩ := first.unique early
  exact ⟨b,cut,late⟩

/-- The derivation is read outside-in. In contrast, Run computes
from the head outwards, retaining the ordered sequence of reads. -/
inductive Peel (d : Table H n) : ATm H n → Nat → ATm H n → Prop where
  | start (x) : Peel d x 0 x
  | next {h k r body reads} (a) : Peel d h k r → Open d r reads body →
      Peel d (.app h a) (k+1) (ATm.inst0 a body)

theorem peel_iff : Peel d (spine f xs) xs.length u ↔ ∃ trace, Run d f xs trace u := by
  induction xs using List.reverseRecOn generalizing u with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨_, .stop _⟩
    rintro ⟨_,h⟩
    cases h
    exact .start _
  | append_singleton before a ih =>
    have snoc : spine f (before ++ [a]) = .app (spine f before) a := by simp [spine]
    rw [snoc,List.length_append,List.length_singleton]
    constructor
    · intro h
      cases h with
      | next x prev last =>
        obtain ⟨reads,given⟩ := ih.mp prev
        exact ⟨_, given.append (.use last (.stop _))⟩
    rintro ⟨_,path⟩
    obtain ⟨r,left,right,_,first,last⟩ := path.split
    cases last with
    | use step done =>
      cases done
      exact .next _ (ih.mpr ⟨left,first⟩) step

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ScopedPrefix
