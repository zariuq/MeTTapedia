module

public import Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaAnswerEffects

/-!
# The prefix-closed region of search with an answer algebra

A trace is stationary when every answer boundary and exhaustion preserve
the supplied world, with each residual resumed at that same world. This
uses the existing stationarity predicate on the demand cursor.

The resulting fragment is closed under finite demands, sequencing and
choice. Right zero holds there. Any subclass closed under stopping at
each finite quota and satisfying right zero must lie in this fragment.
The stronger contract allowing edits between answers is a separate issue.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaStationarySearch

open Mettapedia.GSLT.Dynamics.AnswerEffects
open Mettapedia.Machines.ScopedCommit.Answers (Stationary)
open Mettapedia.Languages.MeTTa.PeTTa.LibTransform (Search Trace)
open PeTTaTransformDemand (encode select)
open PeTTaWorldSemantics.Search (pure append)
open PeTTaAnswerEffects (fail right_zero_iff)

variable {S A B : Type} {s : S}

def At (s : S) (t : Trace S A) : Prop := Stationary s (encode t)

def Stable (m : Search S A) : Prop := ∀ s, At s (m s)

@[simp] theorem at_done {w : S} : At s (Trace.done (α := A) w) ↔ w = s := by
  constructor
  · intro h
    cases (show Stationary s (.stop w : Mettapedia.Machines.ScopedCommit.Answers A S) from h)
    rfl
  · rintro rfl
    exact Stationary.stop

@[simp] theorem at_answer {a : A} {w : S} {k : Search S A} :
    At s (.answer a w k) ↔ w = s ∧ At s (k s) := by
  constructor
  · intro h
    unfold At at h
    rw [encode] at h
    cases h with
    | more rest => exact ⟨rfl,rest⟩
  · rintro ⟨rfl,h⟩
    exact Stationary.more h

theorem At.final {t : Trace S A} (h : At s t) : t.drain.2 = s := by
  rw [← PeTTaTransformDemand.observe_encode]
  exact Stationary.observe_world h

theorem At.append {t : Trace S A} {m : Search S A} (h : At s t) (k : At s (m s)) :
    At s (t.append m) := by
  induction t with
  | done w => obtain rfl := at_done.mp h; exact k
  | answer a w later ih =>
    obtain ⟨rfl,ok⟩ := at_answer.mp h
    exact at_answer.mpr ⟨rfl,ih _ ok⟩

theorem At.bind {t : Trace S A} (h : At s t) (f : A → Search S B)
    (k : ∀ a, At s (f a s)) : At s (t.bind f) := by
  induction t with
  | done w => exact at_done.mpr (at_done.mp h)
  | answer a w later ih =>
    obtain ⟨rfl,ok⟩ := at_answer.mp h
    rw [Trace.bind]
    exact (k a).append (ih _ ok)

theorem At.drain_bind {t : Trace S A} (h : At s t) (f : A → Search S B)
    (k : ∀ a, At s (f a s)) :
    (t.bind f).drain.1 = t.drain.1.flatMap (fun a => (f a s).drain.1) := by
  induction t with
  | done => rfl
  | answer a w later ih =>
    obtain ⟨rfl,ok⟩ := at_answer.mp h
    rw [Trace.bind,Trace.drain_append,Trace.drain_answer]
    simp only [List.flatMap_cons,(k a).final,ih _ ok]

/-- The selected prefix, ending the computation at quota. No call to
the producer is made at zero demand. -/
def cut : Nat → Search S A → Search S A
  | 0, _ => fail
  | n+1, m => fun w => match m w with
    | .done final => .done final
    | .answer a here later => .answer a here (cut n later)

theorem cut_drain (n : Nat) (m : Search S A) (s : S) :
    (cut n m s).drain = ((select n m s).1, (select n m s).2.1) := by
  induction n generalizing m s with
  | zero => rfl
  | succ n ih =>
    cases h : m s <;> simp only [cut,select,h,Trace.drain,ih]

theorem cut_stable (n : Nat) {m : Search S A} (h : Stable m) : Stable (cut n m) := by
  suffices ∀ (q : Search S A) (w : S), At w (q w) → At w (cut n q w) from
    fun w => this m w (h w)
  induction n with
  | zero => intro q w _; exact Stationary.stop
  | succ n ih =>
    intro q w ok
    cases v : q w with
    | done t => simp only [cut,v]; rw [v] at ok; exact ok
    | answer a t rest =>
      rw [v,at_answer] at ok
      simp only [cut,v]
      exact at_answer.mpr ⟨ok.1,ih _ _ ok.2⟩

theorem stable_iff (m : Search S A) :
    Stable m ↔ ∀ s n, (select n m s).2.1 = s := by
  constructor
  · intro h w n
    simpa only [cut_drain] using (cut_stable n h w).final
  · intro h w
    suffices ∀ t : Trace S A, (∀ n, (select (n+1) (fun _ => t) w).2.1 = w) → At w t from
      this (m w) (fun n => by simpa only [select] using h w (n+1))
    intro t
    induction t with
    | done v => intro all; exact at_done.mpr (all 0)
    | answer a v rest ih =>
      intro all
      have eq : v = w := all 0
      subst v
      exact at_answer.mpr ⟨rfl,ih w fun n => by
        simpa only [select] using all (n+1)⟩

/-- Exact right-zero criterion, including the consumer's choice of quota. -/
theorem quota_iff (m : Search S A) :
    (∀ n, (cut n m).bind (fun _ => fail) = (fail : Search S Unit)) ↔ Stable m := by
  simp only [right_zero_iff, cut_drain, stable_iff]
  exact forall_comm

theorem greatest (region : Set (Search S A))
    (prefixes : ∀ m ∈ region, ∀ n, cut n m ∈ region)
    (zero : ∀ m ∈ region, m.bind (fun _ => fail) = (fail : Search S Unit)) :
    region ⊆ {m | Stable m} :=
  fun m hm => (quota_iff m).mp fun n => zero _ (prefixes m hm n)

abbrev Query (S A : Type) := {m : Search S A // Stable m}

def value (x : A) : Query S A :=
  ⟨pure x,fun _ => Stationary.more Stationary.stop⟩

def none : Query S A :=
  ⟨fail,fun _ => Stationary.stop⟩

def choice (m n : Query S A) : Query S A :=
  ⟨append m.val n.val,fun w => (m.property w).append (n.property w)⟩

def next (m : Query S A) (f : A → Query S B) : Query S B :=
  ⟨m.val.bind (fun x => (f x).val),fun w =>
    (m.property w).bind _ fun x => (f x).property w⟩

/-- A genuine subalgebra, keeping the residual searches. Its carrier
consists of the PeTTa programs with the proved prefix property. -/
def effect (S : Type) : AnswerEffect where
  Carrier := Query S
  pure := value
  empty := none
  choice := choice
  bind := next
  pure_bind a f := Subtype.ext (PeTTaWorldSemantics.Search.pure_bind a (fun x => (f x).val))
  bind_pure m := Subtype.ext (PeTTaWorldSemantics.Search.bind_pure m.val)
  bind_assoc m f g :=
    Subtype.ext (PeTTaWorldSemantics.Search.bind_assoc m.val
      (fun a => (f a).val) (fun b => (g b).val))
  choice_assoc m n k := Subtype.ext <| funext fun w =>
    PeTTaWorldSemantics.Trace.append_assoc (m.val w) n.val k.val
  empty_choice _ := rfl
  choice_empty m := Subtype.ext <| funext fun w => PeTTaWorldSemantics.Trace.append_done (m.val w)
  empty_bind _ := rfl
  bind_empty m := Subtype.ext ((right_zero_iff m.val).mpr fun w => (m.property w).final)
  choice_bind m n f := Subtype.ext <| funext fun w =>
    PeTTaWorldSemantics.Trace.append_bind (m.val w) n.val (fun a => (f a).val)

/-- At a fixed world, draining to the list of answers respects all four
answer operations. In particular it preserves multiplicities and order. -/
def observe (w : S) : AnswerEffect.Morphism (effect S) listEffect where
  map m := (m.val w).drain.1
  map_pure _ := rfl
  map_empty := rfl
  map_choice m n := by
    change ((m.val w).append n.val).drain.1 = (m.val w).drain.1 ++ (n.val w).drain.1
    rw [Trace.drain_append,(m.property w).final]
  map_bind m f := (m.property w).drain_bind (fun a => (f a).val) (fun a => (f a).property w)

/-- A write visible at the first answer and undone by exhausting
the search. Observing only the end misses its effect. -/
def restore : Search Bool Bool :=
  fun w => .answer w (!w) (fun _ => .done w)

theorem final_only :
    restore.bind (fun _ => fail) = (fail : Search Bool Unit) ∧
      ¬ Stable restore ∧ (select 1 restore false).2.1 = true := by
  refine ⟨(right_zero_iff restore).mpr (fun _ => rfl),?_,rfl⟩
  intro h
  have wrong : true = false := (stable_iff restore).mp h false 1
  contradiction

/-- A state supplied by another computation can distinguish the
residuals of two stationary searches. -/
def onceRead : Search Bool Bool :=
  fun w => .answer w w (fun v => .answer w v .done)

def eachRead : Search Bool Bool :=
  fun w => .answer w w (fun v => .answer v v .done)

theorem consumer_edit :
    Stable onceRead ∧ Stable eachRead ∧
    (∀ s, (onceRead s).drain = (eachRead s).drain) ∧
    (((select 1 onceRead false).2.2 true).drain.1 = [false]) ∧
    (((select 1 eachRead false).2.2 true).drain.1 = [true]) :=
  ⟨fun _ => Stationary.more (Stationary.more Stationary.stop),
    fun _ => Stationary.more (Stationary.more Stationary.stop),fun _ => rfl,rfl,rfl⟩

end Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaStationarySearch
