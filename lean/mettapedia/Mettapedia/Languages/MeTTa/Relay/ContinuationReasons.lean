module

public import Mettapedia.Languages.MeTTa.Relay.JointAnswers
public import Mettapedia.Languages.MeTTa.Relay.ReasonsInWorlds

/-!
# What must a retained continuation remember?

The observer asks for a decided successful answer. Deciding the first
answer does not imply that every world can deliver it. Additional
observations are needed only among worlds that really deliver it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ReasonsInWorlds

open Handler AllResults

variable {Q A B : Type} {R : Q → Type} [DecidableEq Q] {w : ∀ q, R q}
    {s t : Finset Q} {law : Set (∀ q, R q)} {p : Program Q R A} {a : A}
    {k : A → Program Q R B} {b : B}

/-- The worlds that deliver this intermediate answer, with the
original observations still in force. -/
def delivered (law : Set (∀ q, R q)) (w : ∀ q, R q) (p : Program Q R A) (a : A)
    (s : Finset Q) : Set (∀ q, R q) :=
  {v | v ∈ law ∧ (∀ i ∈ s, v i = w i) ∧ Verdict.ok a ∈ observe (fixed v) p}

theorem Reason.delivers (h : Reason law w p a s) : (delivered law w p a s).Nonempty :=
  (worlds.mp h a).mpr rfl

theorem Reason.answer (h : Reason law w p a s) {x : A} {v : ∀ q, R q}
    (seen : v ∈ delivered law w p x s) : x = a :=
  (worlds.mp h x).mp ⟨v,seen⟩

/-- Conditioning the continuation is exact, even when the new
observations exclude the last successful world. -/
theorem Reason.delivery (h : Reason law w p a s) :
    delivered law w (continueWith k p) b (s ∪ t) =
      delivered (delivered law w p a s) w (k a) b t := by
  ext v
  constructor
  · rintro ⟨hv,agree,success⟩
    obtain ⟨x,first,last⟩ := (observe_continue_ok v p k b).mp success
    have old : v ∈ delivered law w p x s :=
      ⟨hv, fun i hi => agree i (Finset.mem_union.mpr (.inl hi)), first⟩
    obtain rfl := h.answer old
    exact ⟨old, fun i hi => agree i (Finset.mem_union.mpr (.inr hi)), last⟩
  rintro ⟨⟨hv,left,first⟩,right,last⟩
  exact ⟨hv, fun i hi => (Finset.mem_union.mp hi).elim (left i) (right i),
    (observe_continue_ok v p k b).mpr ⟨a,first,last⟩⟩

theorem reason_iff_delivered :
    Reason law w p a s ↔ ∀ x, (delivered law w p x s).Nonempty ↔ x = a :=
  worlds

/-- Precisely the *extra* support required for the final verdict. -/
theorem Reason.extra_iff (h : Reason law w p a s) :
    Reason law w (continueWith k p) b (s ∪ t) ↔
      Reason (delivered law w p a s) w (k a) b t := by
  rw [reason_iff_delivered, reason_iff_delivered]
  exact forall_congr' fun x => by rw [h.delivery]

/-- Separately sufficient observations compose if and only if there
is a single compatible witness. There is no totality premise. -/
theorem Reason.joint_iff (first : Reason law w p a s) (last : Reason law w (k a) b t) :
    Reason law w (continueWith k p) b (s ∪ t) ↔
      (delivered law w p a s ∩ delivered law w (k a) b t).Nonempty := by
  rw [first.extra_iff]
  constructor
  · intro h
    obtain ⟨v,hv,agree,answer⟩ := h.delivers
    exact ⟨v,hv,hv.1,agree,answer⟩
  rintro ⟨v,hv,_,agree,answer⟩
  apply reason_iff_delivered.mpr
  intro x
  constructor
  · rintro ⟨u,hu,rest,success⟩
    exact last.answer (v := u) ⟨hu.1,rest,success⟩
  rintro rfl
  exact ⟨v,hv,agree,answer⟩

namespace Gate

def world (v : Bool) : Unit → Bool := fun _ => v

def enter (bit : Bool) : Program Unit (fun _ => Bool) Bool :=
  .ask () fun x => if x = bit then .ret bit else .fail

theorem enters (bit : Bool) (v : Unit → Bool) (x : Bool) :
    Verdict.ok x ∈ observe (fixed v) (enter bit) ↔ v () = bit ∧ x = bit := by
  rw [enter,observe_fixed_ask]
  split <;> simp_all [observe]

theorem either (bit : Bool) : Reason Set.univ (world false) (enter bit) bit ∅ := by
  apply worlds.mpr
  intro x
  constructor
  · rintro ⟨v,_,_,ok⟩
    exact ((enters bit v x).mp ok).2
  intro h
  subst x
  exact ⟨world bit, Set.mem_univ _, by simp, (enters _ _ _).mpr ⟨rfl,rfl⟩⟩

/-- Each stage is decided on its own. There is no world in which
both can succeed, so the composite has no such reason. -/
theorem incompatible :
    Reason Set.univ (world false) (enter true) true ∅ ∧
    Reason Set.univ (world false) (enter false) false ∅ ∧
    ¬ Reason Set.univ (world false) (continueWith (fun _ => enter false) (enter true)) false ∅ := by
  refine ⟨either true, either false, ?_⟩
  have law := (either true).joint_iff (k := fun _ => enter false) (either false)
  rw [Finset.empty_union] at law
  rw [law]
  rintro ⟨v,left,right⟩
  have on := ((enters _ v _).mp left.2.2).1
  have off := ((enters _ v _).mp right.2.2).1
  exact Bool.noConfusion (on.symm.trans off)

def read : Program Unit (fun _ => Bool) Bool := .ask () .ret

theorem reads (v : Unit → Bool) (x : Bool) :
    Verdict.ok x ∈ observe (fixed v) read ↔ x = v () := by
  rw [read,observe_fixed_ask]
  simp [observe]

theorem unknown : ¬ Reason Set.univ (world false) read true ∅ := by
  intro h
  have wrong : false = true := h.answer (v := world false)
    ⟨Set.mem_univ _, by simp, (reads _ _).mpr rfl⟩
  contradiction

/-- Reaching the read implies the switch is on. The isolated read
is not decided, yet no additional observation is needed in sequence. -/
theorem conditional :
    ¬ Reason Set.univ (world false) read true ∅ ∧
    Reason Set.univ (world false) (continueWith (fun _ => read) (enter true)) true ∅ := by
  refine ⟨unknown, ?_⟩
  have law := (either true).extra_iff (k := fun _ => read) (b := true) (t := ∅)
  rw [Finset.empty_union] at law
  rw [law, reason_iff_delivered]
  intro x
  constructor
  · rintro ⟨v,hv,_,hit⟩
    exact ((reads v x).mp hit).trans (((enters true v true).mp hv.2.2).1)
  intro h
  subst x
  obtain ⟨v,hv⟩ := (either true).delivers
  exact ⟨v,hv, by simp, (reads _ _).mpr (((enters _ v _).mp hv.2.2).1.symm)⟩

def sameAs (b : Bool) : Program Unit (fun _ => Bool) Bool :=
  .ask () fun x => .ret (decide (x = b))

/-- The two reads agree without knowing the bit. Deciding the
final answer does not imply deciding the intermediate one. -/
theorem hidden :
    (∀ a, ¬ Reason Set.univ (world false) read a ∅) ∧
    Reason Set.univ (world false) (continueWith sameAs read) true ∅ := by
  constructor
  · intro a h
    have wrong : (!a) = a := h.answer (v := world (!a))
      ⟨Set.mem_univ _, by simp, (reads _ _).mpr rfl⟩
    cases a <;> contradiction
  apply worlds.mpr
  intro x
  have observed (v : Unit → Bool) :
      Verdict.ok x ∈ observe (fixed v) (continueWith sameAs read) ↔ x = true := by
    simp only [read,sameAs,continueWith,observe_fixed_ask]
    simp [observe]
  exact ⟨fun ⟨v,_,_,ok⟩ => (observed v).mp ok,
    fun hx => ⟨world false, Set.mem_univ _, by simp, (observed _).mpr hx⟩⟩

end Gate

end Mettapedia.Languages.MeTTa.Relay.ReasonsInWorlds
