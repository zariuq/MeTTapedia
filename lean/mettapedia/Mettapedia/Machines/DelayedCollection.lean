module

public import Mettapedia.Machines.DelayedSupport

/-!
# Collection at any suspended head state

Related closures make exactly corresponding moves. This includes
opening a lambda on a saved argument, looking up a slot and following
a definition supplied by the ambient service. Hence collection at a
suspension preserves future reads, residual readback, refusal and the
number of transitions charged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.Support

open ReadOnlyQuery

variable {α Key : Type} [SizeOf α] {L : Language α} {S : Support L}
    {a b : State α} {e : α} {xs ys : List (Closure α)}

private theorem enter {l r : Closure α} {body : α}
    (size : xs.length = ys.length)
    (outer : ∀ i, S.reads e i → ∀ (a : i < xs.length) (b : i < ys.length), S.Related xs[i] ys[i])
    (closed : S.Related l r) (under : ∀ i, S.reads body (i+1) → S.reads e i) :
    S.Related (.save body (l::xs)) (.save body (r::ys)) := by
  refine .save (by simp [size]) ?_
  intro i used first second
  cases i with
  | zero => exact closed
  | succ i =>
    rw [List.getElem_cons_succ,List.getElem_cons_succ]
    exact outer i (under i used) _ _

theorem Paired.step (h : S.Paired a b) :
    Option.Rel S.Paired (Delayed.step L.view a) (Delayed.step L.view b) := by
  obtain ⟨f,input⟩ := a
  obtain ⟨g,output⟩ := b
  obtain ⟨focus,stack⟩ := h
  change S.Related f g at focus
  change List.Forall₂ S.Related input output at stack
  cases focus with
  | @save e xs ys size outer =>
    rw [Delayed.step,Delayed.step]
    cases shape : L.view e with
    | app f x =>
      exact .some ⟨.save size (fun i used => outer i (S.fn shape used)),
        .cons (.save size (fun i used => outer i (S.arg shape used))) stack⟩
    | var i =>
      by_cases existsSlot : i < xs.length
      · have also : i < ys.length := by omega
        simp only [List.getElem?_eq_getElem existsSlot,List.getElem?_eq_getElem also,Option.map_some]
        exact .some ⟨outer i (S.var shape) existsSlot also,stack⟩
      · simp only [List.getElem?_eq_none (by omega : xs.length ≤ i),
          List.getElem?_eq_none (by omega : ys.length ≤ i),Option.map_none]
        exact .none
    | lam body =>
      cases stack with
      | nil => exact .none
      | cons coupled rest => exact .some ⟨enter size outer coupled (fun _ => S.binder shape),rest⟩
    | letE val body =>
      have saved : S.Related (.save val xs) (.save val ys) :=
        .save size (fun i used => outer i (S.value shape used))
      exact .some ⟨enter size outer saved (fun _ => S.body shape),stack⟩
    | other => exact .none

theorem Paired.probe (h : S.Paired a b) (D : Service L Key) : D.probe a = D.probe b := by
  have ctx := h.1
  unfold Service.probe
  generalize a.focus = f, b.focus = g at ctx ⊢
  cases ctx
  rfl

theorem Paired.reply (h : S.Paired a b) (v : Reply α) :
    Option.Rel (Option.Rel S.Paired) (Service.reply a v) (Service.reply b v) := by
  cases v with
  | absent => exact .some .none
  | sealed => exact .none
  | body => exact .some (.some ⟨.save rfl (fun _ _ bad => by cases bad),h.2⟩)

variable (D : Service L Key) (store : Key → Reply α)
    {p q : Option (State α)}

theorem service_move (eq : Option.Rel S.Paired p q) :
    let l := ReadOnlyQuery.run store (D.advance p)
    let r := ReadOnlyQuery.run store (D.advance q)
    l.reads = r.reads ∧ Option.Rel (Option.Rel S.Paired) l.answer r.answer := by
  cases eq with
  | none => exact ⟨rfl,.none⟩
  | @some a b h =>
    simp only [Service.advance]
    have prior := h.step
    cases ea : Delayed.step L.view a <;> cases eb : Delayed.step L.view b <;>
      rw [ea,eb] at prior
    · rw [h.probe D]
      cases D.probe b with
      | none => exact ⟨rfl,.none⟩
      | some key => exact ⟨rfl,h.reply (store key)⟩
    · contradiction
    · contradiction
    · cases prior with
      | some next => exact ⟨rfl,.some (.some next)⟩

theorem observe (eq : Option.Rel S.Paired p q) (n : Nat) :
    let left := D.machine.observe store n p
    let right := D.machine.observe store n q
    left.reads = right.reads ∧ left.answer.2 = right.answer.2 ∧
      Option.Rel S.Paired left.answer.1 right.answer.1 := by
  induction n generalizing p q with
  | zero => exact ⟨rfl,rfl,eq⟩
  | succ n ih =>
    obtain ⟨same,follow⟩ := service_move D store eq
    simp only [AdaptiveSlice.Machine.observe,AdaptiveSlice.Machine.slice,run_bind]
    change (ReadOnlyQuery.run store (D.machine.advance p)).reads =
      (ReadOnlyQuery.run store (D.machine.advance q)).reads at same
    change Option.Rel _ (ReadOnlyQuery.run store (D.machine.advance p)).answer
      (ReadOnlyQuery.run store (D.machine.advance q)).answer at follow
    rw [same]
    generalize (ReadOnlyQuery.run store (D.machine.advance p)).answer = a,
      (ReadOnlyQuery.run store (D.machine.advance q)).answer = b at follow ⊢
    cases follow with
    | none => exact ⟨rfl,rfl,eq⟩
    | some next =>
      obtain ⟨reads,paid,couple⟩ := ih next
      simp only [AdaptiveSlice.Machine.observe] at reads paid couple
      simpa only [run_map,reads,paid,true_and] using couple

theorem Related.trans {x y z : Closure α} (a : S.Related x y) (b : S.Related y z) :
    S.Related x z := by
  induction a generalizing z with
  | @save e xs ys size _ ih =>
    cases b with
    | @save _ _ zs next live =>
      refine .save (size.trans next) ?_
      intro i used first last
      have middle : i < ys.length := by omega
      exact ih i used first middle (live i used middle last)

theorem Paired.trans {c : State α} (first : S.Paired a b) (last : S.Paired b c) :
    S.Paired a c := by
  refine ⟨first.1.trans last.1,?_⟩
  have one := first.2
  have two := last.2
  generalize a.stack = xs, b.stack = ys, c.stack = zs at one two ⊢
  induction one generalizing zs with
  | nil => exact two
  | cons paired _ ih =>
    cases two with
    | cons mid rest => exact .cons (paired.trans mid) (ih _ rest)

theorem retained {p : Option (State α)} (S : Support L) (blank : α) :
    Option.Rel S.Paired p (p.map (S.collect blank)) := by
  cases p with
  | none => exact .none
  | some => exact .some (S.collected _ _)

theorem collect_later (h : Option.Rel S.Paired p q) (blank : α) :
    Option.Rel S.Paired p (q.map (S.collect blank)) := by
  cases h with
  | none => exact .none
  | some pair => exact .some (pair.trans (S.collected _ _))

theorem same_result (h : Option.Rel S.Paired p q) :
    p.map L.readback = q.map L.readback := by
  cases h with
  | none => rfl
  | some pair => exact congrArg some pair.readback

/-- The nonempty residual is compacted after every successful
transition. The current store is consulted exactly as before. -/
def collecting (S : Support L) (blank : α) :
    AdaptiveSlice.Machine α (Option (State α)) Key (Reply α) where
  start := D.machine.start
  advance x := ReadOnlyQuery.map (Option.map (Option.map (S.collect blank))) (D.advance x)

theorem always (blank : α) (eq : Option.Rel S.Paired p q) (n : Nat) :
    let left := D.machine.observe store n p
    let right := (collecting D S blank).observe store n q
    left.reads = right.reads ∧ left.answer.2 = right.answer.2 ∧
      Option.Rel S.Paired left.answer.1 right.answer.1 := by
  induction n generalizing p q with
  | zero => exact ⟨rfl,rfl,eq⟩
  | succ n ih =>
    obtain ⟨same,follow⟩ := service_move D store eq
    simp only [AdaptiveSlice.Machine.observe,AdaptiveSlice.Machine.slice,run_bind]
    have right : (collecting D S blank).advance q =
        ReadOnlyQuery.map (Option.map (Option.map (S.collect blank))) (D.advance q) := rfl
    rw [right,run_map]
    dsimp only
    rw [same]
    generalize (ReadOnlyQuery.run store (D.advance p)).answer = a,
      (ReadOnlyQuery.run store (D.advance q)).answer = b at follow ⊢
    cases follow with
    | none => exact ⟨rfl,rfl,eq⟩
    | some next =>
      obtain ⟨reads,paid,couple⟩ := ih (collect_later next blank)
      simp only [AdaptiveSlice.Machine.observe] at reads paid couple
      simpa only [Option.map_some,run_map,reads,paid,true_and] using couple

end Mettapedia.Machines.Delayed.Support
