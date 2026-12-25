module

public import Mettapedia.Machines.AssignableArguments.Store

/-!
# What may be stored for good

No retry undoes a value that is stored for good. If a retry can still change a part of the value,
then the alternatives do not agree on it, and the theorems on collections say nothing. `Settled`
excludes this: no variable that the value reaches has a record above the mark of an alternative. A
machine need not look at the log to know it, because the way in which the value was made decides it.

`Storable` is the rule. Three kinds of values may be stored: a term in which no variable stands, not
even a bound one, and no location; a free variable that is no location; and a term that was just
built from such values and new variables. *Just built* means that nothing was written since, and
that no alternative was retried. So a copy that is made for the purpose may be stored: whoever makes
it looks at the term, takes new variables, builds the copy from the bottom up, and shares the parts
in which no variable and no location stands. After a write or a retry the rule asks for a new one.

* `Storable.settled`: such a value is settled, after any program, whatever that program has stored.
* `settled_by_construction`: a program that stores only such values for good is in the region that
  the theorems on collections and on the frontier assume.

A part of an old term may not be shared when a variable stands in it, and a location that an
assignment freed may not be stored, although it is a free variable; a retry can undo both.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

open Mettapedia.Machines.MarkedUndoLog (Logged)
open Mettapedia.Machines.MarkedUndoLog.Logged (Keyed restore)

universe u

variable {F : Type u}

/-! ## The rule -/

/-- **What may be stored for good**: after the program `ops`, register `x` holds a value that was
made in one of these ways. -/
inductive Storable : List (Op F) → ℕ → Prop
  /-- No variable stands in it, not even a bound one, and no location, however it came there. -/
  | fixed {ops : List (Op F)} {x : ℕ} {r : Ref F} : (after {} ops).value x = some r →
      r.fixed = true → Storable ops x
  /-- It is a free variable that is no location, a new one for instance. -/
  | free {ops : List (Op F)} {x v : ℕ} : (after {} ops).value x = some (.var v) →
      (after {} ops).heap.store v = none → (after {} ops).location v = false → Storable ops x
  /-- It was built from such values and new variables, or it is one of those variables. -/
  | build {ops : List (Op F)} {named : Bool} {f : F} {args : List (Option ℕ)} {x : ℕ} :
      (∀ y, some y ∈ args → Storable ops y) → (after {} ops).regs.length ≤ x →
      x < (after {} (ops ++ [.build named f args])).regs.length →
      Storable (ops ++ [.build named f args]) x
  /-- It was made earlier, and nothing was written since and no alternative was retried. -/
  | later {ops : List (Op F)} {op : Op F} {x : ℕ} : Storable ops x →
      written (after {} ops) op = none → op ≠ .retry → Storable (ops ++ [op]) x

/-- The program stores nothing else for good. -/
def StoresByRule (ops : List (Op F)) : Prop :=
  ∀ first op rest, ops = first ++ op :: rest → ∀ x, op.stores = some x → Storable first x

/-- So the rule can be kept from one operation to the next. -/
theorem StoresByRule.snoc {ops : List (Op F)} {op : Op F} (rule : StoresByRule ops)
    (last : ∀ x, op.stores = some x → Storable ops x) : StoresByRule (ops ++ [op]) := by
  intro first op' rest split x stores
  rcases List.eq_nil_or_concat rest with rfl | ⟨rest, z, rfl⟩
  · obtain ⟨rfl, same⟩ := List.append_inj' split rfl
    cases same
    exact last x stores
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at split
    obtain ⟨rfl, _⟩ := List.append_inj' split rfl
    exact rule first op' rest rfl x stores

/-! ## A state that only grows -/

section Growth

variable {σ σ' : ℕ → Option (Ref F)} {reads assigns : ℕ → Prop} {c d : State F} {r t : Ref F}
  {x : ℕ}

/-- More steps go on from where fewer end. -/
theorem chase_add (σ : ℕ → Option (Ref F)) (k : ℕ) :
    ∀ (n : ℕ) (r : Ref F), chase σ (n + k) r = chase σ k (chase σ n r)
  | 0, r => by rw [Nat.zero_add]; rfl
  | n + 1, .var v => by
    rw [Nat.succ_add]
    cases found : σ v with
    | none => cases k <;> simp only [chase, found]
    | some r => simp only [chase, found]; exact chase_add σ k n r
  | n + 1, .shared .. => by rw [Nat.succ_add]; cases k <;> rfl
  | n + 1, .located .. => by rw [Nat.succ_add]; cases k <;> rfl

/-- Following stays in a set that contains the contents of its variables, so only those matter. -/
theorem chase_congr (same : ∀ v, reads v → σ' v = σ v)
    (closed : ∀ v r, reads v → σ v = some r → r.Within reads assigns) :
    ∀ (n : ℕ) (r : Ref F), r.Within reads assigns → chase σ' n r = chase σ n r
  | 0, _, _ => rfl
  | n + 1, .var v, .var read => by
    simp only [chase, same v read]
    cases found : σ v with
    | none => rfl
    | some r => exact chase_congr same closed n r (closed v r read found)
  | _ + 1, .shared .., _ => rfl
  | _ + 1, .located .., _ => rfl

theorem Reaches.congr (reaches : Reaches σ' r t) (same : ∀ v, reads v → σ' v = σ v)
    (closed : ∀ v r, reads v → σ v = some r → r.Within reads assigns)
    (within : r.Within reads assigns) : Reaches σ r t := by
  induction reaches with
  | here => exact .here
  | bound bound _ ih => cases within with
    | var read =>
      have found := (same _ read).symm.trans bound
      exact .bound found (ih (closed _ _ read found))
  | part mem _ ih => cases within with
    | shared parts => exact .part mem (ih (parts _ mem))
  | cell mem _ ih => cases within with
    | located cells => exact .cell mem (ih (.var (cells _ mem).1))

theorem Unrecorded.grow (unrecorded : Unrecorded c r) (located : Located c) (named : c.Named r)
    (grown : Grown c d) : Unrecorded d r := fun w reaches => by
  rw [grown.live, grown.log]
  exact unrecorded w (reaches.congr grown.store located.store named)

/-- With more variables following takes more steps, but it goes on only within the value. -/
theorem Settled.grow (settled : Settled c x) (located : Located c) (old : x < c.regs.length)
    (grown : Grown c d) : Settled d x := by
  obtain ⟨s, at_x⟩ : ∃ s, c.regs[x]? = some s := ⟨_, List.getElem?_eq_getElem old⟩
  have named := located.regs s (List.mem_of_getElem? at_x)
  have at_x' : d.regs[x]? = some s := by
    obtain ⟨more, eq⟩ := grown.regs
    rw [← eq, List.getElem?_append_left old, at_x]
  obtain ⟨k, next⟩ := Nat.exists_eq_add_of_le grown.next
  have ends : d.deref s = chase c.heap.store k (c.deref s) := by
    rw [State.deref, chase_congr grown.store located.store _ s named, next, chase_add, State.deref]
  intro r value
  have value : (d.regs[x]?).map d.deref = some r := value
  rw [at_x', Option.map_some, Option.some.injEq, ends] at value
  have there : Reaches c.heap.store (c.deref s) r := value ▸ reaches_chase _ k _
  refine Unrecorded.grow (c := c) (fun w reaches => settled (c.deref s) ?_ w (there.trans reaches))
    located (there.within located.store (located.deref named)) grown
  rw [State.value, at_x, Option.map_some]

end Growth

/-! ## Terms built from settled values -/

/-- What building adds to `c`: the new variables, and what the new registers hold, reach no variable
with a record that a retry would undo. -/
structure Built (c d : State F) : Prop extends Grown c d where
  located : Located d
  new_variable : ∀ v, c.next ≤ v → v < d.next → Unrecorded d (.var v)
  new_register : ∀ x r, c.regs.length ≤ x → d.regs[x]? = some r → Unrecorded d r

section Built

variable {c d : State F} {r : Ref F}

theorem Built.refl (located : Located c) : Built c c where
  toGrown := .refl c
  located := located
  new_variable _ le lt := absurd lt (Nat.not_lt.2 le)
  new_register _ _ le at_x := absurd (List.getElem?_eq_some_iff.1 at_x).1 (Nat.not_lt.2 le)

theorem Built.push (built : Built c d) (named : d.Named r) (unrecorded : Unrecorded d r) :
    Built c (d.push r) where
  toGrown := built.toGrown.trans (.push d r)
  located := built.located.push named
  new_variable := built.new_variable
  new_register x s le at_x := by
    have at_x : (d.regs ++ [r])[x]? = some s := at_x
    by_cases lt : x < d.regs.length
    · exact built.new_register x s le (by rwa [List.getElem?_append_left lt] at at_x)
    · rw [List.getElem?_append_right (Nat.not_lt.1 lt)] at at_x
      exact List.mem_singleton.1 (List.mem_of_getElem? at_x) ▸ unrecorded

/-- The log speaks of older variables, so a new one has no record. -/
theorem Built.allocate (built : Built c d) {content : Option (Ref F)}
    (value : ∀ s, content = some s → d.Named s ∧ Unrecorded d s) {location : ℕ → Bool}
    (same : ∀ v < d.next, location v = d.location v) :
    Built c {d.new content with location := location} := by
  have grown : Grown d {d.new content with location := location} :=
    { Grown.new d content with location := same }
  refine ⟨built.toGrown.trans grown, built.located.allocate (fun s found => (value s found).1) same,
    fun v le lt => ?_, fun x r le at_x => ?_⟩
  · by_cases new : v = d.next
    · subst new
      have at_v : ({d.new content with location := location} : State F).heap.store d.next =
        content := Function.update_self ..
      intro w reaches
      cases reaches with
      | here =>
        exact fun e _ record above =>
          Nat.ne_of_lt (built.located.log record (List.mem_of_mem_drop above)).1
      | bound found reaches =>
        obtain ⟨named, unrecorded⟩ := value _ (at_v.symm.trans found)
        exact unrecorded.grow built.located named grown w reaches
    · have lt : v < d.next := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) new
      exact (built.new_variable v le lt).grow built.located (.var lt) grown
  · exact (built.new_register x r le at_x).grow built.located
      (built.located.regs r (List.mem_of_getElem? at_x)) grown

/-- **A term built from settled values is settled**, and so are the new variables among its
arguments. -/
theorem settled_build (located : Located c) (named : Bool) (f : F) (args : List (Option ℕ))
    (settled : ∀ y, some y ∈ args → y < c.regs.length ∧ Settled c y) :
    Built c (step c (.build named f args)).1 := by
  have fresh : ∀ {d : State F}, Built c d → ∀ {location : ℕ → Bool},
      (∀ v < d.next, location v = d.location v) →
      Built c (State.push {d.new none with location := location} (.var d.next)) := by
    intro d built location same
    have new := built.allocate (content := none) nofun same
    exact new.push (.var (Nat.lt_succ_self _))
      (new.new_variable d.next built.next (Nat.lt_succ_self _))
  have value : ∀ {d : State F}, Built c d → ∀ {y : ℕ} {r : Ref F}, some y ∈ args →
      d.value y = some r → d.Named r ∧ Unrecorded d r := fun built _ _ mem found =>
    have ⟨old, settled⟩ := settled _ mem
    ⟨built.located.value found, settled.grow located old built.toGrown _ found⟩
  cases named with
  | true =>
    have built : Built c (c.locate args).1 := State.locate_induction (P := Built c)
      (fun d built => fresh built (Grown.newLocation d none).location)
      (fun d y mem built => built.allocate (fun _ => value built mem)
        (Grown.newLocation d (d.value y)).location) (.refl located)
    refine built.push (.located fun w mem => (c.locate_cells args w mem).2) fun w reaches => ?_
    cases reaches with
    | cell mem reaches =>
      have ⟨le, lt, _⟩ := c.locate_cells args _ mem
      exact built.new_variable _ le lt w reaches
  | false =>
    obtain ⟨built, parts⟩ := State.share_induction (P := Built c)
      (Q := fun d r => ∃ e, Grown e d ∧ Located e ∧ e.Named r ∧ Unrecorded e r)
      (fun _ built => fresh built fun _ _ => rfl)
      (fun _ built => built.allocate (content := none) nofun fun _ _ => rfl)
      (fun d _ _ mem built found => ⟨d, .refl d, built.located, value built mem found⟩)
      (fun d built =>
        have new := built.allocate (content := none) nofun fun _ _ => rfl
        ⟨_, .refl _, new.located, .var (Nat.lt_succ_self _),
          new.new_variable d.next built.next (Nat.lt_succ_self _)⟩)
      (fun _ _ _ grown ⟨e, before, rest⟩ => ⟨e, before.trans grown, rest⟩) (Built.refl located)
    have parts : ∀ r ∈ (c.share args).2, (c.share args).1.Named r ∧
        Unrecorded (c.share args).1 r := fun r mem =>
      have ⟨_, grown, located, named, unrecorded⟩ := parts r mem
      ⟨named.grow grown, unrecorded.grow located named grown⟩
    refine built.push (.shared fun r mem => (parts r mem).1) fun w reaches => ?_
    cases reaches with
    | part mem reaches => exact (parts _ mem).2 w reaches

end Built

/-! ## A free variable that is no location -/

/-- Whoever still has a record of a variable that is no location finds it bound: only a location can
be made free again. -/
def BoundWhereRecorded (c : State F) : Prop := ∀ v, c.location v = false →
  ∀ m, (∃ record ∈ c.heap.log.take m, record.1 = v) → seen c.heap m v ≠ none

section Free

variable {c : State F}

theorem BoundWhereRecorded.write (bound : BoundWhereRecorded c) {w : ℕ}
    {content : Option (Ref F)} (value : c.location w = false → content ≠ none) :
    BoundWhereRecorded {c with heap := c.heap.write w content} := by
  rintro v unlocated m ⟨record, mem, eq⟩
  have mem : record ∈ List.take m (c.heap.log ++ [⟨w, c.heap.store w⟩]) := mem
  show seen (c.heap.write w content) m v ≠ none
  by_cases le : m ≤ c.heap.log.length
  · rw [List.take_append_of_le_length le] at mem
    rw [seen_write c.heap content le]
    exact bound v unlocated m ⟨record, mem, eq⟩
  · have length : (c.heap.write w content).log.length = c.heap.log.length + 1 := by
      simp only [Logged.write, List.length_append, List.length_singleton]
    rw [seen_of_length_le _ (by rw [length]; exact Nat.lt_of_not_le le)]
    show Function.update c.heap.store w content v ≠ none
    by_cases same : v = w
    · subst same
      rw [Function.update_self]
      exact value unlocated
    · rw [Function.update_of_ne same, ← seen_length c.heap]
      refine bound v unlocated _ ⟨record, ?_, eq⟩
      rw [List.take_length]
      rcases List.mem_append.1 (List.mem_of_mem_take mem) with old | new
      · exact old
      · rw [List.mem_singleton.1 new] at eq
        exact absurd eq.symm same

theorem BoundWhereRecorded.of_step (bound : BoundWhereRecorded c) (located : Located c)
    (op : Op F) : BoundWhereRecorded (step c op).1 := by
  have quiet (unwritten : written c op = none) : BoundWhereRecorded (step c op).1 := by
    have effect := step_effect c op
    generalize (step c op).1 = d at effect ⊢
    cases effect with
    | write wrote | overwrite wrote => rw [unwritten] at wrote; cases wrote
    | save | cut | put => exact bound
    | grown _ grown =>
      rintro v unlocated m ⟨record, mem, eq⟩
      rw [grown.log] at mem
      have lt : v < c.next := eq ▸ (located.log record (List.mem_of_mem_take mem)).1
      rw [seen_congr_at grown.log (grown.store v lt)]
      exact bound v ((grown.location v lt).symm.trans unlocated) m ⟨record, mem, eq⟩
    | @retry e older _ _ =>
      rintro v unlocated m ⟨record, mem, eq⟩
      have mem : record ∈ (c.heap.log.take e.mark).take m := mem
      show seen (c.heap.rollback restore e.mark) m v ≠ none
      by_cases le : m ≤ e.mark
      · rw [List.take_take, Nat.min_eq_left le] at mem
        rw [seen_rollback c.heap le]
        exact bound v unlocated m ⟨record, mem, eq⟩
      · have le := Nat.le_of_not_le le
        rw [List.take_take, Nat.min_eq_right le] at mem
        rw [seen_of_length_le _ (Nat.le_trans (List.length_take_le ..) le)]
        exact bound v unlocated e.mark ⟨record, mem, eq⟩
  cases op with
  | bind x y =>
    rcases step_bind c x y with ⟨_, unwritten⟩ | ⟨v, r, _, _, _, _, eq⟩
    · exact quiet unwritten
    · rw [eq]; exact bound.write nofun
  | assign undone x i y =>
    rcases step_assign c undone x i y with ⟨_, unwritten⟩ | ⟨f, cells, w, value, at_i, _, eq⟩
    · exact quiet unwritten
    · have is_location : c.location w = true := by
        cases located.value value with
        | located parts => exact (parts w (List.mem_of_getElem? at_i)).2
      rw [eq]
      cases undone with
      | true => exact bound.write fun unlocated => by simp [is_location] at unlocated
      | false =>
        intro v unlocated m recorded
        have ne : v ≠ w := by
          rintro rfl
          exact Bool.false_ne_true (unlocated.symm.trans is_location)
        exact (seen_overwrite_of_ne c.heap _ ne).symm ▸ bound v unlocated m recorded
  | _ => exact quiet rfl

/-- **A free variable that is no location has no record**, after any program. -/
theorem free_unrecorded (ops : List (Op F)) (v : ℕ)
    (free : (after {} ops).heap.store v = none) (unlocated : (after {} ops).location v = false) :
    ∀ record ∈ (after {} ops).heap.log, record.1 ≠ v := fun record mem eq => by
  have bound : BoundWhereRecorded (after ({} : State F) ops) :=
    after_induction (P := fun _ d => BoundWhereRecorded d) ops
      (fun _ _ _ ⟨_, mem, _⟩ => by simp at mem)
      fun first op _ _ bound => bound.of_step (AllLocated.empty.after first).toLocated op
  refine bound v unlocated _ ⟨record, by rwa [List.take_length], eq⟩ ?_
  rw [seen_length]
  exact free

end Free

/-! ## The rule is right -/

/-- **What the rule allows to be stored is settled**, after any program: it does not matter whether
the program itself has kept to the rule. -/
theorem Storable.settled {ops : List (Op F)} {x : ℕ} (storable : Storable ops x) :
    x < (after {} ops).regs.length ∧ Settled (after {} ops) x := by
  induction storable with
  | @fixed ops x r value fixed =>
    obtain ⟨_, at_x, _⟩ := Option.map_eq_some_iff.1 value
    refine ⟨(List.getElem?_eq_some_iff.1 at_x).1, fun s value' w reaches => ?_⟩
    obtain rfl := Option.some.inj (value.symm.trans value')
    exact absurd fixed reaches.not_fixed
  | @free ops x v value free unlocated =>
    obtain ⟨r, at_x, _⟩ := Option.map_eq_some_iff.1 value
    refine ⟨(List.getElem?_eq_some_iff.1 at_x).1, fun s value' w reaches e _ record above => ?_⟩
    obtain rfl := Option.some.inj (value.symm.trans value')
    cases reaches with
    | here => exact free_unrecorded ops v free unlocated record (List.mem_of_mem_drop above)
    | bound bound _ => rw [free] at bound; cases bound
  | @build ops named f args x _ le lt ih =>
    refine ⟨lt, ?_⟩
    have built := settled_build (AllLocated.empty.after ops).toLocated named f args ih
    rw [after_append] at lt ⊢
    show Settled (step (after {} ops) (.build named f args)).1 x
    intro r value w reaches
    obtain ⟨s, at_x, rfl⟩ := Option.map_eq_some_iff.1 value
    exact built.new_register x s le at_x w ((reaches_chase _ _ s).trans reaches)
  | @later ops op x _ unwritten not_retry ih =>
    obtain ⟨old, settled⟩ := ih
    have located := (AllLocated.empty.after ops).toLocated
    have effect := step_effect (after {} ops) op
    rw [after_append]
    show x < (step (after {} ops) op).1.regs.length ∧ Settled (step (after {} ops) op).1 x
    generalize (step (after {} ops) op).1 = d at effect ⊢
    cases effect with
    | write wrote | overwrite wrote => rw [unwritten] at wrote; cases wrote
    | retry same => exact (not_retry same).elim
    | grown _ grown =>
      exact ⟨Nat.lt_of_lt_of_le old grown.regs.length_le, settled.grow located old grown⟩
    | put => exact ⟨old, settled⟩
    | cut => exact ⟨old, fun r value w reaches e mem =>
        settled r value w reaches e (List.mem_of_mem_drop mem)⟩
    | save =>
      refine ⟨old, fun r value w reaches => List.forall_mem_cons.2
        ⟨fun record above => ?_, settled r value w reaches⟩⟩
      have above : record ∈ (after {} ops).heap.log.drop (after {} ops).heap.log.length := above
      rw [List.drop_length] at above
      cases above

/-- **A program that keeps to the rule is in the region**, by the way in which its values are
made. -/
theorem settled_by_construction {ops : List (Op F)} (rule : StoresByRule ops) :
    StoresSettled {} ops := fun first op rest split x stores =>
  (rule first op rest split x stores).settled.2

end Mettapedia.Machines.AssignableArguments
