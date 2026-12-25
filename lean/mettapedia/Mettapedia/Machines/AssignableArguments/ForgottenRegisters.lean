module

public import Mettapedia.Machines.AssignableArguments.Collection

/-!
# Registers that the program never mentions again

The registers of a state only grow. A collector does not look at all of them: it starts from the
goals that are still to run, and what only the other registers lead to is garbage. The computation
has goals of its own, and so has each alternative. So there is a set of forgotten registers for the
computation, and one for each alternative.

* `forgotten_runs_alike`: put terms in which no variable and no location stands into the forgotten
  registers of a state, and collect it. The rest of a program in the region goes on as it would
  have.
* The sets have to be apart: an alternative may still read what the computation has forgotten
  (`Controls.forgets_alone`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

universe u

variable {F : Type u}

/-! ## What a program mentions -/

/-- The registers that an operation reads. -/
def Op.mentions : Op F → List ℕ
  | .build _ _ args => args.filterMap id
  | .bind x y | .same x y | .older x y => [x, y]
  | .assign _ x _ y => x :: y.toList
  | .arg x _ | .look x | .put _ x => [x]
  | _ => []

/-- **What goes along with the computation and with each alternative**, newest first, after an
operation: a new alternative takes over what the computation has, and a retry goes on with what its
alternative has. -/
def Op.along {α : Type*} : Op F → α × List α → α × List α
  | .save, (now, later) => (now, now :: later)
  | .retry, (_, first :: later) => (first, later)
  | .cut n, (now, later) => (now, later.drop n)
  | _, table => table

/-- The same after a program. -/
def along {α : Type*} (ops : List (Op F)) (table : α × List α) : α × List α :=
  ops.foldl (fun table op => op.along table) table

theorem along_append {α : Type*} (first last : List (Op F)) (table : α × List α) :
    along (first ++ last) table = along last (along first table) := List.foldl_append

/-- What goes along with the reader number `j`. The computation has the number 0, its newest
alternative the number 1, and so on. -/
def ofReader {α : Type*} (table : α × List α) (j : ℕ) : Option α := (table.1 :: table.2)[j]?

/-- **`k` retries lead to what the reader number `k` has.** -/
theorem along_retries {α : Type*} {table : α × List α} {k : ℕ} {a : α}
    (at_k : ofReader table k = some a) :
    along (List.replicate k (.retry : Op F)) table = (a, table.2.drop k) := by
  induction k generalizing table with
  | zero => cases at_k; rfl
  | succ k ih =>
    obtain ⟨now, _ | ⟨first, later⟩⟩ := table
    · cases at_k
    · exact ih (table := (first, later)) at_k

/-- A set of registers for the computation, and one for each alternative, newest first. -/
abbrev Gone : Type := (ℕ → Prop) × List (ℕ → Prop)

/-- **The program never mentions a register that is gone** for the one who runs it then. -/
def Spares (gone : Gone) : List (Op F) → Prop
  | [] => True
  | op :: rest => (∀ x ∈ op.mentions, ¬ gone.1 x) ∧ Spares (op.along gone) rest

theorem spares_append {gone : Gone} {first last : List (Op F)} :
    Spares gone (first ++ last) ↔ Spares gone first ∧ Spares (along first gone) last := by
  induction first generalizing gone with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, And.right⟩
  | cons op rest ih => exact (and_congr_right fun _ => ih).trans and_assoc.symm

/-- What is gone in one of the two. -/
def Gone.or (gone gone' : Gone) : Gone :=
  (fun x => gone.1 x ∨ gone'.1 x, List.zipWith (fun p q x => p x ∨ q x) gone.2 gone'.2)

/-- What neither mentions, both spare. They have the same alternatives. -/
theorem Spares.or {gone gone' : Gone} {ops : List (Op F)} (spares : Spares gone ops)
    (spares' : Spares gone' ops) (len : gone.2.length = gone'.2.length) :
    Spares (gone.or gone') ops := by
  induction ops generalizing gone gone' with
  | nil => trivial
  | cons op rest ih =>
    suffices op.along (gone.or gone') = Gone.or (op.along gone) (op.along gone') ∧
        (op.along gone).2.length = (op.along gone').2.length from
      ⟨fun x mem => not_or.2 ⟨spares.1 x mem, spares'.1 x mem⟩,
        this.1 ▸ ih spares.2 spares'.2 this.2⟩
    obtain ⟨now, later⟩ := gone
    obtain ⟨now', later'⟩ := gone'
    cases op with
    | save => exact ⟨rfl, congrArg Nat.succ len⟩
    | cut n => exact ⟨congrArg (Prod.mk _) List.drop_zipWith, by
        simp only [Op.along, List.length_drop]; exact congrArg (· - n) len⟩
    | retry =>
      cases later <;> cases later' <;>
        first | exact ⟨rfl, Nat.succ.inj len⟩ | exact ⟨rfl, rfl⟩ | cases len
    | _ => exact ⟨rfl, len⟩

/-- Nothing is gone. -/
theorem spares_nothing (later : List (ℕ → Prop)) (none : ∀ gone ∈ later, ∀ x, ¬ gone x)
    (ops : List (Op F)) : Spares (fun _ => False, later) ops := by
  suffices ∀ gone : Gone, (∀ x, ¬ gone.1 x) → (∀ g ∈ gone.2, ∀ x, ¬ g x) → Spares gone ops from
    this _ (fun _ => id) none
  clear none
  induction ops with
  | nil => exact fun _ _ _ => trivial
  | cons op rest ih =>
    rintro ⟨now, later⟩ first others
    refine ⟨fun x _ => first x, ?_⟩
    cases op with
    | save => exact ih _ first (List.forall_mem_cons.2 ⟨first, others⟩)
    | cut n => exact ih _ first fun g mem => others g (List.mem_of_mem_drop mem)
    | retry =>
      cases later with
      | nil => exact ih _ first others
      | cons => exact ih _ (others _ (.head _)) fun g mem => others g (.tail _ mem)
    | _ => exact ih _ first others

theorem Op.mentions_of_stores {op : Op F} {x : ℕ} (stores : op.stores = some x) :
    x ∈ op.mentions := by
  cases op with
  | assign undone z i y =>
    cases undone with
    | true => cases stores
    | false => obtain rfl : y = some x := stores; exact .tail _ (.head _)
  | put k z => cases stores; exact .head _
  | _ => cases stores

/-! ## States with forgotten registers -/

/-- Each register is as it was, or it is gone and holds a term now that leads to nothing. -/
def Forgot (gone : ℕ → Prop) (regs regs' : List (Ref F)) : Prop :=
  regs.length = regs'.length ∧
    ∀ x, regs'[x]? = regs[x]? ∨ gone x ∧ ∀ r, regs'[x]? = some r → r.fixed = true

/-- The same for the registers of each alternative. -/
inductive ForgotLater : List (ℕ → Prop) → List (Choice F) → List (Choice F) → Prop
  | nil : ForgotLater [] [] []
  | cons {gone : ℕ → Prop} {later : List (ℕ → Prop)} {e : Choice F} {regs' : List (Ref F)}
      {live live' : List (Choice F)} : Forgot gone e.regs regs' → ForgotLater later live live' →
      ForgotLater (gone :: later) (e :: live) ({e with regs := regs'} :: live')

/-- The state `c` when the computation and each alternative have forgotten what is gone. -/
inductive Forgotten (gone : Gone) (c : State F) : State F → Prop
  | intro {regs' : List (Ref F)} {live' : List (Choice F)} : Forgot gone.1 c.regs regs' →
      ForgotLater gone.2 c.live live' → Forgotten gone c {c with regs := regs', live := live'}

section Forgotten

variable {gone : Gone} {now : ℕ → Prop} {later : List (ℕ → Prop)} {c c' : State F}
  {regs regs' : List (Ref F)} {live live' : List (Choice F)} {args : List (Option ℕ)}

theorem Forgot.push (forgot : Forgot now regs regs') (r : Ref F) :
    Forgot now (regs ++ [r]) (regs' ++ [r]) := by
  refine ⟨by simp only [List.length_append, forgot.1], fun x => ?_⟩
  simp only [List.getElem?_append, forgot.1]
  split
  · exact forgot.2 x
  · exact .inl rfl

/-- Who forgets twice has forgotten both. -/
theorem Forgot.trans {now' : ℕ → Prop} {regs'' : List (Ref F)} (first : Forgot now regs regs')
    (second : Forgot now' regs' regs'') : Forgot (fun x => now x ∨ now' x) regs regs'' :=
  ⟨first.1.trans second.1, fun x => (second.2 x).elim
    (fun same => same ▸ (first.2 x).imp_right (And.imp_left .inl))
    fun ⟨gone, fixed⟩ => .inr ⟨.inr gone, fixed⟩⟩

/-- Who has forgotten something reads less. -/
theorem Forgot.reads (forgot : Forgot now c.regs regs') {v : ℕ}
    (read : Reads {c with regs := regs'} (.var v)) : Reads c (.var v) := by
  rcases read with ⟨r, mem, reaches⟩ | kept
  · obtain ⟨x, at_x⟩ := List.mem_iff_getElem?.1 mem
    rcases forgot.2 x with same | ⟨_, fixed⟩
    · exact .inl ⟨r, List.mem_of_getElem? (same.symm.trans at_x), reaches⟩
    · exact absurd (fixed r at_x) reaches.not_fixed
  · exact .inr kept

theorem ForgotLater.drop (n : ℕ) (forgot : ForgotLater later live live') :
    ForgotLater (later.drop n) (live.drop n) (live'.drop n) := by
  induction forgot generalizing n with
  | nil => cases n <;> exact .nil
  | cons regs rest ih =>
    cases n with
    | zero => exact .cons regs rest
    | succ n => exact ih n

theorem ForgotLater.marks (forgot : ForgotLater later live live') :
    live'.map Choice.mark = live.map Choice.mark := by
  induction forgot with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) ih

/-- An alternative is one that was there, in the same place, with fewer registers. -/
theorem ForgotLater.zip {α : Type*} (forgot : ForgotLater later live live') (l : List α)
    {e' : Choice F} {a : α} (mem : (e', a) ∈ live'.zip l) :
    ∃ e, (e, a) ∈ live.zip l ∧ ∃ now regs', Forgot now e.regs regs' ∧
      e' = {e with regs := regs'} := by
  induction forgot generalizing l with
  | nil => cases mem
  | cons regs _ ih =>
    cases l with
    | nil => cases mem
    | cons b l =>
      rcases List.mem_cons.1 mem with eq | mem
      · cases eq
        exact ⟨_, .head _, _, _, regs, rfl⟩
      · obtain ⟨e, old, rest⟩ := ih l mem
        exact ⟨e, .tail _ old, rest⟩

theorem ForgotLater.mem (forgot : ForgotLater later live live') {e' : Choice F} (mem : e' ∈ live') :
    ∃ e ∈ live, ∃ now regs', Forgot now e.regs regs' ∧ e' = {e with regs := regs'} := by
  rw [← List.map_fst_zip (l₂ := live') (Nat.le_refl _)] at mem
  obtain ⟨p, there, rfl⟩ := List.mem_map.1 mem
  obtain ⟨e, old, rest⟩ := forgot.zip live' there
  exact ⟨e, (List.of_mem_zip old).1, rest⟩

namespace Forgotten

theorem push (same : Forgotten gone c c') (r : Ref F) : Forgotten gone (c.push r) (c'.push r) := by
  cases same with | intro regs live => exact .intro (regs.push r) live

theorem new (same : Forgotten gone c c') (content : Option (Ref F)) :
    Forgotten gone (c.new content) (c'.new content) := by
  cases same with | intro regs live => exact .intro regs live

theorem newLocation (same : Forgotten gone c c') (content : Option (Ref F)) :
    Forgotten gone (c.newLocation content) (c'.newLocation content) := by
  cases same with | intro regs live => exact .intro regs live

theorem value (same : Forgotten gone c c') {x : ℕ} (used : ¬ gone.1 x) :
    c'.value x = c.value x := by
  cases same with | intro regs _ =>
  exact congrArg (Option.map c.deref) ((regs.2 x).resolve_right fun left => used left.1)

theorem locate (same : Forgotten gone c c') (used : ∀ x, some x ∈ args → ¬ gone.1 x) :
    Forgotten gone (c.locate args).1 (c'.locate args).1 ∧
      (c'.locate args).2 = (c.locate args).2 := by
  induction args generalizing c c' with
  | nil => exact ⟨same, rfl⟩
  | cons arg rest ih =>
    have used' : ∀ x, some x ∈ rest → ¬ gone.1 x := fun x mem => used x (.tail _ mem)
    cases arg with
    | none =>
      obtain ⟨last, cells⟩ := ih ((same.newLocation none).push (.var c.next)) used'
      cases same
      exact ⟨last, congrArg (c.next :: ·) cells⟩
    | some x =>
      obtain ⟨last, cells⟩ := ih (same.newLocation (c.value x)) used'
      simp only [State.locate, same.value (used x (.head _))]
      cases same
      exact ⟨last, congrArg (c.next :: ·) cells⟩

theorem share (same : Forgotten gone c c') (used : ∀ x, some x ∈ args → ¬ gone.1 x) :
    Forgotten gone (c.share args).1 (c'.share args).1 ∧
      (c'.share args).2 = (c.share args).2 := by
  induction args generalizing c c' with
  | nil => exact ⟨same, rfl⟩
  | cons arg rest ih =>
    have used' : ∀ x, some x ∈ rest → ¬ gone.1 x := fun x mem => used x (.tail _ mem)
    cases arg with
    | none =>
      obtain ⟨last, parts⟩ := ih ((same.new none).push (.var c.next)) used'
      cases same
      exact ⟨last, congrArg (Ref.var c.next :: ·) parts⟩
    | some x =>
      simp only [State.share, same.value (used x (.head _))]
      cases c.value x with
      | some r =>
        obtain ⟨last, parts⟩ := ih same used'
        exact ⟨last, congrArg (r :: ·) parts⟩
      | none =>
        obtain ⟨last, parts⟩ := ih (same.new none) used'
        cases same
        exact ⟨last, congrArg (Ref.var c.next :: ·) parts⟩

/-- An operation that mentions nothing that is gone does the same in both states. -/
theorem of_step (same : Forgotten gone c c') (op : Op F) (used : ∀ x ∈ op.mentions, ¬ gone.1 x) :
    Forgotten (op.along gone) (step c op).1 (step c' op).1 ∧ (step c' op).2 = (step c op).2 := by
  have value : ∀ x ∈ op.mentions, c'.value x = c.value x := fun x mem => same.value (used x mem)
  obtain ⟨now, later⟩ := gone
  cases op with
  | build named f args =>
    have used' : ∀ x, some x ∈ args → ¬ now x := fun x mem =>
      used x (List.mem_filterMap.2 ⟨_, mem, rfl⟩)
    cases named with
    | true =>
      obtain ⟨last, cells⟩ := same.locate used'
      simp only [step, cells]
      exact ⟨last.push _, trivial⟩
    | false =>
      obtain ⟨last, parts⟩ := same.share used'
      simp only [step, parts]
      exact ⟨last.push _, trivial⟩
  | bind x y =>
    simp only [step, value x (.head _), value y (.tail _ (.head _))]
    cases same with | intro regs live =>
    rcases c.value x with _ | (_ | _ | _) <;> rcases c.value y with _ | (_ | _ | _) <;>
      first
        | exact ⟨.intro regs live, rfl⟩
        | dsimp only; split <;> exact ⟨.intro regs live, rfl⟩
  | assign undone x i y =>
    have content : ∀ w, content c' w y = content c w y := fun w => by
      cases y with
      | none => rfl
      | some y =>
        simp only [AssignableArguments.content, Option.bind_some, value y (.tail _ (.head _))]
    simp only [step, value x (.head _), content]
    cases same with | intro regs live =>
    repeat' split
    all_goals exact ⟨.intro regs live, rfl⟩
  | save => cases same with | intro regs live => exact ⟨.intro regs (.cons regs live), rfl⟩
  | cut n => cases same with | intro regs live => exact ⟨.intro regs (live.drop n), rfl⟩
  | retry =>
    have saved := same
    cases same with | intro _ live =>
    simp only [step]
    generalize c.live = l at live
    cases live with
    | nil => exact ⟨saved, rfl⟩
    | cons regs live => exact ⟨.intro regs live, rfl⟩
  | fresh => cases same with | intro regs live => exact ⟨.intro (regs.push _) live, rfl⟩
  | arg x i =>
    simp only [step, value x (.head _)]
    cases same with | intro regs live =>
    repeat' split
    all_goals first | exact ⟨.intro regs live, rfl⟩ | exact ⟨.intro (regs.push _) live, rfl⟩
  | get k =>
    cases same with | intro regs live =>
    simp only [step]
    split
    · exact ⟨.intro (regs.push _) live, rfl⟩
    · exact ⟨.intro regs live, rfl⟩
  | put k x =>
    simp only [step, value x (.head _)]
    cases same with | intro regs live =>
    split <;> exact ⟨.intro regs live, rfl⟩
  | look x => exact ⟨same, by simp only [step, value x (.head _)]⟩
  | same x y | older x y =>
    exact ⟨same, by simp only [step, value x (.head _), value y (.tail _ (.head _))]⟩

/-- So the program gives the same outputs. -/
theorem outs_eq (same : Forgotten gone c c') (ops : List (Op F)) (spares : Spares gone ops) :
    outs c' ops = outs c ops := by
  induction ops generalizing gone c c' with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨next, out⟩ := same.of_step op spares.1
    simp only [outs, out, ih next spares.2]

theorem after (same : Forgotten gone c c') {ops : List (Op F)} (spares : Spares gone ops) :
    Forgotten (along ops gone) (AssignableArguments.after c ops)
      (AssignableArguments.after c' ops) := by
  induction ops generalizing gone c c' with
  | nil => exact same
  | cons op rest ih => exact ih (same.of_step op spares.1).1 spares.2

/-- What such a program stores for good stays settled. -/
theorem storesSettled (same : Forgotten gone c c') {ops : List (Op F)} (spares : Spares gone ops)
    (settled : StoresSettled c ops) : StoresSettled c' ops := by
  rintro first op rest rfl x stores r value w reaches e' live
  obtain ⟨before, spares⟩ := spares_append.1 spares
  have same := same.after before
  have used := spares.1 x (Op.mentions_of_stores stores)
  have settled := settled first op rest rfl x stores r ((same.value used).symm.trans value) w
  generalize AssignableArguments.after c first = d at same settled
  generalize AssignableArguments.after c' first = d' at same value reaches live ⊢
  cases same with | intro _ later =>
  obtain ⟨e, old, _, _, _, rfl⟩ := later.mem live
  exact settled reaches e old

theorem sound (same : Forgotten gone c c') (sound : Sound c) : Sound c' := by
  cases same with | intro regs later =>
  refine ⟨fun a mem v read => ?_, fun e' live => ?_, ?_⟩
  · rcases List.mem_cons.1 mem with rfl | mem
    · exact sound.reads _ (.head _) v (regs.reads read)
    · obtain ⟨e', live, rfl⟩ := List.mem_map.1 mem
      obtain ⟨e, old, _, _, forgot, rfl⟩ := later.mem live
      exact sound.reads _ (alternative_mem old) v (forgot.reads (c := c.alternative e) read)
  · obtain ⟨e, old, _, _, _, rfl⟩ := later.mem live
    exact sound.logged e old
  · have marks : ((readers c).map Prod.snd).Pairwise fun m n => n ≤ m :=
      List.pairwise_map.2 sound.marks
    refine List.pairwise_map.1 (?_ : ((readers _).map Prod.snd).Pairwise fun m n => n ≤ m)
    simpa only [readers, List.map_cons, List.map_map, Function.comp_def, later.marks] using marks

end Forgotten

end Forgotten

/-- **A collection may forget what the rest of the program never mentions.** `c` is the state that
the program `before` makes. `gone` is a set of registers for its computation, and one for each of
its alternatives. In `c₁` such a register may hold a term that leads to nothing, and all else is as
in `c`. And `c'` is a collection of `c₁`. -/
theorem forgotten_runs_alike (before ops : List (Op F)) (gone : Gone) (c₁ c' : State F)
    (stays : ℕ → Prop) (place : ℕ → ℕ) (term : ℕ → Ref F) : let c := after {} before
    StoresSettled {} (before ++ ops) → Spares gone ops → Forgotten gone c c₁ →
    Collected c₁ c' stays place term → outs c ops = outs c' ops :=
  fun settled spares forgotten collected => (forgotten.outs_eq ops spares).symm.trans
    (collected.runs_alike (forgotten.sound (Sound.empty.after settled.left)) ops
      (forgotten.storesSettled spares settled.right))

end Mettapedia.Machines.AssignableArguments
