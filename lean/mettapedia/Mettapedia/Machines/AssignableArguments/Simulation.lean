module

public import Mettapedia.Machines.AssignableArguments.Store

/-!
# Two states that run alike

`Sim` relates two states whose readers, the computation and each saved alternative, find the same
after a renaming of the variables that keeps their order. Every operation keeps the relation and
gives the same output in both (`Sim.of_step`), so every program does (`Sim.run`). What the program
stores for good comes to every reader. So either it is settled, and every reader finds the same in
it, or the two states have to correspond in every variable, read or not (`Follow.all`). Two uses of
the relation are here.

* `Sound`: what holds of every state that a program makes that stores only settled values for good.
  A reader comes to allocated variables only, and following any of them ends.
* **Which arguments need locations.** As long as no operation meets a term without the locations
  that it needs, no program can tell which terms have them (`names_only_where_needed`). So it is
  enough to give locations to the functors whose terms are assigned or compared
  (`functors_that_need_locations`). Here nothing has to be settled. It is enough that following
  variables ends.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

open Mettapedia.Machines.MarkedUndoLog (Logged)
open Mettapedia.Machines.MarkedUndoLog.Logged (Keyed restore)

universe u v w

variable {F : Type u}

/-! ## Lists of the same length -/

section Lists

variable {α : Type v} {β : Type w} {R : α → β → Prop} {l : List α} {l' : List β}

theorem forall₂_iff_getElem? : List.Forall₂ R l l' ↔ l.length = l'.length ∧
    ∀ (i : ℕ) (a : α) (b : β), l[i]? = some a → l'[i]? = some b → R a b := by
  induction l generalizing l' with
  | nil => cases l' <;> simp
  | cons a l ih =>
    cases l' with
    | nil => simp
    | cons b l' =>
      rw [List.forall₂_cons, ih, List.length_cons, List.length_cons, Nat.add_right_cancel_iff]
      refine ⟨fun ⟨first, len, rest⟩ => ⟨len, ?_⟩, fun ⟨len, all⟩ =>
        ⟨all 0 a b rfl rfl, len, fun i x y at_i at_i' => all (i + 1) x y at_i at_i'⟩⟩
      rintro (_ | i) x y at_i at_i'
      · cases at_i
        cases at_i'
        exact first
      · exact rest i x y at_i at_i'

/-- Each element has a partner. -/
theorem getElem?_partner (len : l.length = l'.length) {i : ℕ} {a : α} (at_i : l[i]? = some a) :
    ∃ b, l'[i]? = some b :=
  ⟨_, List.getElem?_eq_getElem (len ▸ (List.getElem?_eq_some_iff.1 at_i).1)⟩

/-- Both lists have an element at `i`, and the two are related, or neither has one. -/
theorem getElem?_rel (len : l.length = l'.length)
    (all : ∀ (i : ℕ) (a : α) (b : β), l[i]? = some a → l'[i]? = some b → R a b) (i : ℕ) :
    Option.Rel R l[i]? l'[i]? := by
  cases at_i : l[i]? with
  | none =>
    rw [List.getElem?_eq_none_iff.2 (len ▸ List.getElem?_eq_none_iff.1 at_i)]
    exact .none
  | some a =>
    obtain ⟨b, at_i'⟩ := getElem?_partner len at_i
    rw [at_i']
    exact .some (all i a b at_i at_i')

end Lists

/-! ## The variables that one reader can reach -/

/-- The references that satisfy a property closed under following form a region. -/
theorem within_of_closed {σ : ℕ → Option (Ref F)} {P : Ref F → Prop}
    (closed : ∀ r t, P r → Reaches σ r t → P t) :
    ∀ t, P t → t.Within (fun v => P (.var v))
      fun w => ∃ f cells, w ∈ cells ∧ P (.located f cells)
  | .var _, holds => .var holds
  | .shared _ _, holds => .shared fun r mem =>
      within_of_closed closed r (closed _ _ holds (.part mem .here))
  | .located f cells, holds => .located fun w mem =>
      ⟨closed _ _ holds (.cell mem .here), f, cells, mem, holds⟩
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem mem
  simp only [Ref.shared.sizeOf_spec]
  omega

/-- How much of one state must correspond in another. With `all` it is every variable, read or not,
with all its records. Otherwise it is what each reader can reach; and of the records it is with
`assigned` those of a variable that the newer of two readers can assign and the older can reach, and
with `none` no record. -/
inductive Follow
  | all
  | assigned
  | none

/-- **The variables that one reader can reach**: with each of them its content, and all that the
registers and the kept values start from. They are allocated, and following any of them ends. With
`all` the region has every variable instead. -/
structure Region (follow : Follow) (next : ℕ) (kept σ : ℕ → Option (Ref F)) (regs : List (Ref F))
    (reads assigns : ℕ → Prop) : Prop where
  closed : ∀ v r, reads v → σ v = some r → r.Within reads assigns
  within : ∀ r ∈ regs, r.Within reads assigns
  kept_within : ∀ k r, kept k = some r → r.Within reads assigns
  every : follow = .all → ∀ v, reads v ∧ assigns v
  ends : follow ≠ .all → ∀ v, reads v → v < next ∧ ∃ l t, Leads σ (.var v) l t

/-- Everything lies in a region that has every variable. -/
theorem Ref.within_of_every {reads assigns : ℕ → Prop} (every : ∀ v, reads v ∧ assigns v)
    (r : Ref F) : r.Within reads assigns :=
  (within_of_closed (σ := fun _ => none) (P := fun _ => True) (fun _ _ _ _ => trivial) r
    trivial).mono (fun v _ => (every v).1) fun v _ _ => (every v).2

section Region

variable {follow : Follow} {next : ℕ} {kept σ τ : ℕ → Option (Ref F)} {regs : List (Ref F)}
  {reads assigns reads' assigns' : ℕ → Prop} {content : Option (Ref F)} {r : Ref F}

theorem Region.path (region : Region follow next kept σ regs reads assigns)
    (reached : follow ≠ .all) (within : r.Within reads assigns) : ∃ l t, Leads σ r l t := by
  cases within with
  | var read => exact (region.ends reached _ read).2
  | shared => exact ⟨[], _, .shared⟩
  | located => exact ⟨[], _, .located⟩

/-- What a state reads lies within every region of it. -/
theorem Region.within_of_reads {c : State F}
    (region : Region follow next c.kept c.heap.store c.regs reads assigns) (read : Reads c r) :
    r.Within reads assigns := by
  rcases read with ⟨s, mem, reaches⟩ | ⟨k, s, found, reaches⟩
  · exact reaches.within region.closed (region.within s mem)
  · exact reaches.within region.closed (region.kept_within k s found)

/-- Where the contents are the same, a path is the same. -/
theorem Region.leads_congr (region : Region follow next kept σ regs reads assigns)
    (same : ∀ v, reads v → τ v = σ v) {l : List ℕ} {t : Ref F} (within : r.Within reads assigns)
    (path : Leads σ r l t) : Leads τ r l t := by
  obtain ⟨all, last⟩ := path.within region.closed within
  refine path.congr (fun v mem => same v (all v mem)) ?_
  rintro v rfl
  cases last with
  | var read => exact (same v read).trans path.free_end

/-- Only the contents of the region matter. -/
theorem Region.congr (region : Region follow next kept σ regs reads assigns)
    (same : ∀ v, reads v → τ v = σ v) : Region follow next kept τ regs reads assigns where
  closed v r read found := region.closed v r read ((same v read).symm.trans found)
  within := region.within
  kept_within := region.kept_within
  every := region.every
  ends reached v read :=
    let ⟨lt, l, t, path⟩ := region.ends reached v read
    ⟨lt, l, t, region.leads_congr same (.var read) path⟩

/-- After a write whose content is a term or another free variable. -/
theorem Region.update (region : Region follow next kept σ regs reads assigns) {w : ℕ}
    (within : ∀ s, content = some s → s.Within reads assigns)
    (avoids : follow ≠ .all → ∀ s, content = some s → Leads σ s [] s ∧ s ≠ .var w) :
    Region follow next kept (Function.update σ w content) regs reads assigns where
  closed v r read found := by
    by_cases same : v = w
    · subst same
      rw [Function.update_self] at found
      exact within r found
    · rw [Function.update_of_ne same] at found
      exact region.closed v r read found
  within := region.within
  kept_within := region.kept_within
  every := region.every
  ends reached v read :=
    let ⟨lt, _, _, path⟩ := region.ends reached v read
    ⟨lt, path.update (avoids reached)⟩

/-- A region gets the variable `n`, or it does not. -/
structure Widens (n : ℕ) (reads assigns reads' assigns' : ℕ → Prop) : Prop where
  old : ∀ v, v ≠ n → reads' v → reads v
  read : ∀ v, reads v → reads' v
  assign : ∀ v, assigns v → assigns' v

theorem Widens.add (n : ℕ) (reads assigns : ℕ → Prop) :
    Widens n reads assigns (fun v => reads v ∨ v = n) fun v => assigns v ∨ v = n :=
  ⟨fun _ ne read => read.resolve_right ne, fun _ => .inl, fun _ => .inl⟩

theorem Widens.same (n : ℕ) (reads assigns : ℕ → Prop) : Widens n reads assigns reads assigns :=
  ⟨fun _ _ read => read, fun _ read => read, fun _ assign => assign⟩

/-- A region that has a variable that is not allocated has every variable. -/
theorem Region.within_of_new (region : Region follow next kept σ regs reads assigns)
    (read : reads next) (r : Ref F) : r.Within reads assigns := by
  by_cases all : follow = .all
  · exact r.within_of_every (region.every all)
  · exact absurd (region.ends all _ read).1 (Nat.lt_irrefl _)

/-- With a new variable. If the region gets it, it has to have what the content of the variable
speaks of. -/
theorem Region.allocate (region : Region follow next kept σ regs reads assigns)
    (widens : Widens next reads assigns reads' assigns')
    (within : reads' next → ∀ s, content = some s → s.Within reads assigns) :
    Region follow (next + 1) kept (Function.update σ next content) regs reads' assigns' := by
  have grow : ∀ {s : Ref F}, s.Within reads assigns → s.Within reads' assigns' := fun h =>
    h.mono widens.read fun v _ => widens.assign v
  refine ⟨fun v r read found => ?_, fun r mem => grow (region.within r mem),
    fun k r found => grow (region.kept_within k r found),
    fun all v => (region.every all v).imp (widens.read v) (widens.assign v),
    fun reached v read => ?_⟩
  · by_cases same : v = next
    · subst same
      rw [Function.update_self] at found
      exact grow (within read r found)
    · rw [Function.update_of_ne same] at found
      exact grow (region.closed v r (widens.old v same read) found)
  · have stay : ∀ v, reads v → Function.update σ next content v = σ v := fun v read =>
      Function.update_of_ne (Nat.ne_of_lt (region.ends reached v read).1) _ _
    by_cases same : v = next
    · subst same
      refine ⟨Nat.lt_succ_self _, ?_⟩
      cases content with
      | none => exact ⟨[], _, .free (Function.update_self ..)⟩
      | some s =>
        obtain ⟨l, t, path⟩ := region.path reached (within read s rfl)
        exact ⟨_, t, .bound (Function.update_self ..)
          (region.leads_congr stay (within read s rfl) path)⟩
    · have read := widens.old v same read
      obtain ⟨lt, l, t, path⟩ := region.ends reached v read
      exact ⟨Nat.lt_succ_of_lt lt, l, t, region.leads_congr stay (.var read) path⟩

end Region

/-! ## Where the variables of one state are in another -/

/-- Where the variables of one state are in another: `moved v p` when `v` is at the place `p`
there. A variable that is never written again needs no place. With `replaced v t` the first state
has the variable `v`, which holds `t` for good, and the second may have `t` itself in its stead.
With `inserted p t` it is the second state that has such a variable. -/
structure Moves (F : Type u) where
  moved : ℕ → ℕ → Prop := fun _ _ => False
  replaced : ℕ → Ref F → Prop := fun _ _ => False
  inserted : ℕ → Ref F → Prop := fun _ _ => False

/-- A variable and its place, or two terms with one functor whose arguments `R` relates. Where
`bare` allows it, for a functor and a number of arguments, a term that has locations in the first
state may share its arguments in the second, and a constant may be of either kind in both. -/
inductive Moves.Heads (m : Moves F) (bare : F → ℕ → Prop) (R : Ref F → Ref F → Prop) :
    Ref F → Ref F → Prop
  | moved {v p : ℕ} : m.moved v p → Heads m bare R (.var v) (.var p)
  | shared {f : F} {args args' : List (Ref F)} : args.length = args'.length →
      (∀ (i : ℕ) (r r' : Ref F), args[i]? = some r → args'[i]? = some r' → R r r') →
      Heads m bare R (.shared f args) (.shared f args')
  | located {f : F} {cells places : List ℕ} : cells.length = places.length →
      (∀ (i w p : ℕ), cells[i]? = some w → places[i]? = some p → m.moved w p) →
      Heads m bare R (.located f cells) (.located f places)
  | plain {f : F} {cells : List ℕ} {args' : List (Ref F)} : bare f cells.length →
      cells.length = args'.length →
      (∀ (i w : ℕ) (r' : Ref F), cells[i]? = some w → args'[i]? = some r' → R (.var w) r') →
      Heads m bare R (.located f cells) (.shared f args')
  | constant {f : F} : bare f 0 → Heads m bare R (.shared f []) (.located f [])

/-- The same, behind any number of variables that are never written again. -/
inductive Moves.Meets (m : Moves F) (bare : F → ℕ → Prop) (R : Ref F → Ref F → Prop) :
    Ref F → Ref F → Prop
  | heads {r r' : Ref F} : m.Heads bare R r r' → Meets m bare R r r'
  | replaced {v : ℕ} {t r' : Ref F} : m.replaced v t → Meets m bare R t r' →
      Meets m bare R (.var v) r'
  | inserted {p : ℕ} {r t : Ref F} : m.inserted p t → Meets m bare R r t →
      Meets m bare R r (.var p)

/-- **`r'` is `r` after the moves**, as far as one can follow them, which may be without end: a
term can be cyclic, and have its cycle in another place in each state. -/
def Moves.Sends (m : Moves F) (bare : F → ℕ → Prop) (r r' : Ref F) : Prop :=
  ∃ R : Ref F → Ref F → Prop, (∀ s s', R s s' → m.Meets bare R s s') ∧ R r r'

/-- The moves are of allocated variables, one place for each, and of two variables the older one
stays the older. -/
structure Moves.Fits (m : Moves F) (next next' : ℕ) : Prop where
  moved_lt : ∀ {v p}, m.moved v p → v < next
  place_lt : ∀ {v p}, m.moved v p → p < next'
  replaced_lt : ∀ {v t}, m.replaced v t → v < next
  inserted_lt : ∀ {p t}, m.inserted p t → p < next'
  one_place : ∀ {v p p'}, m.moved v p → m.moved v p' → p = p'
  order : ∀ {v w p q}, m.moved v p → m.moved w q → v < w → p < q
  exclusive : ∀ {v p t}, m.moved v p → ¬ m.replaced v t
  exclusive' : ∀ {v p t}, m.moved v p → ¬ m.inserted p t

/-- More variables are placed, replaced or inserted. -/
structure Moves.Sub (m m' : Moves F) : Prop where
  moved : ∀ v p, m.moved v p → m'.moved v p
  replaced : ∀ v t, m.replaced v t → m'.replaced v t
  inserted : ∀ p t, m.inserted p t → m'.inserted p t

/-- More variables are placed or replaced, and these are new: with the frontiers at `next` and
`next'` neither the variable nor its place was allocated. A new variable is replaced only as an
argument of a term that has locations in the first state alone. -/
structure Moves.Grows (m : Moves F) (bare : F → ℕ → Prop) (next next' : ℕ) (m' : Moves F) :
    Prop where
  sub : m.Sub m'
  new : ∀ v p, m'.moved v p → m.moved v p ∨ next ≤ v ∧ next' ≤ p
  replaced : ∀ v t, m'.replaced v t → m.replaced v t ∨ next ≤ v ∧ ∃ f n, bare f n
  inserted : ∀ p t, m'.inserted p t → m.inserted p t

/-- Here `v` moves to `p` as well. -/
def Moves.move (m : Moves F) (v p : ℕ) : Moves F :=
  {m with moved := fun w q => m.moved w q ∨ w = v ∧ q = p}

/-- Here `v` is replaced by `t` as well. -/
def Moves.replace (m : Moves F) (v : ℕ) (t : Ref F) : Moves F :=
  {m with replaced := fun w s => m.replaced w s ∨ w = v ∧ s = t}

section Moves

variable {m m' m'' : Moves F} {bare : F → ℕ → Prop} {R R' : Ref F → Ref F → Prop}
  {r r' t : Ref F} {next next' v w p q : ℕ}

theorem Moves.Sub.refl (m : Moves F) : m.Sub m :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem Moves.Sub.trans (first : m.Sub m') (second : m'.Sub m'') : m.Sub m'' :=
  ⟨fun v p h => second.1 v p (first.1 v p h), fun v t h => second.2 v t (first.2 v t h),
    fun p t h => second.3 p t (first.3 p t h)⟩

theorem Moves.sub_move (m : Moves F) (v p : ℕ) : m.Sub (m.move v p) :=
  ⟨fun _ _ h => .inl h, fun _ _ h => h, fun _ _ h => h⟩

theorem Moves.sub_replace (m : Moves F) (v : ℕ) (t : Ref F) : m.Sub (m.replace v t) :=
  ⟨fun _ _ h => h, fun _ _ h => .inl h, fun _ _ h => h⟩

theorem Moves.Grows.refl (m : Moves F) : m.Grows bare next next' m :=
  ⟨.refl m, fun _ _ => .inl, fun _ _ => .inl, fun _ _ h => h⟩

theorem Moves.Grows.trans (first : m.Grows bare next next' m') {n n' : ℕ} (le : next ≤ n)
    (le' : next' ≤ n') (second : m'.Grows bare n n' m'') : m.Grows bare next next' m'' where
  sub := first.sub.trans second.sub
  new v p h := (second.new v p h).elim (first.new v p) fun ⟨above, above'⟩ =>
    .inr ⟨Nat.le_trans le above, Nat.le_trans le' above'⟩
  replaced v t h := (second.replaced v t h).elim (first.replaced v t) fun ⟨above, ok⟩ =>
    .inr ⟨Nat.le_trans le above, ok⟩
  inserted p t h := first.inserted p t (second.inserted p t h)

theorem Moves.grows_move (m : Moves F) (next next' : ℕ) :
    m.Grows bare next next' (m.move next next') :=
  ⟨m.sub_move _ _, fun _ _ h => h.imp_right fun new =>
    ⟨Nat.le_of_eq new.1.symm, Nat.le_of_eq new.2.symm⟩, fun _ _ => .inl, fun _ _ h => h⟩

theorem Moves.grows_replace (m : Moves F) (next next' : ℕ) (t : Ref F) {f : F} {n : ℕ}
    (ok : bare f n) : m.Grows bare next next' (m.replace next t) :=
  ⟨m.sub_replace _ _, fun _ _ => .inl, fun _ _ h => h.imp_right fun new =>
    ⟨Nat.le_of_eq new.1.symm, f, n, ok⟩, fun _ _ h => h⟩

theorem Moves.Heads.mono (heads : m.Heads bare R r r') (sub : m.Sub m')
    (weaker : ∀ s s', R s s' → R' s s') : m'.Heads bare R' r r' := by
  cases heads with
  | moved h => exact .moved (sub.1 _ _ h)
  | shared len parts => exact .shared len fun i s s' h h' => weaker s s' (parts i s s' h h')
  | located len places => exact .located len fun i w p h h' => sub.1 _ _ (places i w p h h')
  | plain ok len parts => exact .plain ok len fun i w s' h h' => weaker _ s' (parts i w s' h h')
  | constant ok => exact .constant ok

theorem Moves.Meets.mono (meets : m.Meets bare R r r') (sub : m.Sub m')
    (weaker : ∀ s s', R s s' → R' s s') : m'.Meets bare R' r r' := by
  induction meets with
  | heads heads => exact .heads (heads.mono sub weaker)
  | replaced h _ ih => exact .replaced (sub.2 _ _ h) ih
  | inserted h _ ih => exact .inserted (sub.3 _ _ h) ih

theorem Moves.Sends.mono (sends : m.Sends bare r r') (sub : m.Sub m') : m'.Sends bare r r' :=
  let ⟨R, all, here⟩ := sends
  ⟨R, fun s s' there => (all s s' there).mono sub fun _ _ h => h, here⟩

/-- What corresponds does so behind variables that are never written again, and so do the
arguments. -/
theorem Moves.Sends.meets (sends : m.Sends bare r r') : m.Meets bare (m.Sends bare) r r' :=
  let ⟨R, all, here⟩ := sends
  (all r r' here).mono (.refl m) fun _ _ there => ⟨R, all, there⟩

theorem Moves.Meets.sends (meets : m.Meets bare (m.Sends bare) r r') : m.Sends bare r r' :=
  ⟨m.Meets bare (m.Sends bare), fun _ _ meets => meets.mono (.refl m) fun _ _ => (·.meets), meets⟩

theorem Moves.Heads.sends (heads : m.Heads bare (m.Sends bare) r r') : m.Sends bare r r' :=
  (Moves.Meets.heads heads).sends

theorem Moves.Sends.moved (h : m.moved v p) : m.Sends bare (.var v) (.var p) :=
  (Moves.Heads.moved h).sends

theorem Moves.Sends.replaced (h : m.replaced v t) (sends : m.Sends bare t r') :
    m.Sends bare (.var v) r' :=
  (Moves.Meets.replaced h sends.meets).sends

theorem Moves.Sends.shared {f : F} {args args' : List (Ref F)} (len : args.length = args'.length)
    (parts : ∀ (i : ℕ) (r r' : Ref F), args[i]? = some r → args'[i]? = some r' →
      m.Sends bare r r') : m.Sends bare (.shared f args) (.shared f args') :=
  (Moves.Heads.shared len parts).sends

theorem Moves.Sends.located {f : F} {cells places : List ℕ} (len : cells.length = places.length)
    (moved : ∀ (i w p : ℕ), cells[i]? = some w → places[i]? = some p → m.moved w p) :
    m.Sends bare (.located f cells) (.located f places) :=
  (Moves.Heads.located len moved).sends

theorem Moves.Sends.plain {f : F} {cells : List ℕ} {args' : List (Ref F)}
    (ok : bare f cells.length) (len : cells.length = args'.length)
    (parts : ∀ (i w : ℕ) (r' : Ref F), cells[i]? = some w → args'[i]? = some r' →
      m.Sends bare (.var w) r') : m.Sends bare (.located f cells) (.shared f args') :=
  (Moves.Heads.plain ok len parts).sends

/-- Two variables have two places. -/
theorem Moves.Fits.apart (fits : m.Fits next next') (at_v : m.moved v p) (at_w : m.moved w p) :
    v = w := by
  rcases Nat.lt_trichotomy v w with lt | same | lt
  · exact absurd (fits.order at_v at_w lt) (Nat.lt_irrefl _)
  · exact same
  · exact absurd (fits.order at_w at_v lt) (Nat.lt_irrefl _)

theorem Moves.Fits.eq_iff (fits : m.Fits next next') (at_v : m.moved v p) (at_w : m.moved w q) :
    v = w ↔ p = q :=
  ⟨fun same => fits.one_place (same ▸ at_v) at_w, fun same => fits.apart (same ▸ at_v) at_w⟩

/-- The older of two variables is known by its place. -/
theorem Moves.Fits.lt_iff (fits : m.Fits next next') (at_v : m.moved v p) (at_w : m.moved w q) :
    v < w ↔ p < q := by
  refine ⟨fits.order at_v at_w, fun lt => ?_⟩
  rcases Nat.lt_trichotomy v w with lt' | same | lt'
  · exact lt'
  · exact absurd ((fits.eq_iff at_v at_w).1 same) (Nat.ne_of_lt lt)
  · exact absurd (fits.order at_w at_v lt') (Nat.lt_asymm lt)

/-- Two terms with locations are one exactly when their images are. -/
theorem Moves.Fits.cells_eq_iff (fits : m.Fits next next') {cells cells' places places' : List ℕ}
    (len : cells.length = places.length) (len' : cells'.length = places'.length)
    (moved : ∀ (i w p : ℕ), cells[i]? = some w → places[i]? = some p → m.moved w p)
    (moved' : ∀ (i w p : ℕ), cells'[i]? = some w → places'[i]? = some p → m.moved w p) :
    cells = cells' ↔ places = places' := by
  constructor <;> intro same <;> refine List.ext_getElem? fun i => ?_
  · have at_i := getElem?_rel len moved i
    have at_i' := getElem?_rel len' moved' i
    rw [← same] at at_i'
    generalize cells[i]? = a, places[i]? = b, places'[i]? = b' at at_i at_i'
    cases at_i with
    | none => cases at_i'; rfl
    | some moved => cases at_i' with
      | some moved' => rw [fits.one_place moved moved']
  · have at_i := getElem?_rel len moved i
    have at_i' := getElem?_rel len' moved' i
    rw [← same] at at_i'
    generalize cells[i]? = a, cells'[i]? = a', places[i]? = b at at_i at_i'
    cases at_i with
    | none => cases at_i'; rfl
    | some moved => cases at_i' with
      | some moved' => rw [fits.apart moved moved']

theorem Moves.Fits.move (fits : m.Fits next next') :
    (m.move next next').Fits (next + 1) (next' + 1) where
  moved_lt := by
    rintro v p (h | ⟨rfl, rfl⟩)
    · exact Nat.lt_succ_of_lt (fits.moved_lt h)
    · exact Nat.lt_succ_self _
  place_lt := by
    rintro v p (h | ⟨rfl, rfl⟩)
    · exact Nat.lt_succ_of_lt (fits.place_lt h)
    · exact Nat.lt_succ_self _
  replaced_lt h := Nat.lt_succ_of_lt (fits.replaced_lt h)
  inserted_lt h := Nat.lt_succ_of_lt (fits.inserted_lt h)
  one_place := by
    rintro v p p' (h | ⟨rfl, rfl⟩) (h' | ⟨eq, rfl⟩)
    · exact fits.one_place h h'
    · exact absurd (fits.moved_lt h) (by omega)
    · exact absurd (fits.moved_lt h') (by omega)
    · rfl
  order := by
    rintro v w p q (h | ⟨rfl, rfl⟩) (h' | ⟨rfl, rfl⟩) lt
    · exact fits.order h h' lt
    · exact fits.place_lt h
    · exact absurd (fits.moved_lt h') (Nat.lt_asymm lt)
    · exact absurd lt (Nat.lt_irrefl _)
  exclusive := by
    rintro v p t (h | ⟨rfl, rfl⟩) h'
    · exact fits.exclusive h h'
    · exact absurd (fits.replaced_lt h') (Nat.lt_irrefl _)
  exclusive' := by
    rintro v p t (h | ⟨rfl, rfl⟩) h'
    · exact fits.exclusive' h h'
    · exact absurd (fits.inserted_lt h') (Nat.lt_irrefl _)

theorem Moves.Fits.replace (fits : m.Fits next next') (t : Ref F) :
    (m.replace next t).Fits (next + 1) next' where
  moved_lt h := Nat.lt_succ_of_lt (fits.moved_lt h)
  place_lt h := fits.place_lt h
  replaced_lt := by
    rintro v s (h | ⟨rfl, rfl⟩)
    · exact Nat.lt_succ_of_lt (fits.replaced_lt h)
    · exact Nat.lt_succ_self _
  inserted_lt := fits.inserted_lt
  one_place := fits.one_place
  order := fits.order
  exclusive := by
    rintro v p s h (h' | ⟨rfl, rfl⟩)
    · exact fits.exclusive h h'
    · exact absurd (fits.moved_lt h) (Nat.lt_irrefl _)
  exclusive' := fits.exclusive'

end Moves

/-! ## One reader of two states -/

/-- One reader of two states: in its region of the first, every variable that is moved has its
content at its place, and every one that is replaced holds its term. So does every one that the
second state has inserted. -/
structure Agrees (m : Moves F) (bare : F → ℕ → Prop) (follow : Follow) (next : ℕ)
    (kept σ σ' : ℕ → Option (Ref F)) (regs regs' : List (Ref F)) (reads assigns : ℕ → Prop) : Prop
    extends Region follow next kept σ regs reads assigns where
  moved : ∀ v p, reads v → m.moved v p → Option.Rel (m.Sends bare) (σ v) (σ' p)
  replaced : ∀ v t, reads v → m.replaced v t → σ v = some t
  inserted : ∀ p t, m.inserted p t → σ' p = some t
  registers : List.Forall₂ (m.Sends bare) regs regs'

section Agrees

variable {m m' : Moves F} {bare : F → ℕ → Prop} {follow : Follow} {next next' : ℕ}
  {kept kept' σ σ' τ τ' : ℕ → Option (Ref F)} {regs regs' : List (Ref F)}
  {reads assigns reads' assigns' : ℕ → Prop} {content content' : Option (Ref F)}
  {r r' s s' t t' : Ref F} {l : List ℕ} {R : Ref F → Ref F → Prop} {v p : ℕ}

theorem sends_mono {a a' : Option (Ref F)} (rel : Option.Rel (m.Sends bare) a a')
    (sub : m.Sub m') : Option.Rel (m'.Sends bare) a a' := by
  cases rel with
  | some sends => exact .some (sends.mono sub)
  | none => exact .none

theorem heads_sends {a a' : Option (Ref F)} (rel : Option.Rel (m.Heads bare (m.Sends bare)) a a') :
    Option.Rel (m.Sends bare) a a' := by
  cases rel with
  | some heads => exact .some heads.sends
  | none => exact .none

/-- Only the contents of the region matter. -/
theorem Agrees.congr (agrees : Agrees m bare follow next kept σ σ' regs regs' reads assigns)
    (same : ∀ v, reads v → τ v = σ v) (same' : ∀ v p, reads v → m.moved v p → τ' p = σ' p)
    (still : ∀ p t, m.inserted p t → τ' p = σ' p) :
    Agrees m bare follow next kept τ τ' regs regs' reads assigns where
  toRegion := agrees.toRegion.congr same
  moved v p read moved := by
    rw [same v read, same' v p read moved]
    exact agrees.moved v p read moved
  replaced v t read replaced := (same v read).trans (agrees.replaced v t read replaced)
  inserted p t inserted := (still p t inserted).trans (agrees.inserted p t inserted)
  registers := agrees.registers

/-- Corresponding writes to a variable that is moved. -/
theorem Agrees.update (agrees : Agrees m bare follow next kept σ σ' regs regs' reads assigns)
    (fits : m.Fits next next') {w p : ℕ} (moved : m.moved w p)
    (within : ∀ s, content = some s → s.Within reads assigns)
    (avoids : follow ≠ .all → ∀ s, content = some s → Leads σ s [] s ∧ s ≠ .var w)
    (sends : Option.Rel (m.Sends bare) content content') :
    Agrees m bare follow next kept (Function.update σ w content) (Function.update σ' p content')
      regs regs' reads assigns where
  toRegion := agrees.toRegion.update within avoids
  moved v q read moved' := by
    by_cases same : v = w
    · subst same
      obtain rfl := fits.one_place moved moved'
      rwa [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne same, Function.update_of_ne]
      · exact agrees.moved v q read moved'
      · rintro rfl
        exact same (fits.apart moved' moved)
  replaced v t read replaced := by
    rw [Function.update_of_ne]
    · exact agrees.replaced v t read replaced
    · rintro rfl
      exact fits.exclusive moved replaced
  inserted q t inserted := by
    rw [Function.update_of_ne]
    · exact agrees.inserted q t inserted
    · rintro rfl
      exact fits.exclusive' moved inserted
  registers := agrees.registers

/-- With a new variable in both. -/
theorem Agrees.allocate (agrees : Agrees m bare follow next kept σ σ' regs regs' reads assigns)
    (fits : m.Fits next next') (widens : Widens next reads assigns reads' assigns')
    (within : reads' next → ∀ s, content = some s → s.Within reads assigns)
    (sends : Option.Rel (m.Sends bare) content content') :
    Agrees (m.move next next') bare follow (next + 1) kept (Function.update σ next content)
      (Function.update σ' next' content') regs regs' reads' assigns' where
  toRegion := agrees.toRegion.allocate widens within
  moved := by
    rintro v p read (moved | ⟨rfl, rfl⟩)
    · have ne := Nat.ne_of_lt (fits.moved_lt moved)
      rw [Function.update_of_ne ne, Function.update_of_ne (Nat.ne_of_lt (fits.place_lt moved))]
      exact sends_mono (agrees.moved v p (widens.old v ne read) moved) (m.sub_move _ _)
    · rw [Function.update_self, Function.update_self]
      exact sends_mono sends (m.sub_move _ _)
  replaced v t read replaced := by
    have ne := Nat.ne_of_lt (fits.replaced_lt replaced)
    exact (Function.update_of_ne ne _ _).trans (agrees.replaced v t (widens.old v ne read) replaced)
  inserted p t inserted := (Function.update_of_ne (Nat.ne_of_lt (fits.inserted_lt inserted))
    _ _).trans (agrees.inserted p t inserted)
  registers := agrees.registers.imp fun _ _ sends => sends.mono (m.sub_move _ _)

/-- With a new variable in the first only, which a term replaces. -/
theorem Agrees.replace (agrees : Agrees m bare follow next kept σ σ' regs regs' reads assigns)
    (fits : m.Fits next next') (widens : Widens next reads assigns reads' assigns')
    (within : reads' next → r.Within reads assigns) :
    Agrees (m.replace next r) bare follow (next + 1) kept (Function.update σ next (some r)) σ'
      regs regs' reads' assigns' where
  toRegion := agrees.toRegion.allocate widens fun read s eq => Option.some.inj eq ▸ within read
  moved v p read moved := by
    have ne := Nat.ne_of_lt (fits.moved_lt moved)
    rw [Function.update_of_ne ne]
    exact sends_mono (agrees.moved v p (widens.old v ne read) moved) (m.sub_replace _ _)
  replaced := by
    rintro v t read (replaced | ⟨rfl, rfl⟩)
    · have ne := Nat.ne_of_lt (fits.replaced_lt replaced)
      exact (Function.update_of_ne ne _ _).trans
        (agrees.replaced v t (widens.old v ne read) replaced)
    · exact Function.update_self ..
  inserted := agrees.inserted
  registers := agrees.registers.imp fun _ _ sends => sends.mono (m.sub_replace _ _)

/-- **What corresponds leads to heads that do**, in both states through variables that are never
written again. -/
theorem Agrees.heads (agrees : Agrees m bare follow next kept σ σ' regs regs' reads assigns)
    (meets : m.Meets bare R r r') : r.Within reads assigns →
      ∃ l s l' s', Passes σ r l s ∧ Passes σ' r' l' s' ∧ (∀ v ∈ l, ∃ t, m.replaced v t) ∧
        (∀ p ∈ l', ∃ t, m.inserted p t) ∧ s.Within reads assigns ∧ m.Heads bare R s s' := by
  induction meets with
  | heads heads => exact fun within => ⟨[], _, [], _, .here, .here, nofun, nofun, within, heads⟩
  | @replaced v t r' is _ ih =>
    intro within
    cases within with
    | var read =>
      have found := agrees.replaced v t read is
      obtain ⟨l, s, l', s', pass, pass', all, rest⟩ := ih (agrees.closed v t read found)
      exact ⟨v :: l, s, l', s', .bound found pass, pass',
        List.forall_mem_cons.2 ⟨⟨t, is⟩, all⟩, rest⟩
  | @inserted p r t is _ ih =>
    intro within
    obtain ⟨l, s, l', s', pass, pass', all, all', rest⟩ := ih within
    exact ⟨l, s, p :: l', s', pass, .bound (agrees.inserted p t is) pass', all,
      List.forall_mem_cons.2 ⟨⟨t, is⟩, all'⟩, rest⟩

/-- **Corresponding references lead to corresponding ends**, through allocated variables. -/
theorem Agrees.leads (agrees : Agrees m bare follow next kept σ σ' regs regs' reads assigns)
    (fits : m.Fits next next') (path : Leads σ r l t) (within : r.Within reads assigns)
    (sends : m.Sends bare r r') : (∀ v ∈ l, v < next) ∧ ∃ l' t', Leads σ' r' l' t' ∧
      (∀ p ∈ l', p < next') ∧ t.Within reads assigns ∧ m.Heads bare (m.Sends bare) t t' := by
  induction len : l.length using Nat.strongRecOn generalizing l r r' with
  | ind n ih =>
    obtain ⟨k, s, k', s', pass, pass', all, all', inner, heads⟩ := agrees.heads sends.meets within
    have below : ∀ v ∈ k, v < next := fun v mem => (all v mem).elim fun _ => fits.replaced_lt
    have below' : ∀ p ∈ k', p < next' := fun p mem => (all' p mem).elim fun _ => fits.inserted_lt
    obtain ⟨l, rfl, path⟩ := pass.split path
    -- Where the head is the end of the way.
    have done (stop : l = [] ∧ t = s) (there : Leads σ' s' [] s') :
        (∀ v ∈ k ++ l, v < next) ∧ ∃ l' t', Leads σ' r' l' t' ∧ (∀ p ∈ l', p < next') ∧
          t.Within reads assigns ∧ m.Heads bare (m.Sends bare) t t' := by
      obtain ⟨rfl, rfl⟩ := stop
      exact ⟨by rwa [List.append_nil], k', s', by simpa using pass'.leads there, below', inner,
        heads⟩
    cases heads with
    | @moved v p moved =>
      cases inner with
      | var read =>
        have rel := agrees.moved v p read moved
        cases path with
        | free free =>
          rw [free] at rel
          generalize there : σ' p = content at rel
          cases rel
          exact done ⟨rfl, rfl⟩ (.free there)
        | @bound _ u _ l bound path =>
          rw [bound] at rel
          generalize there : σ' p = content at rel
          cases rel with
          | some sends =>
            obtain ⟨inside, l', t', path', places, rest⟩ := ih l.length
              (by rw [← len, List.length_append, List.length_cons]; omega) path
              (agrees.closed v u read bound) sends rfl
            exact ⟨List.forall_mem_append.2
              ⟨below, List.forall_mem_cons.2 ⟨fits.moved_lt moved, inside⟩⟩, k' ++ p :: l', t',
              pass'.leads (.bound there path'), List.forall_mem_append.2
              ⟨below', List.forall_mem_cons.2 ⟨fits.place_lt moved, places⟩⟩, rest⟩
    | shared => cases path; exact done ⟨rfl, rfl⟩ .shared
    | located => cases path; exact done ⟨rfl, rfl⟩ .located
    | plain => cases path; exact done ⟨rfl, rfl⟩ .shared
    | constant => cases path; exact done ⟨rfl, rfl⟩ .located

/-- What a bound variable of the first state holds corresponds to something that the second state
reaches. -/
theorem Agrees.holds (agrees : Agrees m bare follow next kept σ σ' regs regs' reads assigns)
    (read : reads v) (found : σ v = some s) (sends : m.Sends bare (.var v) r') :
    ∃ s', Reaches σ' r' s' ∧ m.Sends bare s s' := by
  have meets := sends.meets
  generalize start : Ref.var v = r at meets
  induction meets with
  | heads heads =>
    subst start
    cases heads with
    | @moved _ p moved =>
      have rel := agrees.moved v p read moved
      rw [found] at rel
      generalize there : σ' p = content at rel
      cases rel with
      | some sends => exact ⟨_, .bound there .here, sends⟩
  | replaced is meets =>
    cases start
    obtain rfl := Option.some.inj (found.symm.trans (agrees.replaced v _ read is))
    exact ⟨_, .here, meets.sends⟩
  | inserted is meets ih =>
    subst start
    obtain ⟨s', reaches, sends⟩ := ih meets.sends rfl
    exact ⟨s', .bound (agrees.inserted _ _ is) reaches, sends⟩

/-- And so does what a bound variable of the second state holds. -/
theorem Agrees.holds_back (agrees : Agrees m bare follow next kept σ σ' regs regs' reads assigns)
    (found : σ' p = some s') (within : r.Within reads assigns)
    (sends : m.Sends bare r (.var p)) :
    ∃ s, Reaches σ r s ∧ s.Within reads assigns ∧ m.Sends bare s s' := by
  have meets := sends.meets
  generalize start : Ref.var p = r' at meets
  induction meets with
  | heads heads =>
    subst start
    cases heads with
    | @moved v _ moved =>
      cases within with
      | var read =>
        have rel := agrees.moved v p read moved
        rw [found] at rel
        generalize there : σ v = content at rel
        cases rel with
        | some sends => exact ⟨_, .bound there .here, agrees.closed v _ read there, sends⟩
  | replaced is meets ih =>
    subst start
    cases within with
    | var read =>
      have there := agrees.replaced _ _ read is
      obtain ⟨s, reaches, rest⟩ := ih (agrees.closed _ _ read there) meets.sends rfl
      exact ⟨s, .bound there reaches, rest⟩
  | inserted is meets =>
    cases start
    obtain rfl := Option.some.inj (found.symm.trans (agrees.inserted p _ is))
    exact ⟨_, .here, within, meets.sends⟩

/-- **What the first state reaches, the second reaches as well**, after the moves. -/
theorem Agrees.reaches (agrees : Agrees m bare follow next kept σ σ' regs regs' reads assigns)
    (reaches : Reaches σ r t) : ∀ {r'}, r.Within reads assigns → m.Sends bare r r' →
      ∃ t', Reaches σ' r' t' ∧ m.Sends bare t t' := by
  induction reaches with
  | here => exact fun _ sends => ⟨_, .here, sends⟩
  | bound bound _ ih =>
    intro r' within sends
    cases within with
    | var read =>
      obtain ⟨s', first, sends⟩ := agrees.holds read bound sends
      obtain ⟨t', rest, sends⟩ := ih (agrees.closed _ _ read bound) sends
      exact ⟨t', first.trans rest, sends⟩
  | part mem _ ih =>
    intro r' within sends
    obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
    obtain ⟨_, _, _, _, pass, pass', _, _, within, heads⟩ := agrees.heads sends.meets within
    cases pass
    cases within with
    | shared parts =>
      cases heads with
      | shared len sends =>
        obtain ⟨s', at_i'⟩ := getElem?_partner len at_i
        obtain ⟨t', rest, sends⟩ := ih (parts _ mem) (sends i _ _ at_i at_i')
        exact ⟨t', pass'.reaches.trans (.part (List.mem_of_getElem? at_i') rest), sends⟩
      | constant => cases mem
  | cell mem _ ih =>
    intro r' within sends
    obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
    obtain ⟨_, _, _, _, pass, pass', _, _, within, heads⟩ := agrees.heads sends.meets within
    cases pass
    cases within with
    | located parts =>
      cases heads with
      | located len moved =>
        obtain ⟨q, at_i'⟩ := getElem?_partner len at_i
        obtain ⟨t', rest, sends⟩ := ih (.var (parts _ mem).1) (.moved (moved i _ _ at_i at_i'))
        exact ⟨t', pass'.reaches.trans (.cell (List.mem_of_getElem? at_i') rest), sends⟩
      | plain _ len sends =>
        obtain ⟨s', at_i'⟩ := getElem?_partner len at_i
        obtain ⟨t', rest, sends⟩ := ih (.var (parts _ mem).1) (sends i _ _ at_i at_i')
        exact ⟨t', pass'.reaches.trans (.part (List.mem_of_getElem? at_i') rest), sends⟩

/-- **And what the second state reaches, the first reaches.** -/
theorem Agrees.reaches_back (agrees : Agrees m bare follow next kept σ σ' regs regs' reads assigns)
    (reaches : Reaches σ' r' t') : ∀ {r}, r.Within reads assigns → m.Sends bare r r' →
      ∃ t, Reaches σ r t ∧ t.Within reads assigns ∧ m.Sends bare t t' := by
  induction reaches with
  | here => exact fun within sends => ⟨_, .here, within, sends⟩
  | bound bound _ ih =>
    intro r within sends
    obtain ⟨s, first, within, sends⟩ := agrees.holds_back bound within sends
    obtain ⟨t, rest, last⟩ := ih within sends
    exact ⟨t, first.trans rest, last⟩
  | part mem _ ih =>
    intro r within sends
    obtain ⟨i, at_i'⟩ := List.mem_iff_getElem?.1 mem
    obtain ⟨_, _, _, _, pass, pass', _, _, within, heads⟩ := agrees.heads sends.meets within
    cases pass'
    cases heads with
    | shared len sends =>
      cases within with
      | shared parts =>
        obtain ⟨u, at_i⟩ := getElem?_partner len.symm at_i'
        have mem := List.mem_of_getElem? at_i
        obtain ⟨t, rest, last⟩ := ih (parts _ mem) (sends i _ _ at_i at_i')
        exact ⟨t, pass.reaches.trans (.part mem rest), last⟩
    | plain _ len sends =>
      cases within with
      | located parts =>
        obtain ⟨u, at_i⟩ := getElem?_partner len.symm at_i'
        have mem := List.mem_of_getElem? at_i
        obtain ⟨t, rest, last⟩ := ih (.var (parts _ mem).1) (sends i _ _ at_i at_i')
        exact ⟨t, pass.reaches.trans (.cell mem rest), last⟩
  | cell mem _ ih =>
    intro r within sends
    obtain ⟨i, at_i'⟩ := List.mem_iff_getElem?.1 mem
    obtain ⟨_, _, _, _, pass, pass', _, _, within, heads⟩ := agrees.heads sends.meets within
    cases pass'
    cases heads with
    | located len moved =>
      cases within with
      | located parts =>
        obtain ⟨u, at_i⟩ := getElem?_partner len.symm at_i'
        have mem := List.mem_of_getElem? at_i
        obtain ⟨t, rest, last⟩ := ih (.var (parts _ mem).1) (.moved (moved i _ _ at_i at_i'))
        exact ⟨t, pass.reaches.trans (.cell mem rest), last⟩
    | constant => cases mem

/-- What corresponds to the place of a variable leads to this variable. -/
theorem Agrees.passes_moved (agrees : Agrees m bare follow next kept σ σ' regs regs' reads assigns)
    (fits : m.Fits next next') (moved : m.moved v p) (within : r.Within reads assigns)
    (sends : m.Sends bare r (.var p)) : ∃ l, Passes σ r l (.var v) := by
  obtain ⟨l, _, _, _, pass, pass', _, inserted, _, heads⟩ := agrees.heads sends.meets within
  cases pass' with
  | here => cases heads with
    | moved moved' => exact fits.apart moved' moved ▸ ⟨l, pass⟩
  | bound => exact (inserted p (.head _)).elim fun _ is => (fits.exclusive' moved is).elim

/-- **Where following ends in the second state, it ends in the first.** -/
theorem Agrees.leads_back (agrees : Agrees m bare follow next kept σ σ' regs regs' reads assigns)
    (path : Leads σ' r' l t') (within : r.Within reads assigns) (sends : m.Sends bare r r') :
    ∃ l t, Leads σ r l t := by
  induction len : l.length using Nat.strongRecOn generalizing l r r' with
  | ind n ih =>
    obtain ⟨_, _, _, _, pass, pass', _, _, within, heads⟩ := agrees.heads sends.meets within
    obtain ⟨l, rfl, path⟩ := pass'.split path
    cases heads with
    | @moved v p moved =>
      cases within with
      | var read =>
        have rel := agrees.moved v p read moved
        cases path with
        | free free =>
          rw [free] at rel
          generalize there : σ v = content at rel
          cases rel
          exact ⟨_, _, pass.leads (.free there)⟩
        | @bound _ _ _ l bound path =>
          rw [bound] at rel
          generalize there : σ v = content at rel
          cases rel with
          | some sends =>
            obtain ⟨_, _, path⟩ := ih l.length
              (by rw [← len, List.length_append, List.length_cons]; omega) path
              (agrees.closed v _ read there) sends rfl
            exact ⟨_, _, pass.leads (.bound there path)⟩
    | shared | constant => exact ⟨_, _, pass.leads .shared⟩
    | located | plain => exact ⟨_, _, pass.leads .located⟩

/-- The variables that correspond to something in a region. -/
def Moves.image (m : Moves F) (bare : F → ℕ → Prop) (reads assigns : ℕ → Prop) (p : ℕ) : Prop :=
  ∃ r : Ref F, r.Within reads assigns ∧ m.Sends bare r (.var p)

/-- Each of them is the place of a variable of the region, or the second state has inserted it. -/
theorem Agrees.of_image (agrees : Agrees m bare follow next kept σ σ' regs regs' reads assigns)
    (image : m.image bare reads assigns p) :
    (∃ t, m.inserted p t) ∨ ∃ v, reads v ∧ m.moved v p := by
  obtain ⟨r, within, sends⟩ := image
  obtain ⟨_, _, _, _, _, pass', _, inserted, within, heads⟩ := agrees.heads sends.meets within
  cases pass' with
  | bound => exact .inl (inserted p (.head _))
  | here => cases heads with
    | moved moved => cases within with
      | var read => exact .inr ⟨_, read, moved⟩

/-- The image of a reference stays among the variables that correspond to something. -/
theorem Agrees.within_image
    (agrees : Agrees m bare follow next kept σ σ' regs regs' reads assigns) :
    ∀ (r' : Ref F) {r : Ref F}, r.Within reads assigns → m.Sends bare r r' →
      r'.Within (m.image bare reads assigns) fun p => ∃ v, assigns v ∧ m.moved v p
  | .var _, r, within, sends => .var ⟨r, within, sends⟩
  | .shared _ args', r, within, sends => .shared fun s' mem => by
    obtain ⟨i, at_i'⟩ := List.mem_iff_getElem?.1 mem
    obtain ⟨_, _, _, _, _, pass', _, _, within, heads⟩ := agrees.heads sends.meets within
    cases pass'
    cases heads with
    | shared len sends =>
      cases within with
      | shared parts =>
        obtain ⟨u, at_i⟩ := getElem?_partner len.symm at_i'
        exact agrees.within_image s' (parts u (List.mem_of_getElem? at_i))
          (sends i u s' at_i at_i')
    | plain _ len sends =>
      cases within with
      | located parts =>
        obtain ⟨w, at_i⟩ := getElem?_partner len.symm at_i'
        exact agrees.within_image s' (.var (parts w (List.mem_of_getElem? at_i)).1)
          (sends i w s' at_i at_i')
  | .located _ places, r, within, sends => .located fun p mem => by
    obtain ⟨i, at_i'⟩ := List.mem_iff_getElem?.1 mem
    obtain ⟨_, _, _, _, _, pass', _, _, within, heads⟩ := agrees.heads sends.meets within
    cases pass'
    cases heads with
    | located len moved =>
      cases within with
      | located parts =>
        obtain ⟨w, at_i⟩ := getElem?_partner len.symm at_i'
        obtain ⟨read, assign⟩ := parts w (List.mem_of_getElem? at_i)
        have moved := moved i w p at_i at_i'
        exact ⟨⟨.var w, .var read, .moved moved⟩, w, assign, moved⟩
    | constant => cases mem
termination_by r' => sizeOf r'
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem mem
    simp only [Ref.shared.sizeOf_spec]
    omega

/-- **What corresponds to a region of reached variables is such a region of the second state.** -/
theorem Agrees.image (agrees : Agrees m bare follow next kept σ σ' regs regs' reads assigns)
    (reached : follow ≠ .all) (fits : m.Fits next next')
    (keeps : ∀ k, Option.Rel (m.Sends bare) (kept k) (kept' k)) :
    Region follow next' kept' σ' regs' (m.image bare reads assigns)
      fun p => ∃ v, assigns v ∧ m.moved v p where
  closed := by
    rintro p r' ⟨r, within, sends⟩ found
    obtain ⟨s, _, within, sends⟩ := agrees.holds_back found within sends
    exact agrees.within_image r' within sends
  within r' mem := by
    obtain ⟨i, at_i'⟩ := List.mem_iff_getElem?.1 mem
    obtain ⟨len, sends⟩ := forall₂_iff_getElem?.1 agrees.registers
    obtain ⟨r, at_i⟩ := getElem?_partner len.symm at_i'
    exact agrees.within_image r' (agrees.within r (List.mem_of_getElem? at_i))
      (sends i r r' at_i at_i')
  kept_within k r' found := by
    have rel := keeps k
    rw [found] at rel
    generalize there : kept k = content at rel
    cases rel with
    | some sends => exact agrees.within_image r' (agrees.kept_within k _ there) sends
  every all := (reached all).elim
  ends _ p image := by
    refine ⟨(agrees.of_image image).elim (fun ⟨_, is⟩ => fits.inserted_lt is)
      fun ⟨_, _, moved⟩ => fits.place_lt moved, ?_⟩
    obtain ⟨r, within, sends⟩ := image
    obtain ⟨l, t, path⟩ := agrees.toRegion.path reached within
    obtain ⟨_, l', t', path', _⟩ := agrees.leads fits path within sends
    exact ⟨l', t', path'⟩

end Agrees

/-! ## Records between two marks -/

/-- The records of the writes that a retry undoes, oldest first: a variable and what it held. -/
abbrev Log (F : Type u) : Type u := List ((_ : ℕ) × Option (Ref F))

/-- The log has a record of `w` between the two marks: a write that a retry to the older mark
undoes, and one to the newer mark does not. -/
def Recorded (log : Log F) (older newer w : ℕ) : Prop :=
  ∃ record ∈ (log.take newer).drop older, record.1 = w

section Recorded

variable {log : Log F} {older newer m v w : ℕ}

theorem recorded_length : Recorded log older log.length w ↔
    ∃ record ∈ log.drop older, record.1 = w := by
  rw [Recorded, List.take_length]

theorem not_recorded_self : ¬ Recorded log m m w := by
  rintro ⟨record, mem, _⟩
  rw [List.drop_eq_nil_of_le (List.length_take_le _ _)] at mem
  cases mem

theorem Recorded.above (recorded : Recorded log older newer w) :
    ∃ record ∈ log.drop older, record.1 = w := by
  obtain ⟨record, mem, eq⟩ := recorded
  rw [List.drop_take] at mem
  exact ⟨record, List.mem_of_mem_take mem, eq⟩

/-- A retry to a newer mark keeps the interval. -/
theorem recorded_take (le : newer ≤ m) : Recorded (log.take m) older newer w ↔
    Recorded log older newer w := by
  rw [Recorded, List.take_take, Nat.min_eq_left le, Recorded]

theorem recorded_append (le : newer ≤ log.length) (record : (_ : ℕ) × Option (Ref F)) :
    Recorded (log ++ [record]) older newer w ↔ Recorded log older newer w := by
  rw [Recorded, List.take_append_of_le_length le, Recorded]

theorem recorded_append_length (le : older ≤ log.length) (record : (_ : ℕ) × Option (Ref F)) :
    Recorded (log ++ [record]) older (log.length + 1) w ↔
      Recorded log older log.length w ∨ record.1 = w := by
  have all : log.length + 1 = (log ++ [record]).length := by simp
  rw [all, recorded_length, recorded_length, List.drop_append_of_le_length le]
  simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]

end Recorded

/-- Whether the second state must have a record of the first, when the newer of two readers can
assign its variable, or not, and the older can reach it, or not. -/
def Follow.asks : Follow → Prop → Prop → Prop
  | .all, _, _ => True
  | .assigned, assigns, reads => assigns ∧ reads
  | .none, _, _ => False

theorem Follow.asks_mono {follow : Follow} {assigns reads assigns' reads' : Prop}
    (asks : follow.asks assigns reads) (assign : assigns → assigns') (read : reads → reads') :
    follow.asks assigns' reads' := by
  cases follow with
  | all => trivial
  | assigned => exact ⟨assign asks.1, read asks.2⟩
  | none => exact asks

/-- Between the marks of two readers the second state has no record that the first lacks, and has
those that it must have. -/
structure Keeps (m : Moves F) (follow : Follow) (log log' : Log F)
    (newer newer' older older' : ℕ) (assigns reads : ℕ → Prop) : Prop where
  no_new : ∀ p, Recorded log' older' newer' p → ∃ v, m.moved v p ∧ Recorded log older newer v
  still : ∀ v, follow.asks (assigns v) (reads v) → Recorded log older newer v →
    ∃ p, m.moved v p ∧ Recorded log' older' newer' p
  marks : older ≤ newer
  marks' : older' ≤ newer'

/-! ## Two states that run alike -/

/-- A saved alternative as it is in two states, with its region of the first: the variables, and
those of them that it can assign. -/
structure Reader (F : Type u) where
  old : Choice F
  new : Choice F
  reads : ℕ → Prop
  assigns : ℕ → Prop

/-- **Two states that run alike.** Every reader of the second, the computation itself and each
saved alternative, finds what it finds in the first, after the moves; and the logs correspond as far
as a later write can tell. -/
structure Sim (m : Moves F) (bare : F → ℕ → Prop) (follow : Follow) (c c' : State F)
    (reads assigns : ℕ → Prop) (saved : List (Reader F)) : Prop where
  live : c.live = saved.map (·.old)
  live' : c'.live = saved.map (·.new)
  fits : m.Fits c.next c'.next
  kept : ∀ k, Option.Rel (m.Sends bare) (c.kept k) (c'.kept k)
  now : Agrees m bare follow c.next c.kept c.heap.store c'.heap.store c.regs c'.regs reads assigns
  later : ∀ a ∈ saved, Agrees m bare follow c.next c.kept (seen c.heap a.old.mark)
    (seen c'.heap a.new.mark) a.old.regs a.new.regs a.reads a.assigns
  newest : ∀ b ∈ saved, Keeps m follow c.heap.log c'.heap.log c.heap.log.length c'.heap.log.length
    b.old.mark b.new.mark assigns b.reads
  older : saved.Pairwise fun a b => Keeps m follow c.heap.log c'.heap.log a.old.mark a.new.mark
    b.old.mark b.new.mark a.assigns b.reads
  logged : ∀ a ∈ saved, ∀ record ∈ c.heap.log.drop a.old.mark, record.1 < c.next

section Sim

variable {m m' : Moves F} {bare : F → ℕ → Prop} {follow : Follow} {c c' : State F}
  {reads assigns : ℕ → Prop} {saved : List (Reader F)} {r r' : Ref F} {x : ℕ} {log log' : Log F}

theorem Keeps.mono {newer newer' older older' : ℕ}
    (keeps : Keeps m follow log log' newer newer' older older' assigns reads) (sub : m.Sub m') :
    Keeps m' follow log log' newer newer' older older' assigns reads where
  no_new p recorded :=
    let ⟨v, moved, recorded⟩ := keeps.no_new p recorded
    ⟨v, sub.1 _ _ moved, recorded⟩
  still v asks recorded :=
    let ⟨p, moved, recorded⟩ := keeps.still v asks recorded
    ⟨p, sub.1 _ _ moved, recorded⟩
  marks := keeps.marks
  marks' := keeps.marks'

/-- Following ends in a region of reached variables. -/
theorem Sim.ends (sim : Sim m bare follow c c' reads assigns saved) (reached : follow ≠ .all) :
    Ends c := fun _ read => sim.now.path reached (sim.now.within_of_reads read)

/-- **Following ends in the one state exactly when it ends in the other**, for all that the
computation reads. -/
theorem Sim.ends_iff (sim : Sim m bare follow c c' reads assigns saved) : Ends c ↔ Ends c' := by
  obtain ⟨len, sends⟩ := forall₂_iff_getElem?.1 sim.now.registers
  constructor
  · have back : ∀ {s s' r' : Ref F}, s.Within reads assigns → m.Sends bare s s' → Reads c s →
        Reaches c'.heap.store s' r' → Ends c → ∃ l t, Leads c'.heap.store r' l t := by
      intro s s' r' within sends read reaches ends
      obtain ⟨r, reaches, within, sends⟩ := sim.now.reaches_back reaches within sends
      obtain ⟨l, t, path⟩ := ends r (read.trans reaches)
      obtain ⟨_, l', t', path', _⟩ := sim.now.leads sim.fits path within sends
      exact ⟨l', t', path'⟩
    rintro ends r' (⟨s', mem, reaches⟩ | ⟨k, s', found, reaches⟩)
    · obtain ⟨i, at_i'⟩ := List.mem_iff_getElem?.1 mem
      obtain ⟨s, at_i⟩ := getElem?_partner len.symm at_i'
      have mem := List.mem_of_getElem? at_i
      exact back (sim.now.within s mem) (sends i s s' at_i at_i') (.inl ⟨s, mem, .here⟩) reaches
        ends
    · have rel := sim.kept k
      rw [found] at rel
      generalize there : c.kept k = content at rel
      cases rel with
      | some sends =>
        exact back (sim.now.kept_within k _ there) sends (.inr ⟨k, _, there, .here⟩) reaches ends
  · have back : ∀ {s s' r : Ref F}, s.Within reads assigns → m.Sends bare s s' → Reads c' s' →
        Reaches c.heap.store s r → Ends c' → ∃ l t, Leads c.heap.store r l t := by
      intro s s' r within sends read reaches ends
      obtain ⟨r', reaches', sends⟩ := sim.now.reaches reaches within sends
      obtain ⟨l, t, path⟩ := ends r' (read.trans reaches')
      exact sim.now.leads_back path (reaches.within sim.now.closed within) sends
    rintro ends r (⟨s, mem, reaches⟩ | ⟨k, s, found, reaches⟩)
    · obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
      obtain ⟨s', at_i'⟩ := getElem?_partner len at_i
      exact back (sim.now.within s mem) (sends i s s' at_i at_i')
        (.inl ⟨s', List.mem_of_getElem? at_i', .here⟩) reaches ends
    · have rel := sim.kept k
      rw [found] at rel
      generalize there : c'.kept k = content at rel
      cases rel with
      | some sends =>
        exact back (sim.now.kept_within k s found) sends (.inr ⟨k, _, there, .here⟩) reaches ends

/-- Corresponding references have corresponding ends, where following ends. -/
theorem Sim.deref (sim : Sim m bare follow c c' reads assigns saved)
    (ends : ∃ l t, Leads c.heap.store r l t) (within : r.Within reads assigns)
    (sends : m.Sends bare r r') :
    (∃ l, Leads c.heap.store r l (c.deref r)) ∧ (c.deref r).Within reads assigns ∧
      m.Heads bare (m.Sends bare) (c.deref r) (c'.deref r') := by
  obtain ⟨l, t, path⟩ := ends
  obtain ⟨inside, l', t', path', places, rest⟩ := sim.now.leads sim.fits path within sends
  have here : c.deref r = t := path.chase_eq (path.length_le inside)
  have there : c'.deref r' = t' := path'.chase_eq (path'.length_le places)
  rw [here, there]
  exact ⟨⟨l, path⟩, rest⟩

/-- What two states that run alike find in the same register. -/
inductive Found (m : Moves F) (bare : F → ℕ → Prop) (reads assigns : ℕ → Prop) :
    Option (Ref F) → Option (Ref F) → Prop
  | nothing : Found m bare reads assigns none none
  | free {v p : ℕ} : m.moved v p → reads v →
      Found m bare reads assigns (some (.var v)) (some (.var p))
  | shared {f : F} {args args' : List (Ref F)} : args.length = args'.length →
      (∀ (i : ℕ) (r r' : Ref F), args[i]? = some r → args'[i]? = some r' → m.Sends bare r r') →
      (∀ r ∈ args, r.Within reads assigns) →
      Found m bare reads assigns (some (.shared f args)) (some (.shared f args'))
  | located {f : F} {cells places : List ℕ} : cells.length = places.length →
      (∀ (i w p : ℕ), cells[i]? = some w → places[i]? = some p → m.moved w p) →
      (∀ w ∈ cells, reads w ∧ assigns w) →
      Found m bare reads assigns (some (.located f cells)) (some (.located f places))
  | plain {f : F} {cells : List ℕ} {args' : List (Ref F)} : bare f cells.length →
      cells.length = args'.length →
      (∀ (i w : ℕ) (r' : Ref F), cells[i]? = some w → args'[i]? = some r' →
        m.Sends bare (.var w) r') →
      (∀ w ∈ cells, reads w ∧ assigns w) →
      Found m bare reads assigns (some (.located f cells)) (some (.shared f args'))
  | constant {f : F} : bare f 0 →
      Found m bare reads assigns (some (.shared f [])) (some (.located f []))

theorem Found.rel {a a' : Option (Ref F)} (found : Found m bare reads assigns a a') :
    Option.Rel (fun r r' => m.Heads bare (m.Sends bare) r r' ∧ r.Within reads assigns) a a' := by
  cases found with
  | nothing => exact .none
  | free moved read => exact .some ⟨.moved moved, .var read⟩
  | shared len sends parts => exact .some ⟨.shared len sends, .shared parts⟩
  | located len moved parts => exact .some ⟨.located len moved, .located parts⟩
  | plain ok len sends parts => exact .some ⟨.plain ok len sends, .located parts⟩
  | constant ok => exact .some ⟨.constant ok, .shared nofun⟩

theorem Sim.value (sim : Sim m bare follow c c' reads assigns saved) (ends : RegistersEnd c)
    (x : ℕ) : Found m bare reads assigns (c.value x) (c'.value x) := by
  obtain ⟨len, all⟩ := forall₂_iff_getElem?.1 sim.now.registers
  simp only [State.value]
  cases at_x : c.regs[x]? with
  | none =>
    rw [List.getElem?_eq_none_iff.2 (len ▸ List.getElem?_eq_none_iff.1 at_x)]
    exact .nothing
  | some r =>
    obtain ⟨r', at_x'⟩ := getElem?_partner len at_x
    have mem := List.mem_of_getElem? at_x
    obtain ⟨_, within, heads⟩ :=
      sim.deref (ends r mem) (sim.now.within r mem) (all x r r' at_x at_x')
    rw [at_x']
    simp only [Option.map_some]
    generalize c.deref r = t at within heads
    generalize c'.deref r' = t' at heads
    cases within with
    | var read => cases heads with
      | moved moved => exact .free moved read
    | shared parts => cases heads with
      | shared len sends => exact .shared len sends parts
      | constant ok => exact .constant ok
    | located parts => cases heads with
      | located len moved => exact .located len moved parts
      | plain ok len sends => exact .plain ok len sends parts

/-- The value of a register is a free variable or a term, and it is not a new variable. -/
theorem Sim.value_ends (sim : Sim m bare follow c c' reads assigns saved) (ends : RegistersEnd c)
    (value : c.value x = some r) : Leads c.heap.store r [] r ∧ r ≠ .var c.next := by
  obtain ⟨s, at_x, rfl⟩ := Option.map_eq_some_iff.1 value
  obtain ⟨len, all⟩ := forall₂_iff_getElem?.1 sim.now.registers
  obtain ⟨s', at_x'⟩ := getElem?_partner len at_x
  have mem := List.mem_of_getElem? at_x
  obtain ⟨⟨_, path⟩, _, heads⟩ :=
    sim.deref (ends s mem) (sim.now.within s mem) (all x s s' at_x at_x')
  refine ⟨path.ends, fun eq => ?_⟩
  rw [eq] at heads
  generalize c'.deref s' = t' at heads
  cases heads with
  | moved moved => exact Nat.lt_irrefl _ (sim.fits.moved_lt moved)

/-! ### Registers, new variables and records in both states -/

theorem Sim.push (sim : Sim m bare follow c c' reads assigns saved)
    (within : r.Within reads assigns) (sends : m.Sends bare r r') :
    Sim m bare follow (c.push r) (c'.push r') reads assigns saved where
  live := sim.live
  live' := sim.live'
  fits := sim.fits
  kept := sim.kept
  now :=
    { sim.now with
      registers := List.rel_append sim.now.registers (.cons sends .nil)
      within := fun s mem => (List.mem_append.1 mem).elim (sim.now.within s) fun mem =>
        List.mem_singleton.1 mem ▸ within }
  later := sim.later
  newest := sim.newest
  older := sim.older
  logged := sim.logged

/-- No record is of a new variable. -/
theorem Sim.keeps_new (sim : Sim m bare follow c c' reads assigns saved) (sub : m.Sub m')
    {b : Reader F} (mem : b ∈ saved) :
    Keeps m' follow c.heap.log c'.heap.log c.heap.log.length c'.heap.log.length b.old.mark
      b.new.mark (fun v => assigns v ∨ v = c.next) b.reads := by
  have keeps := (sim.newest b mem).mono sub
  refine ⟨keeps.no_new, fun v asks recorded => ?_, keeps.marks, keeps.marks'⟩
  obtain ⟨record, above, eq⟩ := recorded.above
  have lt := sim.logged b mem record above
  exact keeps.still v (Follow.asks_mono asks (fun h => h.resolve_right (by omega)) id) recorded

/-- So every alternative finds the first content in it. -/
theorem Sim.seen_new (sim : Sim m bare follow c c' reads assigns saved) {a : Reader F}
    (mem : a ∈ saved) (content : Option (Ref F)) :
    seen (c.new content).heap a.old.mark =
      Function.update (seen c.heap a.old.mark) c.next content :=
  seen_overwrite_of_unrecorded _ _ fun record above =>
    Nat.ne_of_lt (sim.logged a mem record above)

/-- A new variable in both. -/
theorem Sim.allocate (sim : Sim m bare follow c c' reads assigns saved)
    {content content' : Option (Ref F)} (within : ∀ s, content = some s → s.Within reads assigns)
    (sends : Option.Rel (m.Sends bare) content content') (location location' : ℕ → Bool) :
    Sim (m.move c.next c'.next) bare follow {c.new content with location := location}
      {c'.new content' with location := location'} (fun v => reads v ∨ v = c.next)
      (fun v => assigns v ∨ v = c.next) saved := by
  have sub := m.sub_move c.next c'.next
  refine ⟨sim.live, sim.live', sim.fits.move, fun k => sends_mono (sim.kept k) sub,
    sim.now.allocate sim.fits (.add ..) (fun _ => within) sends, fun a mem => ?_,
    fun b mem => sim.keeps_new sub mem, sim.older.imp fun keeps => keeps.mono sub,
    fun a mem record above => Nat.lt_succ_of_lt (sim.logged a mem record above)⟩
  have there : seen (c'.new content').heap a.new.mark =
      Function.update (seen c'.heap a.new.mark) c'.next content' := by
    refine seen_overwrite_of_unrecorded _ _ fun record above => Nat.ne_of_lt ?_
    obtain ⟨v, moved, _⟩ := (sim.newest a mem).no_new _ (recorded_length.2 ⟨record, above, rfl⟩)
    exact sim.fits.place_lt moved
  show Agrees _ bare follow (c.next + 1) c.kept (seen (c.new content).heap a.old.mark)
    (seen (c'.new content').heap a.new.mark) _ _ _ _
  rw [sim.seen_new mem, there]
  exact (sim.later a mem).allocate sim.fits (.same ..)
    (fun read s _ => (sim.later a mem).within_of_new read s) sends

/-- A new variable in the first state only, for a term that the second uses directly. -/
theorem Sim.replace (sim : Sim m bare follow c c' reads assigns saved)
    (within : r.Within reads assigns) (location : ℕ → Bool) :
    Sim (m.replace c.next r) bare follow {c.new (some r) with location := location} c'
      (fun v => reads v ∨ v = c.next) (fun v => assigns v ∨ v = c.next) saved := by
  have sub := m.sub_replace c.next r
  refine ⟨sim.live, sim.live', sim.fits.replace r, fun k => sends_mono (sim.kept k) sub,
    sim.now.replace sim.fits (.add ..) fun _ => within, fun a mem => ?_,
    fun b mem => sim.keeps_new sub mem, sim.older.imp fun keeps => keeps.mono sub,
    fun a mem record above => Nat.lt_succ_of_lt (sim.logged a mem record above)⟩
  show Agrees _ bare follow (c.next + 1) c.kept (seen (c.new (some r)).heap a.old.mark) _ _ _ _ _
  rw [sim.seen_new mem]
  exact (sim.later a mem).replace sim.fits (.same ..) fun read =>
    (sim.later a mem).within_of_new read r

/-- A recorded write in both. -/
theorem Sim.write (sim : Sim m bare follow c c' reads assigns saved) {w p : ℕ}
    {content content' : Option (Ref F)} (moved : m.moved w p)
    (within : ∀ s, content = some s → s.Within reads assigns)
    (avoids : ∀ s, content = some s → Leads c.heap.store s [] s ∧ s ≠ .var w)
    (sends : Option.Rel (m.Sends bare) content content') :
    Sim m bare follow {c with heap := c.heap.write w content}
      {c' with heap := c'.heap.write p content'} reads assigns saved := by
  refine ⟨sim.live, sim.live', sim.fits, sim.kept,
    sim.now.update sim.fits moved within (fun _ => avoids) sends, fun a mem => ?_, fun b mem => ?_,
    ?_, fun a mem record above => ?_⟩
  · show Agrees m bare follow c.next c.kept (seen (c.heap.write w content) a.old.mark)
      (seen (c'.heap.write p content') a.new.mark) _ _ _ _
    rw [seen_write _ _ (sim.newest a mem).marks, seen_write _ _ (sim.newest a mem).marks']
    exact sim.later a mem
  · have keeps := sim.newest b mem
    have length : (c.heap.write w content).log.length = c.heap.log.length + 1 := by
      simp [Logged.write]
    have length' : (c'.heap.write p content').log.length = c'.heap.log.length + 1 := by
      simp [Logged.write]
    show Keeps m follow (c.heap.log ++ [⟨w, c.heap.store w⟩])
      (c'.heap.log ++ [⟨p, c'.heap.store p⟩]) (c.heap.write w content).log.length
      (c'.heap.write p content').log.length _ _ _ _
    rw [length, length']
    refine ⟨fun q recorded => ?_, fun v asks recorded => ?_, Nat.le_succ_of_le keeps.marks,
      Nat.le_succ_of_le keeps.marks'⟩
    · rcases (recorded_append_length keeps.marks' _).1 recorded with recorded | rfl
      · obtain ⟨v, moved, recorded⟩ := keeps.no_new q recorded
        exact ⟨v, moved, (recorded_append_length keeps.marks _).2 (.inl recorded)⟩
      · exact ⟨w, moved, (recorded_append_length keeps.marks _).2 (.inr rfl)⟩
    · rcases (recorded_append_length keeps.marks _).1 recorded with recorded | rfl
      · obtain ⟨q, moved, recorded⟩ := keeps.still v asks recorded
        exact ⟨q, moved, (recorded_append_length keeps.marks' _).2 (.inl recorded)⟩
      · exact ⟨p, moved, (recorded_append_length keeps.marks' _).2 (.inr rfl)⟩
  · refine sim.older.imp_of_mem fun {a b} mem _ keeps => ?_
    have le := (sim.newest a mem).marks
    have le' := (sim.newest a mem).marks'
    refine ⟨fun q recorded => ?_, fun v asks recorded => ?_, keeps.marks, keeps.marks'⟩
    · obtain ⟨v, moved, recorded⟩ := keeps.no_new q ((recorded_append le' _).1 recorded)
      exact ⟨v, moved, (recorded_append le _).2 recorded⟩
    · obtain ⟨q, moved, recorded⟩ := keeps.still v asks ((recorded_append le _).1 recorded)
      exact ⟨q, moved, (recorded_append le' _).2 recorded⟩
  · simp only [Logged.write, List.drop_append_of_le_length (sim.newest a mem).marks,
      List.mem_append, List.mem_singleton] at above
    rcases above with above | rfl
    · exact sim.logged a mem record above
    · exact sim.fits.moved_lt moved

/-! ### Writes that last -/

/-- What the current reader can reach without a record that a retry would undo, every alternative
finds the same. So the regions of the alternatives may be extended by it. A region that has every
variable has it already. -/
theorem Sim.extend (sim : Sim m bare follow c c' reads assigns saved)
    (within : r.Within reads assigns) (settled : follow ≠ .all → Unrecorded c r) :
    ∃ saved', Sim m bare follow c c' reads assigns saved' ∧
      ∀ a ∈ saved', r.Within a.reads a.assigns ∧ (follow ≠ .all →
        Leads c.heap.store r [] r → Leads (seen c.heap a.old.mark) r [] r) := by
  by_cases reached : follow = .all
  · exact ⟨saved, sim, fun a mem => ⟨r.within_of_every ((sim.later a mem).every reached),
      fun not_all => (not_all reached).elim⟩⟩
  have settled := settled reached
  let extend (a : Reader F) : Reader F :=
    { a with
      reads := fun v => a.reads v ∨ Reaches c.heap.store r (.var v)
      assigns := fun w => a.assigns w ∨
        ∃ f cells, w ∈ cells ∧ Reaches c.heap.store r (.located f cells) }
  have region : ∀ (a : Reader F) t, Reaches c.heap.store r t →
      t.Within (extend a).reads (extend a).assigns := fun a t reaches =>
    (within_of_closed (P := Reaches c.heap.store r) (fun _ _ => Reaches.trans) t reaches).mono
      (fun _ => .inr) fun _ _ => .inr
  have grow : ∀ (a : Reader F) {t : Ref F}, t.Within a.reads a.assigns →
      t.Within (extend a).reads (extend a).assigns := fun a t h =>
    h.mono (fun _ => .inl) fun _ _ => .inl
  have unrecorded : ∀ a ∈ saved, ∀ v, Reaches c.heap.store r (.var v) →
      ∀ record ∈ c.heap.log.drop a.old.mark, record.1 ≠ v := fun a mem v reaches =>
    settled v reaches a.old (by rw [sim.live]; exact List.mem_map_of_mem mem)
  refine ⟨saved.map extend, ⟨?_, ?_, sim.fits, sim.kept, sim.now, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [sim.live, List.map_map]; rfl
  · rw [sim.live', List.map_map]; rfl
  · intro a' mem'
    obtain ⟨a, mem, rfl⟩ := List.mem_map.1 mem'
    have old := sim.later a mem
    have same : ∀ v, Reaches c.heap.store r (.var v) →
        seen c.heap a.old.mark v = c.heap.store v := fun v reaches =>
      seen_of_unrecorded _ (unrecorded a mem v reaches)
    refine ⟨⟨?_, fun s mem => grow a (old.within s mem),
      fun k s found => grow a (old.kept_within k s found), fun all => (reached all).elim, ?_⟩,
      ?_, ?_, old.inserted, old.registers⟩
    · rintro v s (read | reaches) found
      · exact grow a (old.closed v s read found)
      · have found : seen c.heap a.old.mark v = some s := found
        rw [same v reaches] at found
        exact region a s (reaches.trans (.bound found .here))
    · rintro _ v (read | reaches)
      · exact old.ends reached v read
      · cases reaches.within sim.now.closed within with
        | var read =>
          obtain ⟨lt, l, t, path⟩ := sim.now.ends reached v read
          refine ⟨lt, l, t,
            path.congr (fun u mem => same u (reaches.trans (path.reaches_mem mem))) ?_⟩
          rintro u rfl
          exact (same u (reaches.trans path.reaches)).trans path.free_end
    · rintro v p (read | reaches) moved
      · exact old.moved v p read moved
      · have same' : seen c'.heap a.new.mark p = c'.heap.store p := by
          refine seen_of_unrecorded _ fun record above eq => ?_
          obtain ⟨u, moved', recorded⟩ :=
            (sim.newest a mem).no_new p (recorded_length.2 ⟨record, above, eq⟩)
          obtain ⟨record, above, eq⟩ := recorded_length.1 recorded
          exact unrecorded a mem v reaches record above (eq.trans (sim.fits.apart moved' moved))
        show Option.Rel _ (seen c.heap a.old.mark v) (seen c'.heap a.new.mark p)
        rw [same v reaches, same']
        cases reaches.within sim.now.closed within with
        | var read => exact sim.now.moved v p read moved
    · rintro v t (read | reaches) replaced
      · exact old.replaced v t read replaced
      · cases reaches.within sim.now.closed within with
        | var read => exact (same v reaches).trans (sim.now.replaced v t read replaced)
  · intro b' mem'
    obtain ⟨b, mem, rfl⟩ := List.mem_map.1 mem'
    have keeps := sim.newest b mem
    refine ⟨keeps.no_new, fun v asks recorded => keeps.still v ?_ recorded, keeps.marks,
      keeps.marks'⟩
    refine Follow.asks_mono asks id fun read => read.resolve_right fun reaches => ?_
    obtain ⟨record, above, eq⟩ := recorded_length.1 recorded
    exact unrecorded b mem v reaches record above eq
  · refine List.pairwise_map.2 (sim.older.imp_of_mem fun {a b} _ mem keeps => ?_)
    refine ⟨keeps.no_new, fun v asks recorded => keeps.still v ?_ recorded, keeps.marks,
      keeps.marks'⟩
    obtain ⟨record, above, eq⟩ := recorded.above
    refine Follow.asks_mono asks (fun assign => assign.resolve_right ?_)
      fun read => read.resolve_right fun reaches => unrecorded b mem v reaches record above eq
    rintro ⟨f, cells, mem', reaches⟩
    exact unrecorded b mem v (reaches.trans (.cell mem' .here)) record above eq
  · intro a' mem'
    obtain ⟨a, mem, rfl⟩ := List.mem_map.1 mem'
    exact sim.logged a mem
  · intro a' mem'
    obtain ⟨a, mem, rfl⟩ := List.mem_map.1 mem'
    refine ⟨region a r .here, fun _ path => path.congr nofun ?_⟩
    rintro v rfl
    exact (seen_of_unrecorded _ (unrecorded a mem v .here)).trans path.free_end

/-- A value put where a retry leaves it alone. -/
theorem Sim.put (sim : Sim m bare follow c c' reads assigns saved) (k : ℕ)
    (within : r.Within reads assigns) (everywhere : ∀ a ∈ saved, r.Within a.reads a.assigns)
    (sends : m.Sends bare r r') :
    Sim m bare follow {c with kept := Function.update c.kept k (some r)}
      {c' with kept := Function.update c'.kept k (some r')} reads assigns saved := by
  have kept : ∀ {reads assigns : ℕ → Prop}, r.Within reads assigns →
      (∀ k s, c.kept k = some s → s.Within reads assigns) →
      ∀ k' s, Function.update c.kept k (some r) k' = some s → s.Within reads assigns := by
    intro reads assigns within old k' s found
    by_cases same : k' = k
    · subst same
      rw [Function.update_self] at found
      exact Option.some.inj found ▸ within
    · rw [Function.update_of_ne same] at found
      exact old k' s found
  refine ⟨sim.live, sim.live', sim.fits, fun k' => ?_,
    { sim.now with kept_within := kept within sim.now.kept_within },
    fun a mem => { sim.later a mem with
      kept_within := kept (everywhere a mem) (sim.later a mem).kept_within },
    sim.newest, sim.older, sim.logged⟩
  show Option.Rel _ (Function.update c.kept k (some r) k') (Function.update c'.kept k (some r') k')
  by_cases same : k' = k
  · subst same
    rw [Function.update_self, Function.update_self]
    exact .some sends
  · rw [Function.update_of_ne same, Function.update_of_ne same]
    exact sim.kept k'

/-- **A write that lasts, in both.** An alternative finds the new content in the first exactly when
the variable has no record above its mark, and the records correspond: in the second it does
too. -/
theorem Sim.overwrite (sim : Sim m bare follow c c' reads assigns saved) (follows : follow ≠ .none)
    {w p : ℕ} {content content' : Option (Ref F)} (assign : assigns w) (moved : m.moved w p)
    (within : ∀ s, content = some s → s.Within reads assigns)
    (avoids : ∀ s, content = some s → Leads c.heap.store s [] s ∧ s ≠ .var w)
    (everywhere : ∀ a ∈ saved, ∀ s, content = some s → s.Within a.reads a.assigns ∧
      (follow ≠ .all → Leads (seen c.heap a.old.mark) s [] s))
    (sends : Option.Rel (m.Sends bare) content content') :
    Sim m bare follow {c with heap := ⟨Function.update c.heap.store w content, c.heap.log⟩}
      {c' with heap := ⟨Function.update c'.heap.store p content', c'.heap.log⟩}
      reads assigns saved := by
  refine ⟨sim.live, sim.live', sim.fits, sim.kept,
    sim.now.update sim.fits moved within (fun _ => avoids) sends, fun a mem => ?_, sim.newest,
    sim.older, sim.logged⟩
  have old := sim.later a mem
  show Agrees m bare follow c.next c.kept
    (seen ⟨Function.update c.heap.store w content, c.heap.log⟩ a.old.mark)
    (seen ⟨Function.update c'.heap.store p content', c'.heap.log⟩ a.new.mark) _ _ _ _
  by_cases read : a.reads w
  · by_cases above : ∃ record ∈ c.heap.log.drop a.old.mark, record.1 = w
    · have asks : follow.asks (assigns w) (a.reads w) := by
        cases follow with
        | all => trivial
        | assigned => exact ⟨assign, read⟩
        | none => exact follows rfl
      obtain ⟨q, moved', recorded⟩ := (sim.newest a mem).still w asks (recorded_length.2 above)
      obtain rfl := sim.fits.one_place moved moved'
      rw [seen_overwrite_of_recorded _ _ above,
        seen_overwrite_of_recorded _ _ (recorded_length.1 recorded)]
      exact old
    · have above' : ∀ record ∈ c'.heap.log.drop a.new.mark, record.1 ≠ p := by
        intro record above' eq
        obtain ⟨v, moved', recorded⟩ :=
          (sim.newest a mem).no_new p (recorded_length.2 ⟨record, above', eq⟩)
        obtain rfl := sim.fits.apart moved' moved
        exact above (recorded_length.1 recorded)
      rw [seen_overwrite_of_unrecorded _ _ fun record mem eq => above ⟨record, mem, eq⟩,
        seen_overwrite_of_unrecorded _ _ above']
      exact old.update sim.fits moved (fun s eq => (everywhere a mem s eq).1)
        (fun reached s eq => ⟨(everywhere a mem s eq).2 reached, (avoids s eq).2⟩) sends
  · refine old.congr (fun v read' => ?_) (fun v q read' moved' => ?_) fun q t inserted => ?_
    · exact seen_overwrite_of_ne _ _ fun same => read (same ▸ read')
    · refine seen_overwrite_of_ne _ _ ?_
      rintro rfl
      exact read (sim.fits.apart moved' moved ▸ read')
    · refine seen_overwrite_of_ne _ _ ?_
      rintro rfl
      exact sim.fits.exclusive' moved inserted

/-! ### Saved alternatives -/

theorem Sim.save (sim : Sim m bare follow c c' reads assigns saved) :
    Sim m bare follow {c with live := c.choice :: c.live} {c' with live := c'.choice :: c'.live}
      reads assigns (⟨c.choice, c'.choice, reads, assigns⟩ :: saved) where
  live := by simp only [sim.live, List.map_cons]
  live' := by simp only [sim.live', List.map_cons]
  fits := sim.fits
  kept := sim.kept
  now := sim.now
  later := List.forall_mem_cons.2 ⟨by
    show Agrees m bare follow c.next c.kept (seen c.heap c.heap.log.length)
      (seen c'.heap c'.heap.log.length) _ _ _ _
    rw [seen_length, seen_length]
    exact sim.now, sim.later⟩
  newest := List.forall_mem_cons.2 ⟨⟨fun _ recorded => (not_recorded_self recorded).elim,
    fun _ _ recorded => (not_recorded_self recorded).elim, Nat.le_refl _, Nat.le_refl _⟩,
    sim.newest⟩
  older := List.pairwise_cons.2 ⟨sim.newest, sim.older⟩
  logged := List.forall_mem_cons.2 ⟨fun record above => by simp [State.choice] at above, sim.logged⟩

theorem Sim.retry {a : Reader F} (sim : Sim m bare follow c c' reads assigns (a :: saved)) :
    Sim m bare follow {c.alternative a.old with live := saved.map (·.old)}
      {c'.alternative a.new with live := saved.map (·.new)} a.reads a.assigns saved := by
  obtain ⟨now, later⟩ := List.forall_mem_cons.1 sim.later
  obtain ⟨newest, older⟩ := List.pairwise_cons.1 sim.older
  have le : a.old.mark ≤ c.heap.log.length := (sim.newest a List.mem_cons_self).marks
  have le' : a.new.mark ≤ c'.heap.log.length := (sim.newest a List.mem_cons_self).marks'
  have length : (c.heap.rollback restore a.old.mark).log.length = a.old.mark :=
    List.length_take_of_le le
  have length' : (c'.heap.rollback restore a.new.mark).log.length = a.new.mark :=
    List.length_take_of_le le'
  have cut : ∀ {n n' o o' : ℕ} {assigns reads : ℕ → Prop}, n ≤ a.old.mark → n' ≤ a.new.mark →
      Keeps m follow c.heap.log c'.heap.log n n' o o' assigns reads →
      Keeps m follow (c.heap.log.take a.old.mark) (c'.heap.log.take a.new.mark) n n' o o'
        assigns reads := fun n_le n_le' keeps =>
    ⟨fun p recorded =>
      let ⟨v, moved, recorded⟩ := keeps.no_new p ((recorded_take n_le').1 recorded)
      ⟨v, moved, (recorded_take n_le).2 recorded⟩,
    fun v asks recorded =>
      let ⟨p, moved, recorded⟩ := keeps.still v asks ((recorded_take n_le).1 recorded)
      ⟨p, moved, (recorded_take n_le').2 recorded⟩, keeps.marks, keeps.marks'⟩
  refine ⟨rfl, rfl, sim.fits, sim.kept, now, fun b mem => ?_, fun b mem => ?_, ?_,
    fun b mem record above => ?_⟩
  · show Agrees m bare follow c.next c.kept (seen (c.heap.rollback restore a.old.mark) b.old.mark)
      (seen (c'.heap.rollback restore a.new.mark) b.new.mark) _ _ _ _
    rw [seen_rollback _ (newest b mem).marks, seen_rollback _ (newest b mem).marks']
    exact later b mem
  · show Keeps m follow _ _ (c.heap.rollback restore a.old.mark).log.length
      (c'.heap.rollback restore a.new.mark).log.length _ _ _ _
    rw [length, length']
    exact cut (Nat.le_refl _) (Nat.le_refl _) (newest b mem)
  · exact older.imp_of_mem fun mem _ keeps => cut (newest _ mem).marks (newest _ mem).marks' keeps
  · exact sim.logged b (List.mem_cons_of_mem _ mem) record
      (Logged.mem_above_rollback restore c.heap above)

theorem Sim.cut (sim : Sim m bare follow c c' reads assigns saved) (n : ℕ) :
    Sim m bare follow {c with live := c.live.drop n} {c' with live := c'.live.drop n}
      reads assigns (saved.drop n) where
  live := by simp only [sim.live, List.map_drop]
  live' := by simp only [sim.live', List.map_drop]
  fits := sim.fits
  kept := sim.kept
  now := sim.now
  later a mem := sim.later a (List.mem_of_mem_drop mem)
  newest a mem := sim.newest a (List.mem_of_mem_drop mem)
  older := sim.older.drop
  logged a mem := sim.logged a (List.mem_of_mem_drop mem)

end Sim

/-! ### Building a term -/

section Building

variable {m : Moves F} {bare : F → ℕ → Prop} {follow : Follow} {c c' : State F}
  {reads assigns : ℕ → Prop} {saved : List (Reader F)}

/-- Both states made the arguments of a term, with the frontiers at `next` and `next'` before, and
still run alike; `R` relates what they made for each argument. -/
def BuiltAlike {α : Type v} {β : Type w} (m : Moves F) (next next' : ℕ) (bare : F → ℕ → Prop)
    (follow : Follow) (reads assigns : ℕ → Prop) (saved : List (Reader F))
    (R : Moves F → (ℕ → Prop) → (ℕ → Prop) → α → β → Prop)
    (d : State F × List α) (d' : State F × List β) : Prop :=
  ∃ m' reads' assigns', Sim m' bare follow d.1 d'.1 reads' assigns' saved ∧
    (m.Grows bare next next' m' ∧ (∀ v, reads v → reads' v) ∧ ∀ v, assigns v → assigns' v) ∧
    List.Forall₂ (R m' reads' assigns') d.2 d'.2

theorem BuiltAlike.cons {α : Type v} {β : Type w}
    {R : Moves F → (ℕ → Prop) → (ℕ → Prop) → α → β → Prop} {m' : Moves F}
    {next next' n n' : ℕ} {reads' assigns' : ℕ → Prop} {d : State F × List α}
    {d' : State F × List β} {a : α} {b : β}
    (rest : BuiltAlike m' n n' bare follow reads' assigns' saved R d d')
    (le : next ≤ n) (le' : next' ≤ n')
    (wider : m.Grows bare next next' m' ∧ (∀ v, reads v → reads' v) ∧
      ∀ v, assigns v → assigns' v)
    (first : ∀ {m'' reads'' assigns''}, m'.Sub m'' → (∀ v, reads' v → reads'' v) →
      (∀ v, assigns' v → assigns'' v) → R m'' reads'' assigns'' a b) :
    BuiltAlike m next next' bare follow reads assigns saved R (d.1, a :: d.2)
      (d'.1, b :: d'.2) := by
  obtain ⟨m'', reads'', assigns'', sim, ⟨grows, read, assign⟩, all⟩ := rest
  exact ⟨m'', reads'', assigns'', sim, ⟨wider.1.trans le le' grows,
    fun v h => read v (wider.2.1 v h), fun v h => assign v (wider.2.2 v h)⟩,
    .cons (first grows.sub read assign) all⟩

/-- Locations in both. -/
theorem Sim.locate (sim : Sim m bare follow c c' reads assigns saved) (ends : RegistersEnd c)
    (args : List (Option ℕ)) :
    BuiltAlike m c.next c'.next bare follow reads assigns saved
      (fun m reads assigns w p => m.moved w p ∧ reads w ∧ assigns w)
      (c.locate args) (c'.locate args) := by
  induction args generalizing c c' m reads assigns with
  | nil => exact ⟨m, reads, assigns, sim, ⟨.refl m, fun _ h => h, fun _ h => h⟩, .nil⟩
  | cons arg rest ih =>
    have wider : m.Grows bare c.next c'.next (m.move c.next c'.next) ∧
        (∀ v, reads v → reads v ∨ v = c.next) ∧ ∀ v, assigns v → assigns v ∨ v = c.next :=
      ⟨m.grows_move _ _, fun _ => .inl, fun _ => .inl⟩
    cases arg with
    | none =>
      have later : RegistersEnd ((c.newLocation none).push (.var c.next)) := ends.fresh
      exact (ih ((sim.allocate (content := none) (content' := none) nofun .none _ _).push
          (r := .var c.next) (r' := .var c'.next) (.var (.inr rfl))
          (.moved (.inr ⟨rfl, rfl⟩))) later).cons (Nat.le_succ _) (Nat.le_succ _) wider
        fun sub read assign =>
          ⟨sub.1 _ _ (.inr ⟨rfl, rfl⟩), read _ (.inr rfl), assign _ (.inr rfl)⟩
    | some x =>
      have later : RegistersEnd (c.newLocation (c.value x)) := ends.new fun _ => sim.value_ends ends
      have rel := (sim.value ends x).rel
      have within : ∀ s, c.value x = some s → s.Within reads assigns := by
        intro s at_x
        rw [at_x] at rel
        generalize c'.value x = a' at rel
        cases rel with
        | some h => exact h.2
      have sends : Option.Rel (m.Sends bare) (c.value x) (c'.value x) := by
        generalize c.value x = a, c'.value x = a' at rel
        cases rel with
        | some h => exact .some h.1.sends
        | none => exact .none
      exact (ih (sim.allocate within sends _ _) later).cons (Nat.le_succ _) (Nat.le_succ _) wider
        fun sub read assign =>
          ⟨sub.1 _ _ (.inr ⟨rfl, rfl⟩), read _ (.inr rfl), assign _ (.inr rfl)⟩

/-- Locations in the first state only: each holds what the second shares. -/
theorem Sim.locate_share (sim : Sim m bare follow c c' reads assigns saved)
    (ends : RegistersEnd c) {f : F} {n : ℕ} (ok : bare f n) (args : List (Option ℕ)) :
    BuiltAlike m c.next c'.next bare follow reads assigns saved
      (fun m reads assigns w r' => m.Sends bare (.var w) r' ∧ reads w ∧ assigns w)
      (c.locate args) (c'.share args) := by
  induction args generalizing c c' m reads assigns with
  | nil => exact ⟨m, reads, assigns, sim, ⟨.refl m, fun _ h => h, fun _ h => h⟩, .nil⟩
  | cons arg rest ih =>
    have wider : m.Grows bare c.next c'.next (m.move c.next c'.next) ∧
        (∀ v, reads v → reads v ∨ v = c.next) ∧ ∀ v, assigns v → assigns v ∨ v = c.next :=
      ⟨m.grows_move _ _, fun _ => .inl, fun _ => .inl⟩
    cases arg with
    | none =>
      have later : RegistersEnd ((c.newLocation none).push (.var c.next)) := ends.fresh
      exact (ih ((sim.allocate (content := none) (content' := none) nofun .none _ _).push
          (r := .var c.next) (r' := .var c'.next) (.var (.inr rfl))
          (.moved (.inr ⟨rfl, rfl⟩))) later).cons (Nat.le_succ _) (Nat.le_succ _) wider
        fun sub read assign =>
          ⟨.moved (sub.1 _ _ (.inr ⟨rfl, rfl⟩)), read _ (.inr rfl), assign _ (.inr rfl)⟩
    | some x =>
      have rel := (sim.value ends x).rel
      have later : RegistersEnd (c.newLocation (c.value x)) := ends.new fun _ => sim.value_ends ends
      cases at_x : c.value x with
      | none =>
        rw [at_x] at rel later
        generalize at_x' : c'.value x = a' at rel
        cases rel
        simp only [State.locate, State.share, at_x, at_x']
        exact (ih (sim.allocate (content := none) (content' := none) nofun .none _ _) later).cons
          (Nat.le_succ _) (Nat.le_succ _) wider fun sub read assign =>
            ⟨.moved (sub.1 _ _ (.inr ⟨rfl, rfl⟩)), read _ (.inr rfl), assign _ (.inr rfl)⟩
      | some r =>
        rw [at_x] at rel later
        generalize at_x' : c'.value x = a' at rel
        cases rel with
        | some h =>
          simp only [State.locate, State.share, at_x, at_x']
          exact (ih (sim.replace h.2 _) later).cons (Nat.le_succ _) (Nat.le_refl _)
            ⟨m.grows_replace _ _ _ ok, fun _ => .inl, fun _ => .inl⟩ fun sub read assign =>
              ⟨.replaced (sub.2 _ _ (.inr ⟨rfl, rfl⟩))
                (h.1.sends.mono ((m.sub_replace _ _).trans sub)), read _ (.inr rfl),
                assign _ (.inr rfl)⟩

/-- Shared arguments in both. -/
theorem Sim.share (sim : Sim m bare follow c c' reads assigns saved) (ends : RegistersEnd c)
    (args : List (Option ℕ)) :
    BuiltAlike m c.next c'.next bare follow reads assigns saved
      (fun m reads assigns r r' => m.Sends bare r r' ∧ r.Within reads assigns)
      (c.share args) (c'.share args) := by
  induction args generalizing c c' m reads assigns with
  | nil => exact ⟨m, reads, assigns, sim, ⟨.refl m, fun _ h => h, fun _ h => h⟩, .nil⟩
  | cons arg rest ih =>
    have wider : m.Grows bare c.next c'.next (m.move c.next c'.next) ∧
        (∀ v, reads v → reads v ∨ v = c.next) ∧ ∀ v, assigns v → assigns v ∨ v = c.next :=
      ⟨m.grows_move _ _, fun _ => .inl, fun _ => .inl⟩
    cases arg with
    | none =>
      exact (ih ((sim.allocate (content := none) (content' := none) nofun .none _ _).push
          (r := .var c.next) (r' := .var c'.next) (.var (.inr rfl))
          (.moved (.inr ⟨rfl, rfl⟩))) ends.fresh).cons (Nat.le_succ _) (Nat.le_succ _) wider
        fun sub read _ => ⟨.moved (sub.1 _ _ (.inr ⟨rfl, rfl⟩)), .var (read _ (.inr rfl))⟩
    | some x =>
      have rel := (sim.value ends x).rel
      cases at_x : c.value x with
      | none =>
        rw [at_x] at rel
        generalize at_x' : c'.value x = a' at rel
        cases rel
        simp only [State.share, at_x, at_x']
        exact (ih (sim.allocate (content := none) (content' := none) nofun .none _ _)
            (ends.new nofun)).cons (Nat.le_succ _) (Nat.le_succ _) wider
          fun sub read _ => ⟨.moved (sub.1 _ _ (.inr ⟨rfl, rfl⟩)), .var (read _ (.inr rfl))⟩
      | some r =>
        rw [at_x] at rel
        generalize at_x' : c'.value x = a' at rel
        cases rel with
        | some h =>
          simp only [State.share, at_x, at_x']
          exact (ih sim ends).cons (Nat.le_refl _) (Nat.le_refl _)
            ⟨.refl m, fun _ h => h, fun _ h => h⟩
            fun sub read assign => ⟨h.1.sends.mono sub, h.2.mono read fun v _ => assign v⟩

end Building

/-! ## Every operation -/

/-- The operation needs the locations of a term with the functor `f` and `n` arguments: it assigns
an argument of the term, or asks whether it and another term with locations are one. -/
def Op.Needs (c : State F) (f : F) (n : ℕ) : Op F → Prop
  | .assign _ x i _ => ∃ cells, c.value x = some (.located f cells) ∧ cells.length = n ∧ i < n
  | .same x y => ∃ g cells g' cells', c.value x = some (.located g cells) ∧
      c.value y = some (.located g' cells') ∧ cells ≠ [] ∧ cells' ≠ [] ∧
      (f = g ∧ cells.length = n ∨ f = g' ∧ cells'.length = n)
  | _ => False

/-- No operation needs the locations of a constant: it has none. -/
theorem Op.Needs.pos {c : State F} {f : F} {n : ℕ} {op : Op F} (needs : op.Needs c f n) : n ≠ 0 := by
  cases op with
  | assign =>
    obtain ⟨_, _, _, lt⟩ := needs
    exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
  | same =>
    obtain ⟨_, _, _, _, _, _, some, some', ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := needs
    · exact fun none => some (List.eq_nil_of_length_eq_zero none)
    · exact fun none => some' (List.eq_nil_of_length_eq_zero none)
  | _ => exact needs.elim

section Steps

variable {m : Moves F} {bare : F → ℕ → Prop} {follow : Follow} {c c' : State F}
  {reads assigns : ℕ → Prop} {saved : List (Reader F)} {x : ℕ}

/-- The same operation in both, or one that names the arguments in the first only. -/
inductive SameOp (bare : F → ℕ → Prop) : Op F → Op F → Prop
  | same (op : Op F) : SameOp bare op op
  | plain {f : F} (args : List (Option ℕ)) : bare f args.length →
      SameOp bare (.build true f args) (.build false f args)

theorem Sim.content (sim : Sim m bare follow c c' reads assigns saved) (ends : RegistersEnd c)
    {w p : ℕ} (moved : m.moved w p) (y : Option ℕ) :
    Option.Rel (m.Heads bare (m.Sends bare)) (content c w y) (content c' p y) ∧
      ∀ s, content c w y = some s → s.Within reads assigns := by
  cases y with
  | none => exact ⟨.none, nofun⟩
  | some x =>
    have found := sim.value ends x
    simp only [AssignableArguments.content, Option.bind_some]
    generalize c.value x = a, c'.value x = a' at found
    cases found with
    | nothing => exact ⟨.none, nofun⟩
    | @free v q moved' read =>
      by_cases same : v = w
      · subst same
        obtain rfl := sim.fits.one_place moved moved'
        simp only [ite_true]
        exact ⟨.none, nofun⟩
      · have ne : q ≠ p := fun eq => same (sim.fits.apart (eq ▸ moved') moved)
        simp only [same, ne, ite_false]
        exact ⟨.some (.moved moved'), fun s eq => Option.some.inj eq ▸ .var read⟩
    | shared len sends parts =>
      exact ⟨.some (.shared len sends), fun s eq => Option.some.inj eq ▸ .shared parts⟩
    | located len places parts =>
      exact ⟨.some (.located len places), fun s eq => Option.some.inj eq ▸ .located parts⟩
    | plain ok len sends parts =>
      exact ⟨.some (.plain ok len sends), fun s eq => Option.some.inj eq ▸ .located parts⟩
    | constant ok =>
      exact ⟨.some (.constant ok), fun s eq => Option.some.inj eq ▸ .shared nofun⟩

/-- The operation binds a variable or assigns one. -/
def Op.Writes : Op F → Prop
  | .bind _ _ | .assign _ _ _ _ => True
  | _ => False

/-- An operation writes `s` to `w` in the first state and `s'` to `p` in the second, with a record
or without. The variables correspond, and so do the contents. A content for good is the value of a
register. -/
structure SameWrite (m : Moves F) (bare : F → ℕ → Prop) (c c' : State F) (reads assigns : ℕ → Prop)
    (op op' : Op F) (w p : ℕ) (undone : Bool) (s s' : Option (Ref F)) : Prop where
  moved : m.moved w p
  assign : undone = false → assigns w
  wrote : written c op = some (w, undone)
  wrote' : written c' op' = some (p, undone)
  heads : Option.Rel (m.Heads bare (m.Sends bare)) s s'
  content : ∀ r, s = some r → r.Within reads assigns ∧ (Leads c.heap.store r [] r ∧ r ≠ .var w) ∧
    (undone = false → ∃ x, op.stores = some x ∧ c.value x = some r)
  content' : undone = false → ∀ r, s' = some r → ∃ x, op'.stores = some x ∧ c'.value x = some r
  step : step c op = (if undone then {c with heap := c.heap.write w s}
    else {c with heap := ⟨Function.update c.heap.store w s, c.heap.log⟩}, .ok)
  step' : AssignableArguments.step c' op' = (if undone then {c' with heap := c'.heap.write p s'}
    else {c' with heap := ⟨Function.update c'.heap.store p s', c'.heap.log⟩}, .ok)

/-- **An operation writes in both states or in neither.** When a binding or an assignment writes
nothing it leaves both as they were, with the same output. -/
theorem Sim.writes (sim : Sim m bare follow c c' reads assigns saved) (ends : RegistersEnd c)
    {op op' : Op F} (same : SameOp bare op op')
    (named : ∀ f n, op.Needs c f n → bare f n → (step c' op').2 ≠ .unnamed) :
    (written c op = none ∧ written c' op' = none ∧
      (op.Writes → ∃ out, step c op = (c, out) ∧ step c' op' = (c', out))) ∨
    ∃ w p undone s s', SameWrite m bare c c' reads assigns op op' w p undone s s' := by
  cases same with
  | plain => exact .inl ⟨rfl, rfl, nofun⟩
  | same =>
  cases op with
  | bind x y =>
    have first := sim.value ends x
    have second := sim.value ends y
    have leads : ∀ r, c.value y = some r → Leads c.heap.store r [] r := fun _ value =>
      (sim.value_ends ends value).1
    generalize at_x : c.value x = a, at_x' : c'.value x = a' at first
    generalize at_y : c.value y = b, at_y' : c'.value y = b' at second leads
    cases first with
    | @free v p moved _ =>
      have rel := second.rel
      cases second with
      | nothing =>
        exact .inl ⟨by simp [written, at_x, at_y], by simp [written, at_x', at_y'],
          fun _ => ⟨.no, by simp [step, at_x, at_y], by simp [step, at_x', at_y']⟩⟩
      | @free u q moved' _ =>
        by_cases same : u = v
        · subst same
          obtain rfl := sim.fits.one_place moved moved'
          exact .inl ⟨by simp [written, at_x, at_y], by simp [written, at_x', at_y'],
            fun _ => ⟨.ok, by simp [step, at_x, at_y], by simp [step, at_x', at_y']⟩⟩
        · have ne : q ≠ p := fun eq => same (sim.fits.apart (eq ▸ moved') moved)
          cases rel with | some h =>
          refine .inr ⟨v, p, true, _, _, moved, nofun, by simp [written, at_x, at_y, same],
            by simp [written, at_x', at_y', ne], .some h.1, fun r eq => ?_, nofun,
            by simp [step, at_x, at_y, same], by simp [step, at_x', at_y', ne]⟩
          cases eq
          exact ⟨h.2, ⟨leads _ rfl, fun eq => same (Ref.var.inj eq)⟩, nofun⟩
      | _ =>
        cases rel with | some h =>
        refine .inr ⟨v, p, true, _, _, moved, nofun, by simp only [written, at_x, at_y],
          by simp only [written, at_x', at_y'], .some h.1, fun r eq => ?_, nofun,
          by simp [step, at_x, at_y], by simp [step, at_x', at_y']⟩
        cases eq
        exact ⟨h.2, ⟨leads _ rfl, nofun⟩, nofun⟩
    | _ =>
      exact .inl ⟨by simp only [written, at_x], by simp only [written, at_x'],
        fun _ => ⟨.no, by simp only [step, at_x], by simp only [step, at_x']⟩⟩
  | assign undone x i y =>
    have found := sim.value ends x
    generalize at_x : c.value x = a, at_x' : c'.value x = a' at found
    cases found with
    | @located f cells places len moved parts =>
      have at_i := getElem?_rel len moved i
      generalize eq : cells[i]? = b, eq' : places[i]? = b' at at_i
      cases at_i with
      | none =>
        exact .inl ⟨by simp [written, at_x, eq], by simp [written, at_x', eq'],
          fun _ => ⟨.no, by simp only [step, at_x, eq], by simp only [step, at_x', eq']⟩⟩
      | @some w p moved =>
        obtain ⟨heads, within⟩ := sim.content ends moved y
        refine .inr ⟨w, p, undone, _, _, moved, fun _ => (parts w (List.mem_of_getElem? eq)).2,
          by simp [written, at_x, eq], by simp [written, at_x', eq'], heads, fun r found => ?_,
          fun lasting r found => ?_, by simp only [step, at_x, eq], by simp only [step, at_x', eq']⟩
        · obtain ⟨x', stores, value, ne⟩ := content_some found
          exact ⟨within r found, ⟨(sim.value_ends ends value).1, ne⟩,
            by rintro rfl; exact ⟨x', stores, value⟩⟩
        · subst lasting
          obtain ⟨x', stores, value, _⟩ := content_some found
          exact ⟨x', stores, value⟩
    | @plain f cells args' ok len =>
      have no : ¬ i < cells.length := fun lt =>
        named f _ ⟨cells, at_x, rfl, lt⟩ ok (by simp [step, at_x', ← len, lt])
      have none := List.getElem?_eq_none (Nat.le_of_not_lt no)
      exact .inl ⟨by simp [written, at_x, none], by simp only [written, at_x'],
        fun _ => ⟨.no, by simp only [step, at_x, none], by simp [step, at_x', ← len, no]⟩⟩
    | constant =>
      exact .inl ⟨by simp only [written, at_x], by simp [written, at_x'],
        fun _ => ⟨.no, by simp [step, at_x], by simp [step, at_x']⟩⟩
    | nothing | free =>
      exact .inl ⟨by simp only [written, at_x], by simp only [written, at_x'],
        fun _ => ⟨.no, by simp only [step, at_x], by simp only [step, at_x']⟩⟩
    | @shared f args args' len =>
      exact .inl ⟨by simp only [written, at_x], by simp only [written, at_x'],
        fun _ => ⟨if i < args.length then .unnamed else .no, by simp only [step, at_x],
          by simp only [step, at_x', len]⟩⟩
  | _ => exact .inl ⟨rfl, rfl, nofun⟩

/-- What is settled in the first state is settled in the second, which has no new record. -/
theorem Sim.settled_after (sim : Sim m bare follow c c' reads assigns saved)
    (ends : RegistersEnd c) (settled : Settled c x) : Settled c' x := by
  intro r' at_x' p reaches e' mem record above eq
  have rel := (sim.value ends x).rel
  rw [at_x'] at rel
  generalize at_x : c.value x = content at rel
  cases rel with
  | some h =>
    rw [sim.live'] at mem
    obtain ⟨a, mem', rfl⟩ := List.mem_map.1 mem
    obtain ⟨v, moved, recorded⟩ :=
      (sim.newest a mem').no_new p (recorded_length.2 ⟨record, above, eq⟩)
    obtain ⟨record', above', eq'⟩ := recorded_length.1 recorded
    obtain ⟨t, reaches, within, sends⟩ := sim.now.reaches_back reaches h.2 h.1.sends
    obtain ⟨_, pass⟩ := sim.now.passes_moved sim.fits moved within sends
    exact settled _ at_x _ (reaches.trans pass.reaches) a.old
      (by rw [sim.live]; exact List.mem_map_of_mem mem') record' above' eq'

/-- **Every operation keeps two states alike and gives the same output in both**, where following
ends for what the computation reads: when what it stores for good is settled, or every variable
corresponds, and it needs no locations that a term has in the first only. -/
theorem Sim.of_step (sim : Sim m bare follow c c' reads assigns saved) (ends : Ends c)
    {op op' : Op F} (same : SameOp bare op op')
    (settled : follow ≠ .all → ∀ x, op.stores = some x → Settled c x)
    (named : ∀ f n, op.Needs c f n → bare f n → (step c' op').2 ≠ .unnamed)
    (follows : follow = .none → ∀ x i y, op ≠ .assign false x i y) :
    (step c op).2 = (step c' op').2 ∧ ∃ m' reads' assigns' saved',
      m.Grows bare c.next c'.next m' ∧
      Sim m' bare follow (step c op).1 (step c' op').1 reads' assigns' saved' := by
  have values := sim.value ends.registers
  rcases sim.writes ends.registers same named with ⟨_, _, unchanged⟩ | ⟨w, p, undone, s, s', write⟩
  swap
  · have within : ∀ r, s = some r → r.Within reads assigns := fun r at_s =>
      (write.content r at_s).1
    have avoids : ∀ r, s = some r → Leads c.heap.store r [] r ∧ r ≠ .var w := fun r at_s =>
      (write.content r at_s).2.1
    have sends := heads_sends write.heads
    rw [write.step, write.step']
    refine ⟨rfl, ?_⟩
    cases undone with
    | true => exact ⟨_, _, _, _, .refl m, sim.write write.moved within avoids sends⟩
    | false =>
      have not_none : follow ≠ .none := fun none =>
        let ⟨⟨x, i, y, eq⟩, _⟩ := assign_of_written write.wrote
        follows none x i y eq
      cases s with
      | none =>
        exact ⟨_, _, _, _, .refl m, sim.overwrite not_none (write.assign rfl) write.moved nofun
          nofun (fun _ _ => nofun) sends⟩
      | some r =>
        obtain ⟨here, ⟨leads, _⟩, stored⟩ := write.content r rfl
        obtain ⟨x, stores, value⟩ := stored rfl
        obtain ⟨saved', sim', everywhere⟩ :=
          sim.extend here fun reached => settled reached x stores r value
        exact ⟨_, _, _, _, .refl m, sim'.overwrite not_none (write.assign rfl) write.moved within
          avoids (fun a mem t eq => Option.some.inj eq ▸ ⟨(everywhere a mem).1,
            fun reached => (everywhere a mem).2 reached leads⟩) sends⟩
  cases same with
  | @plain f args ok =>
    obtain ⟨m', reads', assigns', sim', ⟨grows, _⟩, all⟩ :=
      sim.locate_share ends.registers ok args
    obtain ⟨len, all⟩ := forall₂_iff_getElem?.1 all
    rw [← List.length_range' (s := c.next) (step := 1) (n := args.length),
      ← c.locate_range args] at ok
    refine ⟨rfl, m', reads', assigns', saved, grows, sim'.push (.located fun w mem => ?_)
      (.plain ok len fun i w r' at_i at_i' => (all i w r' at_i at_i').1)⟩
    obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
    obtain ⟨r', at_i'⟩ := getElem?_partner len at_i
    exact (all i w r' at_i at_i').2
  | same =>
  cases op with
  | fresh =>
    exact ⟨rfl, _, _, _, _, m.grows_move _ _,
      (sim.allocate (content := none) (content' := none) nofun .none c.location
        c'.location).push (r := .var c.next) (r' := .var c'.next) (.var (.inr rfl))
        (.moved (.inr ⟨rfl, rfl⟩))⟩
  | build name f args =>
    cases name with
    | true =>
      obtain ⟨m', reads', assigns', sim', ⟨grows, _⟩, all⟩ := sim.locate ends.registers args
      obtain ⟨len, all⟩ := forall₂_iff_getElem?.1 all
      refine ⟨rfl, m', reads', assigns', saved, grows, sim'.push (.located fun w mem => ?_)
        (.located len fun i w p at_i at_i' => (all i w p at_i at_i').1)⟩
      obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
      obtain ⟨p, at_i'⟩ := getElem?_partner len at_i
      exact (all i w p at_i at_i').2
    | false =>
      obtain ⟨m', reads', assigns', sim', ⟨grows, _⟩, all⟩ := sim.share ends.registers args
      obtain ⟨len, all⟩ := forall₂_iff_getElem?.1 all
      refine ⟨rfl, m', reads', assigns', saved, grows, sim'.push (.shared fun r mem => ?_)
        (.shared len fun i r r' at_i at_i' => (all i r r' at_i at_i').1)⟩
      obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
      obtain ⟨r', at_i'⟩ := getElem?_partner len at_i
      exact (all i r r' at_i at_i').2
  | bind | assign =>
    obtain ⟨out, eq, eq'⟩ := unchanged trivial
    rw [eq, eq']
    exact ⟨rfl, _, _, _, _, .refl m, sim⟩
  | arg x i =>
    have found := values x
    have read : ∀ r, c.value x = some r → Reads c r := fun _ => State.reads_value
    simp only [step]
    generalize c.value x = a, c'.value x = a' at found read
    cases found with
    | nothing => exact ⟨rfl, _, _, _, _, .refl m, sim⟩
    | free => exact ⟨rfl, _, _, _, _, .refl m, sim⟩
    | @shared f args args' len sends parts =>
      have at_i := getElem?_rel len sends i
      generalize eq : args[i]? = b, eq' : args'[i]? = b' at at_i
      cases at_i with
      | none => simp only [eq, eq']; exact ⟨trivial, _, _, _, _, .refl m, sim⟩
      | some sends =>
        have mem := List.mem_of_getElem? eq
        obtain ⟨_, within, heads⟩ :=
          sim.deref (ends _ ((read _ rfl).trans (.part mem .here))) (parts _ mem) sends
        simp only [eq, eq']
        exact ⟨trivial, _, _, _, _, .refl m, sim.push within heads.sends⟩
    | @located f cells places len moved parts =>
      have at_i := getElem?_rel len moved i
      generalize eq : cells[i]? = b, eq' : places[i]? = b' at at_i
      cases at_i with
      | none => simp only [eq, eq']; exact ⟨trivial, _, _, _, _, .refl m, sim⟩
      | some moved =>
        have mem := List.mem_of_getElem? eq
        obtain ⟨_, within, heads⟩ := sim.deref (ends _ ((read _ rfl).trans (.cell mem .here)))
          (.var (parts _ mem).1) (.moved moved)
        simp only [eq, eq']
        exact ⟨trivial, _, _, _, _, .refl m, sim.push within heads.sends⟩
    | constant => exact ⟨rfl, _, _, _, _, .refl m, sim⟩
    | @plain f cells args' ok len sends parts =>
      have at_i := getElem?_rel len sends i
      generalize eq : cells[i]? = b, eq' : args'[i]? = b' at at_i
      cases at_i with
      | none => simp only [eq, eq']; exact ⟨trivial, _, _, _, _, .refl m, sim⟩
      | some sends =>
        have mem := List.mem_of_getElem? eq
        obtain ⟨_, within, heads⟩ :=
          sim.deref (ends _ ((read _ rfl).trans (.cell mem .here))) (.var (parts _ mem).1) sends
        simp only [eq, eq']
        exact ⟨trivial, _, _, _, _, .refl m, sim.push within heads.sends⟩
  | look x =>
    have found := values x
    simp only [step]
    generalize c.value x = a, c'.value x = a' at found
    refine ⟨?_, _, _, _, _, .refl m, sim⟩
    cases found with
    | nothing => rfl
    | free => rfl
    | shared len => simp only [len]
    | located len => simp only [len]
    | plain _ len => simp only [len]
    | constant => rfl
  | same x y =>
    refine ⟨?_, _, _, _, _, .refl m, sim⟩
    have first := values x
    have second := values y
    -- A term that shares its arguments in the second state only is not compared with another one.
    have empty : ∀ {f g : F} {cells cells' : List ℕ}, c.value x = some (.located f cells) →
        c.value y = some (.located g cells') → bare f cells.length ∨ bare g cells'.length →
        (step c' (.same x y)).2 = .unnamed → cells = [] ∨ cells' = [] := by
      intro f g cells cells' at_x at_y ok out
      by_contra both
      obtain ⟨left, right⟩ := not_or.1 both
      rcases ok with ok | ok
      · exact named f _ ⟨f, cells, g, cells', at_x, at_y, left, right, .inl ⟨rfl, rfl⟩⟩ ok out
      · exact named g _ ⟨f, cells, g, cells', at_x, at_y, left, right, .inr ⟨rfl, rfl⟩⟩ ok out
    simp only [step] at empty ⊢
    generalize c.value x = a, c'.value x = a' at first empty
    generalize c.value y = b, c'.value y = b' at second empty
    cases first with
    | nothing => rfl
    | free moved _ =>
      cases second with
      | free moved' _ => simp only [Ref.same, sim.fits.eq_iff moved moved']
      | _ => rfl
    | shared => cases second <;> rfl
    | constant => cases second <;> simp [Ref.same]
    | located len moved _ =>
      cases second with
      | located len' moved' _ =>
        have none_iff : ∀ {l l' : List ℕ}, l.length = l'.length → (l = [] ↔ l' = []) :=
          fun len => by rw [← List.length_eq_zero_iff, len, List.length_eq_zero_iff]
        simp only [Ref.same, none_iff len, none_iff len',
          sim.fits.cells_eq_iff len len' moved moved']
      | plain ok => simp only [Ref.same, empty rfl rfl (.inr ok) rfl, ite_true]
      | constant => simp [Ref.same]
      | _ => rfl
    | plain ok =>
      cases second with
      | located => simp only [Ref.same, empty rfl rfl (.inl ok) rfl, ite_true]
      | plain => simp only [Ref.same, empty rfl rfl (.inl ok) rfl, ite_true]
      | _ => rfl
  | older x y =>
    have first := values x
    have second := values y
    refine ⟨?_, _, _, _, _, .refl m, sim⟩
    simp only [step]
    generalize c.value x = a, c'.value x = a' at first
    generalize c.value y = b, c'.value y = b' at second
    cases first with
    | free moved _ =>
      cases second with
      | free moved' _ => simp only [Ref.older, sim.fits.lt_iff moved moved']
      | _ => rfl
    | _ => cases second <;> rfl
  | save => exact ⟨rfl, _, _, _, _, .refl m, sim.save⟩
  | retry =>
    have live := sim.live
    have live' := sim.live'
    cases saved with
    | nil =>
      simp only [List.map_nil] at live live'
      simp only [step, live, live']
      exact ⟨trivial, _, _, _, _, .refl m, sim⟩
    | cons a saved =>
      simp only [List.map_cons] at live live'
      simp only [step, live, live']
      exact ⟨trivial, _, _, _, _, .refl m, sim.retry⟩
  | cut n => exact ⟨rfl, _, _, _, _, .refl m, sim.cut n⟩
  | put k x =>
    have rel := (values x).rel
    generalize at_x : c.value x = a, at_x' : c'.value x = a' at rel
    simp only [step, at_x, at_x']
    cases rel with
    | none => exact ⟨rfl, _, _, _, _, .refl m, sim⟩
    | some h =>
      obtain ⟨saved', sim', everywhere⟩ :=
        sim.extend h.2 fun reached => settled reached x rfl _ at_x
      exact ⟨rfl, _, _, _, _, .refl m,
        sim'.put k h.2 (fun a mem => (everywhere a mem).1) h.1.sends⟩
  | get k =>
    have rel := sim.kept k
    generalize at_k : c.kept k = a, at_k' : c'.kept k = a' at rel
    simp only [step, at_k, at_k']
    cases rel with
    | none => exact ⟨rfl, _, _, _, _, .refl m, sim⟩
    | some sends =>
      obtain ⟨_, within, heads⟩ := sim.deref (ends _ (.inr ⟨k, _, at_k, .here⟩))
        (sim.now.kept_within k _ at_k) sends
      exact ⟨rfl, _, _, _, _, .refl m, sim.push within heads.sends⟩

/-- **Two states that run alike give the same outputs for every program**, and stay alike: when
what the program stores for good is settled, and no operation of the second run meets a term that
lacks the locations it needs. When the two correspond in every variable, nothing has to be settled,
and it is enough that following ends in one of the two runs. -/
theorem Sim.run (sim : Sim m bare follow c c' reads assigns saved) {ops ops' : List (Op F)}
    (same : List.Forall₂ (SameOp bare) ops ops')
    (settled : follow ≠ .all → StoresSettled c ops)
    (ends : follow = .all → FollowingEnds c ops ∨ FollowingEnds c' ops')
    (named : ∀ first op rest f n, ops = first ++ op :: rest → op.Needs (after c first) f n →
      bare f n → Out.unnamed ∉ outs c' ops')
    (follows : follow = .none → ∀ op ∈ ops, ∀ x i y, op ≠ .assign false x i y) :
    outs c ops = outs c' ops' ∧ ∃ m' reads' assigns' saved', m.Grows bare c.next c'.next m' ∧
      Sim m' bare follow (after c ops) (after c' ops') reads' assigns' saved' := by
  induction same generalizing c c' m reads assigns saved with
  | nil => exact ⟨rfl, _, _, _, _, .refl m, sim⟩
  | @cons op op' ops ops' first rest ih =>
    have now : Ends c := by
      by_cases reached : follow = .all
      · exact (ends reached).elim (·.now) fun ends => sim.ends_iff.2 ends.now
      · exact sim.ends reached
    obtain ⟨out, m', reads', assigns', saved', grows, sim'⟩ := sim.of_step now first
      (fun reached => settled reached [] op ops rfl)
      (fun f n needs ok unnamed =>
        named [] op ops f n rfl needs ok (List.mem_cons.2 (.inl unnamed.symm)))
      fun none => follows none op List.mem_cons_self
    obtain ⟨outs_eq, m'', reads'', assigns'', saved'', later, sim''⟩ := ih sim'
      (fun reached first op' rest split =>
        settled reached (op :: first) op' rest (by rw [split]; rfl))
      (fun reached => (ends reached).imp (·.next) (·.next))
      (fun first op'' rest f n split needs ok mem => named (op :: first) op'' rest f n
        (by rw [split]; rfl) needs ok (List.mem_cons_of_mem _ mem))
      fun none op mem => follows none op (List.mem_cons_of_mem _ mem)
    exact ⟨by rw [outs, outs, out, outs_eq], m'', reads'', assigns'', saved'',
      grows.trans (step_effect c op).next_le (step_effect c' op').next_le later, sim''⟩

/-- The same program in both, where only what is reached corresponds. -/
theorem Sim.run_same (sim : Sim m (fun _ _ => False) follow c c' reads assigns saved)
    (reached : follow ≠ .all) {ops : List (Op F)} (settled : StoresSettled c ops)
    (follows : follow = .none → ∀ op ∈ ops, ∀ x i y, op ≠ .assign false x i y) :
    outs c ops = outs c' ops ∧ ∃ m' reads' assigns' saved',
      m.Grows (fun _ _ => False) c.next c'.next m' ∧
      Sim m' (fun _ _ => False) follow (after c ops) (after c' ops) reads' assigns' saved' :=
  sim.run (List.forall₂_same.2 fun op _ => .same op) (fun _ => settled)
    (fun all => (reached all).elim) (fun _ _ _ _ _ _ _ bare => bare.elim) follows

/-- The empty state runs like itself. -/
theorem Sim.empty (bare : F → ℕ → Prop) (follow : Follow) :
    Sim {} bare follow {} {} (fun _ => follow = .all) (fun _ => follow = .all) [] where
  live := rfl
  live' := rfl
  fits := ⟨False.elim, False.elim, False.elim, False.elim, fun h => h.elim, fun h => h.elim,
    fun h => h.elim, fun h => h.elim⟩
  kept _ := .none
  now := ⟨⟨nofun, nofun, nofun, fun all _ => ⟨all, all⟩, fun reached _ all => (reached all).elim⟩,
    fun _ _ _ => False.elim, fun _ _ _ => False.elim, fun _ _ => False.elim, .nil⟩
  later := nofun
  newest := nofun
  older := .nil
  logged := nofun

end Steps

/-! ## What holds of every state that a program makes -/

/-- **What holds of every state that a program makes**, collected or not, as long as what it stores
for good is settled (`Sound.after`, `SameViews.sound_after`): a reader reads allocated variables
only, and following any of them ends; the records that a retry can undo are of allocated variables;
and the marks are in order. Of what nobody reads it says nothing. -/
structure Sound (c : State F) : Prop where
  reads : ∀ a ∈ readers c, ∀ v, Reads a.1 (.var v) →
    v < c.next ∧ ∃ l t, Leads a.1.heap.store (.var v) l t
  logged : ∀ e ∈ c.live, ∀ record ∈ c.heap.log.drop e.mark, record.1 < c.next
  marks : (readers c).Pairwise fun a b => b.2 ≤ a.2

section Reading

variable {c : State F} {r : Ref F}

theorem Reads.within (read : Reads c r) : r.Within (fun v => Reads c (.var v)) (Assigns c) :=
  within_of_closed (P := Reads c) (fun _ _ => Reads.trans) r read

theorem Assigns.reads {w : ℕ} (assigns : Assigns c w) : Reads c (.var w) :=
  let ⟨_, _, mem, read⟩ := assigns
  read.trans (.cell mem .here)

theorem readers_kept {a : State F × ℕ} (mem : a ∈ readers c) : a.1.kept = c.kept := by
  rcases List.mem_cons.1 mem with rfl | mem
  · rfl
  · obtain ⟨e, _, rfl⟩ := List.mem_map.1 mem
    rfl

theorem alternative_mem {e : Choice F} (live : e ∈ c.live) :
    (c.alternative e, e.mark) ∈ readers c := List.mem_cons_of_mem _ (List.mem_map_of_mem live)

/-- When the records above the marks of the alternatives are of variables below `n`, so are those
above the mark of a reader: above that of the computation there is none. -/
theorem Recorded.lt {b : State F × ℕ} {newer w n : ℕ} (recorded : Recorded c.heap.log b.2 newer w)
    (all : ∀ e ∈ c.live, ∀ record ∈ c.heap.log.drop e.mark, record.1 < n) (mem : b ∈ readers c) :
    w < n := by
  obtain ⟨record, above, rfl⟩ := recorded.above
  rcases List.mem_cons.1 mem with rfl | alternative
  · simp at above
  · obtain ⟨e, live, rfl⟩ := List.mem_map.1 alternative
    exact all e live record above

end Reading

section Sound

variable {m : Moves F} {bare : F → ℕ → Prop} {follow : Follow} {c c' : State F}
  {reads assigns : ℕ → Prop} {saved : List (Reader F)} {r : Ref F}

/-- A state is sound when each reader has a region of reached variables. -/
theorem Sound.of_regions (reached : follow ≠ .all)
    (now : ∃ reads assigns, Region follow c.next c.kept c.heap.store c.regs reads assigns)
    (later : ∀ e ∈ c.live, ∃ reads assigns,
      Region follow c.next c.kept (seen c.heap e.mark) e.regs reads assigns)
    (logged : ∀ e ∈ c.live, ∀ record ∈ c.heap.log.drop e.mark, record.1 < c.next)
    (marks_le : ∀ e ∈ c.live, e.mark ≤ c.heap.log.length)
    (marks : c.live.Pairwise fun a b => b.mark ≤ a.mark) : Sound c where
  reads a mem v read := by
    have find : ∀ {d : State F} {reads assigns : ℕ → Prop},
        Region follow c.next d.kept d.heap.store d.regs reads assigns →
        Reads d (.var v) → v < c.next ∧ ∃ l t, Leads d.heap.store (.var v) l t := by
      intro d reads assigns region read
      cases region.within_of_reads read with
      | var read => exact region.ends reached v read
    rcases List.mem_cons.1 mem with rfl | alternative
    · obtain ⟨_, _, region⟩ := now
      exact find region read
    · obtain ⟨e, live, rfl⟩ := List.mem_map.1 alternative
      obtain ⟨_, _, region⟩ := later e live
      exact find region read
  logged := logged
  marks := List.pairwise_cons.2 ⟨fun p alternative => by
    obtain ⟨e, live, rfl⟩ := List.mem_map.1 alternative
    exact marks_le e live, List.pairwise_map.2 marks⟩

/-- The first of two states that run alike is sound. -/
theorem Sim.sound (sim : Sim m bare follow c c' reads assigns saved) (reached : follow ≠ .all) :
    Sound c := by
  have at_live : ∀ e ∈ c.live, ∃ a ∈ saved, a.old = e := fun e live => by
    rw [sim.live] at live
    exact List.mem_map.1 live
  refine .of_regions reached ⟨_, _, sim.now.toRegion⟩ (fun e live => ?_)
    (fun e live => ?_) (fun e live => ?_) ?_
  · obtain ⟨a, mem, rfl⟩ := at_live e live
    exact ⟨_, _, (sim.later a mem).toRegion⟩
  · obtain ⟨a, mem, rfl⟩ := at_live e live
    exact sim.logged a mem
  · obtain ⟨a, mem, rfl⟩ := at_live e live
    exact (sim.newest a mem).marks
  · rw [sim.live]
    exact List.pairwise_map.2 (sim.older.imp fun keeps => keeps.marks)

/-- **And so is the second**, whatever it holds that nobody reads. -/
theorem Sim.sound_after (sim : Sim m bare follow c c' reads assigns saved)
    (reached : follow ≠ .all) : Sound c' := by
  have at_live : ∀ e ∈ c'.live, ∃ a ∈ saved, a.new = e := fun e live => by
    rw [sim.live'] at live
    exact List.mem_map.1 live
  refine .of_regions reached ⟨_, _, sim.now.image reached sim.fits sim.kept⟩ (fun e live => ?_)
    (fun e live record above => ?_) (fun e live => ?_) ?_
  · obtain ⟨a, mem, rfl⟩ := at_live e live
    exact ⟨_, _, (sim.later a mem).image reached sim.fits sim.kept⟩
  · obtain ⟨a, mem, rfl⟩ := at_live e live
    obtain ⟨v, moved, _⟩ := (sim.newest a mem).no_new _ (recorded_length.2 ⟨record, above, rfl⟩)
    exact sim.fits.place_lt moved
  · obtain ⟨a, mem, rfl⟩ := at_live e live
    exact (sim.newest a mem).marks'
  · rw [sim.live']
    exact List.pairwise_map.2 (sim.older.imp fun keeps => keeps.marks')

theorem Sound.empty : Sound ({} : State F) :=
  (Sim.empty (fun _ _ => False) .assigned).sound nofun

/-- What a reader reads is a region of reached variables. -/
theorem Sound.region (sound : Sound c) (reached : follow ≠ .all) {a : State F × ℕ}
    (mem : a ∈ readers c) :
    Region follow c.next c.kept a.1.heap.store a.1.regs (fun v => Reads a.1 (.var v))
      (Assigns a.1) where
  closed _ _ read found := (read.trans (.bound found .here)).within
  within r mem := Reads.within (.inl ⟨r, mem, .here⟩)
  kept_within k r found :=
    Reads.within (.inr ⟨k, r, (congrFun (readers_kept mem) k).trans found, .here⟩)
  every all := (reached all).elim
  ends _ := sound.reads a mem

/-- Following a reference that the computation reads ends. -/
theorem Sound.leads (sound : Sound c) : Ends c := fun _ read =>
  (sound.region (follow := .none) nofun List.mem_cons_self).path nofun read.within

/-- **The bound on the steps of `deref` is never what stops it.** -/
theorem Sound.deref (sound : Sound c) (read : Reads c r) :
    (∃ l, Leads c.heap.store r l (c.deref r)) ∧ Reads c (c.deref r) := by
  obtain ⟨l, t, path⟩ := sound.leads r read
  have ends : c.deref r = t := path.chase_eq (path.length_le fun v at_v =>
    (sound.reads _ List.mem_cons_self v (read.trans (path.reaches_mem at_v))).1)
  rw [ends]
  exact ⟨⟨l, path⟩, read.trans path.reaches⟩

theorem Sound.mark_le (sound : Sound c) {e : Choice F} (live : e ∈ c.live) :
    e.mark ≤ c.heap.log.length :=
  (List.pairwise_cons.1 sound.marks).1 _ (List.mem_map_of_mem live)

end Sound

/-! ## Which arguments need locations -/

/-- Give locations to the arguments of the terms with these functors, and to no others. -/
def Op.name (S : F → Bool) : Op F → Op F
  | .build _ f args => .build (S f) f args
  | op => op

/-- An operation is the one that gives locations to every functor, or it leaves some out. -/
theorem Op.name_same (op : Op F) : SameOp (fun _ _ => True) (op.name fun _ => true) op := by
  cases op with
  | build name f args =>
    cases name with
    | true => exact .same _
    | false => exact .plain args trivial
  | _ => exact .same _

/-- **Terms need locations only where an operation asks for them.** As long as no operation meets a
term without the locations that it needs, no program can tell which terms have them. The program may
give locations to more functors as it runs. It may store anything for good, as long as following
variables ends. -/
theorem names_only_where_needed (ops : List (Op F)) (ends : FollowingEnds {} ops)
    (named : Out.unnamed ∉ outs {} ops) :
    outs {} ops = outs {} (ops.map (Op.name fun _ => true)) :=
  ((Sim.empty (fun _ _ => True) .all).run
    (List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun op _ => op.name_same))
    (fun reached => (reached rfl).elim) (fun _ => .inr ends) (fun _ _ _ _ _ _ _ _ => named)
    nofun).1.symm

/-- **So it is enough to give locations to the functors whose terms the program assigns or
compares**, as long as following variables ends. -/
theorem functors_that_need_locations (S : F → Bool) (ops : List (Op F)) :
    let all := ops.map (Op.name fun _ => true)
    FollowingEnds {} all →
    (∀ first op rest f n, all = first ++ op :: rest → op.Needs (after {} first) f n →
      S f = true) →
    outs {} (ops.map (Op.name S)) = outs {} all := by
  intro all ends needed
  refine ((Sim.empty (fun f _ => S f = false) .all).run ?_ (fun reached => (reached rfl).elim)
    (fun _ => .inl ends) (fun first op rest f n split needs bare =>
      absurd (needed first op rest f n split needs) (by simp [bare])) nofun).1.symm
  refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
    (List.forall₂_same.2 fun op _ => ?_))
  cases op with
  | build name f args =>
    show SameOp _ (.build true f args) (.build (S f) f args)
    cases named : S f with
    | true => exact .same _
    | false => exact .plain args named
  | _ => exact .same _

end Mettapedia.Machines.AssignableArguments
