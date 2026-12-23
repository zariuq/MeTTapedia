module

public import Mettapedia.Machines.AssignableArguments.CollectedRecords

/-!
# The newest store for good that can still be read

A retry may undo everything from a store for good on, and put the frontier back to where it was at
that store, as long as nothing that can still be got at lies at or above it
(`Late.Noted.retryFrom`). A machine does not want to look at every variable to know this. It looks for
the newest store for good whose term can still be read, and goes back to that one. This says that the
test is right.

* `Late.Noted.found_after`: what an alternative finds in a variable below its bound changes only by an
  assignment for good.
* `Gets.of_same`: when a reader finds in a variable what it found before, or something without a
  variable, then it can get at nothing new.
* `Late.Noted.below_unread`: **so all that can be got at after the retry lies below the frontier of
  the newest store for good that can still be read** (`Late.Unread`).
* `Late.Noted.note_after`: the note of this store is still there at the retry, or one that stands no
  higher and says no less.
* `Late.Noted.retryFrom_unread`: a retry that undoes everything since this store, and puts the
  frontier back as far as it was there, gives the same outputs in every program.

A store of something without a variable does not count. A free variable that becomes an argument for
good does count, though such a store may leave no note. The bar after it is that of an earlier store
then, or that of the save, and the retry may go back as far as there.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

universe u

variable {F : Type u}

/-! ## What an alternative finds -/

section Found

variable {l : Layered F} {op : Op F} {newer older : List (Layer F)} {e : Layer F} {bar v : ℕ}

theorem length_cuts (tidy : Bool) (bar n : ℕ) (ls : List (Layer F)) :
    ((cutNewest tidy bar)^[n] ls).length ≤ ls.length := by
  induction n generalizing ls with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    refine (ih (cutNewest tidy bar ls)).trans ?_
    match ls with
    | [] | [_] => exact Nat.zero_le _
    | _ :: _ :: _ => exact Nat.le_succ _

/-- **After cuts an alternative gives back what it gave back before together with those that are
cut**, if it is not cut itself. -/
theorem cuts_found {tidy : Bool} (n : ℕ) (own : ∀ q ∈ newer, e.own ≤ q.own)
    (stays : older.length < ((cutNewest tidy bar)^[n] (newer ++ e :: older)).length) :
    ∃ newer' e', (cutNewest tidy bar)^[n] (newer ++ e :: older) = newer' ++ e' :: older ∧
      e'.own = e.own ∧ e'.regs = e.regs ∧
      ∀ v < max e.own bar, givenBack (newer' ++ [e']) v = givenBack (newer ++ [e]) v := by
  induction n generalizing newer e with
  | zero => exact ⟨newer, e, rfl, rfl, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at stays ⊢
    match newer, own, stays with
    | [], _, stays =>
      refine absurd stays (Nat.not_lt.2 ((length_cuts tidy bar n _).trans ?_))
      cases older with
      | nil => exact Nat.le_refl 0
      | cons => exact Nat.le_refl _
    | [q], _, stays =>
      obtain ⟨newer', e', eq, own', regs, same⟩ := ih (newer := []) nofun stays
      refine ⟨newer', e', eq, own', regs, fun v lt => (same v lt).trans ?_⟩
      show Option.or none (if _ then none else (e.back v).or (q.back v)) =
        (Option.or none (e.back v)).or (q.back v)
      rw [ite_eq_right fun h => Nat.not_lt.2 h.2 lt]
      simp only [Option.none_or]
    | q :: p :: rest, own, stays =>
      have ⟨low, own⟩ := List.forall_mem_cons.1 (List.forall_mem_cons.1 own).2
      obtain ⟨newer', e', eq, own', regs, same⟩ := ih (newer := ⟨p.regs, p.own, fun v =>
        if tidy ∧ max p.own bar ≤ v then none else (p.back v).or (q.back v)⟩ :: rest)
        (List.forall_mem_cons.2 ⟨low, own⟩) stays
      refine ⟨newer', e', eq, own', regs, fun v lt => (same v lt).trans ?_⟩
      show (givenBack (rest ++ [e]) v).or (if _ then none else (p.back v).or (q.back v)) =
        ((givenBack (rest ++ [e]) v).or (p.back v)).or (q.back v)
      rw [ite_eq_right fun h => Nat.not_lt.2 h.2 (lt.trans_le (max_le_max_right _ low)),
        Option.or_assoc]

/-- **A record gives back the content before**, if nothing older does. -/
theorem record_found {w : ℕ} {content : Option (Ref F)} (own : ∀ q ∈ newer, e.own ≤ q.own) :
    ∃ newer' e', record bar w content (newer ++ e :: older) = newer' ++ e' :: older ∧
      e'.own = e.own ∧ e'.regs = e.regs ∧ ∀ v < max e.own bar, givenBack (newer' ++ [e']) v =
        (givenBack (newer ++ [e]) v).or (if v = w then some content else none) := by
  have below : ∀ {q : Layer F} {v : ℕ}, e.own ≤ q.own → v < max e.own bar →
      (if v = w ∧ w < max q.own bar then some content else none) =
        if v = w then some content else none := fun {q v} low lt => by
    by_cases here : v = w
    · subst here
      rw [ite_eq_left ⟨rfl, lt.trans_le (max_le_max_right _ low)⟩, ite_eq_left rfl]
    · rw [ite_eq_right fun h => here h.1, ite_eq_right here]
  cases newer with
  | nil =>
    refine ⟨[], _, rfl, rfl, rfl, fun v lt => ?_⟩
    show Option.or none ((e.back v).or _) = (Option.or none (e.back v)).or _
    rw [below (Nat.le_refl _) lt, Option.none_or, Option.none_or]
  | cons q rest =>
    refine ⟨_ :: rest, e, rfl, rfl, rfl, fun v lt => ?_⟩
    show (givenBack (rest ++ [e]) v).or ((q.back v).or _) =
      ((givenBack (rest ++ [e]) v).or (q.back v)).or _
    rw [below (own q (.head _)) lt, Option.or_assoc]

/-- **What an alternative finds in a variable below its bound stays**, unless the operation assigns
the variable for good. The alternatives that are older than it stay as they are. -/
theorem Layered.found_step (low : e.own ≤ l.next) (bar : l.bar ≤ l.next)
    (own : ∀ q ∈ newer, e.own ≤ q.own) (layers : l.layers = newer ++ e :: older)
    (stays : older.length < (l.step op).layers.length) :
    ∃ newer' e', (l.step op).layers = newer' ++ e' :: older ∧ e'.own = e.own ∧ e'.regs = e.regs ∧
      ∀ v < max e.own l.bar, written l.state op ≠ some (v, false) →
        (givenBack (newer' ++ [e']) v).getD ((l.step op).store v) =
          (givenBack (newer ++ [e]) v).getD (l.store v) := by
  by_cases controls : op.Controls
  · cases op with
    | save =>
      refine ⟨_ :: newer, e, congrArg (_ :: ·) layers, rfl, rfl, fun v _ _ => ?_⟩
      show ((givenBack (newer ++ [e]) v).or none).getD (l.store v) = _
      rw [Option.or_none]
    | retry =>
      obtain ⟨c, ls, bar', rule, tidy⟩ := l
      obtain rfl : ls = _ := layers
      cases newer with
      | nil => exact absurd stays (Nat.lt_irrefl _)
      | cons q newer =>
        refine ⟨newer, e, rfl, rfl, rfl, fun v _ _ => ?_⟩
        show (givenBack (newer ++ [e]) v).getD ((q.back v).getD (c.store v)) =
          ((givenBack (newer ++ [e]) v).or (q.back v)).getD (c.store v)
        cases givenBack (newer ++ [e]) v <;> rfl
    | cut n =>
      have stays : older.length < ((cutNewest l.tidy l.bar)^[n] l.layers).length := stays
      rw [layers] at stays
      obtain ⟨newer', e', eq, own', regs, same⟩ := cuts_found n own stays
      exact ⟨newer', e', (congrArg _ layers).trans eq, own', regs, fun v lt _ => by
        rw [same v lt]; rfl⟩
    | _ => exact controls.elim
  · have step := (l.step_of_free controls).2
    have store : (l.step op).store = (AssignableArguments.step l.state op).1.heap.store :=
      congrArg (fun l : Layered F => l.store) step
    have recorded : (l.step op).layers = l.recorded (written l.state op) :=
      congrArg (fun l : Layered F => l.layers) step
    rw [store, recorded]
    have effect := step_effect l.state op
    rcases wrote : written l.state op with _ | ⟨w, _ | _⟩
    · refine ⟨newer, e, layers, rfl, rfl, fun v lt _ => ?_⟩
      rw [store_of_unwritten wrote controls v (lt.trans_le (max_le low bar))]
      rfl
    · refine ⟨newer, e, layers, rfl, rfl, fun v _ ne => ?_⟩
      have same : (AssignableArguments.step l.state op).1.heap.store v = l.store v := by
        generalize (AssignableArguments.step l.state op).1 = d at effect
        cases effect with
        | overwrite wrote' =>
          rw [wrote] at wrote'
          cases wrote'
          exact Function.update_of_ne (fun eq => ne (by rw [eq])) _ _
        | grown wrote' | write wrote' => rw [wrote] at wrote'; cases wrote'
        | save same | retry same | cut same => exact (controls (same ▸ trivial)).elim
        | put same => subst same; cases wrote
      rw [same]
    · obtain ⟨s, eq⟩ := effect.of_written wrote
      obtain ⟨newer', e', eq', own', regs, same⟩ := record_found (bar := l.bar) (w := w)
        (content := l.store w) (older := older) own
      refine ⟨newer', e', (congrArg (record l.bar w (l.store w)) layers).trans eq', own', regs,
        fun v lt _ => ?_⟩
      rw [eq, same v lt]
      show (Option.or _ _).getD (Function.update l.store w s v) = _
      by_cases here : v = w
      · subst here
        rw [ite_eq_left rfl]
        cases givenBack (newer ++ [e]) v <;> rfl
      · rw [ite_eq_right here, Option.or_none, Function.update_of_ne here]

/-- **What an alternative finds in a variable below its bound stays all through a program**, as long
as the alternative is open and nothing assigns the variable for good. -/
theorem Late.Noted.found_after {m : Late F} (noted : m.Noted) {ops : List (Op F)}
    (layers : m.layered.layers = newer ++ e :: older)
    (opened : ∀ first last, ops = first ++ last → older.length < (m.after first).live.length) :
    ∃ newer' e', (m.after ops).layered.layers = newer' ++ e' :: older ∧ e'.own = e.own ∧
      e'.regs = e.regs ∧ ∀ v < max e.own m.bar, (∀ first op last, ops = first ++ op :: last →
        written (m.after first).toState op ≠ some (v, false)) →
        (givenBack (newer' ++ [e']) v).getD ((m.after ops).heap.store v) =
          (givenBack (newer ++ [e]) v).getD (m.heap.store v) := by
  induction ops generalizing m newer e with
  | nil => exact ⟨newer, e, layers, rfl, rfl, fun _ _ _ => rfl⟩
  | cons op ops ih =>
    have sorted := noted.own
    rw [← own_layersOf (takes := takenBack m.notes) (log := m.heap.log) (top := m.heap.log.length)
      noted.length, show layersOf .. = _ from layers, List.map_append] at sorted
    obtain ⟨first, rest⟩ := List.pairwise_cons.1 sorted
    have step := (Late.layered_step noted op).2
    obtain ⟨newer₁, e₁, layers₁, own₁, regs₁, same₁⟩ := Layered.found_step (l := m.layered) (op := op)
      (first _ (List.mem_append_right _ (.head _))) noted.bar (fun q mem =>
        (List.pairwise_append.1 rest).2.2 _ (List.mem_map_of_mem mem) _ (.head _)) layers (by
          rw [step]
          exact (opened [op] ops rfl).trans_eq (length_layersOf (noted.step op).length).symm)
    rw [step] at layers₁ same₁
    obtain ⟨newer₂, e₂, layers₂, own₂, regs₂, same₂⟩ := ih (noted.step op) layers₁
      fun first last split => opened (op :: first) last (congrArg (op :: ·) split)
    refine ⟨newer₂, e₂, layers₂, own₂.trans own₁, regs₂.trans regs₁, fun v lt free => ?_⟩
    exact (same₂ v (own₁ ▸ lt.trans_le (max_le_max_left _ (noted.toNested.bar_le op)))
      fun first op' last split => free (op :: first) op' last (congrArg (op :: ·) split)).trans
        (same₁ v lt fun wrote => free [] op ops rfl
          ((written_unseen m.toState [] [] (fun _ => false) op).symm.trans wrote))

end Found

/-! ## What the readers can get at -/

section Readers

variable {bar bar' : ℕ} {c c' : View F} {ls : List (Layer F)} {i j n v : ℕ}

theorem Ref.Within.and {p q p' q' : ℕ → Prop} {r : Ref F} (first : r.Within p p')
    (second : r.Within q q') : r.Within (fun v => p v ∧ q v) fun v => p' v ∧ q' v := by
  induction first with
  | var h => cases second with | var h' => exact .var ⟨h, h'⟩
  | shared _ ih => cases second with
    | shared parts => exact .shared fun r mem => ih r mem (parts r mem)
  | located h => cases second with
    | located h' => exact .located fun w mem =>
        ⟨⟨(h w mem).1, (h' w mem).1⟩, (h w mem).2, (h' w mem).2⟩

theorem View.reader_regs : ∀ {c c' : View F}, c'.regs = c.regs → ∀ (ls : List (Layer F)) (j : ℕ),
    (c'.reader bar' ls j).regs = (c.reader bar ls j).regs
  | _, _, same, [], _ | _, _, same, _ :: _, 0 => same
  | c, c', _, _ :: older, j + 1 =>
    View.reader_regs (c := c.returned _ _) (c' := c'.returned _ _) rfl older j

/-- The older readers are the readers of the machine after some retries. -/
theorem Gets.later (inside : i ≤ ls.length) (got : Gets bar (c.reader bar ls i) (ls.drop i) j v) :
    Gets bar c ls (i + j) v := by
  induction got with
  | reads le read =>
    rw [List.length_drop] at le
    exact .reads (by omega) (by rwa [View.reader_add bar c ls i _ inside])
  | linked _ at_j lt reaches ih =>
    exact .linked ih (List.getElem?_drop.symm.trans at_j) lt
      (by rwa [← View.reader_add bar c ls i _ inside] at reaches)

/-- **An older reader finds in a variable what some newer one finds there that can get at it**, or it
can get at the variable itself. -/
theorem Gets.found (sorted : (ls.map fun e => max e.own bar).Pairwise fun a b => b ≤ a)
    (low : ∀ e ∈ ls, ∀ v, e.back v ≠ none → v < max e.own bar) (got : Gets bar c ls i v)
    (le : i ≤ n) (inside : n ≤ ls.length) :
    ∃ k ≤ n, Gets bar c ls k v ∧ (c.reader bar ls n).store v = (c.reader bar ls k).store v := by
  suffices Gets bar c ls n v ∨ (∃ k ≤ n, Gets bar c ls k v ∧
      (c.reader bar ls n).store v = (c.reader bar ls k).store v) ∧
        ∀ m ≥ n, ∀ e, ls[m]? = some e → max e.own bar ≤ v from
    this.elim (fun got => ⟨n, Nat.le_refl n, got, rfl⟩) And.left
  induction n, le using Nat.le_induction with
  | base => exact .inl got
  | succ n le ih =>
    have at_n := List.getElem?_eq_getElem (l := ls) inside
    have stays (ge : max ls[n].own bar ≤ v) :
        (c.reader bar ls (n + 1)).store v = (c.reader bar ls n).store v := by
      have none : ls[n].back v = none := by_contra fun some =>
        Nat.not_lt.2 ge (low _ (List.getElem_mem inside) v some)
      rw [View.reader_succ at_n]
      show (ls[n].back v).getD _ = _
      rw [none]
      rfl
    rcases ih (Nat.le_of_succ_le inside) with got | ⟨⟨k, at_k, got, same⟩, high⟩
    · rcases Nat.lt_or_ge v (max ls[n].own bar) with lt | ge
      · exact .inl (.linked got at_n lt .here)
      · exact .inr ⟨⟨n, Nat.le_succ n, got, stays ge⟩, fun m more e at_m =>
          (le_of_descending sorted (Nat.le_of_succ_le more)
            (List.getElem?_map.trans (congrArg (Option.map _) at_n))
            (List.getElem?_map.trans (congrArg (Option.map _) at_m))).trans ge⟩
    · exact .inr ⟨⟨k, Nat.le_succ_of_le at_k, got,
        (stays (high n (Nat.le_refl n) _ at_n)).trans same⟩,
          fun m more => high m (Nat.le_of_succ_le more)⟩

/-- **A reader can get at nothing new, when it finds what it found before**, or something without a
variable. The kept values may change in the same way, and the bar in any way. It does not matter what
is found in a variable that no reader can get at. -/
theorem Gets.of_same (sorted : (c.next :: ls.map fun e => max e.own bar).Pairwise fun a b => b ≤ a)
    (low : ∀ e ∈ ls, ∀ v, e.back v ≠ none → v < max e.own bar)
    (allocated : ∀ j v, Gets bar c ls j v → v < (c.reader bar ls j).next) (regs : c'.regs = c.regs)
    (kept : ∀ k r, c'.kept k = some r → c.kept k = some r ∨ r.fixed = true)
    (store : ∀ v < c.next, c'.store v = c.store v ∨ (∀ j, ¬ Gets bar' c' ls j v) ∨
      ∀ r, c'.store v = some r → r.fixed = true)
    (got : Gets bar' c' ls j v) : ∃ i ≤ j, Gets bar c ls i v := by
  have before := Gets.covers bar c ls
  have after := Gets.covers bar' c' ls
  have old {j k : ℕ} {r : Ref F} (le : k ≤ j) (within : r.Within (Gets bar c ls k) (Gets bar c ls k)) :
      r.Within (fun v => ∃ i ≤ j, Gets bar c ls i v) fun v => ∃ i ≤ j, Gets bar c ls i v :=
    within.mono (fun _ h => ⟨k, le, h⟩) fun _ h _ => ⟨k, le, h⟩
  -- What the reader finds in a variable that some reader could get at leads to no others.
  have leads {n : ℕ} (inside : n ≤ ls.length) (v : ℕ) (r : Ref F)
      (h : (∃ i ≤ n, Gets bar c ls i v) ∧ Gets bar' c' ls n v)
      (found : (c'.reader bar' ls n).store v = some r) :
      r.Within (fun v => (∃ i ≤ n, Gets bar c ls i v) ∧ Gets bar' c' ls n v)
        fun v => (∃ i ≤ n, Gets bar c ls i v) ∧ Gets bar' c' ls n v := by
    obtain ⟨⟨i, le, got⟩, got'⟩ := h
    refine .and ?_ (got'.within found)
    obtain ⟨k, le, got, same⟩ := got.found (List.pairwise_cons.1 sorted).2 low le inside
    have known (found : (c.reader bar ls n).store v = some r) := old le (got.within (same ▸ found))
    rw [View.reader_found] at found known
    cases back : givenBack (ls.take n) v with
    | some content =>
      rw [back] at found known
      exact known found
    | none =>
      rw [back] at found known
      rcases store v ((allocated k v got).trans_le (View.reader_next_le sorted k)) with
        same | none | fixed
      · exact known (same ▸ found)
      · exact (none n got').elim
      · exact Ref.fixed_within _ _ r (fixed r found)
  induction got with
  | @reads j v le read =>
    suffices ∀ r, Reaches (c'.reader bar' ls j).store r (.var v) →
        r.Within (Gets bar' c' ls j) (Gets bar' c' ls j) →
        r.Within (fun v => ∃ i ≤ j, Gets bar c ls i v) (fun v => ∃ i ≤ j, Gets bar c ls i v) →
        ∃ i ≤ j, Gets bar c ls i v by
      rcases read with ⟨r, mem, reaches⟩ | ⟨k, r, found, reaches⟩
      · exact this r reaches ((after.closed j le).regs r mem)
          (old (Nat.le_refl j) ((before.closed j le).regs r (View.reader_regs regs ls j ▸ mem)))
      · refine this r reaches ((after.closed j le).kept k r found) ?_
        rcases kept k r ((congrFun (View.reader_kept bar' c' ls j) k).symm.trans found) with
          same | fixed
        · exact old (Nat.le_refl j) ((before.closed j le).kept k r
            ((congrFun (View.reader_kept bar c ls j) k).trans same))
        · exact Ref.fixed_within _ _ r fixed
    intro r reaches now then_
    cases reaches.within (leads le) (then_.and now) with | var h => exact h.1
  | @linked j u v e got at_j lt reaches ih =>
    obtain ⟨i, le, old⟩ := ih
    cases reaches.within (leads (List.getElem?_eq_some_iff.1 at_j).1)
      (.var ⟨⟨i, Nat.le_succ_of_le le, old⟩, .linked got at_j lt .here⟩) with | var h => exact h.1

end Readers

/-! ## The test at the retry -/

/-- **After the retry nothing with a variable in it can be read that `ops` has stored for good.** Here
`m₀` is the machine before `ops`. A kept value is the one that `m₀` has, or no variable occurs in it.
And a variable that was assigned for good cannot be got at, or no variable occurs in what it holds. -/
structure Late.Unread (m₀ : Late F) (ops : List (Op F)) : Prop where
  kept : ∀ k r, (m₀.after ops).kept k = some r → m₀.kept k = some r ∨ r.fixed = true
  assigned : ∀ first op last v, ops = first ++ op :: last →
    written (m₀.after first).toState op = some (v, false) →
    (∀ j, ¬ ((m₀.after ops).step .retry).layered.InReach j v) ∨
      ∀ r, ((m₀.after ops).step .retry).heap.store v = some r → r.fixed = true

section Unread

theorem Layered.step_retry {l : Layered F} {e : Layer F} {older : List (Layer F)}
    (layers : l.layers = e :: older) : l.step .retry =
      {l with toView := l.returned e (max e.own l.bar), layers := older} := by
  obtain ⟨c, ls, bar, rule, tidy⟩ := l
  subst layers
  rfl

theorem Layered.follows_append {l : Layered F} {first last : List (Op F)} :
    l.Follows (first ++ last) ↔ l.Follows first ∧ (l.after first).Follows last := by
  induction first generalizing l with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, And.right⟩
  | cons op rest ih => exact (and_congr_right fun _ => ih).trans and_assoc.symm

variable {m₀ : Late F} {ops : List (Op F)} {e : Choice F} {older : List (Choice F)} {own : ℕ}
  {owns : List ℕ}

/-- **The newest store for good that can still be read says how far a retry may go back.** Let `m₀` be
the machine right after this store. If the store has raised the bar, then the bar is the frontier
there. Or let `m₀` be the machine right after the save, if no such store can be read. The alternative
`e` has been open since, and it is the one that is retried. After the retry all that can be got at
lies below the bar of `m₀`, or below the number of the alternative. -/
theorem Late.Noted.below_unread (noted : m₀.Noted) (allocated : m₀.layered.Allocated)
    (live : (m₀.after ops).live = e :: older) (numbers : (m₀.after ops).own = own :: owns)
    (opened : ∀ first last, ops = first ++ last → older.length < (m₀.after first).live.length)
    (unread : m₀.Unread ops) :
    ∀ j v, ((m₀.after ops).step .retry).layered.InReach j v → v < max own m₀.bar := by
  have noted' := noted.after ops
  have last : (m₀.after ops).layered.layers = layerOf (takenBack (m₀.after ops).notes)
      (m₀.after ops).heap.log (m₀.after ops).heap.log.length e own ::
        layersOf (takenBack (m₀.after ops).notes) (m₀.after ops).heap.log e.mark older owns := by
    show layersOf _ _ _ (m₀.after ops).live (m₀.after ops).own = _
    rw [live, numbers]
    rfl
  have length : (layersOf (takenBack (m₀.after ops).notes) (m₀.after ops).heap.log e.mark older
      owns).length = older.length := length_layersOf (Nat.succ.inj (by
    have length := noted'.length
    rwa [live, numbers] at length))
  -- The layer of `e` in `m₀`, the ones that are newer, and the ones that are older.
  obtain ⟨newer, e₀, older₀, layers₀, len⟩ : ∃ newer e₀ older₀,
      m₀.layered.layers = newer ++ e₀ :: older₀ ∧ older₀.length = older.length := by
    have many : older.length < m₀.layered.layers.length :=
      (opened [] ops rfl).trans_eq (length_layersOf noted.length).symm
    have lt : m₀.layered.layers.length - (older.length + 1) < m₀.layered.layers.length := by omega
    exact ⟨_, _, _, (List.take_append_drop _ _).symm.trans
      (congrArg _ (List.drop_eq_getElem_cons lt)), by rw [List.length_drop]; omega⟩
  obtain ⟨newer', e', layers, own', regs, same⟩ := noted.found_after layers₀ (len ▸ opened)
  obtain rfl : newer' = [] := by
    have count := congrArg List.length (last.symm.trans layers)
    rw [List.length_cons, length, List.length_append, List.length_cons, len] at count
    exact List.length_eq_zero_iff.1 (by omega)
  obtain rfl : e₀.own = own := own'.symm.trans
    (congrArg Layer.own (List.cons.inj (last.symm.trans layers)).1).symm
  have after := (Late.layered_step noted' .retry).2.symm.trans (Layered.step_retry layers)
  -- What the alternative would have found in `m₀`.
  have at_e : m₀.layered.layers[newer.length]? = some e₀ := by
    rw [layers₀, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have inside : newer.length + 1 ≤ m₀.layered.layers.length := (List.getElem?_eq_some_iff.1 at_e).1
  have rest : m₀.layered.layers.drop (newer.length + 1) = older₀ := by
    rw [layers₀, List.drop_append, List.drop_eq_nil_of_le (Nat.le_succ _), Nat.add_sub_cancel_left]
    rfl
  have start : m₀.layered.reader (newer.length + 1) =
      (m₀.layered.reader newer.length).returned e₀ (max e₀.own m₀.bar) := View.reader_succ at_e
  have bounds : (m₀.next :: m₀.layered.layers.map fun e => max e.own m₀.bar).Pairwise
      fun a b => b ≤ a := bounds_layersOf noted.length noted.bar noted.own
  have low : ∀ e ∈ m₀.layered.layers, ∀ v, e.back v ≠ none → v < max e.own m₀.bar :=
    low_layersOf noted.takenBack_low
  rw [layers₀] at bounds low
  have sorted : ((m₀.layered.reader (newer.length + 1)).next ::
      older₀.map fun e => max e.own m₀.bar).Pairwise fun a b => b ≤ a := by
    rw [start]
    have part := (List.pairwise_cons.1 bounds).2.sublist
      ((List.sublist_append_right newer (e₀ :: older₀)).map _)
    exact part
  intro j v got
  have got : Gets (m₀.after ops).bar ((m₀.after ops).layered.returned e' _) older₀ j v :=
    (congrArg (Layered.InReach · j v) after).mp got
  have settled : ∀ j v, Gets m₀.bar (m₀.layered.reader (newer.length + 1)) older₀ j v →
      v < ((m₀.layered.reader (newer.length + 1)).reader m₀.bar older₀ j).next := fun j v got => by
    have lt := allocated _ v (Gets.later inside (rest.symm ▸ got))
    rwa [Layered.reader, View.reader_add _ _ _ _ _ inside, rest] at lt
  suffices ∃ i ≤ j, Gets m₀.bar (m₀.layered.reader (newer.length + 1)) older₀ i v by
    obtain ⟨i, _, old⟩ := this
    have lt := (settled i v old).trans_le (View.reader_next_le sorted i)
    rwa [start] at lt
  refine Gets.of_same sorted (fun e mem => low e (List.mem_append_right _ (.tail _ mem))) settled
    (regs.trans (congrArg View.regs start).symm) (fun k r found => ?_) (fun v lt => ?_) got
  · exact (unread.kept k r found).imp_left ((congrFun (View.reader_kept ..) k).trans ·)
  · by_cases assigned : ∃ first op last, ops = first ++ op :: last ∧
        written (m₀.after first).toState op = some (v, false)
    · obtain ⟨first, op, last, split, wrote⟩ := assigned
      refine .inr ((unread.assigned first op last v split wrote).imp (fun none j got => none j ?_)
        fun fixed r found => fixed r ?_)
      · exact (congrArg (Layered.InReach · j v) after).mpr got
      · exact (congrArg (fun l : Layered F => l.store v) after).trans found
    · have lt : v < max e₀.own m₀.bar := by rwa [start] at lt
      refine .inl (Eq.trans ?_ ((same v lt fun first op last split wrote =>
        assigned ⟨first, op, last, split, wrote⟩).trans ?_))
      · show _ = (Option.or none (e'.back v)).getD _
        rw [Option.none_or]
        rfl
      · rw [Layered.reader, View.reader_found, layers₀, List.take_append,
          List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left]
        rfl

/-- **An alternative that is open all through a program was open before**, with the same number and the
same older ones. -/
theorem Late.open_before {m : Late F} {p : Choice F × ℕ} {rest : List (Choice F × ℕ)}
    (last : (m.after ops).live.zip (m.after ops).own = p :: rest)
    (opened : ∀ first last, ops = first ++ last →
      rest.length < ((m.after first).live.zip (m.after first).own).length) :
    ∃ newer, m.live.zip m.own = newer ++ p :: rest := by
  induction ops generalizing m with
  | nil => exact ⟨[], last⟩
  | cons op ops ih =>
    obtain ⟨newer, eq⟩ := ih last fun first last split =>
      opened (op :: first) last (congrArg (op :: ·) split)
    have eq : (m.toMachine.step op).live.zip (m.toMachine.step op).own = newer ++ p :: rest := eq
    rcases m.toMachine.step_own op with ⟨_, live, own⟩ | ⟨n, live, own⟩
    · rw [live, own, List.zip_cons_cons] at eq
      cases newer with
      | nil =>
        have same : m.live.zip m.own = rest := (List.cons.inj eq).2
        exact absurd (opened [] _ rfl) (Nat.not_lt.2 (Nat.le_of_eq (congrArg List.length same)))
      | cons _ newer => exact ⟨newer, (List.cons.inj eq).2⟩
    · rw [live, own, List.zip, ← List.drop_zipWith] at eq
      exact ⟨(m.live.zip m.own).take n ++ newer, by
        rw [List.append_assoc, ← eq]; exact (List.take_append_drop n _).symm⟩

/-- **A note since the save stays until the retry**, or one takes its place that stands no higher and
says no less. The retry of a newer alternative leaves such a one. -/
theorem Late.Noted.note_after {m : Late F} (noted : m.Noted) {p : Choice F × ℕ}
    {rest : List (Choice F × ℕ)} (last : (m.after ops).live.zip (m.after ops).own = p :: rest)
    (opened : ∀ first last, ops = first ++ last →
      rest.length < ((m.after first).live.zip (m.after first).own).length)
    {P N : ℕ} (low : N ≤ m.bar) (note : ∃ n ∈ m.notes, p.1.mark ≤ n.1 ∧ n.1 ≤ P ∧ N ≤ n.2) :
    ∃ n ∈ (m.after ops).notes, p.1.mark ≤ n.1 ∧ n.1 ≤ P ∧ N ≤ n.2 := by
  induction ops generalizing m with
  | nil => exact note
  | cons op ops ih =>
    have opened' : ∀ first last, ops = first ++ last → rest.length <
        (((m.step op).after first).live.zip ((m.step op).after first).own).length :=
      fun first last split => opened (op :: first) last (congrArg (op :: ·) split)
    refine ih (noted.step op) last opened' (low.trans (noted.toNested.bar_le op)) ?_
    obtain ⟨n, mem, above, under, high⟩ := note
    have kept (other : (m.step op).notes = if m.raises op = true then m.raisedNotes else m.notes) :
        ∃ n ∈ (m.step op).notes, p.1.mark ≤ n.1 ∧ n.1 ≤ P ∧ N ≤ n.2 := by
      refine ⟨n, ?_, above, under, high⟩
      rw [other]
      split
      · exact Late.mem_raisedNotes.2 (.inr (.inr mem))
      · exact mem
    cases op with
    | retry =>
      obtain ⟨newer, eq⟩ := Late.open_before (m := m.step .retry) last opened'
      have marks := noted.marks
      obtain ⟨⟨⟨_, _, _, _, alternatives, _⟩, _, bar, _⟩, notes⟩ := m
      cases alternatives with
      | nil => exact kept rfl
      | cons q older =>
        rcases Nat.lt_or_ge q.mark n.1 with lt | le
        · have there : p.1 ∈ older := (List.of_mem_zip (a := p.1) (b := p.2)
            (eq ▸ List.mem_append_right newer (.head _))).1
          exact ⟨(q.mark, bar), .head _, (List.pairwise_cons.1 (List.pairwise_cons.1 marks).2).1 _
            (List.mem_map_of_mem there), lt.le.trans under, low⟩
        · exact ⟨n, .tail _ (List.mem_filter.2 ⟨mem, decide_eq_true le⟩), above, under, high⟩
    | _ => exact kept rfl

/-- **So the retry may go back as far as that, and no program notices.** It puts the frontier back to
where it was at the store, and undoes everything that was written since, from the place `P` of the
store on. If the bar of `m₀` comes from an earlier store, then it may as well undo everything from the
place of that one on, where its note stands. Following variables has to end in the whole program. -/
theorem Late.Noted.retryFrom_unread (noted : m₀.Noted) (allocated : m₀.layered.Allocated)
    (live : (m₀.after ops).live = e :: older) (numbers : (m₀.after ops).own = own :: owns)
    (opened : ∀ first last, ops = first ++ last → older.length < (m₀.after first).live.length)
    (unread : m₀.Unread ops) {P : ℕ} (since : m₀.heap.log.length ≤ P ∨
      ∃ n ∈ m₀.notes, e.mark ≤ n.1 ∧ n.1 ≤ P ∧ m₀.bar ≤ n.2) :
    ((m₀.after ops).retryFrom P (max own m₀.bar)).Noted ∧
      ∀ rest, m₀.layered.Follows (ops ++ .retry :: rest) →
        ((m₀.after ops).retryFrom P (max own m₀.bar)).outs rest =
          ((m₀.after ops).step .retry).outs rest := by
  have noted' := noted.after ops
  have newest : (m₀.after ops).live.zip (m₀.after ops).own = (e, own) :: older.zip owns := by
    rw [live, numbers]
    rfl
  have opened' : ∀ first last, ops = first ++ last → (older.zip owns).length <
      ((m₀.after first).live.zip (m₀.after first).own).length := fun first last split => by
    rw [List.length_zip, List.length_zip, (noted.after first).length, Nat.min_self]
    exact (Nat.min_le_left ..).trans_lt (opened first last split)
  have note (note : ∃ n ∈ m₀.notes, e.mark ≤ n.1 ∧ n.1 ≤ P ∧ m₀.bar ≤ n.2) :
      max own m₀.bar = own ∨ ∃ n ∈ (m₀.after ops).notes,
        e.mark ≤ n.1 ∧ n.1 ≤ P ∧ max own m₀.bar ≤ n.2 :=
    (Nat.le_total m₀.bar own).imp Nat.max_eq_left fun le => by
      rw [Nat.max_eq_right le]
      exact noted.note_after newest opened' (Nat.le_refl _) note
  obtain ⟨collected, last⟩ := noted'.retryFrom live numbers (P := P) (Nat.le_max_left own m₀.bar)
    (since.elim (fun all => by
      obtain ⟨newer, eq⟩ := Late.open_before newest opened'
      rcases noted.raised (e, own) (eq ▸ List.mem_append_right newer (.head _)) with
        le | ⟨n, mem, above, high⟩
      · exact .inl (Nat.max_eq_left le)
      · exact note ⟨n, mem, above, (noted.low n mem).1.trans all, high⟩) note)
    (noted.below_unread allocated live numbers opened unread)
  refine ⟨last, fun rest ends => ?_⟩
  have there : m₀.layered.after (ops ++ [.retry]) = ((m₀.after ops).step .retry).layered :=
    (Late.layered_after noted _).trans (congrArg Late.layered List.foldl_append)
  obtain ⟨now, later⟩ := Layered.follows_append.1 (List.append_cons ops .retry rest ▸ ends)
  have run : ((m₀.after ops).step .retry).Run rest [] ((m₀.after ops).retryFrom P _) rest :=
    .collect collected last .done
  exact (run.outs_eq (noted'.step .retry)
    (there ▸ ((noted.renumbered allocated).outs_eq now).2.allocated) (there ▸ later)).1

end Unread

end Mettapedia.Machines.AssignableArguments
