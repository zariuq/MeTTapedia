module

public import Mettapedia.Machines.AssignableArguments.Layers

/-!
# A log as layers

A retry gives a variable what its oldest record above the mark holds (`undone_eq`). So a log with
the marks of the open alternatives has a `Layer` for each of them. What the alternative gives back
stands in the records between its mark and the mark of the next newer one (`layersOf`). A machine
may take back only some of these records. Which ones is up to it: `takes` is any function of the
mark and the number of the alternative, and of the position and the variable of the record.

* `record_layersOf`, `cuts_layersOf`, `layersOf_congr`: what a write, a cut and a retry do to the
  records, they do to the layers, when `takes` fits.
* `Machine.layered_step`: the machine with one number for all alternatives is a machine with layers.
  When it drops its records late, it is one but for what a retry leaves at or above its frontier
  (`Machine.layered_step_below`).
* `Machine.layered_outs`: so what holds of the outputs of two machines with layers
  (`Carried.outs_eq`) holds of two machines with logs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

open Mettapedia.Machines.MarkedUndoLog (Logged)
open Mettapedia.Machines.MarkedUndoLog.Logged (restore)

universe u

variable {F C : Type u}

/-! ## What an operation does not see

Only a retry reads the log and the alternatives, and no operation reads which variables are
locations. -/

section Unseen

variable (c : State F) (log : Log F) (live : List (Choice F)) (location : ℕ → Bool)

theorem State.locate_unseen (args : List (Option ℕ)) :
    let d : State F := {c with heap := ⟨c.heap.store, log⟩, live := live, location := location}
    (d.locate args).2 = (c.locate args).2 ∧ (d.locate args).1.view = (c.locate args).1.view := by
  induction args generalizing c location with
  | nil => exact ⟨rfl, rfl⟩
  | cons x rest ih =>
    cases x with
    | none =>
      have rest := ih ((c.newLocation none).push (.var c.next))
        (Function.update location c.next true)
      exact ⟨congrArg (c.next :: ·) rest.1, rest.2⟩
    | some x =>
      have rest := ih (c.newLocation (c.value x)) (Function.update location c.next true)
      exact ⟨congrArg (c.next :: ·) rest.1, rest.2⟩

theorem State.share_unseen (args : List (Option ℕ)) :
    let d : State F := {c with heap := ⟨c.heap.store, log⟩, live := live, location := location}
    (d.share args).2 = (c.share args).2 ∧ (d.share args).1.view = (c.share args).1.view := by
  induction args generalizing c location with
  | nil => exact ⟨rfl, rfl⟩
  | cons x rest ih =>
    intro d
    cases x with
    | none =>
      have rest := ih ((c.new none).push (.var c.next)) location
      exact ⟨congrArg (Ref.var c.next :: ·) rest.1, rest.2⟩
    | some x =>
      cases at_x : c.value x with
      | none =>
        have at_x' : d.value x = none := at_x
        have rest := ih (c.new none) location
        simp only [State.share, at_x, at_x']
        exact ⟨congrArg (Ref.var c.next :: ·) rest.1, rest.2⟩
      | some r =>
        have at_x' : d.value x = some r := at_x
        have rest := ih c location
        simp only [State.share, at_x, at_x']
        exact ⟨congrArg (r :: ·) rest.1, rest.2⟩

variable {op : Op F}

/-- **An operation that does not save, retry or cut goes by what the state shows.** -/
theorem step_unseen (free : ¬ op.Controls) :
    let d : State F := {c with heap := ⟨c.heap.store, log⟩, live := live, location := location}
    (step d op).2 = (step c op).2 ∧ (step d op).1.view = (step c op).1.view := by
  intro d
  have value : ∀ x, d.value x = c.value x := fun _ => rfl
  cases op with
  | save | retry | cut => exact (free trivial).elim
  | fresh | look | same | older => exact ⟨rfl, rfl⟩
  | build named f args =>
    cases named with
    | true =>
      have made := c.locate_unseen log live location args
      exact ⟨rfl, congrArg₂ (fun (v : View F) (cells : List ℕ) =>
        {v with regs := v.regs ++ [Ref.located f cells]}) made.2 made.1⟩
    | false =>
      have made := c.share_unseen log live location args
      exact ⟨rfl, congrArg₂ (fun (v : View F) (args : List (Ref F)) =>
        {v with regs := v.regs ++ [Ref.shared f args]}) made.2 made.1⟩
  | bind x y =>
    rcases at_x : c.value x with _ | (_ | _ | _) <;> rcases at_y : c.value y with _ | (_ | _ | _) <;>
      constructor <;> simp only [step, value, at_x, at_y] <;> (try split) <;> rfl
  | assign undone x i y =>
    rcases at_x : c.value x with _ | (_ | _ | ⟨f, cells⟩)
    · exact ⟨by simp only [step, value, at_x], by simp only [step, value, at_x]; rfl⟩
    · exact ⟨by simp only [step, value, at_x], by simp only [step, value, at_x]; rfl⟩
    · exact ⟨by simp only [step, value, at_x], by simp only [step, value, at_x]; rfl⟩
    · cases at_i : cells[i]? <;> cases undone <;> constructor <;>
        simp only [step, value, at_x, at_i] <;> rfl
  | arg x i =>
    rcases at_x : c.value x with _ | (_ | ⟨f, args⟩ | ⟨f, cells⟩)
    · exact ⟨by simp only [step, value, at_x], by simp only [step, value, at_x]; rfl⟩
    · exact ⟨by simp only [step, value, at_x], by simp only [step, value, at_x]; rfl⟩
    · cases at_i : args[i]? <;> constructor <;> simp only [step, value, at_x, at_i] <;> rfl
    · cases at_i : cells[i]? <;> constructor <;> simp only [step, value, at_x, at_i] <;> rfl
  | put k x =>
    cases at_x : c.value x <;> constructor <;> simp only [step, value, at_x] <;> rfl
  | get k =>
    have kept : d.kept k = c.kept k := rfl
    cases at_k : c.kept k <;> constructor <;> simp only [step, kept, at_k] <;> rfl

theorem written_unseen (op : Op F) :
    written {c with heap := ⟨c.heap.store, log⟩, live := live, location := location} op =
      written c op := by
  cases op <;> rfl

/-- Whether an operation makes a variable refer to a newer one does not depend on them either. -/
theorem newerToOlder_unseen (op : Op F) :
    NewerToOlder {c with heap := ⟨c.heap.store, log⟩, live := live, location := location} op ↔
      NewerToOlder c op := by
  cases op <;> exact Iff.rfl

/-- Nor does such an operation raise the bar for one of the two states only. -/
theorem Rule.raises_unseen (rule : Rule F) (free : ¬ op.Controls) :
    rule.raises {c with heap := ⟨c.heap.store, log⟩, live := live, location := location} op =
      rule.raises c op := by
  unfold Rule.raises Op.stored refersBack
  rw [(step_unseen c log live location free).1, written_unseen]
  rfl

/-- An operation that stores nothing for good never raises the bar. -/
theorem Rule.raises_of_none {rule : Rule F} {c : State F} (none : op.stores = none) :
    rule.raises c op = false :=
  Bool.eq_false_iff.2 fun raises => by
    obtain ⟨_, stores⟩ := Rule.stores_of_raises raises
    rw [none] at stores
    cases stores

theorem Op.Controls.stores (controls : op.Controls) : op.stores = none := by
  cases op with
  | save | retry | cut => rfl
  | _ => exact controls.elim

variable {c}

/-- So a machine with layers does what a state does that shows the same. -/
theorem Layered.step_of_view {l : Layered F} (same : l.toView = c.view) (free : ¬ op.Controls) :
    l.out op = (AssignableArguments.step c op).2 ∧ l.step op = {l with
      toView := (AssignableArguments.step c op).1.view
      layers := l.recorded (written c op)
      bar := if l.rule.raises c op then c.next else l.bar} := by
  obtain ⟨v, layers, bar, rule, tidy⟩ := l
  subst same
  obtain ⟨out, eq⟩ := (Layered.mk c.view layers bar rule tidy).step_of_free free
  obtain ⟨out', view⟩ : (AssignableArguments.step c.view.state op).2 = _ ∧ _ :=
    step_unseen c [] [] (fun _ => false) free
  have raises : rule.raises c.view.state op = rule.raises c op :=
    rule.raises_unseen c [] [] (fun _ => false) free
  have wrote : written c.view.state op = written c op :=
    written_unseen c [] [] (fun _ => false) op
  refine ⟨out.trans out', eq.trans ?_⟩
  show Layered.mk (AssignableArguments.step c.view.state op).1.view
      (Layered.recorded _ (written c.view.state op))
      (if rule.raises c.view.state op = true then c.next else bar) rule tidy = _
  rw [raises, wrote]
  exact congrArg (fun v => Layered.mk v _ _ _ _) view

/-- **And a program that neither saves nor retries nor cuts runs as in the model**, whatever the
alternatives are. -/
theorem Layered.run_of_free {l : Layered F} (same : l.toView = c.view) {ops : List (Op F)}
    (free : ∀ op ∈ ops, ¬ op.Controls) :
    l.outs ops = AssignableArguments.outs c ops ∧
      (l.after ops).toView = (AssignableArguments.after c ops).view ∧
      (FollowingEnds c ops → l.Follows ops) := by
  induction ops generalizing l c with
  | nil => exact ⟨rfl, same, fun _ => trivial⟩
  | cons op rest ih =>
    obtain ⟨now, later⟩ := List.forall_mem_cons.1 free
    obtain ⟨out, eq⟩ := Layered.step_of_view same now
    obtain ⟨outs, view, follows⟩ :=
      ih (l := l.step op) (c := (AssignableArguments.step c op).1) (by rw [eq]) later
    refine ⟨congrArg₂ List.cons out outs, view, fun ends => ⟨?_, follows fun first start =>
      ends (op :: first) (List.cons_prefix_cons.2 ⟨rfl, start⟩)⟩⟩
    have here : Ends c.view.state := ends [] List.nil_prefix
    rwa [← same] at here

/-- An operation that does not retry adds a record when it writes what a retry undoes, and no
other. -/
theorem step_log (c : State F) (free : ¬ op.Controls) :
    (∃ w, written c op = some (w, true) ∧
      (step c op).1.heap.log = c.heap.log ++ [⟨w, c.heap.store w⟩]) ∨
    (∀ w, written c op ≠ some (w, true)) ∧ (step c op).1.heap.log = c.heap.log := by
  have effect := step_effect c op
  generalize (step c op).1 = d at effect
  cases effect with
  | grown unwritten grown =>
    exact .inr ⟨fun w wrote => (by rw [unwritten] at wrote; cases wrote), grown.log⟩
  | write wrote => exact .inl ⟨_, wrote, rfl⟩
  | overwrite wrote => exact .inr ⟨fun w eq => (by rw [wrote] at eq; cases eq), rfl⟩
  | save same | retry same | cut same => subst same; exact (free trivial).elim
  | put same => subst same; exact .inr ⟨nofun, rfl⟩

end Unseen

/-! ## The layers of a log -/

/-- What an alternative gives back whose records end at `top`: the content in the oldest record of
the variable, of those that `takes` selects. It goes by the mark and the number of the alternative,
and by the position and the variable of the record. The records may hold contents of any kind. -/
def layerOf (takes : ℕ → ℕ → ℕ → ℕ → Bool) (log : List ((_ : ℕ) × Option C)) (top : ℕ)
    (e : Choice F) (own : ℕ) : Layer F C :=
  ⟨e.regs, own, fun v =>
    (selected (takes e.mark own) e.mark ((log.take top).drop e.mark)).dlookup v⟩

/-- **The layers of the open alternatives.** The records of each end where those of the next newer
one begin. -/
def layersOf (takes : ℕ → ℕ → ℕ → ℕ → Bool) (log : List ((_ : ℕ) × Option C)) :
    ℕ → List (Choice F) → List ℕ → List (Layer F C)
  | top, e :: live, own :: owns =>
    layerOf takes log top e own :: layersOf takes log e.mark live owns
  | _, _, _ => []

/-- After a cut the older alternative `p` has the records of the newer one `q` as well. Of these it
takes back the same ones, or, when the cut is `tidy`, only what lies below its bound. -/
def TakesOver (takes : ℕ → ℕ → ℕ → ℕ → Bool) (tidy : Bool) (bar : ℕ) (q p : Choice F × ℕ) : Prop :=
  ∀ i v, (tidy = true ∧ max p.2 bar ≤ v → takes p.1.mark p.2 i v = false) ∧
    (q.1.mark ≤ i → ¬ (tidy = true ∧ max p.2 bar ≤ v) →
      takes p.1.mark p.2 i v = takes q.1.mark q.2 i v)

section Layers

variable {takes takes' : ℕ → ℕ → ℕ → ℕ → Bool} {log log' : List ((_ : ℕ) × Option C)}

/-- Each open alternative has a layer, with its number. -/
theorem own_layersOf : ∀ {top : ℕ} {live : List (Choice F)} {owns : List ℕ},
    owns.length = live.length → (layersOf takes log top live owns).map Layer.own = owns
  | _, [], [], _ => rfl
  | _, [], _ :: _, len | _, _ :: _, [], len => nomatch len
  | _, _ :: _, _ :: _, len => congrArg (_ :: ·) (own_layersOf (Nat.succ.inj len))

theorem length_layersOf {top : ℕ} {live : List (Choice F)} {owns : List ℕ}
    (same : owns.length = live.length) : (layersOf takes log top live owns).length = live.length :=
  (List.length_map _).symm.trans ((congrArg List.length (own_layersOf same)).trans same)

/-- The bounds are in order when the numbers are. -/
theorem bounds_layersOf {next bar top : ℕ} {live : List (Choice F)} {owns : List ℕ}
    (length : owns.length = live.length) (le : bar ≤ next)
    (sorted : (next :: owns).Pairwise fun a b => b ≤ a) :
    (next :: (layersOf takes log top live owns).map fun e => max e.own bar).Pairwise
      fun a b => b ≤ a := by
  have same : (layersOf takes log top live owns).map (fun e => max e.own bar) =
      owns.map (max · bar) :=
    List.map_map.symm.trans (congrArg (List.map (max · bar)) (own_layersOf length))
  obtain ⟨first, rest⟩ := List.pairwise_cons.1 sorted
  rw [same]
  exact List.pairwise_cons.2 ⟨List.forall_mem_map.2 fun b mem => max_le (first b mem) le,
    List.pairwise_map.2 (rest.imp fun le => max_le_max_right _ le)⟩

/-- One layer. Its records end at the mark of the next newer alternative, or at the end of all. -/
theorem layersOf_getElem? {l : Layer F C} : ∀ {top : ℕ} {live : List (Choice F)} {owns : List ℕ}
    {j : ℕ}, (layersOf takes log top live owns)[j]? = some l → ∃ t e own,
      (top :: live.map Choice.mark)[j]? = some t ∧ live[j]? = some e ∧ owns[j]? = some own ∧
        l = layerOf takes log t e own
  | _, [], _, _, at_j => nomatch at_j
  | _, _ :: _, [], _, at_j => nomatch at_j
  | top, e :: _, own :: _, 0, at_j => ⟨top, e, own, rfl, rfl, rfl, (Option.some.inj at_j).symm⟩
  | _, e :: live, _ :: owns, j + 1, at_j =>
    layersOf_getElem? (top := e.mark) (live := live) (owns := owns) (j := j) at_j

/-- An alternative gives back only what lies below its bound, if `takes` selects nothing else. -/
theorem low_layersOf {bar top : ℕ} {live : List (Choice F)} {owns : List ℕ}
    (low : ∀ mark own i v, takes mark own i v = true → v < max own bar) :
    ∀ e ∈ layersOf takes log top live owns, ∀ v, e.back v ≠ none → v < max e.own bar := by
  intro l mem v some
  obtain ⟨j, at_j⟩ := List.mem_iff_getElem?.1 mem
  obtain ⟨_, _, _, _, _, _, rfl⟩ := layersOf_getElem? at_j
  obtain ⟨_, taken⟩ := exists_of_dlookup_selected some
  exact low _ _ _ _ taken

/-- They read only the records below their end; and each alternative only those that lie above its
mark, and below the marks of the newer ones. -/
theorem layersOf_congr : ∀ {top : ℕ} {live : List (Choice F)} {owns : List ℕ},
    log.take top = log'.take top →
    (top :: live.map Choice.mark).Pairwise (fun a b => b ≤ a) →
    (∀ newer p older, live.zip owns = newer ++ p :: older → ∀ i record, log[i]? = some record →
      p.1.mark ≤ i → i < top → (∀ q ∈ newer, i < q.1.mark) →
      takes p.1.mark p.2 i record.1 = takes' p.1.mark p.2 i record.1) →
    layersOf takes log top live owns = layersOf takes' log' top live owns
  | _, [], _, _, _, _ => rfl
  | _, _ :: _, [], _, _, _ => rfl
  | top, e :: live, own :: owns, same, marks, alike => by
    obtain ⟨below, marks⟩ := List.pairwise_cons.1 marks
    have le : e.mark ≤ top := below _ (.head _)
    have same' : log.take e.mark = log'.take e.mark := by
      have shorter := congrArg (List.take e.mark) same
      rwa [List.take_take, List.take_take, Nat.min_eq_left le] at shorter
    have first : selected (takes e.mark own) e.mark ((log.take top).drop e.mark) =
        selected (takes' e.mark own) e.mark ((log.take top).drop e.mark) :=
      selected_congr fun n record at_n =>
        have ⟨at_n, lt⟩ := getElem?_between.1 at_n
        alike [] (e, own) _ rfl _ record at_n (Nat.le_add_right ..) lt nofun
    have rest := layersOf_congr (owns := owns) same' marks
      fun newer p older split i record at_i above lt outside =>
        alike ((e, own) :: newer) p older (congrArg ((e, own) :: ·) split) i record at_i above
          (Nat.lt_of_lt_of_le lt le) (List.forall_mem_cons.2 ⟨lt, outside⟩)
    rw [layersOf, layersOf, layerOf, layerOf, first, same, rest]

/-- What lies between two marks, when a third one lies between them. -/
theorem segment_append {a b top : ℕ} (le : a ≤ b) (le' : b ≤ top) (inside : top ≤ log.length) :
    (log.take top).drop a = (log.take b).drop a ++ (log.take top).drop b := by
  have split := List.take_append_drop b (log.take top)
  rw [List.take_take, Nat.min_eq_left le'] at split
  refine (congrArg (List.drop a) split.symm).trans (List.drop_append_of_le_length ?_)
  rwa [List.length_take, Nat.min_eq_left (Nat.le_trans le' inside)]

/-- An alternative that is saved now has no record yet. -/
theorem layerOf_save (takes : ℕ → ℕ → ℕ → ℕ → Bool) (log : List ((_ : ℕ) × Option C))
    (regs : List (Ref F)) (own : ℕ) :
    layerOf takes log log.length ⟨log.length, regs⟩ own = ⟨regs, own, fun _ => none⟩ := by
  rw [layerOf, List.drop_take_self]
  rfl

/-- What the retry of the newest alternative finds in a variable. -/
theorem layerOf_undone (takes : ℕ → ℕ → ℕ → ℕ → Bool) (log : List ((_ : ℕ) × Option C))
    (e : Choice F) (own : ℕ) (σ : ℕ → Option C) :
    (fun v => ((layerOf takes log log.length e own).back v).getD (σ v)) =
      (selected (takes e.mark own) e.mark (log.drop e.mark)).foldr restore σ := by
  funext v
  rw [undone_eq, layerOf, List.take_length]

/-- A write to a variable at or above the bound of the newest alternative changes no layer. -/
theorem record_above {bar w : ℕ} (old : Option C) {e : Layer F C} (older : List (Layer F C))
    (above : max e.own bar ≤ w) : record bar w old (e :: older) = e :: older :=
  congrArg (· :: older) (congrArg (Layer.mk e.regs e.own) (funext fun v => by
    rw [ite_eq_right fun h => Nat.not_lt.2 above h.2, Option.or_none]))

/-- **An undoable write**: the newest alternative takes it back when `takes` selects the new
record. -/
theorem record_layersOf (bar w : ℕ) (old : Option C) (log : List ((_ : ℕ) × Option C))
    {e : Choice F} {live : List (Choice F)} {own : ℕ} {owns : List ℕ}
    (marks : (log.length :: (e :: live).map Choice.mark).Pairwise fun a b => b ≤ a)
    (newest : takes e.mark own log.length w = decide (w < max own bar)) :
    record bar w old (layersOf takes log log.length (e :: live) (own :: owns)) =
      layersOf takes (log ++ [⟨w, old⟩]) (log ++ [(⟨w, old⟩ : (_ : ℕ) × Option C)]).length
        (e :: live) (own :: owns) := by
  obtain ⟨below, marks⟩ := List.pairwise_cons.1 marks
  have le : e.mark ≤ log.length := below _ (.head _)
  refine congrArg₂ List.cons (congrArg (Layer.mk e.regs own) (funext fun v => ?_))
    (layersOf_congr (List.take_append_of_le_length le).symm marks fun _ _ _ _ _ _ _ _ _ _ => rfl)
  show ((layerOf takes log log.length e own).back v).or _ = _
  simp only [layerOf, List.take_length]
  rw [List.drop_append_of_le_length le, selected_append, List.dlookup_append, List.length_drop,
    Nat.add_sub_cancel' le, selected_cons, newest]
  refine congrArg _ ?_
  by_cases same : v = w
  · subst same
    by_cases lt : v < max own bar
    · rw [ite_eq_left ⟨rfl, lt⟩, decide_eq_true lt, ite_eq_left rfl, List.dlookup_cons_eq]
    · rw [ite_eq_right fun h => lt h.2, decide_eq_false lt, ite_eq_right Bool.false_ne_true]
      rfl
  · rw [ite_eq_right fun h => same h.1]
    split
    · rw [List.dlookup_cons_ne _ _ same]
      rfl
    · rfl

/-- **A cut**: the records of the newest alternative go to the next one. -/
theorem cut_layersOf {tidy : Bool} {bar top : ℕ} (inside : top ≤ log.length) :
    ∀ {live : List (Choice F)} {owns : List ℕ},
    (top :: live.map Choice.mark).Pairwise (fun a b => b ≤ a) →
    (live.zip owns).Pairwise (TakesOver takes tidy bar) →
    cutNewest tidy bar (layersOf takes log top live owns) =
      layersOf takes log top (live.drop 1) (owns.drop 1)
  | [], _, _, _ | [_], [], _, _ | [_], [_], _, _ | [_], _ :: _ :: _, _, _ | _ :: _ :: _, [], _, _
  | _ :: _ :: _, [_], _, _ => rfl
  | e :: e' :: live, own :: own' :: owns, marks, over => by
    obtain ⟨below, marks⟩ := List.pairwise_cons.1 marks
    have le : e'.mark ≤ e.mark := (List.pairwise_cons.1 marks).1 _ (.head _)
    have le' : e.mark ≤ top := below _ (.head _)
    have over : TakesOver takes tidy bar (e, own) (e', own') :=
      (List.pairwise_cons.1 over).1 _ (.head _)
    have start : e'.mark + ((log.take e.mark).drop e'.mark).length = e.mark := by
      rw [List.length_drop, List.length_take, Nat.min_eq_left (Nat.le_trans le' inside),
        Nat.add_sub_cancel' le]
    refine congrArg (· :: _) (congrArg (Layer.mk e'.regs own') (funext fun v => ?_))
    show (if tidy = true ∧ max own' bar ≤ v then none
      else ((layerOf takes log e.mark e' own').back v).or ((layerOf takes log top e own).back v)) =
        (layerOf takes log top e' own').back v
    simp only [layerOf]
    rw [segment_append le le' inside, selected_append, List.dlookup_append, start]
    by_cases high : tidy = true ∧ max own' bar ≤ v
    · have none := fun i => (over i v).1 high
      rw [ite_eq_left high, dlookup_selected_none fun n => none _,
        dlookup_selected_none fun n => none _]
      rfl
    · rw [ite_eq_right high]
      exact congrArg _ (dlookup_selected_congr fun n =>
        ((over _ v).2 (Nat.le_add_right ..) high).symm)

theorem zip_drop {α β : Type*} (n : ℕ) (l : List α) (l' : List β) :
    (l.drop n).zip (l'.drop n) = (l.zip l').drop n :=
  List.drop_zipWith.symm

theorem cuts_layersOf {tidy : Bool} {bar top : ℕ} (inside : top ≤ log.length) (n : ℕ)
    {live : List (Choice F)} {owns : List ℕ}
    (marks : (top :: live.map Choice.mark).Pairwise fun a b => b ≤ a)
    (over : (live.zip owns).Pairwise (TakesOver takes tidy bar)) :
    (cutNewest tidy bar)^[n] (layersOf takes log top live owns) =
      layersOf takes log top (live.drop n) (owns.drop n) := by
  induction n generalizing live owns with
  | zero => rfl
  | succ n ih =>
    obtain ⟨below, sorted⟩ := List.pairwise_cons.1 marks
    rw [Function.iterate_succ_apply, cut_layersOf inside marks over, ih, List.drop_drop,
      List.drop_drop, Nat.add_comm]
    · rw [List.map_drop]
      exact List.pairwise_cons.2 ⟨fun k mem => below k (List.mem_of_mem_drop mem), sorted.drop⟩
    · rw [zip_drop]
      exact over.drop

theorem Layered.recorded_of_ne {l : Layered F} {wrote : Option (ℕ × Bool)}
    (none : ∀ w, wrote ≠ some (w, true)) : l.recorded wrote = l.layers := by
  rcases wrote with _ | ⟨w, _ | _⟩
  · rfl
  · rfl
  · exact (none w rfl).elim

end Layers

/-! ## The alternatives in their order -/

section Order

variable {m : Machine F}

theorem pairwise_zip {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} :
    ∀ {l : List α} {l' : List β}, l.Pairwise R → l'.Pairwise S →
      (l.zip l').Pairwise fun p q => R p.1 q.1 ∧ S p.2 q.2
  | [], _, _, _ | _ :: _, [], _, _ => .nil
  | _ :: _, _ :: _, h, h' => by
    obtain ⟨first, rest⟩ := List.pairwise_cons.1 h
    obtain ⟨first', rest'⟩ := List.pairwise_cons.1 h'
    exact List.pairwise_cons.2 ⟨fun p mem => ⟨first _ (List.of_mem_zip mem).1,
      first' _ (List.of_mem_zip mem).2⟩, pairwise_zip rest rest'⟩

/-- An older alternative has a lower mark and a lower number. -/
theorem Machine.Nested.zipped (nested : m.Nested) :
    (m.live.zip m.own).Pairwise fun q p => p.1.mark ≤ q.1.mark ∧ p.2 ≤ q.2 :=
  pairwise_zip (List.pairwise_map.1 (List.pairwise_cons.1 nested.marks).2)
    (List.pairwise_cons.1 nested.own).2

/-- The records that `p` has for itself lie above its mark and below those of the newer ones. An
alternative whose mark lies below such a record is no newer than `p`. -/
theorem Machine.Nested.no_newer (nested : m.Nested) {newer older : List (Choice F × ℕ)}
    {p q : Choice F × ℕ} {i : ℕ} (split : m.live.zip m.own = newer ++ p :: older)
    (outside : ∀ q ∈ newer, i < q.1.mark) (mem : q ∈ m.live.zip m.own) (le : q.1.mark ≤ i) :
    q.2 ≤ p.2 := by
  have sorted := nested.zipped
  rw [split] at mem sorted
  rcases List.mem_append.1 mem with new | mem
  · exact absurd (outside q new) (Nat.not_lt.2 le)
  · rcases List.mem_cons.1 mem with rfl | old
    · exact Nat.le_refl _
    · exact ((List.pairwise_cons.1 (List.pairwise_append.1 sorted).2.1).1 q old).2

end Order

/-! ## The machine with one number for all alternatives -/

/-- What a retry takes back, of an alternative with the number `own`: each record above the mark,
or, when it is `tidy`, only the records of variables below the bound. -/
def takesBelow (tidy : Bool) (bar _mark own _i v : ℕ) : Bool := !tidy || decide (v < max own bar)

/-- **The machine, with its records as layers.** A retry undoes all that lies above the mark. The
`tidy` one undoes only the changes of variables below the bound of its alternative. -/
def Machine.layered (m : Machine F) (tidy : Bool := false) : Layered F where
  toView := m.toState.view
  layers := layersOf (takesBelow tidy m.bar) m.heap.log m.heap.log.length m.live m.own
  bar := m.bar
  rule := m.rule
  tidy := tidy

/-- At which operations of a program the machine raises its bar. -/
def Machine.raised (m : Machine F) : List (Op F) → List Bool
  | [] => []
  | op :: rest => m.raises op :: (m.step op).raised rest

/-- **Following ends all through the run** of the machine: in each of its states, for all that the
computation reads there. -/
def Machine.FollowingEnds (m : Machine F) (ops : List (Op F)) : Prop :=
  ∀ first, first <+: ops → Ends (m.after first).toState

section Machine

variable {m : Machine F} {op : Op F}

/-- What the operations that do not save, retry or cut leave as it is. -/
theorem Machine.step_of_free (m : Machine F) (free : ¬ op.Controls) :
    (m.step op).toState.view = (AssignableArguments.step m.toState op).1.view ∧
      (m.step op).live = m.live ∧ (m.step op).own = m.own := by
  refine ⟨?_, (step_effect m.toState op).same_live (fun same => free (same ▸ trivial))
    (fun same => free (same ▸ trivial)) fun _ same => free (same ▸ trivial), ?_⟩ <;>
  cases op with
  | save | retry | cut => exact (free trivial).elim
  | _ => rfl

/-- **The machine is a machine with layers**, but for what a retry leaves at or above its frontier.
The `tidy` one is so as long as each record serves an alternative when the bar goes up. If each does
at a retry as well, then there is no difference at all. -/
theorem Machine.layered_step_below (nested : m.Nested) {tidy : Bool} (op : Op F)
    (serve : tidy = true → m.raises op = true → m.RecordsServe) :
    (m.layered tidy).out op = (AssignableArguments.step m.toState op).2 ∧
      {(m.layered tidy).step op with store := (m.step op).heap.store} = (m.step op).layered tidy ∧
      ∀ v, v < (m.step op).next ∨ (tidy = true → m.RecordsServe) →
        (m.step op).heap.store v = ((m.layered tidy).step op).store v := by
  have length := nested.length
  have sorted := nested.marks
  by_cases controls : op.Controls
  · cases op with
    | save =>
      exact ⟨rfl, congrArg (fun e => ({m.layered tidy with
        layers := e :: (m.layered tidy).layers} : Layered F)) (layerOf_save ..).symm,
        fun _ _ => rfl⟩
    | retry =>
      obtain ⟨⟨next, ⟨store, log⟩, regs, kept, live, location⟩, own, bar, rule⟩ := m
      cases live with
      | nil => cases own with
        | nil => exact ⟨rfl, rfl, fun _ _ => rfl⟩
        | cons => cases length
      | cons e older => cases own with
        | nil => cases length
        | cons n owns =>
          obtain ⟨inside, marks⟩ := List.pairwise_cons.1 sorted
          have le : e.mark ≤ log.length := inside _ (.head _)
          have layers : layersOf (takesBelow tidy bar) log e.mark older owns =
              layersOf (takesBelow tidy bar) (log.take e.mark) (log.take e.mark).length older
                owns := by
            rw [List.length_take, Nat.min_eq_left le]
            exact layersOf_congr (by rw [List.take_take, Nat.min_self]) marks
              fun _ _ _ _ _ _ _ _ _ _ => rfl
          refine ⟨rfl, congrArg (fun ls => (⟨⟨max n bar, (log.drop e.mark).foldr restore store,
            e.regs, kept⟩, ls, bar, rule, tidy⟩ : Layered F)) layers, fun v which => ?_⟩
          show (log.drop e.mark).foldr restore store v =
            ((layerOf (takesBelow tidy bar) log log.length e n).back v).getD (store v)
          rw [undone_eq]
          simp only [layerOf, List.take_length]
          refine congrArg (Option.getD · _) ?_
          rcases which with lt | serve
          · -- Below the frontier every record is taken back.
            have all := dlookup_selected_congr (log := log.drop e.mark) (start := e.mark) (v := v)
              (takes := takesBelow tidy bar e.mark n) (takes' := fun _ _ => true)
              fun _ => (congrArg (!tidy || ·) (decide_eq_true lt)).trans (Bool.or_true _)
            rw [all, selected_all]
          · rw [(selected_congr fun i record at_i => ?_).trans (selected_all e.mark _)]
            cases tidy with
            | false => rfl
            | true =>
              rw [List.getElem?_drop] at at_i
              obtain ⟨p, mem, _, lt⟩ := serve rfl _ record at_i
              exact decide_eq_true
                (Nat.lt_of_lt_of_le lt (nested.le_newest (List.of_mem_zip mem).2 0))
    | cut n =>
      refine ⟨rfl, congrArg (fun ls => ({m.layered tidy with layers := ls} : Layered F))
        (cuts_layersOf (Nat.le_refl _) n sorted (nested.zipped.imp fun {q p} ⟨_, le⟩ i v =>
          ⟨fun ⟨is_tidy, high⟩ => ?_, fun _ low => ?_⟩)), fun _ _ => rfl⟩
      · subst is_tidy
        exact decide_eq_false (Nat.not_lt.2 high)
      · cases tidy with
        | false => rfl
        | true =>
          have lt : v < max p.2 m.bar := Nat.lt_of_not_le fun high => low ⟨rfl, high⟩
          exact (decide_eq_true lt).trans
            (decide_eq_true (Nat.lt_of_lt_of_le lt (max_le_max_right _ le))).symm
    | _ => exact controls.elim
  · obtain ⟨out, eq⟩ := Layered.step_of_view (l := m.layered tidy) (c := m.toState) rfl controls
    obtain ⟨view, live, own⟩ := m.step_of_free controls
    have layers : (m.layered tidy).recorded (written m.toState op) =
        layersOf (takesBelow tidy (m.step op).bar) (m.step op).heap.log
          (m.step op).heap.log.length m.live m.own := by
      have log : (m.step op).heap.log = match written m.toState op with
        | some (w, true) => if m.newest 0 ≤ w then m.heap.log else
            (AssignableArguments.step m.toState op).1.heap.log
        | _ => (AssignableArguments.step m.toState op).1.heap.log := rfl
      rcases step_log m.toState controls with ⟨w, wrote, longer⟩ | ⟨none, same⟩
      · have low : m.raises op = false := Bool.eq_false_iff.2 fun raises => by
          obtain ⟨x, stores⟩ := Rule.stores_of_raises raises
          exact written_of_stores stores wrote
        rw [Machine.bar_stays low, log]
        simp only [wrote, longer]
        show record m.bar w (m.heap.store w) (layersOf _ _ _ m.live m.own) = _
        by_cases above : m.newest 0 ≤ w
        · rw [ite_eq_left above]
          clear log longer wrote low eq out view live own
          obtain ⟨⟨next, ⟨store, log⟩, regs, kept, live, location⟩, own, bar, rule⟩ := m
          cases live with
          | nil => rfl
          | cons e older => cases own with
            | nil => cases length
            | cons n owns => exact record_above _ _ above
        · rw [ite_eq_right above]
          clear log longer wrote low eq out view live own
          obtain ⟨⟨next, ⟨store, log⟩, regs, kept, live, location⟩, own, bar, rule⟩ := m
          cases live with
          | nil => rfl
          | cons e older => cases own with
            | nil => cases length
            | cons n owns =>
              have lt : decide (w < max n bar) = true := decide_eq_true (Nat.lt_of_not_le above)
              exact record_layersOf bar w _ log sorted
                ((congrArg (!tidy || ·) lt).trans ((Bool.or_true _).trans lt.symm))
      · have same : (m.step op).heap.log = m.heap.log := by
          rw [log]
          split
          · next w wrote => exact (none w wrote).elim
          · exact same
        rw [Layered.recorded_of_ne none, same]
        cases raises : m.raises op with
        | false => rw [Machine.bar_stays raises]; rfl
        | true =>
          rw [Machine.bar_raised raises]
          refine layersOf_congr rfl sorted fun newer p older split i record at_i _ _ outside => ?_
          cases tidy with
          | false => rfl
          | true =>
            obtain ⟨q, mem, le, lt⟩ := serve rfl raises i record at_i
            have lt : record.1 < max p.2 m.bar := Nat.lt_of_lt_of_le lt
              (max_le_max_right _ (nested.no_newer split outside mem le))
            exact (decide_eq_true lt).trans
              (decide_eq_true (Nat.lt_of_lt_of_le lt (max_le_max_left _ nested.bar))).symm
    have same : (m.layered tidy).step op = (m.step op).layered tidy := by
      refine eq.trans ?_
      show Layered.mk (AssignableArguments.step m.toState op).1.view
          ((m.layered tidy).recorded (written m.toState op))
          (if m.raises op = true then m.next else m.bar) m.rule tidy =
        Layered.mk (m.step op).toState.view (layersOf (takesBelow tidy (m.step op).bar)
          (m.step op).heap.log (m.step op).heap.log.length (m.step op).live (m.step op).own)
          (if m.raises op = true then m.next else m.bar) m.rule tidy
      rw [layers, view, live, own]
    exact ⟨out, by rw [same]; rfl, fun v _ => by rw [same]; rfl⟩

/-- **The machine is a machine with layers**: every operation does the same in both. This holds of
the `tidy` one as long as each record serves an alternative. -/
theorem Machine.layered_step (nested : m.Nested) {tidy : Bool}
    (serve : tidy = true → m.RecordsServe) (op : Op F) :
    (m.layered tidy).out op = (AssignableArguments.step m.toState op).2 ∧
      (m.layered tidy).step op = (m.step op).layered tidy := by
  obtain ⟨out, same, store⟩ := Machine.layered_step_below nested op fun is _ => serve is
  refine ⟨out, Eq.trans ?_ same⟩
  rw [funext fun v => store v (.inr serve)]

/-- So it gives the same outputs. -/
theorem Machine.layered_outs (nested : m.Nested) (ops : List (Op F)) :
    m.layered.outs ops = m.outs ops := by
  induction ops generalizing m with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨out, step⟩ := Machine.layered_step nested (tidy := false) nofun op
    exact congrArg₂ List.cons out (step ▸ ih (nested.step op))

/-- And it is the same machine after a program. -/
theorem Machine.layered_after (nested : m.Nested) (ops : List (Op F)) :
    m.layered.after ops = (m.after ops).layered := by
  induction ops generalizing m with
  | nil => rfl
  | cons op rest ih =>
    exact (congrArg (·.after rest) (Machine.layered_step nested (tidy := false) nofun op).2).trans
      (ih (nested.step op))

/-- And its bar goes up at the same operations. -/
theorem Machine.layered_raised (nested : m.Nested) (ops : List (Op F)) :
    m.layered.raised ops = m.raised ops := by
  induction ops generalizing m with
  | nil => rfl
  | cons op rest ih =>
    refine congrArg₂ List.cons ?_
      ((Machine.layered_step nested (tidy := false) nofun op).2 ▸ ih (nested.step op))
    by_cases controls : op.Controls
    · exact (Rule.raises_of_none controls.stores).trans (Rule.raises_of_none controls.stores).symm
    · exact m.rule.raises_unseen m.toState [] [] (fun _ => false) controls

theorem Machine.layered_follows (nested : m.Nested) {ops : List (Op F)}
    (ends : m.FollowingEnds ops) : m.layered.Follows ops := by
  induction ops generalizing m with
  | nil => trivial
  | cons op rest ih =>
    exact ⟨ends [] List.nil_prefix, (Machine.layered_step nested (tidy := false) nofun op).2 ▸
      ih (nested.step op) fun first start => ends (op :: first)
        (List.cons_prefix_cons.2 ⟨rfl, start⟩)⟩

/-- Following ends all through the run when the newer of two free variables refers to the older. -/
theorem Machine.Allocated.followingEnds (all : m.Allocated) (ordered : Ordered m.heap)
    (ops : List (Op F)) (down : ∀ first op rest, ops = first ++ op :: rest →
      NewerToOlder (m.after first).toState op) : m.FollowingEnds ops := by
  rintro start ⟨last, rfl⟩ r _
  exact (Machine.ordered_after all ordered start fun first op rest split => down first op
    (rest ++ last) (by rw [split, List.append_assoc]; rfl)).leads r

end Machine

end Mettapedia.Machines.AssignableArguments
