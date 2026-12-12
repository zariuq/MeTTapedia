module

public import Mettapedia.Languages.MeTTa.SpaceKindTheories
public import Mathlib.CategoryTheory.Category.Basic

/-!
# Views of a space instance as morphisms

A **view** presents a space instance of atoms `α` as a space of atoms `β`
(`View`): a command addressed to the view reaches the instance as a command,
or is refused and changes nothing (`View.put`), and the view reads the
instance's read through `View.get`. Views compose, and form a category whose
objects are atom types (`View.comp`, `Interface`). A machine seen through a
view (`through`) shows the instance's behaviour on the commands that pass
(`through_behaviour`), and seeing through a composite is seeing through each
in turn (`through_comp`).

* **Renamed views** (`import-as!`). A renaming is an injection of the
  instance's atoms into the view's with its partial inverse (`Renaming`); a
  write spelling an atom the inverse does not reach is refused. Through a
  renaming of a bag, a write in the view's range is read back, a refused
  write changes nothing, and removal takes one occurrence
  (`rename_bag_laws`).
* **Sealed views.** A sealed view passes exactly the commands it authorizes
  (`sealedView`): through it the instance moves only by authorized commands
  (`seal_behaviour`); a read-only view passes none (`readOnly_behaviour`).
  Sealing a sealed view authorizes the conjunction: authority only narrows
  (`seal_comp`).
* **Overlays.** An overlay over a base keeps only its changes: base
  occurrences it hides and rows of its own (`overlayMachine`). It answers as
  the bag kind started at the base (`overlay_view`) while the base is never
  written, and its changes grow by at most one entry per command
  (`overlay_size_le`).
* **`import-as!` shares one instance.** A store binds names to instances,
  each through its own view (`Store`). A write through a name reaches the
  name's instance and is read through every name of that instance
  (`read_write_shared`), names of other instances do not see it
  (`read_write_separate`), and over whole histories the instance has run the
  commands of every name's writes in order (`instance_writes`). `import-as!`
  binds a new name to the instance of an existing one (`importAs_shares`).
  `import!`'s copy makes a fresh instance holding the source's state as of the
  copy (`importCopy_read`), and from then on writes through other names do not
  reach it (`importCopy_independent`). A copy read through a view that refuses
  every write is a snapshot: no later write changes what it reads
  (`snapshot_frozen`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceKindViews

open Mettapedia.Languages.MeTTa.SpaceKinds
open Mettapedia.Languages.MeTTa.SpaceKindRefinement
open Mettapedia.Languages.MeTTa.SpaceKindTheories

universe u v w x

/-! ## Views and their composition -/

/-- **A view** presents a space instance of atoms `α` as a space of atoms
`β`: a command addressed to the view reaches the instance through `put`, or
is refused (`none`); the view reads the instance's read through `get`. -/
structure View (α : Type u) (β : Type v) where
  put : Command β → Option (Command α)
  get : List α → List β

namespace View

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}

/-- The instance seen as itself. -/
protected def id (α : Type u) : View α α := ⟨some, fun read => read⟩

/-- A view of a view. -/
def comp (V : View α β) (W : View β γ) : View α γ :=
  ⟨fun command => (W.put command).bind V.put, fun read => W.get (V.get read)⟩

@[ext] theorem ext {V W : View α β} (put : V.put = W.put) (get : V.get = W.get) : V = W := by
  cases V
  cases W
  cases put
  cases get
  rfl

theorem id_comp (V : View α β) : (View.id α).comp V = V := by
  apply ext
  · funext command
    show (V.put command).bind some = V.put command
    cases V.put command <;> rfl
  · rfl

theorem comp_id (V : View α β) : V.comp (View.id β) = V := ext rfl rfl

theorem comp_assoc (V : View α β) (W : View β γ) (X : View γ δ) :
    (V.comp W).comp X = V.comp (W.comp X) := by
  apply ext
  · funext command
    show ((X.put command).bind fun c => (W.put c).bind V.put) =
      ((X.put command).bind W.put).bind V.put
    cases X.put command <;> rfl
  · rfl

/-- The commands a history addressed to the view sends to the instance. -/
def translate (V : View α β) (history : List (Command β)) : List (Command α) :=
  history.filterMap V.put

theorem translate_comp (V : View α β) (W : View β γ) (history : List (Command γ)) :
    (V.comp W).translate history = V.translate (W.translate history) := by
  unfold translate comp
  rw [List.filterMap_filterMap]

theorem translate_snoc (V : View α β) (history : List (Command β)) (command : Command β) :
    V.translate (history ++ [command]) = V.translate history ++ (V.put command).toList := by
  unfold translate
  rw [List.filterMap_append]
  cases found : V.put command <;> simp [found]

end View

/-- Atom types, as the objects of the category of views. -/
def Interface : Type (u + 1) := Type u

/-- **Views form a category**: a morphism from `α` to `β` presents an
instance of atoms `α` as a space of atoms `β`. -/
instance : CategoryTheory.Category Interface.{u} where
  Hom α β := View α β
  id α := View.id α
  comp V W := V.comp W
  id_comp := View.id_comp
  comp_id := View.comp_id
  assoc := View.comp_assoc

/-! ## Seeing a machine through a view -/

section Through

variable {α : Type u} {β : Type v} {γ : Type w}

/-- **The instance as seen through a view**: the same states; a command
reaches the instance through `put`, a refused one changes nothing, and the read
is seen through `get`. -/
def through (M : Machine.{u, u, x} (Command α) (List α)) (V : View α β) :
    Machine.{v, v, x} (Command β) (List β) where
  State := M.State
  init := M.init
  step state command := match V.put command with
    | some sent => M.step state sent
    | none => state
  observe state := V.get (M.observe state)

theorem through_run (M : Machine.{u, u, x} (Command α) (List α)) (V : View α β)
    (history : List (Command β)) : (through M V).run history = M.run (V.translate history) := by
  induction history using List.reverseRecOn with
  | nil => rfl
  | append_singleton history command ih =>
      rw [run_append_singleton, ih, View.translate_snoc]
      show (match V.put command with
        | some sent => M.step (M.run (V.translate history)) sent
        | none => M.run (V.translate history)) = _
      cases V.put command with
      | none => simp
      | some sent => simp [run_append_singleton]

/-- **What a view shows** is the instance's behaviour on the commands that
pass, read through the view. -/
theorem through_behaviour (M : Machine.{u, u, x} (Command α) (List α)) (V : View α β)
    (history : List (Command β)) :
    (through M V).behaviour history = V.get (M.behaviour (V.translate history)) := by
  rw [behaviour_eq_observe_run, through_run]
  rfl

/-- Seeing through a composite view is seeing through each in turn. -/
theorem through_comp (M : Machine.{u, u, x} (Command α) (List α)) (V : View α β)
    (W : View β γ) : (through M (V.comp W)).behaviour = (through (through M V) W).behaviour := by
  funext history
  rw [through_behaviour, through_behaviour, through_behaviour, View.translate_comp]
  rfl

/-- Seeing through the identity view is seeing the instance. -/
theorem through_id (M : Machine.{u, u, x} (Command α) (List α)) :
    (through M (View.id α)).behaviour = M.behaviour := by
  funext history
  rw [through_behaviour]
  show M.behaviour (history.filterMap some) = _
  rw [List.filterMap_some]

end Through

/-! ## Renamed views -/

/-- **A renaming**: an injection of the instance's atoms into the view's, with
its partial inverse. A view atom outside the range has no preimage. -/
structure Renaming (α : Type u) (β : Type v) where
  out : α → β
  back : β → Option α
  back_eq_some : ∀ a b, back b = some a ↔ out a = b

namespace Renaming

variable {α : Type u} {β : Type v}

theorem back_out (ρ : Renaming α β) (a : α) : ρ.back (ρ.out a) = some a :=
  (ρ.back_eq_some a _).mpr rfl

theorem injective (ρ : Renaming α β) : Function.Injective ρ.out := fun a b same =>
  Option.some.inj ((ρ.back_out a).symm.trans (same ▸ ρ.back_out b))

/-- The renamed view: a write is renamed back to the instance's atoms, or
refused when it spells an atom outside the range; reads are renamed out. -/
def view (ρ : Renaming α β) : View α β where
  put
    | .add b => (ρ.back b).map .add
    | .remove b => (ρ.back b).map .remove
  get := List.map ρ.out

end Renaming

section RenamedBag

variable {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
theorem view_through_rename (M : Machine.{u, u, x} (Command α) (List α)) (ρ : Renaming α β)
    (history : List (Command β)) :
    view (through M ρ.view).behaviour history =
      (view M.behaviour (ρ.view.translate history)).map ρ.out := by
  unfold view
  rw [through_behaviour]
  rfl

/-- **The laws of a renamed bag.** Through a renaming of a model of the bag
theory, the view starts empty and removal takes one occurrence; a write in the
view's range is read back; a write outside it is refused and changes
nothing. -/
theorem rename_bag_laws (M : Machine.{u, u, x} (Command α) (List α)) (ρ : Renaming α β)
    (bag : Models M bagTheory) :
    startsEmpty (through M ρ.view).behaviour ∧ removesOne (through M ρ.view).behaviour ∧
      (∀ history a, view (through M ρ.view).behaviour (history ++ [.add (ρ.out a)]) =
        ρ.out a ::ₘ view (through M ρ.view).behaviour history) ∧
      (∀ history b, ρ.back b = none →
        view (through M ρ.view).behaviour (history ++ [.add b]) =
          view (through M ρ.view).behaviour history) := by
  obtain ⟨empty, remove, add⟩ := bagTheory_holds.mp bag
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (M.behaviour []).map ρ.out = []
    rw [empty]
    rfl
  · intro history b
    rw [view_through_rename, view_through_rename, View.translate_snoc]
    cases found : ρ.back b with
    | none =>
        have absent : b ∉ (view M.behaviour (ρ.view.translate history)).map ρ.out := by
          intro member
          obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp member
          rw [ρ.back_out] at found
          cases found
        have refused : ρ.view.put (.remove b) = none := by
          show (ρ.back b).map Command.remove = none
          rw [found]
          rfl
        rw [refused, Option.toList_none, List.append_nil]
        exact (Multiset.erase_of_notMem absent).symm
    | some a =>
        have equal : ρ.out a = b := (ρ.back_eq_some a b).mp found
        have sent : ρ.view.put (.remove b) = some (.remove a) := by
          show (ρ.back b).map Command.remove = _
          rw [found]
          rfl
        rw [sent, Option.toList_some, remove, Multiset.map_erase _ ρ.injective, equal]
  · intro history a
    have sent : ρ.view.put (.add (ρ.out a)) = some (.add a) := by
      show (ρ.back (ρ.out a)).map Command.add = _
      rw [ρ.back_out]
      rfl
    rw [view_through_rename, view_through_rename, View.translate_snoc, sent, Option.toList_some,
      add, Multiset.map_cons]
  · intro history b refused
    have none : ρ.view.put (.add b) = none := by
      show (ρ.back b).map Command.add = none
      rw [refused]
      rfl
    rw [view_through_rename, view_through_rename, View.translate_snoc, none, Option.toList_none,
      List.append_nil]

end RenamedBag

/-! ## Sealed views -/

section Sealed

variable {α : Type u}

/-- **A sealed view** passes exactly the commands its seal authorizes. -/
def sealedView (authorized : Command α → Bool) : View α α :=
  ⟨fun command => if authorized command then some command else none, fun read => read⟩

/-- A read-only view: the seal authorizes no command. -/
def readOnly : View α α := sealedView fun _ => false

theorem seal_translate (authorized : Command α → Bool) (history : List (Command α)) :
    (sealedView authorized).translate history = history.filter authorized := by
  unfold View.translate sealedView
  induction history with
  | nil => rfl
  | cons command rest ih =>
      cases h : authorized command <;> simp [h, ih]

/-- **A seal is authority**: through a sealed view the instance moves exactly
by the authorized commands. -/
theorem seal_behaviour (M : Machine.{u, u, x} (Command α) (List α))
    (authorized : Command α → Bool) (history : List (Command α)) :
    (through M (sealedView authorized)).behaviour history =
      M.behaviour (history.filter authorized) := by
  rw [through_behaviour, seal_translate]
  rfl

/-- Through a read-only view, nothing a client writes reaches the instance. -/
theorem readOnly_behaviour (M : Machine.{u, u, x} (Command α) (List α))
    (history : List (Command α)) :
    (through M readOnly).behaviour history = M.behaviour [] := by
  rw [readOnly, seal_behaviour]
  simp

/-- **Attenuation**: sealing a sealed view authorizes the conjunction. -/
theorem seal_comp (first second : Command α → Bool) :
    (sealedView first).comp (sealedView second) =
      sealedView fun command => second command && first command := by
  apply View.ext
  · funext command
    simp only [View.comp, sealedView]
    by_cases h₂ : second command = true <;> by_cases h₁ : first command = true <;> simp [h₁, h₂]
  · rfl

end Sealed

/-! ## Overlays -/

section Overlay

variable {α : Type u} [DecidableEq α]

/-- **An overlay's changes** over a shared base: base occurrences it hides,
and rows added through it. -/
structure Overlay (α : Type u) where
  hidden : List α
  own : List α

/-- A removal through an overlay takes from its own rows first, then hides one
base occurrence. -/
def overlayRemove (base : List α) (state : Overlay α) (x : α) : Overlay α :=
  if x ∈ state.own then ⟨state.hidden, state.own.erase x⟩
  else if x ∈ base.diff state.hidden then ⟨x :: state.hidden, state.own⟩
  else state

/-- **The overlay over a base**: the base itself is never written. -/
def overlayMachine (base : List α) : Machine.{u, u, u} (Command α) (List α) where
  State := Overlay α
  init := ⟨[], []⟩
  step state
    | .add x => ⟨state.hidden, state.own ++ [x]⟩
    | .remove x => overlayRemove base state x
  observe state := base.diff state.hidden ++ state.own

/-- The bag kind started at a view: `add-atom` adds an occurrence and
`remove-atom` takes one. -/
def bagRun (start : Multiset α) : List (Command α) → Multiset α
  | [] => start
  | .add x :: rest => bagRun (x ::ₘ start) rest
  | .remove x :: rest => bagRun (start.erase x) rest

theorem bagRun_append_singleton (start : Multiset α) (history : List (Command α))
    (command : Command α) :
    bagRun start (history ++ [command]) = match command with
      | .add x => x ::ₘ bagRun start history
      | .remove x => (bagRun start history).erase x := by
  induction history generalizing start with
  | nil => cases command <;> rfl
  | cons head rest ih => cases head <;> exact ih _

/-- Every model of the bag theory has the view of the bag kind started
empty. -/
theorem bag_view_eq_bagRun {B : Behaviour α} (bag : bagTheory.Holds B)
    (history : List (Command α)) : view B history = bagRun 0 history := by
  obtain ⟨empty, remove, add⟩ := bagTheory_holds.mp bag
  induction history using List.reverseRecOn with
  | nil => exact view_nil empty
  | append_singleton history command ih =>
      rw [bagRun_append_singleton]
      cases command with
      | add x => rw [add, ih]
      | remove x => rw [remove, ih]

/-- The view of an overlay: the base without what it hides, and its own
rows. -/
def overlayView (base : List α) (state : Overlay α) : Multiset α :=
  (base : Multiset α) - state.hidden + state.own

/-- **The overlay's removal law**, on bags: taking from its own rows, else
hiding one base occurrence, else nothing, is removing one occurrence from the
overlay's view. -/
theorem overlay_remove_view (base hidden own : Multiset α) (x : α) :
    (if x ∈ own then base - hidden + own.erase x
      else if x ∈ base - hidden then base - (x ::ₘ hidden) + own
      else base - hidden + own) = (base - hidden + own).erase x := by
  by_cases inOwn : x ∈ own
  · rw [ite_eq_left inOwn, Multiset.erase_add_right_pos _ inOwn]
  · rw [ite_eq_right inOwn]
    by_cases inBase : x ∈ base - hidden
    · rw [ite_eq_left inBase, Multiset.erase_add_left_pos _ inBase, ← Multiset.singleton_add,
        add_comm ({x} : Multiset α), ← tsub_tsub, Multiset.sub_singleton]
    · have absent : x ∉ base - hidden + own := by
        rw [Multiset.mem_add]
        exact fun h => h.elim inBase inOwn
      rw [ite_eq_right inBase, Multiset.erase_of_notMem absent]

theorem overlayView_remove (base : List α) (state : Overlay α) (x : α) :
    overlayView base (overlayRemove base state x) = (overlayView base state).erase x := by
  unfold overlayView
  rw [← overlay_remove_view]
  unfold overlayRemove
  have inBase : x ∈ base.diff state.hidden ↔ x ∈ (base : Multiset α) - state.hidden := by
    rw [Multiset.coe_sub, Multiset.mem_coe]
  by_cases inOwn : x ∈ state.own
  · rw [ite_eq_left inOwn, ite_eq_left (Multiset.mem_coe.mpr inOwn)]
    exact congrArg _ (Multiset.coe_erase _ _).symm
  · rw [ite_eq_right inOwn, ite_eq_right (fun h => inOwn (Multiset.mem_coe.mp h))]
    by_cases found : x ∈ base.diff state.hidden
    · rw [ite_eq_left found, ite_eq_left (inBase.mp found)]
      rfl
    · rw [ite_eq_right found, ite_eq_right (fun h => found (inBase.mpr h))]

/-- **An overlay answers as the bag kind started at its base.** -/
theorem overlay_view (base : List α) (history : List (Command α)) :
    view (overlayMachine base).behaviour history = bagRun base history := by
  have viewOf : ∀ history, view (overlayMachine base).behaviour history =
      overlayView base ((overlayMachine base).run history) := fun history => by
    unfold view overlayView
    rw [behaviour_eq_observe_run]
    show ((_ ++ _ : List α) : Multiset α) = _
    rw [← Multiset.coe_add, Multiset.coe_sub]
  induction history using List.reverseRecOn with
  | nil =>
      rw [viewOf]
      show (base : Multiset α) - (([] : List α) : Multiset α) + (([] : List α) : Multiset α) = base
      rw [Multiset.coe_nil, tsub_zero, add_zero]
  | append_singleton history command ih =>
      rw [bagRun_append_singleton, ← ih, viewOf, viewOf, run_append_singleton]
      generalize (overlayMachine base).run history = state
      cases command with
      | add x =>
          show (base : Multiset α) - state.hidden + ((state.own ++ [x] : List α) : Multiset α) = _
          rw [coe_append_singleton, Multiset.add_cons]
          rfl
      | remove x => exact overlayView_remove base state x

theorem overlayRemove_size (base : List α) (state : Overlay α) (x : α) :
    (overlayRemove base state x).hidden.length + (overlayRemove base state x).own.length ≤
      state.hidden.length + state.own.length + 1 := by
  unfold overlayRemove
  have erased := List.length_erase_le (l := state.own) (a := x)
  split_ifs <;> (try simp only [List.length_cons]) <;> omega

/-- An overlay keeps only its changes: at most one entry per command. -/
theorem overlay_size_le (base : List α) (history : List (Command α)) :
    ((overlayMachine base).run history).hidden.length +
      ((overlayMachine base).run history).own.length ≤ history.length := by
  induction history using List.reverseRecOn with
  | nil => exact Nat.le_refl 0
  | append_singleton history command ih =>
      rw [run_append_singleton, List.length_append, List.length_singleton]
      generalize (overlayMachine base).run history = state at ih
      cases command with
      | add x =>
          show state.hidden.length + (state.own ++ [x]).length ≤ _
          rw [List.length_append, List.length_singleton]
          omega
      | remove x =>
          have := overlayRemove_size base state x
          show (overlayRemove base state x).hidden.length +
            (overlayRemove base state x).own.length ≤ _
          omega

end Overlay

/-! ## A store of named instances: `import-as!` shares, `import!` copies -/

section Store

variable {α : Type u} {β : Type v}

/-- **A store**: instances by number, the next free number, and each name's
instance with the view it is addressed through. -/
structure Store (M : Machine.{u, u, x} (Command α) (List α)) (Name : Type w) (β : Type v) where
  instances : ℕ → M.State
  next : ℕ
  binding : Name → Option (ℕ × View α β)

namespace Store

variable {M : Machine.{u, u, x} (Command α) (List α)} {Name : Type w} [DecidableEq Name]

/-- The empty store. -/
def empty (M : Machine.{u, u, x} (Command α) (List α)) (Name : Type w) (β : Type v) :
    Store M Name β :=
  ⟨fun _ => M.init, 0, fun _ => none⟩

/-- A write addressed to a name reaches the name's instance through its
view. -/
def write (σ : Store M Name β) (name : Name) (command : Command β) : Store M Name β :=
  match σ.binding name with
  | none => σ
  | some (i, V) =>
      { σ with
        instances := Function.update σ.instances i ((through M V).step (σ.instances i) command) }

/-- Writes in order. -/
def writes (σ : Store M Name β) (ws : List (Name × Command β)) : Store M Name β :=
  ws.foldl (fun store w => store.write w.1 w.2) σ

/-- What a name reads: its instance's read through its view. -/
def read (σ : Store M Name β) (name : Name) : Option (List β) :=
  (σ.binding name).map fun bound => bound.2.get (M.observe (σ.instances bound.1))

/-- `new-space`: a fresh empty instance bound to a name. -/
def newSpace (σ : Store M Name β) (name : Name) (V : View α β) : Store M Name β :=
  ⟨Function.update σ.instances σ.next M.init, σ.next + 1,
    Function.update σ.binding name (some (σ.next, V))⟩

/-- **`import-as!`**: bind a name to the instance another name addresses,
through a view of its own. -/
def importAs (σ : Store M Name β) (name source : Name) (V : View α β) : Store M Name β :=
  match σ.binding source with
  | none => σ
  | some (i, _) => { σ with binding := Function.update σ.binding name (some (i, V)) }

/-- **`import!`'s copy**: a fresh instance holding the state of the source's
instance, bound to a name. -/
def importCopy (σ : Store M Name β) (name source : Name) (V : View α β) : Store M Name β :=
  match σ.binding source with
  | none => σ
  | some (i, _) =>
      ⟨Function.update σ.instances σ.next (σ.instances i), σ.next + 1,
        Function.update σ.binding name (some (σ.next, V))⟩

/-- Every name addresses an allocated instance. -/
def WellFormed (σ : Store M Name β) : Prop :=
  ∀ name i V, σ.binding name = some (i, V) → i < σ.next

omit [DecidableEq Name] in
theorem binding_write (σ : Store M Name β) (name : Name) (command : Command β) :
    (σ.write name command).binding = σ.binding := by
  unfold write
  split <;> rfl

omit [DecidableEq Name] in
theorem binding_writes (σ : Store M Name β) (ws : List (Name × Command β)) :
    (σ.writes ws).binding = σ.binding := by
  induction ws generalizing σ with
  | nil => rfl
  | cons w rest ih => exact (ih _).trans (binding_write σ w.1 w.2)

omit [DecidableEq Name] in
theorem instances_write_of_ne (σ : Store M Name β) {name : Name} {i : ℕ} {V : View α β}
    (bound : σ.binding name = some (i, V)) (command : Command β) {j : ℕ} (other : j ≠ i) :
    (σ.write name command).instances j = σ.instances j := by
  unfold write
  rw [bound]
  exact Function.update_of_ne other _ _

omit [DecidableEq Name] in
theorem instances_write_self (σ : Store M Name β) {name : Name} {i : ℕ} {V : View α β}
    (bound : σ.binding name = some (i, V)) (command : Command β) :
    (σ.write name command).instances i = (through M V).step (σ.instances i) command := by
  unfold write
  rw [bound]
  exact Function.update_self _ _ _

omit [DecidableEq Name] in
/-- **A write through a view is read through every view of its instance.** -/
theorem read_write_shared (σ : Store M Name β) {name other : Name} {i : ℕ} {V W : View α β}
    (bound : σ.binding name = some (i, V)) (sharing : σ.binding other = some (i, W))
    (command : Command β) :
    (σ.write name command).read other =
      some (W.get (M.observe ((through M V).step (σ.instances i) command))) := by
  unfold read
  rw [binding_write, sharing]
  simp only [Option.map_some]
  rw [instances_write_self σ bound]

omit [DecidableEq Name] in
/-- Names of other instances do not see the write. -/
theorem read_write_separate (σ : Store M Name β) {name other : Name} {i j : ℕ}
    {V W : View α β} (bound : σ.binding name = some (i, V))
    (elsewhere : σ.binding other = some (j, W)) (different : j ≠ i) (command : Command β) :
    (σ.write name command).read other = σ.read other := by
  unfold read
  rw [binding_write, elsewhere]
  simp only [Option.map_some]
  rw [instances_write_of_ne σ bound command different]

omit [DecidableEq Name] in
/-- **Over a whole history, an instance has run the commands of every name's
writes, in order.** For writes through names that all address instance `i`,
each through its view, the instance's state is the instance machine run from
its state on the commands that pass. -/
theorem instance_writes (σ : Store M Name β) (i : ℕ) (views : Name → View α β)
    (ws : List (Name × Command β)) (bound : ∀ w ∈ ws, σ.binding w.1 = some (i, views w.1)) :
    (σ.writes ws).instances i =
      (ws.filterMap fun w => (views w.1).put w.2).foldl M.step (σ.instances i) := by
  induction ws generalizing σ with
  | nil => rfl
  | cons w rest ih =>
      have here := bound w List.mem_cons_self
      have later : ∀ w' ∈ rest, (σ.write w.1 w.2).binding w'.1 = some (i, views w'.1) :=
        fun w' member => (binding_write σ w.1 w.2).symm ▸ bound w' (List.mem_cons_of_mem _ member)
      show ((σ.write w.1 w.2).writes rest).instances i = _
      rw [ih _ later, instances_write_self σ here, List.filterMap_cons]
      show List.foldl M.step (match (views w.1).put w.2 with
          | some sent => M.step (σ.instances i) sent
          | none => σ.instances i) (rest.filterMap fun w => (views w.1).put w.2) = _
      cases (views w.1).put w.2 <;> rfl

/-- **`import-as!` shares**: the new name addresses the source's instance,
the source keeps its binding, and no instance changes. -/
theorem importAs_shares (σ : Store M Name β) {name source : Name} {i : ℕ} {V W : View α β}
    (bound : σ.binding source = some (i, V)) (different : name ≠ source) :
    (σ.importAs name source W).binding name = some (i, W) ∧
      (σ.importAs name source W).binding source = some (i, V) ∧
      (σ.importAs name source W).instances = σ.instances := by
  unfold importAs
  rw [bound]
  refine ⟨Function.update_self _ _ _, ?_, rfl⟩
  show Function.update σ.binding name (some (i, W)) source = some (i, V)
  rw [Function.update_of_ne (Ne.symm different), bound]

/-- A copy reads the source's state as of the copy, through its own view. -/
theorem importCopy_read (σ : Store M Name β) {name source : Name} {i : ℕ} {V W : View α β}
    (bound : σ.binding source = some (i, V)) :
    (σ.importCopy name source W).read name = some (W.get (M.observe (σ.instances i))) := by
  unfold importCopy read
  rw [bound]
  simp only [Function.update_self, Option.map_some]

theorem importCopy_binding_of_ne (σ : Store M Name β) {name source other : Name} {i : ℕ}
    {V W : View α β} (bound : σ.binding source = some (i, V)) (different : other ≠ name) :
    (σ.importCopy name source W).binding other = σ.binding other := by
  unfold importCopy
  rw [bound]
  exact Function.update_of_ne different _ _

theorem importCopy_binding_self (σ : Store M Name β) {name source : Name} {i : ℕ}
    {V W : View α β} (bound : σ.binding source = some (i, V)) :
    (σ.importCopy name source W).binding name = some (σ.next, W) := by
  unfold importCopy
  rw [bound]
  exact Function.update_self _ _ _

/-- **`import!`'s copy is independent**: after the copy, a write through any
other name leaves what the copy reads unchanged. -/
theorem importCopy_independent {σ : Store M Name β} (formed : σ.WellFormed)
    {name source other : Name} {i : ℕ} {V W : View α β}
    (bound : σ.binding source = some (i, V)) (different : other ≠ name) (command : Command β) :
    ((σ.importCopy name source W).write other command).read name =
      (σ.importCopy name source W).read name := by
  cases elsewhere : σ.binding other with
  | none =>
      unfold write
      rw [importCopy_binding_of_ne σ bound different, elsewhere]
  | some target =>
      obtain ⟨j, X⟩ := target
      exact read_write_separate _ ((importCopy_binding_of_ne σ bound different).trans elsewhere)
        (importCopy_binding_self σ bound) (Nat.ne_of_gt (formed other j X elsewhere)) command

/-- A name whose view refuses every command, and whose instance no other name
addresses, reads the same after one write. -/
theorem read_write_frozen (σ : Store M Name β) {name : Name} {k : ℕ} {V : View α β}
    (bound : σ.binding name = some (k, V)) (refuses : ∀ command, V.put command = none)
    (alone : ∀ other j W, other ≠ name → σ.binding other = some (j, W) → j ≠ k)
    (writer : Name) (command : Command β) :
    (σ.write writer command).read name = σ.read name := by
  by_cases same : writer = name
  · subst same
    unfold read
    rw [binding_write, bound]
    simp only [Option.map_some]
    rw [instances_write_self σ bound]
    show some (V.get (M.observe (match V.put command with
      | some sent => M.step (σ.instances k) sent
      | none => σ.instances k))) = _
    rw [refuses]
  · cases elsewhere : σ.binding writer with
    | none =>
        unfold write
        rw [elsewhere]
    | some target =>
        obtain ⟨j, W⟩ := target
        exact read_write_separate σ elsewhere bound (Ne.symm (alone writer j W same elsewhere))
          command

theorem read_writes_frozen (σ : Store M Name β) {name : Name} {k : ℕ} {V : View α β}
    (bound : σ.binding name = some (k, V)) (refuses : ∀ command, V.put command = none)
    (alone : ∀ other j W, other ≠ name → σ.binding other = some (j, W) → j ≠ k)
    (ws : List (Name × Command β)) : (σ.writes ws).read name = σ.read name := by
  induction ws generalizing σ with
  | nil => rfl
  | cons w rest ih =>
      show ((σ.write w.1 w.2).writes rest).read name = _
      rw [ih (σ.write w.1 w.2) (by rw [binding_write]; exact bound)
        (fun other j W different found => alone other j W different (by
          rwa [binding_write] at found))]
      exact read_write_frozen σ bound refuses alone w.1 w.2

/-- **A read-only copy is a snapshot**: after `import!` copies an instance
under a name whose view refuses every command, no later writes, through any
names, change what that name reads; it reads the source as of the copy. -/
theorem snapshot_frozen {σ : Store M Name β} (formed : σ.WellFormed) {name source : Name} {i : ℕ}
    {V W : View α β} (bound : σ.binding source = some (i, V))
    (refuses : ∀ command, W.put command = none) (ws : List (Name × Command β)) :
    ((σ.importCopy name source W).writes ws).read name =
      some (W.get (M.observe (σ.instances i))) := by
  rw [read_writes_frozen _ (importCopy_binding_self σ bound) refuses ?_ ws, importCopy_read σ bound]
  intro other j X different found
  rw [importCopy_binding_of_ne σ bound different] at found
  exact Nat.ne_of_lt (formed other j X found)

end Store

end Store

/-! ## Examples -/

namespace Controls

/-- Prefixes under which `import-as!` names a module's instance. -/
inductive Prefix where
  | s
  | r
  | c
  deriving DecidableEq, Repr

/-- The renaming a prefix gives: the module's facts spelled under it. A fact
spelled under another prefix has no preimage. -/
def prefixed (p : Prefix) : Renaming ℕ (Prefix × ℕ) where
  out n := (p, n)
  back q := if q.1 = p then some q.2 else none
  back_eq_some a b := by
    obtain ⟨q, n⟩ := b
    by_cases same : q = p
    · subst same
      simp [eq_comm]
    · simp only [same, ite_false, reduceCtorEq, false_iff, Prod.mk.injEq, not_and]
      exact fun equal => absurd equal.symm same

/-- The module instance: a bag of facts. -/
abbrev Instance := logMachine (α := ℕ) .front

/-- `s` names a fresh module instance and learns `5`; `r` names the same
instance by `import-as!`; `c` is `import!`'s copy, taken then. -/
def σ₄ : Store Instance Prefix (Prefix × ℕ) :=
  ((((Store.empty Instance Prefix (Prefix × ℕ)).newSpace .s (prefixed .s).view).write .s
    (.add (.s, 5))).importAs .r .s (prefixed .r).view).importCopy .c .s (prefixed .c).view

/-- `r` learns `6`. -/
def σ₅ : Store Instance Prefix (Prefix × ℕ) := σ₄.write .r (.add (.r, 6))

/-- **`import-as!` shares**: the write through `r` is read through `s`, in
`s`'s names; the copy keeps what it had. -/
theorem importAs_example :
    σ₅.read .s = some [(.s, 5), (.s, 6)] ∧ σ₅.read .r = some [(.r, 5), (.r, 6)] ∧
      σ₅.read .c = some [(.c, 5)] := by
  decide

/-- A write through `s` that spells `r`'s name is refused and writes
nothing. -/
theorem renamed_refusal_example : (σ₅.write .s (.add (.r, 7))).read .s = σ₅.read .s := by
  decide

/-- A write through the copy reaches only the copy. -/
theorem copy_write_example :
    (σ₅.write .c (.add (.c, 9))).read .c = some [(.c, 5), (.c, 9)] ∧
      (σ₅.write .c (.add (.c, 9))).read .s = σ₅.read .s := by
  decide

/-- An append-only seal passes additions and refuses removals; a read-only
view passes nothing. -/
theorem sealed_examples :
    (through Instance (sealedView fun
        | .add _ => true
        | .remove _ => false)).behaviour [.add 1, .remove 1, .add 2] = [1, 2] ∧
      (through Instance readOnly).behaviour [.add 1, .remove 1, .add 2] = [] := by
  decide

/-- An overlay takes a removal from its own rows first, then hides a base
occurrence; the base list is never written. -/
theorem overlay_example :
    (overlayMachine [1, 2, 1]).behaviour [.add 1, .remove 1, .remove 1, .add 3] = [2, 1, 3] ∧
      ((overlayMachine [1, 2, 1]).run [.add 1, .remove 1, .remove 1, .add 3]).hidden = [1] ∧
      view (overlayMachine [1, 2, 1]).behaviour [.add 1, .remove 1, .remove 1, .add 3] =
        bagRun ([1, 2, 1] : List ℕ) [.add 1, .remove 1, .remove 1, .add 3] := by
  decide

end Controls

end Mettapedia.Languages.MeTTa.SpaceKindViews
