module

public import Mettapedia.Languages.MeTTa.HE.RawBindingReadout

/-!
# Exposing a raw HE result to its parent scope

Scope exit has three distinct operations. First expose departing names in
the returned value using the old classes, preserving enclosing marks. Then
remove departing names in the reached order. A disappearing valued class
detaches its value under the name that emptied the class. Finally substitute
these detached values into the surviving stored expressions.

The definition takes name orders explicitly. Neither the choice among live
aliases nor the name receiving a detached value is a canonical quotient
operation. Classes here describe the logical members and one payload, not
the numbering or allocation of their representatives.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit

open Spec.Eval.Entry (Value)
open Spec.Match.Merge (AtomOccurs)
open RawBindingReadout (Graph Slot Request Reply)

structure Class where
  members : List String
  representative : String
  payload : Option Value
  deriving Repr

abbrev Frame := List Class
abbrev Detached := Value.Environment
abbrev Visibility := String → Bool

def names (frame : Frame) : List String := frame.flatMap Class.members

@[simp] theorem names_cons (group : Class) (rest : Frame) :
    names (group :: rest) = group.members ++ names rest := by simp [names]

def graph (frame : Frame) : Graph := frame.flatMap fun group =>
  group.members.map fun name =>
    (name, group.payload.elim (.representative group.representative) Slot.assigned)

def departing (frame : Frame) (visible : Visibility) (name : String) : Bool :=
  (names frame).contains name && !(visible name)

def liveAlias (frame : Frame) (visible : Visibility) (order : List String) (name : String) : Value :=
  if departing frame visible name then
    match frame.find? (fun group => group.members.contains name) with
    | none => .var name
    | some group => .var ((order.find? (fun candidate =>
        group.members.contains candidate && visible candidate)).getD name)
  else .var name

/-- A retained name is not looked up here, even if it has a stored value.
One exposure also does not recursively re-expose the inserted value. -/
def expose (frame : Frame) (visible : Visibility) (order : List String)
    (read : Request → Reply) (term : Value) : Value :=
  Value.substitute .preserve (fun name =>
    if departing frame visible name then
      match read ⟨[], name⟩ with
      | .value value => Value.substitute .preserve (liveAlias frame visible order) value
      | .missing | .cycle => .var name
    else .var name) term

protected theorem substitute_congr_at_occurrences (first second : String → Value) (term : Value)
    (agree : ∀ name, AtomOccurs term.erase name → first name = second name) :
    term.substitute .preserve first = term.substitute .preserve second := by
  induction term using Value.rec (motive_2 := fun terms =>
      (∀ child ∈ terms, ∀ name, AtomOccurs child.erase name → first name = second name) →
        terms.map (Value.substitute .preserve first) = terms.map (Value.substitute .preserve second)) with
  | symbol | grounded => simp only [Value.substitute]
  | var name =>
    have occurs : AtomOccurs (Value.var name).erase name := by simpa only [Value.erase] using AtomOccurs.var name
    simpa only [Value.substitute] using agree name occurs
  | expression status children ih =>
    simp only [Value.substitute, Value.rebuildStatus]
    congr 1
    apply ih
    intro child member name read
    apply agree name
    simpa only [Value.erase] using AtomOccurs.expression (List.mem_map.mpr ⟨child, member, rfl⟩) read
  | nil => rfl
  | cons head tail firstChild laterChildren =>
    rename_i agrees
    exact congrArg₂ List.cons (firstChild (agrees head List.mem_cons_self))
      (laterChildren (fun child member => agrees child (List.mem_cons_of_mem _ member)))
open Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit (substitute_congr_at_occurrences)

inductive Exposes (frame : Frame) (visible : Visibility) (order : List String) : Value → Value → Prop where
  | reads (term : Value) (reader : Request → Reply) :
      (∀ name, AtomOccurs term.erase name → departing frame visible name = true →
        RawBindingReadout.Resolves (graph frame) ⟨[], name⟩ (reader ⟨[], name⟩)) →
      Exposes frame visible order term (expose frame visible order reader term)

theorem exposes_iff (frame : Frame) (visible : Visibility) (order : List String) (term out : Value) :
    Exposes frame visible order term out ↔ expose frame visible order (RawBindingReadout.resolve (graph frame)) term = out := by
  constructor
  · intro source
    cases source with
    | reads reader reads =>
      unfold expose
      apply substitute_congr_at_occurrences
      intro name present
      split
      · rename_i leaves
        rw [(reads name present leaves).exact]
      · rfl
  · rintro rfl
    exact .reads term _ (fun name _ _ => RawBindingReadout.resolves _ ⟨[], name⟩)

structure Removal where
  name : String
  preference : List String
  deriving Repr

def afterName (group : Class) (edit : Removal) : List String :=
  group.members.filter (· != edit.name)

def replaceMembers (group : Class) (members : List String) (representative : String) : Class :=
  { group with members, representative }

def detach (group : Class) (name : String) : Option (String × Value) :=
  group.payload.map (name, ·)

def remove (edit : Removal) : Frame → Option (Frame × Option (String × Value))
  | [] => none
  | group :: rest =>
    if edit.name ∈ group.members then
      let members := afterName group edit
      if members.isEmpty then
        some (rest, detach group edit.name)
      else if group.representative = edit.name then
        (edit.preference.find? members.contains).map fun root =>
          (replaceMembers group members root :: rest, none)
      else some (replaceMembers group members group.representative :: rest, none)
    else (remove edit rest).map fun (later, detached) => (group :: later, detached)

/-- One retirement can detach a value only when no member of its class
survives this step. A surviving representative is not chosen again. -/
inductive Removes (edit : Removal) : Frame → Frame → Option (String × Value) → Prop where
  | last {group rest} : edit.name ∈ group.members → afterName group edit = [] →
      Removes edit (group :: rest) rest (detach group edit.name)
  | retained {group rest} : edit.name ∈ group.members → afterName group edit ≠ [] →
      group.representative ≠ edit.name →
      Removes edit (group :: rest)
        (replaceMembers group (afterName group edit) group.representative :: rest) none
  | reselected {group rest root} : edit.name ∈ group.members → afterName group edit ≠ [] →
      group.representative = edit.name → edit.preference.find? (afterName group edit).contains = some root →
      Removes edit (group :: rest) (replaceMembers group (afterName group edit) root :: rest) none
  | later {group rest survivors saved} : edit.name ∉ group.members → Removes edit rest survivors saved →
      Removes edit (group :: rest) (group :: survivors) saved

theorem Removes.exact {edit : Removal} {before after : Frame} {detached : Option (String × Value)}
    (source : Removes edit before after detached) : remove edit before = some (after, detached) := by
  induction source with
  | last inside last => simp [remove, inside, last]
  | retained inside lives keeps => simp [remove, inside, lives, keeps]
  | reselected inside lives removed elected =>
    have nonempty := List.isEmpty_eq_false_iff.mpr lives
    simp only [remove, ite_eq_left inside, nonempty, Bool.false_eq_true, ite_false, ite_eq_left removed, elected, Option.map_some]
  | later outside _ ih => simp [remove, outside, ih]

theorem removes_iff (edit : Removal) (before after : Frame) (detached : Option (String × Value)) :
    Removes edit before after detached ↔ remove edit before = some (after, detached) := by
  refine ⟨Removes.exact, ?_⟩
  intro done
  induction before generalizing after detached with
  | nil => cases done
  | cons group rest ih =>
    unfold remove at done
    split at done
    · rename_i inside
      by_cases last : afterName group edit = []
      · simp only [last, List.isEmpty_nil, ite_true, Option.some.injEq, Prod.mk.injEq] at done
        obtain ⟨rfl, rfl⟩ := done
        exact .last inside last
      · have lives : (afterName group edit).isEmpty = false := (List.isEmpty_eq_false_iff.mpr last)
        simp only [lives, Bool.false_eq_true, ite_false] at done
        split at done
        · rename_i removed
          cases elected : edit.preference.find? (afterName group edit).contains with
          | none => simp only [elected, Option.map_none, reduceCtorEq] at done
          | some root =>
            simp only [elected, Option.map_some, Option.some.injEq, Prod.mk.injEq] at done
            obtain ⟨rfl, rfl⟩ := done
            exact .reselected inside last removed elected
        · rename_i kept
          obtain ⟨rfl, rfl⟩ := Option.some.inj done |> Prod.mk.inj
          exact .retained inside last kept
    · rename_i outside
      cases step : remove edit rest with
      | none => simp [step] at done
      | some result =>
        rcases result with ⟨survivors, saved⟩
        simp only [step, Option.map_some, Option.some.injEq, Prod.mk.injEq] at done
        obtain ⟨rfl, rfl⟩ := done
        exact .later outside (ih survivors saved step)

private theorem absent_filter {xs : List String} {name : String} (absent : name ∉ xs) :
    xs.filter (· != name) = xs := List.filter_eq_self.mpr (fun other present => by
  simpa only [bne_iff_ne] using (fun same : other = name => absent (same ▸ present)))

private theorem other_classes_do_not_bind {group : Class} {rest : Frame} {name : String}
    (unique : (names (group :: rest)).Nodup) (found : name ∈ group.members) : name ∉ names rest := by
  intro outside
  rw [names_cons] at unique
  exact (List.nodup_append.mp unique).2.2 name found name outside rfl

theorem Removes.surviving_names {edit : Removal} {before after : Frame} {detached : Option (String × Value)}
    (source : Removes edit before after detached) (unique : (names before).Nodup) :
    names after = (names before).filter (· != edit.name) := by
  induction source with
  | @last group rest found gone =>
    rw [names_cons, List.filter_append, ← afterName, gone, absent_filter (other_classes_do_not_bind unique found)]
    rfl
  | @retained group rest found _ _ =>
    rw [names_cons, names_cons, List.filter_append, absent_filter (other_classes_do_not_bind unique found)]
    rfl
  | @reselected group rest _ found _ _ _ =>
    rw [names_cons, names_cons, List.filter_append, absent_filter (other_classes_do_not_bind unique found)]
    rfl
  | later outside _ ih =>
    rw [names_cons] at unique
    rw [names_cons, names_cons, List.filter_append, absent_filter outside, ih (List.nodup_append.mp unique).2.1]

theorem removes_exist (edit : Removal) (before : Frame) (member : edit.name ∈ names before)
    (prefers : ∀ name ∈ names before, name ∈ edit.preference) :
    ∃ after detached, Removes edit before after detached := by
  induction before with
  | nil => cases member
  | cons group rest ih =>
    by_cases here : edit.name ∈ group.members
    · cases each : afterName group edit with
      | nil => exact ⟨_, _, .last here each⟩
      | cons first restMembers =>
        have lives : afterName group edit ≠ [] := by simp [each]
        by_cases root : group.representative = edit.name
        · cases elected : edit.preference.find? (afterName group edit).contains with
          | some rootName => exact ⟨_, _, .reselected here lives root elected⟩
          | none =>
            have stillPresent : first ∈ afterName group edit := by simp [each]
            have beforePresent : first ∈ names (group :: rest) := by
              rw [names_cons]
              exact List.mem_append_left _ (List.mem_filter.mp stillPresent).1
            exact ((List.find?_eq_none.mp elected) first (prefers first beforePresent)
              (List.contains_iff_mem.mpr stillPresent)).elim
        · exact ⟨_, _, .retained here lives root⟩
    · have later : edit.name ∈ names rest := by simpa [here] using member
      obtain ⟨after, captured, trace⟩ := ih later (fun name found => prefers name (by
        rw [names_cons]; exact List.mem_append_right _ found))
      exact ⟨_, _, .later here trace⟩

def retire : List Removal → Frame → Option (Frame × Detached)
  | [], frame => some (frame, [])
  | edit :: later, frame => do
    let (next, saved) ← remove edit frame
    let (survivors, detached) ← retire later next
    return (survivors, saved.toList ++ detached)

inductive Retires : List Removal → Frame → Frame → Detached → Prop where
  | nil (frame : Frame) : Retires [] frame frame []
  | cons {edit later before next survivors saved detached} :
      Removes edit before next saved → Retires later next survivors detached →
      Retires (edit :: later) before survivors (saved.toList ++ detached)

theorem retires_iff (edits : List Removal) (before after : Frame) (detached : Detached) :
    Retires edits before after detached ↔ retire edits before = some (after, detached) := by
  constructor
  · intro source
    induction source with
    | nil => rfl
    | cons first _ ih => simp [retire, first.exact, ih]
  · intro done
    induction edits generalizing before after detached with
    | nil =>
      obtain ⟨rfl, rfl⟩ := Option.some.inj done |> Prod.mk.inj
      exact .nil _
    | cons first later ih =>
      cases step : remove first before with
      | none => simp [retire, step] at done
      | some pair =>
        rcases pair with ⟨next, saved⟩
        cases tail : retire later next with
        | none => simp [retire, step, tail] at done
        | some result =>
          rcases result with ⟨survivors, captured⟩
          simp only [retire, step, tail, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at done
          obtain ⟨rfl, rfl⟩ := done
          exact .cons ((removes_iff ..).mpr step) (ih _ _ _ tail)

theorem Retires.surviving_members {edits : List Removal} {before after : Frame} {detached : Detached}
    (source : Retires edits before after detached) (unique : (names before).Nodup) (name : String) :
    name ∈ names after ↔ name ∈ names before ∧ name ∉ edits.map Removal.name := by
  induction source with
  | nil => simp
  | cons removed _ ih =>
    have afterNames := removed.surviving_names unique
    rw [ih (afterNames ▸ unique.filter _), afterNames]
    simp only [List.mem_filter, bne_iff_ne, List.map_cons, List.mem_cons, not_or]
    tauto

/-- Removal order may affect the residual payload, but it neither reorders
the surviving names nor changes their projected inventory. -/
theorem Retires.surviving_order {edits : List Removal} {before after : Frame} {detached : Detached}
    (source : Retires edits before after detached) (unique : (names before).Nodup) :
    names after = (names before).filter (fun key => !((edits.map Removal.name).contains key)) := by
  induction source with
  | nil => simp
  | cons removed _ ih =>
    have afterNames := removed.surviving_names unique
    rw [ih (afterNames ▸ unique.filter _), afterNames, List.filter_filter]
    apply List.filter_congr
    intro key _
    simp only [List.map_cons, List.contains_cons, Bool.not_or, bne, Bool.and_comm]

theorem retires_exist (edits : List Removal) (before : Frame) (unique : (names before).Nodup)
    (once : (edits.map Removal.name).Nodup) (inside : ∀ edit ∈ edits, edit.name ∈ names before)
    (prefers : ∀ edit ∈ edits, ∀ name ∈ names before, name ∈ edit.preference) :
    ∃ after detached, Retires edits before after detached := by
  induction edits generalizing before with
  | nil => exact ⟨_, _, .nil _⟩
  | cons edit remaining ih =>
    obtain ⟨next, saved, first⟩ := removes_exist edit before (inside edit List.mem_cons_self)
      (prefers edit List.mem_cons_self)
    have afterNames := first.surviving_names unique
    have distinct := List.nodup_cons.mp once
    obtain ⟨after, detached, tail⟩ := ih next (afterNames ▸ unique.filter _) distinct.2
      (fun later found => by
        rw [afterNames, List.mem_filter, bne_iff_ne]
        refine ⟨inside later (List.mem_cons_of_mem _ found), ?_⟩
        intro same
        exact distinct.1 (same ▸ List.mem_map_of_mem found))
      (fun later found name stillPresent => prefers later (List.mem_cons_of_mem _ found) name (by
        rw [afterNames] at stillPresent
        exact (List.mem_filter.mp stillPresent).1))
    exact ⟨after, _, .cons first tail⟩

def detachedGraph (detached : Detached) : Graph :=
  detached.map fun (name, value) => (name, .assigned value)

def refresh (detached : Detached) (group : Class) : Class :=
  { group with payload := group.payload.map (RawBindingReadout.materialize (detachedGraph detached)) }

inductive Refreshes (detached : Detached) : Class → Class → Prop where
  | empty {group} : group.payload = none → Refreshes detached group group
  | stored {group term result} : group.payload = some term →
      RawBindingReadout.Materializes (detachedGraph detached) term result →
      Refreshes detached group { group with payload := some result }

theorem refreshes_iff (detached : Detached) (before after : Class) :
    Refreshes detached before after ↔ refresh detached before = after := by
  constructor
  · intro source
    cases source with
    | empty missing => cases before; simp_all [refresh]
    | stored payload read =>
      simp only [refresh, payload, Option.map_some, (RawBindingReadout.materializes_iff ..).mp read]
  · intro same
    cases payload : before.payload with
    | none =>
      have identity : refresh detached before = before := by cases before; simp_all [refresh]
      rw [← same, identity]
      exact .empty payload
    | some term =>
      rw [← same]
      simpa only [refresh, payload, Option.map_some] using
        (Refreshes.stored payload ((RawBindingReadout.materializes_iff ..).mpr rfl))

structure Schedule where
  exposeOrder : List String
  removals : List Removal
  deriving Repr

def complete (frame : Frame) (visible : Visibility) (schedule : Schedule) : Prop :=
  (schedule.removals.map Removal.name).Perm ((names frame).filter (fun name => !(visible name))) ∧
    ∀ name ∈ names frame, name ∈ schedule.exposeOrder

instance (frame : Frame) (visible : Visibility) (schedule : Schedule) : Decidable (complete frame visible schedule) := by
  unfold complete
  infer_instance

def exit (frame : Frame) (visible : Visibility) (schedule : Schedule) (term : Value) : Option (Value × Frame) :=
  if complete frame visible schedule then do
    let (survivors, detached) ← retire schedule.removals frame
    return (expose frame visible schedule.exposeOrder (RawBindingReadout.resolve (graph frame)) term,
      survivors.map (refresh detached))
  else none

inductive Exits (frame : Frame) (visible : Visibility) (schedule : Schedule) (term : Value) : Value → Frame → Prop where
  | returnToParent {out kept survivors detached} : complete frame visible schedule →
      Exposes frame visible schedule.exposeOrder term out → Retires schedule.removals frame survivors detached →
      List.Forall₂ (Refreshes detached) survivors kept → Exits frame visible schedule term out kept

private theorem refreshed_iff (detached : Detached) (survivors kept : Frame) :
    List.Forall₂ (Refreshes detached) survivors kept ↔ survivors.map (refresh detached) = kept := by
  constructor
  · intro source
    induction source with
    | nil => rfl
    | cons first _ ih => exact congrArg₂ List.cons ((refreshes_iff ..).mp first) ih
  · rintro rfl
    induction survivors with
    | nil => exact .nil
    | cons group rest ih => exact .cons ((refreshes_iff ..).mpr rfl) ih

theorem exit_exact (frame : Frame) (visible : Visibility) (schedule : Schedule) (term out : Value) (kept : Frame) :
    Exits frame visible schedule term out kept ↔ exit frame visible schedule term = some (out, kept) := by
  constructor
  · intro source
    cases source with
    | returnToParent allowed exposed retired refreshed =>
      simp only [exit, ite_eq_left allowed, (retires_iff ..).mp retired, bind, Option.bind_some,
        (exposes_iff ..).mp exposed, (refreshed_iff ..).mp refreshed]
      rfl
  · intro done
    unfold exit at done
    split at done
    · rename_i allowed
      cases retired : retire schedule.removals frame with
      | none => simp [retired] at done
      | some result =>
        rcases result with ⟨survivors, detached⟩
        simp only [retired, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at done
        exact .returnToParent allowed ((exposes_iff ..).mpr done.1)
          ((retires_iff ..).mpr retired) ((refreshed_iff ..).mpr done.2)
    · cases done

private theorem refresh_names (frame : Frame) (detached : Detached) :
    names (frame.map (refresh detached)) = names frame := by
  induction frame with
  | nil => rfl
  | cons group rest ih => simp only [List.map_cons, names_cons, refresh, ih]

theorem Exits.visible_names {frame kept : Frame} {visible : Visibility} {schedule : Schedule} {term out : Value}
    (source : Exits frame visible schedule term out kept) (unique : (names frame).Nodup) :
    names kept = (names frame).filter visible := by
  cases source with
  | returnToParent allowed _ retired refreshed =>
    rw [← (refreshed_iff ..).mp refreshed, refresh_names, retired.surviving_order unique]
    apply List.filter_congr
    intro name present
    cases chosen : visible name <;> simp [List.contains_eq_mem, allowed.1.mem_iff, chosen, present]

theorem Exits.visible_members {frame kept : Frame} {visible : Visibility} {schedule : Schedule} {term out : Value}
    (source : Exits frame visible schedule term out kept) (unique : (names frame).Nodup) (name : String) :
    name ∈ names kept ↔ name ∈ names frame ∧ visible name = true := by
  cases source with
  | returnToParent allowed _ retired refreshed =>
    rw [← (refreshed_iff ..).mp refreshed, refresh_names, retired.surviving_members unique, allowed.1.mem_iff]
    cases chosen : visible name <;> simp [chosen]

theorem exit_exists (frame : Frame) (visible : Visibility) (schedule : Schedule) (term : Value)
    (unique : (names frame).Nodup) (allowed : complete frame visible schedule)
    (prefers : ∀ edit ∈ schedule.removals, ∀ name ∈ names frame, name ∈ edit.preference) :
    ∃ out kept, Exits frame visible schedule term out kept := by
  have once := allowed.1.nodup_iff.mpr (unique.filter _)
  have actual : ∀ edit ∈ schedule.removals, edit.name ∈ names frame := by
    intro edit present
    exact (List.mem_filter.mp (allowed.1.mem_iff.mp (List.mem_map_of_mem present))).1
  obtain ⟨survivors, detached, retired⟩ := retires_exist schedule.removals frame unique once actual prefers
  exact ⟨_, _, .returnToParent allowed ((exposes_iff ..).mpr rfl) retired ((refreshed_iff ..).mpr rfl)⟩

#print axioms exposes_iff
#print axioms removes_iff
#print axioms Removes.surviving_names
#print axioms removes_exist
#print axioms retires_iff
#print axioms Retires.surviving_members
#print axioms Retires.surviving_order
#print axioms retires_exist
#print axioms refreshes_iff
#print axioms exit_exact
#print axioms Exits.visible_members
#print axioms Exits.visible_names
#print axioms exit_exists

end Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit
