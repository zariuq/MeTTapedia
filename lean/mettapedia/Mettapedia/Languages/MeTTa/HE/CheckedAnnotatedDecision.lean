import Mathlib.Data.Finset.Card
import Mettapedia.Languages.MeTTa.HE.CheckedAnnotatedUnification

/-!
# Decisive conflicts in bounded annotated unification

The success-only solver and the three-way checker read the same structural
choice. Exhausted allowance is not a conflict. A conflict rules out every
source unifier, including ones that would reach a different environment in
a preceding list position.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.CheckedAnnotatedDecision

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Value RebuildPolicy)
open Spec.Eval.Entry.Value (Environment AppliedUnifyRel UnifyRel UnifyListRel)
open Spec.Type.Presentation.TypeSubst (typeVars)
open CheckedAnnotatedUnification (reduceInto reduced reduced_sound variableName environment_unique)

private inductive Head where
  | solved (output : Environment)
  | children (left right : List Value)
  | clash

private def head (policy : RebuildPolicy) (before : Environment) (left right : Value) : Head :=
  reduceInto policy Head.solved Head.clash (fun _ => Head.children) before left right

private def immediate : Head → Option Environment
  | .solved output => some output
  | _ => none

private theorem project_immediate (policy : RebuildPolicy) (before : Environment) (left right : Value) :
    immediate (head policy before left right) = reduced policy (fun _ _ _ => none) before left right := by
  by_cases equal : left.erase = right.erase
  · simp [head, reduced, reduceInto, equal, immediate]
  · cases ltag : variableName left <;> cases rtag : variableName right <;>
      simp only [head, reduced, reduceInto, equal, ite_false, ltag, rtag] <;>
      split <;> rfl

private theorem head_solved {policy : RebuildPolicy} {before after : Environment} {left right : Value}
    (found : head policy before left right = .solved after) :
    AppliedUnifyRel policy before left right after := by
  apply reduced_sound policy (fun _ _ _ => none) (by intro _ _ _ _ no; cases no)
  rw [← project_immediate, found]
  rfl

private theorem left_binding (policy : RebuildPolicy) (before : Environment) (name : String) (right : Value)
    (fresh : name ∉ typeVars right.erase) :
    head policy before (.var name) right = .solved (Value.bind policy before name right) := by
  have differs : (Value.var name).erase ≠ right.erase := by
    intro equal
    apply fresh
    rw [← equal]
    simp [Value.erase, typeVars]
  simp [head, reduceInto, differs, variableName, fresh]

private theorem right_binding (policy : RebuildPolicy) (before : Environment) (left : Value) (name : String)
    (notVar : ∀ x, left.erase ≠ .var x) (fresh : name ∉ typeVars left.erase) :
    head policy before left (.var name) = .solved (Value.bind policy before name left) := by
  have absent : variableName left = none := by cases left <;> simp_all [variableName, Value.erase]
  have differs : left.erase ≠ (Value.var name).erase := by simpa only [Value.erase] using notVar name
  have present : variableName (.var name) = some name := rfl
  simp only [head, reduceInto, differs, ite_false, absent, present, fresh]

private theorem head_clash {policy : RebuildPolicy} {before after : Environment} {left right : Value}
    (clash : head policy before left right = .clash) :
    ¬AppliedUnifyRel policy before left right after := by
  intro actual
  cases actual with
  | identical same => simp [head, reduceInto, same] at clash
  | @bindLeft _ name _ fresh =>
    rw [left_binding policy before name right fresh] at clash
    cases clash
  | @bindRight _ _ name notVar fresh =>
    rw [right_binding policy before left name notVar fresh] at clash
    cases clash
  | expression _ =>
    simp only [head, reduceInto, variableName] at clash
    split at clash <;> cases clash

private theorem children_sound {policy : RebuildPolicy} {before after : Environment}
    {left right : Value} {ls rs : List Value} (chosen : head policy before left right = .children ls rs)
    (down : UnifyListRel policy before ls rs after) : AppliedUnifyRel policy before left right after := by
  unfold head reduceInto at chosen
  split at chosen
  · cases chosen
  · split at chosen
    · split at chosen <;> cases chosen
    · split at chosen <;> cases chosen
    · split at chosen
      · cases chosen
        exact .expression down
      · cases chosen

private theorem children_complete {policy : RebuildPolicy} {before after : Environment}
    {left right : Value} {ls rs : List Value} (chosen : head policy before left right = .children ls rs)
    (source : AppliedUnifyRel policy before left right after) : UnifyListRel policy before ls rs after := by
  cases source with
  | identical same => simp [head, reduceInto, same] at chosen
  | @bindLeft _ name _ fresh =>
    rw [left_binding policy before name right fresh] at chosen
    cases chosen
  | @bindRight _ _ name notVar fresh =>
    rw [right_binding policy before left name notVar fresh] at chosen
    cases chosen
  | expression actual =>
    simp only [head, reduceInto, variableName] at chosen
    split at chosen
    · cases chosen
    · cases chosen
      exact actual

inductive Decision (relation : Environment → Prop) where
  | deferred
  | conflict (impossible : ∀ output, ¬relation output)
  | solved (output : Environment) (valid : relation output)

private def appliedAt (policy : RebuildPolicy) (before : Environment) (left right : Value)
    (walk : ∀ ls rs, Decision (UnifyListRel policy before ls rs)) :
    (selected : Head) → head policy before left right = selected → Decision (AppliedUnifyRel policy before left right)
  | .solved output, seen => .solved output (head_solved seen)
  | .clash, seen => .conflict (fun _ => head_clash seen)
  | .children ls rs, seen =>
    match walk ls rs with
    | .deferred => .deferred
    | .conflict cannot => .conflict (fun output source => cannot output (children_complete seen source))
    | .solved output down => .solved output (children_sound seen down)

private def applied (policy : RebuildPolicy) (before : Environment) (left right : Value)
    (walk : ∀ ls rs, Decision (UnifyListRel policy before ls rs)) :
    Decision (AppliedUnifyRel policy before left right) :=
  appliedAt policy before left right walk (head policy before left right) rfl

mutual

def check (policy : RebuildPolicy) : Nat → (before : Environment) → (left right : Value) →
    Decision (UnifyRel policy before left right)
  | 0, _, _, _ => .deferred
  | n + 1, before, left, right =>
    match applied policy before (Value.substitute policy (Value.resolve before) left)
      (Value.substitute policy (Value.resolve before) right) (checkList policy n before) with
    | .deferred => .deferred
    | .conflict impossible => .conflict (fun output source => by cases source with | ordinary actual => exact impossible output actual)
    | .solved output obtained => .solved output (.ordinary obtained)
termination_by structural n => n

def checkList (policy : RebuildPolicy) : Nat → (before : Environment) → (left right : List Value) →
    Decision (UnifyListRel policy before left right)
  | _, before, [], [] => .solved before (.nil before)
  | _, _, [], _ :: _ => .conflict (fun _ bad => by cases bad)
  | _, _, _ :: _, [] => .conflict (fun _ bad => by cases bad)
  | 0, _, _ :: _, _ :: _ => .deferred
  | n + 1, before, left :: ls, right :: rs =>
    match check policy n before left right with
    | .deferred => .deferred
    | .conflict impossible =>
      .conflict (fun _ paired => by cases paired with | cons first _ => exact impossible _ first)
    | .solved middle obtained =>
      match checkList policy n middle ls rs with
      | .deferred => .deferred
      | .conflict impossible =>
        .conflict (fun output paired => by
          cases paired with
          | cons first later =>
            have same := environment_unique first obtained
            exact impossible output (same ▸ later))
      | .solved output further => .solved output (.cons obtained further)
termination_by structural n => n

end

private theorem appliedAt_stable (policy : RebuildPolicy) (before : Environment) (left right : Value)
    (less more : ∀ ls rs, Decision (UnifyListRel policy before ls rs))
    (keeps : ∀ ls rs, less ls rs ≠ .deferred → more ls rs = less ls rs)
    (selected : Head) (seen : head policy before left right = selected)
    (ready : appliedAt policy before left right less selected seen ≠ .deferred) :
    appliedAt policy before left right more selected seen = appliedAt policy before left right less selected seen := by
  cases selected with
  | solved _ | clash => rfl
  | children ls rs =>
    simp only [appliedAt] at ready ⊢
    have demanded : less ls rs ≠ .deferred := by
      intro stalled
      simp [stalled] at ready
    rw [keeps ls rs demanded]

mutual

/-- Additional allowance cannot change a completed annotated verdict.
Only a deferred check may gain a new result. -/
theorem check_stable (policy : RebuildPolicy) (fuel extra : Nat) (before : Environment) (left right : Value)
    (ready : check policy fuel before left right ≠ .deferred) :
    check policy (fuel + extra) before left right = check policy fuel before left right := by
  cases fuel with
  | zero => simp [check] at ready
  | succ n =>
    let left' := Value.substitute policy (Value.resolve before) left
    let right' := Value.substitute policy (Value.resolve before) right
    have computed : applied policy before left' right' (checkList policy n before) ≠ .deferred := by
      intro stalled
      simp [check, left', right', stalled] at ready
    have same : applied policy before left' right' (checkList policy (n + extra) before) =
        applied policy before left' right' (checkList policy n before) :=
      appliedAt_stable policy before left' right' (checkList policy n before) (checkList policy (n + extra) before)
        (fun ls rs ready => checkList_stable policy n extra before ls rs ready) _ rfl computed
    dsimp only [left', right'] at same
    simp only [Nat.succ_add, check, same]
termination_by fuel

theorem checkList_stable (policy : RebuildPolicy) (fuel extra : Nat) (before : Environment) (left right : List Value)
    (ready : checkList policy fuel before left right ≠ .deferred) :
    checkList policy (fuel + extra) before left right = checkList policy fuel before left right := by
  cases left <;> cases right
  case nil.nil => simp [checkList]
  case nil.cons => simp [checkList]
  case cons.nil => simp [checkList]
  case cons.cons left ls right rs =>
    cases fuel with
    | zero => simp [checkList] at ready
    | succ n =>
      have headReady : check policy n before left right ≠ .deferred := by
        intro stalled
        simp [checkList, stalled] at ready
      have same := check_stable policy n extra before left right headReady
      cases completed : check policy n before left right with
      | deferred => exact (headReady completed).elim
      | conflict _ =>
        simp only [Nat.succ_add, checkList, same, completed]
      | solved mid _ =>
        have tailReady : checkList policy n mid ls rs ≠ .deferred := by
          intro stalled
          simp [checkList, completed, stalled] at ready
        have stays := checkList_stable policy n extra mid ls rs tailReady
        simp only [Nat.succ_add, checkList, same, completed, stays]
termination_by fuel

end

open Spec.Type.Presentation (TypeSubst AppliedReducedTypeMatchRel AppliedTypePresentationMatchRel
  AppliedReducedTypeListMatchRel)
open Spec.Type.Presentation.TypeSubst (typeVarsList keys_bind)
open Spec.Type.Presentation.Freshness (typeVars_mem_typeVarsList_of_mem)

private abbrev TableWithin (names : Finset String) (table : TypeSubst) : Prop :=
  ∀ name ∉ names, table.Avoids [name]

private abbrev AtomWithin (names : Finset String) (atom : Atom) : Prop :=
  ∀ name ∈ typeVars atom, name ∈ names

private abbrev ValueWithin (names : Finset String) (value : Value) : Prop := AtomWithin names value.erase

private abbrev ListWithin (names : Finset String) (values : List Value) : Prop :=
  ∀ value ∈ values, ValueWithin names value

private abbrev table (environment : Environment) := Value.eraseEnvironment environment

private theorem key_bound {names : Finset String} {s : TypeSubst} (within : TableWithin names s)
    (normal : s.Normal) : s.keys.length ≤ names.card := by
  rw [← List.toFinset_card_of_nodup normal.1]
  apply Finset.card_le_card
  intro name key
  by_contra missing
  exact (within name missing).keys name (List.mem_toFinset.mp key) (by simp)

private theorem atom_avoids {names : Finset String} {atom : Atom} (within : AtomWithin names atom)
    {name : String} (absent : name ∉ names) : ∀ new ∈ typeVars atom, new ∉ [name] := by
  intro new member collision
  have same : new = name := by simpa only [List.mem_singleton] using collision
  exact absent (same ▸ within new member)

private theorem apply_within {names : Finset String} {s : TypeSubst} (within : TableWithin names s)
    {atom : Atom} (allowed : AtomWithin names atom) : AtomWithin names (s.apply atom) := by
  intro name member
  by_contra missing
  exact (TypeSubst.apply_variable_avoids (within name missing).values atom (atom_avoids allowed missing)
    name member) (by simp)

private theorem after_within {policy : RebuildPolicy} {before after : Environment} {left right : Value}
    (derived : UnifyRel policy before left right after) {names : Finset String}
    (within : TableWithin names (table before)) (lhs : ValueWithin names left) (rhs : ValueWithin names right) :
    TableWithin names (table after) :=
  fun name missing => derived.avoids (within name missing) (atom_avoids lhs missing) (atom_avoids rhs missing)

private abbrev Advances (before after : TypeSubst) : Prop := before = after ∨ before.keys.length < after.keys.length

private theorem Advances.trans {a b c : TypeSubst} : Advances a b → Advances b c → Advances a c := by
  rintro (rfl | first) (rfl | next)
  · exact Or.inl rfl
  · exact Or.inr next
  · exact Or.inr first
  · exact Or.inr (Nat.lt_trans first next)

private theorem bind_advances {s : TypeSubst} (normal : s.Normal) (name : String) (value : Atom)
    (fixed : s.apply (.var name) = .var name) : Advances s (s.bind name value) := by
  have unassigned : name ∉ s.keys := normal.apply_variable_not_key (.var name) name (by rw [fixed]; simp [typeVars])
  have keeps : s.keys.filter (· != name) = s.keys := List.filter_eq_self.mpr fun other member => by
    have different : other ≠ name := fun eq => unassigned (eq ▸ member)
    simp [different]
  exact Or.inr (by rw [keys_bind, keeps]; simp)

mutual

private theorem applied_advances {s t : TypeSubst} {left right : Atom}
    (derived : AppliedReducedTypeMatchRel s left right t) (normal : s.Normal)
    (lhs : s.apply left = left) (rhs : s.apply right = right) : Advances s t :=
  match derived with
  | .identical _ _ => Or.inl rfl
  | .bindLeft _ => bind_advances normal _ _ lhs
  | .bindRight _ _ => bind_advances normal _ _ rhs
  | .expression down => list_advances down normal

private theorem ordinary_advances {s t : TypeSubst} {left right : Atom}
    (derived : AppliedTypePresentationMatchRel s left right t) (normal : s.Normal) : Advances s t :=
  match derived with
  | .ordinary lhs rhs down => applied_advances down normal
      (by rw [← lhs]; exact normal.apply_idempotent _) (by rw [← rhs]; exact normal.apply_idempotent _)

private theorem list_advances {s t : TypeSubst} {left right : List Atom}
    (derived : AppliedReducedTypeListMatchRel s left right t) (normal : s.Normal) : Advances s t :=
  match derived with
  | .nil _ => Or.inl rfl
  | .cons first tail => (ordinary_advances first normal).trans (list_advances tail (first.output_normal normal))

end

private abbrev slots (names : Finset String) (before : Environment) : Nat := names.card - (table before).keys.length

private abbrev resolvedAtoms (s : TypeSubst) (values : List Value) : List Atom :=
  values.map (s.apply ∘ Value.erase)

private noncomputable def valueSize (s : TypeSubst) (left right : Value) : Nat :=
  sizeOf (s.apply left.erase) + sizeOf (s.apply right.erase)

private noncomputable def valuesSize (s : TypeSubst) (left right : List Value) : Nat :=
  sizeOf (resolvedAtoms s left) + sizeOf (resolvedAtoms s right)

private theorem child_shape {policy : RebuildPolicy} {before : Environment} {left right : Value} {ls rs : List Value}
    (seen : head policy before left right = .children ls rs) :
    ∃ first second, left = .expression first ls ∧ right = .expression second rs := by
  unfold head reduceInto at seen
  split at seen
  · cases seen
  · split at seen
    · split at seen <;> cases seen
    · split at seen <;> cases seen
    · split at seen
      · cases seen
        exact ⟨_, _, rfl, rfl⟩
      · cases seen

private theorem children_within {names : Finset String} {status : Spec.Eval.Entry.Status} {values : List Value}
    (outer : ValueWithin names (.expression status values)) : ListWithin names values := by
  intro value member name present
  exact outer name (by simpa only [Value.erase, typeVars] using
    typeVars_mem_typeVarsList_of_mem (List.mem_map_of_mem member) name present)

/-- An established verdict is invariant under raising the allowance. -/
theorem check_stable_of_le (policy : RebuildPolicy) {fuel higher : Nat} (bound : fuel ≤ higher)
    (before : Environment) (left right : Value) (ready : check policy fuel before left right ≠ .deferred) :
    check policy higher before left right = check policy fuel before left right := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le bound
  exact check_stable policy fuel extra before left right ready

theorem checkList_stable_of_le (policy : RebuildPolicy) {fuel higher : Nat} (bound : fuel ≤ higher)
    (before : Environment) (left right : List Value) (ready : checkList policy fuel before left right ≠ .deferred) :
    checkList policy higher before left right = checkList policy fuel before left right := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le bound
  exact checkList_stable policy fuel extra before left right ready

private theorem resolved_expression {policy : RebuildPolicy} {before : Environment} {root : Value}
    {status : Spec.Eval.Entry.Status} {children : List Value}
    (normal : (table before).Normal)
    (shape : Value.substitute policy (Value.resolve before) root = .expression status children) :
    Atom.expression (resolvedAtoms (table before) children) = (table before).apply root.erase := by
  rw [← normal.apply_idempotent root.erase, ← Value.erase_substitute_environment policy before root, shape]
  simp only [Value.erase, TypeSubst.apply, resolvedAtoms, List.map_map, Function.comp_def]

private theorem down_size {s : TypeSubst} {left right : Value} {ls rs : List Value}
    (lhs : Atom.expression (resolvedAtoms s ls) = s.apply left.erase)
    (rhs : Atom.expression (resolvedAtoms s rs) = s.apply right.erase) :
    valuesSize s ls rs < valueSize s left right := by
  unfold valueSize
  rw [← lhs, ← rhs]
  simp only [valuesSize, Atom.expression.sizeOf_spec]
  omega

private theorem head_size (s : TypeSubst) (left right : Value) (ls rs : List Value) :
    valueSize s left right < valuesSize s (left :: ls) (right :: rs) := by
  simp only [valueSize, valuesSize, resolvedAtoms, List.map_cons, List.cons.sizeOf_spec, Function.comp_apply]
  omega

private theorem tail_size (s : TypeSubst) (left right : Value) (ls rs : List Value) :
    valuesSize s ls rs < valuesSize s (left :: ls) (right :: rs) := by
  simp only [valuesSize, resolvedAtoms, List.map_cons, List.cons.sizeOf_spec]
  omega

private theorem within_cons {names : Finset String} {value : Value} {values : List Value}
    (allowed : ListWithin names (value :: values)) : ValueWithin names value ∧ ListWithin names values :=
  ⟨allowed value List.mem_cons_self, fun v member => allowed v (List.mem_cons_of_mem _ member)⟩

mutual

private theorem check_within (policy : RebuildPolicy) (names : Finset String) (before : Environment) (left right : Value)
    (normal : (table before).Normal) (within : TableWithin names (table before))
    (lhs : ValueWithin names left) (rhs : ValueWithin names right) :
    ∃ fuel, check policy fuel before left right ≠ .deferred := by
  let l := Value.substitute policy (Value.resolve before) left
  let r := Value.substitute policy (Value.resolve before) right
  have leftWithin : ValueWithin names l := by
    change AtomWithin names l.erase
    rw [show l.erase = (table before).apply left.erase from Value.erase_substitute_environment policy before left]
    exact apply_within within lhs
  have rightWithin : ValueWithin names r := by
    change AtomWithin names r.erase
    rw [show r.erase = (table before).apply right.erase from Value.erase_substitute_environment policy before right]
    exact apply_within within rhs
  have byHead : ∀ selected (seen : head policy before l r = selected),
      ∃ n, appliedAt policy before l r (checkList policy n before) selected seen ≠ .deferred := by
    intro selected seen
    cases selected with
    | solved output => exact ⟨0, by simp [appliedAt]⟩
    | clash => exact ⟨0, by simp [appliedAt]⟩
    | children ls rs =>
      obtain ⟨st, su, first, second⟩ := child_shape seen
      have smaller : valuesSize (table before) ls rs < valueSize (table before) left right :=
        down_size (resolved_expression normal first) (resolved_expression normal second)
      obtain ⟨n, done⟩ := checkList_within policy names before ls rs normal within
        (children_within (first ▸ leftWithin)) (children_within (second ▸ rightWithin))
      refine ⟨n, ?_⟩
      cases answered : checkList policy n before ls rs <;> simp_all [appliedAt]
  obtain ⟨n, finished⟩ := byHead _ rfl
  have complete : applied policy before l r (checkList policy n before) ≠ .deferred := finished
  refine ⟨n + 1, ?_⟩
  cases answered : applied policy before l r (checkList policy n before) with
  | deferred => exact (complete answered).elim
  | solved _ _ | conflict _ =>
    dsimp only [l, r] at answered
    simp [check, answered]
termination_by (slots names before, valueSize (table before) left right)
decreasing_by exact Prod.Lex.right _ smaller

private theorem checkList_within (policy : RebuildPolicy) (names : Finset String) (before : Environment)
    (left right : List Value) (normal : (table before).Normal) (within : TableWithin names (table before))
    (lhs : ListWithin names left) (rhs : ListWithin names right) :
    ∃ fuel, checkList policy fuel before left right ≠ .deferred := by
  cases left <;> cases right
  case nil.nil => exact ⟨0, by simp [checkList]⟩
  case nil.cons => exact ⟨0, by simp [checkList]⟩
  case cons.nil => exact ⟨0, by simp [checkList]⟩
  case cons.cons left ls right rs =>
    obtain ⟨headL, tailL⟩ := within_cons lhs
    obtain ⟨headR, tailR⟩ := within_cons rhs
    obtain ⟨firstFuel, firstReady⟩ := check_within policy names before left right normal within headL headR
    cases answer : check policy firstFuel before left right with
    | deferred => exact (firstReady answer).elim
    | conflict no => exact ⟨firstFuel + 1, by simp [checkList, answer]⟩
    | solved mid derived =>
      have midNormal := derived.output_normal normal
      have midWithin := after_within derived within headL headR
      have smaller : Prod.Lex (· < ·) (· < ·)
          (slots names mid, valuesSize (table mid) ls rs)
          (slots names before, valuesSize (table before) (left :: ls) (right :: rs)) := by
        rcases ordinary_advances derived.erases normal with same | added
        · change table before = table mid at same
          change Prod.Lex (· < ·) (· < ·) (names.card - (table mid).keys.length, valuesSize (table mid) ls rs) _
          rw [← same]
          exact Prod.Lex.right _ (tail_size _ _ _ _ _)
        · apply Prod.Lex.left
          change (table before).keys.length < (table mid).keys.length at added
          have enough : (table mid).keys.length ≤ names.card := key_bound midWithin midNormal
          change names.card - (table mid).keys.length < names.card - (table before).keys.length
          omega
      obtain ⟨tailFuel, tailReady⟩ := checkList_within policy names mid ls rs midNormal midWithin tailL tailR
      let maxFuel := max firstFuel tailFuel
      have firstDone : check policy maxFuel before left right = .solved mid derived :=
        (check_stable_of_le policy (Nat.le_max_left _ _) before left right firstReady).trans answer
      have tailDone : checkList policy maxFuel mid ls rs ≠ .deferred := by
        rw [checkList_stable_of_le policy (Nat.le_max_right _ _) mid ls rs tailReady]
        exact tailReady
      refine ⟨maxFuel + 1, ?_⟩
      simp only [checkList, firstDone]
      cases rest : checkList policy maxFuel mid ls rs <;> simp_all
termination_by (slots names before, valuesSize (table before) left right)
decreasing_by
  all_goals
    subst_vars
    first | exact smaller | exact Prod.Lex.right _ (head_size _ _ _ _ _)

end

/-- Each finite ordinary comparison on a normal annotated environment reaches
a decision. A bind spends one of the finitely many available names; all other
recursive descent removes resolved syntax without changing the erased table. -/
theorem check_eventually (policy : RebuildPolicy) (before : Environment) (left right : Value)
    (normal : (Value.eraseEnvironment before).Normal) :
    ∃ lower, ∀ fuel, lower ≤ fuel → check policy fuel before left right ≠ .deferred := by
  let names := ((table before).keys ++ typeVarsList ((table before).map Prod.snd) ++
    typeVars left.erase ++ typeVars right.erase).toFinset
  have within : TableWithin names (table before) := by
    intro name missing
    constructor
    · intro key member collision
      have eq : key = name := by simpa only [List.mem_singleton] using collision
      subst key
      exact missing (by simp [names, member])
    · intro key value stored actual occurs collision
      have eq : actual = name := by simpa only [List.mem_singleton] using collision
      subst actual
      have listed := typeVars_mem_typeVarsList_of_mem (List.mem_map_of_mem (f := Prod.snd) stored) name occurs
      exact missing (by simp [names, listed])
  obtain ⟨lower, decided⟩ := check_within policy names before left right normal within
    (fun name occurs => by simp [names, occurs]) (fun name occurs => by simp [names, occurs])
  refine ⟨lower, fun fuel enough => ?_⟩
  rwa [check_stable_of_le policy enough before left right decided]

end Mettapedia.Languages.MeTTa.HE.CheckedAnnotatedDecision
