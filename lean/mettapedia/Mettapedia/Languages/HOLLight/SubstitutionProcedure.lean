module

public import Mettapedia.Languages.HOLLight.SourceSubstitution
public import Mettapedia.Languages.OpenTheory.BinderRenaming

/-!
# The substitution procedures of HOL Light's kernel

HOL Light substitutes in named terms. `vsubst` puts terms for variables; it goes
below a binder and renames it if a replacement would be captured. `inst` puts
types for type variables. Two variables that differ in their types only may
become equal by this. Then `inst` stops with the clashing variable, goes back to
the binder that caused the clash, renames it and starts again there.

Both are stated here with the choice of new names left open, and every choice of
*fresh* names gives the simultaneous substitution of the nameless calculus:

* `vsubst_toDB` and `vsubst_checked` for terms, `inst_toDB` and `inst_checked`
  for types.
* `inst_nil`: started at the top, `inst` returns a term. A clash is always with
  a binder that has been passed (`inst_error`).
* `inst_abs`: the recursion equation of the source, in which the renamed
  abstraction as a whole is started again.
* `variant_fresh`: adding primes, HOL Light's own choice, gives fresh names.
* `vsubst_untouched`, `inst_untouched`: a term in which nothing is replaced is
  returned as it is. Below a binder the types of the term do not decide this for
  `inst` (`Controls.untouched_types_clash`).

Freshness is needed: with a choice that keeps the old name the replacement is
captured (`Controls.kept_name_captures`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.HOLLight.SubstitutionProcedure

open Mettapedia.Languages.OpenTheory
open SourceSubstitution

theorem sourceVarSame_of_ne {left right : SourceVar} (different : left ≠ right) :
    sourceVarSame left right = false :=
  Bool.eq_false_iff.mpr fun same => different ((sourceVarSame_eq_true_iff _ _).mp same)

/-! ## Free variables -/

section Occurrences

open DBTerm (FreeOccurrence closeFreeAt)

variable {sourceVar : SourceVar}

@[simp] theorem freeOccurrence_const (constant : Const) (ty : Ty) :
    ¬ FreeOccurrence sourceVar (.const constant ty) := fun found => (nomatch found)

@[simp] theorem freeOccurrence_bound (index : Nat) : ¬ FreeOccurrence sourceVar (.bound index) :=
  fun found => (nomatch found)

@[simp] theorem freeOccurrence_free (other : SourceVar) :
    FreeOccurrence sourceVar (.free other) ↔ sourceVar = other :=
  ⟨fun found => by cases found; rfl, fun same => same ▸ .here⟩

@[simp] theorem freeOccurrence_app (function argument : DBTerm) :
    FreeOccurrence sourceVar (.app function argument) ↔
      FreeOccurrence sourceVar function ∨ FreeOccurrence sourceVar argument := by
  constructor
  · intro found
    cases found with
    | appFunction found => exact .inl found
    | appArgument found => exact .inr found
  · exact fun found => found.elim .appFunction .appArgument

@[simp] theorem freeOccurrence_abs (ty : Ty) (body : DBTerm) :
    FreeOccurrence sourceVar (.abs ty body) ↔ FreeOccurrence sourceVar body :=
  ⟨fun found => by cases found with | absBody found => exact found, .absBody⟩

theorem freeOccurrence_closeFreeAt {closed : SourceVar} (term : DBTerm) : ∀ depth : Nat,
    FreeOccurrence sourceVar (closeFreeAt closed depth term) ↔
      FreeOccurrence sourceVar term ∧ sourceVar ≠ closed := by
  induction term with
  | const | bound => simp [closeFreeAt]
  | free other =>
      intro depth
      by_cases same : closed = other
      · subst same
        simp
      · rw [DBTerm.closeFreeAt_other _ _ _ same]
        simp only [freeOccurrence_free, iff_self_and]
        exact fun equal => equal ▸ Ne.symm same
  | app function argument functionIH argumentIH =>
      simp [closeFreeAt, functionIH, argumentIH, or_and_right]
  | abs _ body ih => simp [closeFreeAt, ih]

/-- The free variables of a named term are those of its nameless form. -/
theorem mem_nominalFreeVariables : ∀ {source : SourceTerm},
    sourceVar ∈ nominalFreeVariables source ↔ FreeOccurrence sourceVar (source.toDB [])
  | .const _ _ => by simp [nominalFreeVariables, SourceTerm.toDB]
  | .var _ _ => by simp [nominalFreeVariables, SourceTerm.toDB, boundIndex]
  | .app function argument => by
      simp [nominalFreeVariables, SourceTerm.toDB, mem_nominalFreeVariables (source := function),
        mem_nominalFreeVariables (source := argument)]
  | .abs name ty body => by
      rw [SourceTerm.toDB_abs]
      simp [nominalFreeVariables, freeOccurrence_closeFreeAt, ← Bool.not_eq_true,
        mem_nominalFreeVariables (source := body)]

/-- The free variables after a substitution are those of the images. -/
theorem freeOccurrence_applyDB (substitution : TermSubst) (term : DBTerm) :
    FreeOccurrence sourceVar (substitution.applyDB term) ↔
      ∃ origin, FreeOccurrence origin term ∧
        FreeOccurrence sourceVar (substitution.applyDB (.free origin)) := by
  induction term with
  | const | bound | free => simp
  | app function argument functionIH argumentIH =>
      simp [functionIH, argumentIH, or_and_right, exists_or]
  | abs _ body ih => simp [ih]

end Occurrences

/-! ## New names -/

/-- A choice of names is fresh: the renamed variable is none of those to avoid. -/
def Fresh (choose : List SourceVar → SourceVar → Name) : Prop :=
  ∀ avoid sourceVar, (⟨choose avoid sourceVar, sourceVar.ty⟩ : SourceVar) ∉ avoid

/-- A name with a number of primes added. -/
def primed (name : Name) (count : Nat) : Name :=
  { name with component := name.component ++ String.ofList (List.replicate count '\'') }

theorem primed_length (name : Name) (count : Nat) :
    (primed name count).component.length = name.component.length + count := by
  simp [primed]

theorem exists_primed (avoid : List SourceVar) (sourceVar : SourceVar) :
    ∃ count, (avoid.any fun other =>
      sourceVarSame other ⟨primed sourceVar.name count, sourceVar.ty⟩) = false := by
  have bounded : ∃ bound, ∀ other ∈ avoid, other.name.component.length < bound := by
    induction avoid with
    | nil => exact ⟨0, fun _ member => (nomatch member)⟩
    | cons head tail ih =>
        obtain ⟨bound, below⟩ := ih
        refine ⟨max bound (head.name.component.length + 1), fun other member => ?_⟩
        rcases List.mem_cons.mp member with rfl | member
        · omega
        · have := below other member
          omega
  obtain ⟨bound, below⟩ := bounded
  refine ⟨bound, List.any_eq_false.mpr fun other member same => ?_⟩
  have equal := (sourceVarSame_eq_true_iff _ _).mp same
  have short := below other member
  rw [equal] at short
  simp only [primed_length] at short
  omega

/-- HOL Light's choice: as few primes as possible. -/
def variant (avoid : List SourceVar) (sourceVar : SourceVar) : Name :=
  primed sourceVar.name (Nat.find (exists_primed avoid sourceVar))

theorem variant_fresh : Fresh variant := by
  intro avoid sourceVar member
  have none := List.any_eq_false.mp (Nat.find_spec (exists_primed avoid sourceVar)) _ member
  exact none ((sourceVarSame_eq_true_iff _ _).mpr rfl)

/-! ## Terms for variables -/

variable (choose : List SourceVar → SourceVar → Name)

/-- The maplet replaces this variable. -/
def replaces (sourceVar : SourceVar) (entry : TermMaplet) : Bool :=
  match entry.2 with
  | .var name ty => sourceVarSame ⟨name, ty⟩ sourceVar
  | _ => false

/-- Below the binder `sourceVar`, a replacement would be captured: some variable
of the body is replaced by a term in which `sourceVar` is free. -/
def captures (entries : List TermMaplet) (sourceVar : SourceVar) (body : SourceTerm) : Bool :=
  entries.any fun entry =>
    (nominalFreeVariables entry.1.source).any (sourceVarSame sourceVar) &&
      (nominalFreeVariables body).any fun other => replaces other entry

/-- HOL Light's substitution of terms for variables. A binder stops the maplets
for its own variable, and is renamed if it would capture a replacement. -/
def vsubst : List TermMaplet → SourceTerm → SourceTerm
  | _, .const constant ty => .const constant ty
  | entries, .var name ty =>
      match termReplacement entries ⟨name, ty⟩ with
      | some replacement => replacement.source
      | none => .var name ty
  | entries, .app function argument => .app (vsubst entries function) (vsubst entries argument)
  | entries, .abs name ty body =>
      let kept := entries.filter fun entry => !replaces ⟨name, ty⟩ entry
      if captures kept ⟨name, ty⟩ body then
        let new : SourceVar := ⟨choose (nominalFreeVariables (vsubst kept body)) ⟨name, ty⟩, ty⟩
        .abs new.name ty (vsubst ((.ofVariable new, .var name ty) :: kept) body)
      else .abs name ty (vsubst kept body)
termination_by _ source => sizeOf source

theorem mem_of_termReplacement {entries : List TermMaplet} {sourceVar : SourceVar}
    {replacement : CheckedSourceTerm}
    (found : termReplacement entries sourceVar = some replacement) :
    ∃ entry ∈ entries, entry.1 = replacement ∧ replaces sourceVar entry = true := by
  induction entries with
  | nil => simp [termReplacement] at found
  | cons entry rest ih =>
      have later (found : termReplacement rest sourceVar = some replacement) :
          ∃ entry' ∈ entry :: rest, entry'.1 = replacement ∧ replaces sourceVar entry' = true :=
        have ⟨other, member, equal, same⟩ := ih found
        ⟨other, List.mem_cons_of_mem _ member, equal, same⟩
      rcases entry with ⟨first, key⟩
      cases key with
      | var name ty =>
          simp only [termReplacement] at found
          split at found
          · next same => exact ⟨_, List.mem_cons_self, Option.some.inj found, same⟩
          · exact later found
      | const | app | abs => exact later (by simpa only [termReplacement] using found)

theorem termReplacement_kept_self (entries : List TermMaplet) (sourceVar : SourceVar) :
    termReplacement (entries.filter fun entry => !replaces sourceVar entry) sourceVar = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun _ found => by
    obtain ⟨entry, member, _, same⟩ := mem_of_termReplacement found
    simp [same] at member

theorem termReplacement_kept {sourceVar other : SourceVar} (different : other ≠ sourceVar) :
    ∀ entries : List TermMaplet,
      termReplacement (entries.filter fun entry => !replaces sourceVar entry) other =
        termReplacement entries other
  | [] => rfl
  | (replacement, key) :: rest => by
      have ih := termReplacement_kept different rest
      cases key with
      | const | app | abs => simpa [termReplacement, replaces] using ih
      | var name ty =>
          by_cases stopped : (⟨name, ty⟩ : SourceVar) = sourceVar
          · subst stopped
            simpa [termReplacement, replaces, Ne.symm different] using ih
          · rw [List.filter_cons_of_pos (by simp [replaces, sourceVarSame_of_ne stopped])]
            simp [termReplacement, ih]

/-- The image of a free variable under a list of maplets. -/
theorem termSubstitution_free (entries : List TermMaplet) (sourceVar : SourceVar) :
    (termSubstitution entries).applyDB (.free sourceVar) =
      (termReplacement entries sourceVar).elim (.free sourceVar) fun replacement =>
        replacement.source.toDB [] := by
  have unchanged : (termSubstitution entries).types.applyVar sourceVar = sourceVar := by
    simp [termSubstitution, TypeSubst.applyVar]
  have found := lookup_termSubstitution entries sourceVar
  cases replaced : termReplacement entries sourceVar with
  | none =>
      rw [TermSubst.applyDB_free_of_lookup_none _ _ (by rw [unchanged, found, replaced]), unchanged]
      rfl
  | some replacement =>
      rw [TermSubst.applyDB_free_of_lookup_some _ _ replacement
        (by rw [unchanged, found, replaced])]
      rfl

theorem not_freeOccurrence_of_captures {entries : List TermMaplet} {sourceVar : SourceVar}
    {body : SourceTerm} (safe : captures entries sourceVar body = false) {other : SourceVar}
    (occurs : DBTerm.FreeOccurrence other (body.toDB [])) (different : other ≠ sourceVar) :
    ¬ DBTerm.FreeOccurrence sourceVar ((termSubstitution entries).applyDB (.free other)) := by
  rw [termSubstitution_free]
  cases found : termReplacement entries other with
  | none => exact fun itself => different ((freeOccurrence_free _).mp itself).symm
  | some replacement =>
      obtain ⟨entry, member, rfl, same⟩ := mem_of_termReplacement found
      intro captured
      refine Bool.false_ne_true (safe.symm.trans (List.any_eq_true.mpr ⟨entry, member, ?_⟩))
      rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true]
      exact ⟨⟨sourceVar, mem_nominalFreeVariables.mpr captured,
          (sourceVarSame_eq_true_iff _ _).mpr rfl⟩,
        ⟨other, mem_nominalFreeVariables.mpr occurs, same⟩⟩

variable {choose}

/-- **`vsubst` with fresh names is simultaneous substitution.** -/
theorem vsubst_toDB (fresh : Fresh choose) (entries : List TermMaplet) (source : SourceTerm) :
    (vsubst choose entries source).toDB [] =
      (termSubstitution entries).applyDB (source.toDB []) := by
  match source with
  | .const constant ty => simp [vsubst, SourceTerm.toDB, termSubstitution]
  | .var name ty =>
      simp only [vsubst, SourceTerm.toDB, boundIndex]
      rw [termSubstitution_free]
      cases termReplacement entries ⟨name, ty⟩ <;> simp [SourceTerm.toDB, boundIndex]
  | .app function argument =>
      simp only [vsubst, SourceTerm.toDB, TermSubst.applyDB_app]
      rw [vsubst_toDB fresh entries function, vsubst_toDB fresh entries argument]
  | .abs name ty body =>
      rw [SourceTerm.toDB_abs, TermSubst.applyDB_abs, vsubst]
      simp only
      generalize keptEq : (entries.filter fun entry => !replaces ⟨name, ty⟩ entry) = kept
      have sameTypes (first second : List TermMaplet) :
          (termSubstitution first).types = (termSubstitution second).types := rfl
      have domain : (termSubstitution entries).types.apply ty = ty := by simp [termSubstitution]
      have others {other : SourceVar} (different : other ≠ ⟨name, ty⟩) :
          (termSubstitution kept).applyDB (.free other) =
            (termSubstitution entries).applyDB (.free other) := by
        rw [termSubstitution_free, termSubstitution_free, ← keptEq, termReplacement_kept different]
      rw [domain]
      split
      · rw [SourceTerm.toDB_abs, vsubst_toDB fresh _ body]
        refine congrArg _ (DBTerm.closeFreeAt_applyDB (sameTypes _ _) (fun _ => ?_)
          (fun other occurs different => ⟨?_, fun captured => ?_⟩) 0)
        · rw [termSubstitution_free, termReplacement,
            ite_eq_left ((sourceVarSame_eq_true_iff _ _).mpr rfl)]
          simp [CheckedSourceTerm.ofVariable, SourceTerm.toDB, boundIndex]
        · rw [← others different, termSubstitution_free, termSubstitution_free, termReplacement,
            ite_eq_right fun same => different ((sourceVarSame_eq_true_iff _ _).mp same).symm]
        · rw [← others different] at captured
          refine fresh (nominalFreeVariables (vsubst choose kept body)) ⟨name, ty⟩
            (mem_nominalFreeVariables.mpr ?_)
          rw [vsubst_toDB fresh kept body]
          exact (freeOccurrence_applyDB _ _).mpr ⟨other, occurs, captured⟩
      · next safe =>
        rw [SourceTerm.toDB_abs, vsubst_toDB fresh _ body]
        refine congrArg _ (DBTerm.closeFreeAt_applyDB (sameTypes _ _) (fun _ => ?_)
          (fun other occurs different => ⟨others different, ?_⟩) 0)
        · rw [termSubstitution_free, ← keptEq, termReplacement_kept_self]
          rfl
        · rw [← others different]
          exact not_freeOccurrence_of_captures (Bool.eq_false_iff.mpr safe) occurs different
termination_by sizeOf source

/-- After the test that HOL Light makes for all maplets, the result checks to
the substituted term. -/
theorem vsubst_checked (fresh : Fresh choose) {entries : List TermMaplet}
    (admitted : TermMapletsAdmissible entries) {source : SourceTerm} {term : CanonicalTerm}
    (checked : source.check = some term) :
    (vsubst choose entries source).check =
      some ((termSubstitution entries).applyChecked
        (termSubstitution_typeCorrect entries admitted) term) := by
  rw [SourceTerm.check_eq_some_iff] at checked ⊢
  simpa only [checked, TermSubst.applyChecked] using vsubst_toDB fresh entries source

/-! ## Types for type variables -/

/-- The number of nodes of a named term. -/
def size : SourceTerm → Nat
  | .const _ _ => 1
  | .var _ _ => 1
  | .app function argument => size function + size argument + 1
  | .abs _ _ body => size body + 1

/-- Renaming keeps the size. -/
theorem size_vsubst (entries : List TermMaplet)
    (renames : ∀ entry ∈ entries, ∃ new, entry.1 = .ofVariable new) (source : SourceTerm) :
    size (vsubst choose entries source) = size source := by
  match source with
  | .const _ _ => simp [vsubst, size]
  | .var name ty =>
      rw [vsubst]
      cases found : termReplacement entries ⟨name, ty⟩ with
      | none => rfl
      | some replacement =>
          obtain ⟨entry, member, rfl, _⟩ := mem_of_termReplacement found
          obtain ⟨new, equal⟩ := renames entry member
          simp only [equal]
          rfl
  | .app function argument =>
      simp only [vsubst, size, size_vsubst entries renames function,
        size_vsubst entries renames argument]
  | .abs name ty body =>
      have kept : ∀ entry ∈ entries.filter fun entry => !replaces ⟨name, ty⟩ entry,
          ∃ new, entry.1 = .ofVariable new :=
        fun entry member => renames entry (List.mem_filter.mp member).1
      rw [vsubst]
      simp only
      split
      · simp only [size]
        refine congrArg (· + 1) (size_vsubst _ (fun entry member => ?_) body)
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨_, rfl⟩
        · exact kept entry member
      · simp only [size, size_vsubst _ kept body]
termination_by sizeOf source

/-- A variable with its type instantiated. -/
def image (entries : List (Ty × Ty)) (sourceVar : SourceVar) : SourceVar :=
  ⟨sourceVar.name, typeAction entries sourceVar.ty⟩

/-- The innermost binder that becomes this variable. -/
def owner (entries : List (Ty × Ty)) (binders : List SourceVar) (target : SourceVar) :
    Option SourceVar :=
  binders.find? fun binder => sourceVarSame (image entries binder) target

variable (choose) in
/-- The new variable for a binder that caused a clash: its image is not the
image of a free variable of the body. -/
def renewed (entries : List (Ty × Ty)) (binder : SourceVar) (body : SourceTerm) : SourceVar :=
  ⟨choose ((nominalFreeVariables body).map (image entries)) (image entries binder), binder.ty⟩

variable (choose) in
/-- The body with the new variable. -/
def renewedBody (entries : List (Ty × Ty)) (binder : SourceVar) (body : SourceTerm) : SourceTerm :=
  let new := renewed choose entries binder body
  vsubst choose [(.ofVariable new, .var binder.name binder.ty)] body

theorem size_renewedBody (entries : List (Ty × Ty)) (binder : SourceVar) (body : SourceTerm) :
    size (renewedBody choose entries binder body) = size body :=
  size_vsubst _ (fun _ member =>
    ⟨renewed choose entries binder body, congrArg Prod.fst (List.mem_singleton.mp member)⟩) body

variable (choose) in
/-- HOL Light's instantiation of type variables. `binders` are the variables of
the binders that have been passed, the innermost first. The result is a term, or
the variable that clashes with one of them. -/
def inst (entries : List (Ty × Ty)) (binders : List SourceVar) (source : SourceTerm) :
    Except SourceVar SourceTerm :=
  match source with
  | .const constant ty => .ok (.const constant (typeAction entries ty))
  | .var name ty =>
      match owner entries binders (image entries ⟨name, ty⟩) with
      | none => .ok (.var name (typeAction entries ty))
      | some binder =>
          if sourceVarSame binder ⟨name, ty⟩ then .ok (.var name (typeAction entries ty))
          else .error (image entries ⟨name, ty⟩)
  | .app function argument =>
      match inst entries binders function, inst entries binders argument with
      | .ok function', .ok argument' => .ok (.app function' argument')
      | .error clash, _ => .error clash
      | .ok _, .error clash => .error clash
  | .abs name ty body =>
      match inst entries (⟨name, ty⟩ :: binders) body with
      | .ok body' => .ok (.abs name (typeAction entries ty) body')
      | .error clash =>
          if sourceVarSame clash (image entries ⟨name, ty⟩) then
            let new := renewed choose entries ⟨name, ty⟩ body
            match inst entries (new :: binders) (renewedBody choose entries ⟨name, ty⟩ body) with
            | .ok body' => .ok (.abs new.name (typeAction entries ty) body')
            | .error clash => .error clash
          else .error clash
termination_by size source
decreasing_by
  all_goals simp only [size, size_renewedBody]
  all_goals omega

theorem owner_cons (entries : List (Ty × Ty)) (binder : SourceVar) (binders : List SourceVar)
    {target : SourceVar} (different : image entries binder ≠ target) :
    owner entries (binder :: binders) target = owner entries binders target := by
  simp only [owner, List.find?_cons]
  rw [sourceVarSame_of_ne different]

theorem owner_cons_self (entries : List (Ty × Ty)) (binder : SourceVar) (binders : List SourceVar) :
    owner entries (binder :: binders) (image entries binder) = some binder := by
  simp only [owner, List.find?_cons]
  rw [show sourceVarSame (image entries binder) (image entries binder) = true from
    (sourceVarSame_eq_true_iff _ _).mpr rfl]

/-- Renaming the binder of the body, on nameless terms. -/
theorem renewedBody_toDB (fresh : Fresh choose) (entries : List (Ty × Ty)) (binder : SourceVar)
    (body : SourceTerm) :
    (renewedBody choose entries binder body).toDB [] =
      (TermSubst.mk .empty [(binder, .ofVariable (renewed choose entries binder body))]).applyDB
        (body.toDB []) :=
  vsubst_toDB fresh _ body

theorem renewed_not_free (fresh : Fresh choose) (entries : List (Ty × Ty)) (binder : SourceVar)
    {body : SourceTerm} {other : SourceVar} (occurs : DBTerm.FreeOccurrence other (body.toDB [])) :
    image entries other ≠ image entries (renewed choose entries binder body) := fun equal =>
  fresh ((nominalFreeVariables body).map (image entries)) (image entries binder)
    (List.mem_map.mpr ⟨other, mem_nominalFreeVariables.mpr occurs, equal⟩)

/-- Renaming the binder gives an α-equivalent abstraction. -/
theorem renewed_alphaEq (fresh : Fresh choose) (entries : List (Ty × Ty)) (name : Name) (ty : Ty)
    (body : SourceTerm) :
    (SourceTerm.abs (renewed choose entries ⟨name, ty⟩ body).name ty
      (renewedBody choose entries ⟨name, ty⟩ body)).AlphaEq (.abs name ty body) :=
  SourceTerm.alphaEq_abs_of_rename
    (fun occurs => (renewed_not_free fresh entries ⟨name, ty⟩ occurs rfl).elim)
    (renewedBody_toDB fresh entries ⟨name, ty⟩ body)

/-- A variable of the renamed body that clashes with one of the binders is a
variable of the body before, and it clashes with an earlier binder. -/
theorem clash_of_renewed (fresh : Fresh choose) {entries : List (Ty × Ty)}
    {binder other found : SourceVar} {binders : List SourceVar} {body : SourceTerm}
    (occurs : DBTerm.FreeOccurrence other ((renewedBody choose entries binder body).toDB []))
    (owned : owner entries (renewed choose entries binder body :: binders) (image entries other) =
      some found) (different : found ≠ other) :
    image entries other ≠ image entries (renewed choose entries binder body) ∧
      DBTerm.FreeOccurrence other (body.toDB []) ∧ other ≠ binder ∧
        owner entries binders (image entries other) = some found := by
  rw [renewedBody_toDB fresh] at occurs
  obtain ⟨origin, inner, occurs⟩ := (freeOccurrence_applyDB _ _).mp occurs
  have origins : other = renewed choose entries binder body ∨ other = origin ∧ other ≠ binder := by
    have action := termSubstitution_free
      [(.ofVariable (renewed choose entries binder body), .var binder.name binder.ty)] origin
    rw [show termSubstitution
      [(.ofVariable (renewed choose entries binder body), .var binder.name binder.ty)] =
        TermSubst.mk .empty [(binder, .ofVariable (renewed choose entries binder body))] from rfl]
      at action
    rw [action, termReplacement, termReplacement] at occurs
    split at occurs
    · left
      simp only [Option.elim, CheckedSourceTerm.ofVariable, SourceTerm.toDB, boundIndex] at occurs
      cases occurs
      rfl
    · next unchanged =>
      right
      cases occurs
      exact ⟨rfl, fun same => unchanged ((sourceVarSame_eq_true_iff _ _).mpr same.symm)⟩
  have distinct : image entries other ≠ image entries (renewed choose entries binder body) := by
    intro equal
    rcases origins with same | ⟨rfl, _⟩
    · rw [equal, owner_cons_self] at owned
      exact different ((Option.some.inj owned).symm.trans same.symm)
    · exact renewed_not_free fresh entries binder inner equal
  rcases origins with same | ⟨rfl, notBinder⟩
  · exact (distinct (congrArg _ same)).elim
  · exact ⟨distinct, inner, notBinder, by rwa [owner_cons _ _ _ (Ne.symm distinct)] at owned⟩

/-- **A clash is with a binder that has been passed**: a free variable of the
term becomes the clashing variable, and so does a binder that is not the
variable itself. -/
theorem inst_error (fresh : Fresh choose) {entries : List (Ty × Ty)} {binders : List SourceVar}
    {source : SourceTerm} {clash : SourceVar}
    (stopped : inst choose entries binders source = .error clash) :
    ∃ sourceVar binder, DBTerm.FreeOccurrence sourceVar (source.toDB []) ∧
      image entries sourceVar = clash ∧ owner entries binders clash = some binder ∧
        binder ≠ sourceVar := by
  match source with
  | .const _ _ => rw [inst] at stopped; cases stopped
  | .var name ty =>
      rw [inst] at stopped
      split at stopped
      · cases stopped
      · next binder owned =>
        split at stopped
        · cases stopped
        · next different =>
          cases stopped
          refine ⟨⟨name, ty⟩, binder, ?_, rfl, owned,
            fun same => different ((sourceVarSame_eq_true_iff _ _).mpr same)⟩
          simp only [SourceTerm.toDB, boundIndex]
          exact .here
  | .app function argument =>
      rw [inst] at stopped
      split at stopped
      · cases stopped
      · next failed =>
        cases stopped
        obtain ⟨sourceVar, binder, occurs, rest⟩ := inst_error fresh failed
        exact ⟨sourceVar, binder, by rw [SourceTerm.toDB]; exact .appFunction occurs, rest⟩
      · next failed =>
        cases stopped
        obtain ⟨sourceVar, binder, occurs, rest⟩ := inst_error fresh failed
        exact ⟨sourceVar, binder, by rw [SourceTerm.toDB]; exact .appArgument occurs, rest⟩
  | .abs name ty body =>
      have below {sourceVar : SourceVar} (occurs : DBTerm.FreeOccurrence sourceVar (body.toDB []))
          (different : sourceVar ≠ ⟨name, ty⟩) :
          DBTerm.FreeOccurrence sourceVar ((SourceTerm.abs name ty body).toDB []) := by
        rw [SourceTerm.toDB_abs]
        exact .absBody ((freeOccurrence_closeFreeAt _ _).mpr ⟨occurs, different⟩)
      rw [inst] at stopped
      split at stopped
      · cases stopped
      · next failed =>
        split at stopped
        · simp only at stopped
          split at stopped
          · cases stopped
          · next second =>
            cases stopped
            obtain ⟨sourceVar, binder, occurs, rfl, owned, different⟩ := inst_error fresh second
            obtain ⟨_, inner, notBinder, earlier⟩ := clash_of_renewed fresh occurs owned different
            exact ⟨sourceVar, binder, below inner notBinder, rfl, earlier, different⟩
        · next other =>
          cases stopped
          obtain ⟨sourceVar, binder, occurs, rfl, owned, different⟩ := inst_error fresh failed
          have distinct : image entries sourceVar ≠ image entries ⟨name, ty⟩ :=
            fun same => other ((sourceVarSame_eq_true_iff _ _).mpr same)
          exact ⟨sourceVar, binder, below occurs fun same => distinct (congrArg _ same), rfl,
            by rwa [owner_cons _ _ _ (Ne.symm distinct)] at owned, different⟩
termination_by size source
decreasing_by
  all_goals simp only [size, size_renewedBody]
  all_goals omega

/-- Started at the top, `inst` returns a term. -/
theorem inst_nil (fresh : Fresh choose) (entries : List (Ty × Ty)) (source : SourceTerm) :
    ∃ target, inst choose entries [] source = .ok target := by
  cases result : inst choose entries [] source with
  | ok target => exact ⟨target, rfl⟩
  | error clash =>
      obtain ⟨_, _, _, _, owned, _⟩ := inst_error fresh result
      cases owned

/-- A variable that clashes with no binder keeps its place. -/
theorem boundIndex_image (entries : List (Ty × Ty)) (sourceVar : SourceVar) :
    ∀ binders : List SourceVar, (∀ binder,
        owner entries binders (image entries sourceVar) = some binder → binder = sourceVar) →
      boundIndex (image entries sourceVar) (binders.map (image entries)) =
        boundIndex sourceVar binders
  | [], _ => rfl
  | binder :: binders, unclashed => by
      by_cases same : image entries binder = image entries sourceVar
      · have equal : binder = sourceVar := unclashed binder (by rw [← same, owner_cons_self])
        subst equal
        simp [boundIndex]
      · have different : binder ≠ sourceVar := fun equal => same (congrArg _ equal)
        simp only [List.map_cons, boundIndex, sourceVarSame_of_ne (Ne.symm same),
          sourceVarSame_of_ne (Ne.symm different)]
        rw [boundIndex_image entries sourceVar binders fun other owned =>
          unclashed other (by rwa [owner_cons _ _ _ same])]

/-- **`inst` with fresh names is type substitution.** -/
theorem inst_toDB (fresh : Fresh choose) {entries : List (Ty × Ty)} {binders : List SourceVar}
    {source target : SourceTerm} (instantiated : inst choose entries binders source = .ok target) :
    target.toDB (binders.map (image entries)) =
      (typeOnlySubstitution entries).raw.applyDB (source.toDB binders) := by
  have type (ty : Ty) : (typeOnlySubstitution entries).raw.types.apply ty = typeAction entries ty :=
    apply_type entries ty
  match source with
  | .const _ _ =>
      rw [inst] at instantiated
      cases instantiated
      simp [SourceTerm.toDB, type]
  | .var name ty =>
      have atVariable (unclashed : ∀ binder,
          owner entries binders (image entries ⟨name, ty⟩) = some binder → binder = ⟨name, ty⟩) :
          (SourceTerm.var name (typeAction entries ty)).toDB (binders.map (image entries)) =
            (typeOnlySubstitution entries).raw.applyDB ((SourceTerm.var name ty).toDB binders) := by
        simp only [SourceTerm.toDB]
        rw [show (⟨name, typeAction entries ty⟩ : SourceVar) = image entries ⟨name, ty⟩ from rfl,
          boundIndex_image entries ⟨name, ty⟩ binders unclashed]
        cases boundIndex (⟨name, ty⟩ : SourceVar) binders with
        | some _ => simp
        | none =>
            rw [TermSubst.applyDB_free_of_lookup_none _ _ rfl]
            exact congrArg DBTerm.free (congrArg (Var.mk name) (type ty).symm)
      rw [inst] at instantiated
      split at instantiated
      · next unowned =>
        cases instantiated
        exact atVariable fun binder owned => by rw [unowned] at owned; cases owned
      · next binder owned =>
        split at instantiated
        · next same =>
          cases instantiated
          exact atVariable fun other owned' => by
            rw [owned] at owned'
            exact (Option.some.inj owned').symm.trans ((sourceVarSame_eq_true_iff _ _).mp same)
        · cases instantiated
  | .app function argument =>
      rw [inst] at instantiated
      split at instantiated
      · next first second =>
        cases instantiated
        simp only [SourceTerm.toDB, TermSubst.applyDB_app, inst_toDB fresh first,
          inst_toDB fresh second]
      · cases instantiated
      · cases instantiated
  | .abs name ty body =>
      rw [inst] at instantiated
      split at instantiated
      · next below =>
        cases instantiated
        have ih := inst_toDB fresh below
        simp only [SourceTerm.toDB, TermSubst.applyDB_abs, type]
        exact congrArg _ ih
      · split at instantiated
        · simp only at instantiated
          split at instantiated
          · next below =>
            cases instantiated
            have ih := inst_toDB fresh below
            rw [← (renewed_alphaEq fresh entries name ty body).toDB_eq binders]
            simp only [SourceTerm.toDB, TermSubst.applyDB_abs, type]
            exact congrArg _ ih
          · cases instantiated
        · cases instantiated
termination_by size source
decreasing_by
  all_goals simp only [size, size_renewedBody]
  all_goals omega

theorem inst_checked (fresh : Fresh choose) {entries : List (Ty × Ty)} {source target : SourceTerm}
    (instantiated : inst choose entries [] source = .ok target) {term : CanonicalTerm}
    (checked : source.check = some term) :
    target.check = some ((typeOnlySubstitution entries).apply term) := by
  rw [SourceTerm.check_eq_some_iff] at checked ⊢
  have done := inst_toDB fresh instantiated
  rw [List.map_nil] at done
  simpa only [checked, TypeCorrectTermSubstitution.apply, TermSubst.applyChecked] using done

/-- **The recursion equation of the source**: after a clash with its own binder
the renamed abstraction is instantiated from the beginning. The second attempt
does not clash with the new binder. -/
theorem inst_abs (fresh : Fresh choose) (entries : List (Ty × Ty)) (binders : List SourceVar)
    (name : Name) (ty : Ty) (body : SourceTerm) :
    inst choose entries binders (.abs name ty body) =
      match inst choose entries (⟨name, ty⟩ :: binders) body with
      | .ok body' => .ok (.abs name (typeAction entries ty) body')
      | .error clash =>
          if sourceVarSame clash (image entries ⟨name, ty⟩) then
            inst choose entries binders (.abs (renewed choose entries ⟨name, ty⟩ body).name ty
              (renewedBody choose entries ⟨name, ty⟩ body))
          else .error clash := by
  rw [inst]
  split
  · rfl
  · split
    · simp only
      generalize newEq : (renewed choose entries ⟨name, ty⟩ body).name = new
      have whole : renewed choose entries ⟨name, ty⟩ body = ⟨new, ty⟩ := by rw [← newEq]; rfl
      rw [inst.eq_def choose entries binders (.abs new _ _), whole]
      simp only
      cases second : inst choose entries (⟨new, ty⟩ :: binders)
          (renewedBody choose entries ⟨name, ty⟩ body) with
      | ok _ => rfl
      | error clash =>
          obtain ⟨sourceVar, binder, occurs, rfl, owned, different⟩ := inst_error fresh second
          rw [← whole] at owned
          have apart := sourceVarSame_of_ne (clash_of_renewed fresh occurs owned different).1
          rw [whole] at apart
          simp [apart]
    · rfl

/-! ## Terms that stay as they are -/

theorem replaces_eq_false {entries : List TermMaplet} {sourceVar : SourceVar}
    (unreplaced : termReplacement entries sourceVar = none) {entry : TermMaplet}
    (member : entry ∈ entries) : replaces sourceVar entry = false := by
  induction entries with
  | nil => cases member
  | cons first rest ih =>
      rcases first with ⟨replacement, key⟩
      cases key with
      | var name ty =>
          simp only [termReplacement] at unreplaced
          split at unreplaced
          · cases unreplaced
          · next different =>
            rcases List.mem_cons.mp member with rfl | later
            · exact Bool.eq_false_iff.mpr different
            · exact ih unreplaced later
      | const | app | abs =>
          simp only [termReplacement] at unreplaced
          rcases List.mem_cons.mp member with rfl | later
          · rfl
          · exact ih unreplaced later

/-- If no free variable of the term is replaced, `vsubst` returns the term as it
is: no binder is renamed. A kernel may therefore skip such a term. -/
theorem vsubst_untouched (entries : List TermMaplet) (source : SourceTerm)
    (unreplaced : ∀ sourceVar ∈ nominalFreeVariables source,
      termReplacement entries sourceVar = none) :
    vsubst choose entries source = source := by
  match source with
  | .const constant ty => rw [vsubst]
  | .var name ty => rw [vsubst, unreplaced _ (by simp [nominalFreeVariables])]
  | .app function argument =>
      rw [vsubst,
        vsubst_untouched entries function
          fun v member => unreplaced v (by simp [nominalFreeVariables, member]),
        vsubst_untouched entries argument
          fun v member => unreplaced v (by simp [nominalFreeVariables, member])]
  | .abs name ty body =>
      have kept : ∀ sourceVar ∈ nominalFreeVariables body,
          termReplacement (entries.filter fun entry => !replaces ⟨name, ty⟩ entry) sourceVar =
            none := by
        intro sourceVar member
        by_cases same : sourceVar = ⟨name, ty⟩
        · subst same
          exact termReplacement_kept_self ..
        · rw [termReplacement_kept same]
          exact unreplaced sourceVar
            (by simp [nominalFreeVariables, member, sourceVarSame_of_ne same])
      have safe : captures (entries.filter fun entry => !replaces ⟨name, ty⟩ entry) ⟨name, ty⟩
          body = false := by
        simp only [captures, List.any_eq_false, Bool.and_eq_true, List.any_eq_true, not_and,
          not_exists]
        intro entry member _ other free
        simp [replaces_eq_false (kept other free) member]
      rw [vsubst]
      simp only [safe, Bool.false_eq_true, ite_false]
      rw [vsubst_untouched _ body kept]
termination_by sizeOf source

/-- A property of every type that is written in a term. -/
def EveryType (property : Ty → Prop) : SourceTerm → Prop
  | .const _ ty => property ty
  | .var _ ty => property ty
  | .app function argument => EveryType property function ∧ EveryType property argument
  | .abs _ ty body => property ty ∧ EveryType property body

/-- If no type of the term is changed, `inst` returns the term as it is, unless a
free variable clashes with a binder that has been passed. -/
theorem inst_untouched {entries : List (Ty × Ty)} (binders : List SourceVar) (source : SourceTerm)
    (same : EveryType (fun ty => typeAction entries ty = ty) source)
    (free : ∀ sourceVar ∈ nominalFreeVariables source, ∀ binder,
      owner entries binders sourceVar = some binder → binder = sourceVar) :
    inst choose entries binders source = .ok source := by
  match source with
  | .const constant ty =>
      rw [EveryType] at same
      rw [inst, same]
  | .var name ty =>
      rw [EveryType] at same
      have unchanged : image entries ⟨name, ty⟩ = ⟨name, ty⟩ := by rw [image, same]
      rw [inst, unchanged]
      split
      · rw [same]
      · next binder found =>
        rw [free _ (by simp [nominalFreeVariables]) _ found,
          ite_eq_left ((sourceVarSame_eq_true_iff _ _).mpr rfl), same]
  | .app function argument =>
      rw [EveryType] at same
      rw [inst,
        inst_untouched binders function same.1
          fun v member => free v (by simp [nominalFreeVariables, member]),
        inst_untouched binders argument same.2
          fun v member => free v (by simp [nominalFreeVariables, member])]
  | .abs name ty body =>
      rw [EveryType] at same
      have unchanged : image entries ⟨name, ty⟩ = ⟨name, ty⟩ := by rw [image, same.1]
      have below : inst choose entries (⟨name, ty⟩ :: binders) body = .ok body := by
        refine inst_untouched _ body same.2 fun sourceVar member binder found => ?_
        rw [owner, List.find?_cons, unchanged] at found
        by_cases first : sourceVar = ⟨name, ty⟩
        · subst first
          rw [(sourceVarSame_eq_true_iff _ _).mpr rfl] at found
          exact (Option.some.inj found).symm
        · rw [sourceVarSame_of_ne (Ne.symm first)] at found
          exact free sourceVar
            (by simp [nominalFreeVariables, member, sourceVarSame_of_ne first]) binder found
      rw [inst, below]
      simp only [same.1]
termination_by sizeOf source

/-- At the top no binder has been passed, and the types decide. -/
theorem inst_untouched_top {entries : List (Ty × Ty)} (source : SourceTerm)
    (same : EveryType (fun ty => typeAction entries ty = ty) source) :
    inst choose entries [] source = .ok source :=
  inst_untouched [] source same fun _ _ _ found => by simp [owner] at found

namespace Controls

open SourceSubstitution.Controls

/-- `y` for `x` in `λy. x`: the binder is renamed, whatever fresh name is chosen. -/
theorem capture_renamed (fresh : Fresh choose) :
    (vsubst choose captureEntries captureSource).AlphaEq captureSafe := by
  rw [SourceTerm.alphaEq_iff_toDB_eq, vsubst_toDB fresh]
  exact capture_safe_substitution.toDB.symm

/-- HOL Light's result is `λy'. y`. -/
theorem capture_primed :
    vsubst variant captureEntries captureSource =
      .abs (.global "y'") Ty.bool (.var (.global "y") Ty.bool) := by
  have one : variant [⟨.global "y", Ty.bool⟩] ⟨.global "y", Ty.bool⟩ = .global "y'" := by
    have count : Nat.find (exists_primed [⟨.global "y", Ty.bool⟩] ⟨.global "y", Ty.bool⟩) = 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨by simp [primed, Name.global, sourceVarSame], fun smaller below => ?_⟩
      obtain rfl : smaller = 0 := by omega
      simp [primed, Name.global, sourceVarSame]
    rw [variant, count]
    rfl
  simp [captureSource, captureEntries, vsubst, captures, replaces, nominalFreeVariables,
    termReplacement, checkedBool, CheckedSourceTerm.ofVariable, sourceVarSame,
    Name.global] at one ⊢
  exact one

/-- A choice that keeps the name gives `λy. y`: the replacement is captured. -/
theorem kept_name_captures :
    vsubst (fun _ sourceVar => sourceVar.name) captureEntries captureSource = captureWrong ∧
      ¬ captureWrong.AlphaEq captureSafe := by
  constructor
  · simp [captureSource, captureEntries, captureWrong, vsubst, captures, replaces,
      nominalFreeVariables, termReplacement, checkedBool, CheckedSourceTerm.ofVariable,
      sourceVarSame, Name.global]
  · rw [SourceTerm.alphaEq_iff_toDB_eq]
    simp [captureWrong, captureSafe, SourceTerm.toDB, boundIndex, sourceVarSame, Name.global]

/-- `B` for the type variable `A` in `λ(x : A). (x : B)`: the body clashes with
the binder. -/
theorem body_clashes :
    inst choose identifyTypes [⟨.global "x", .var alpha⟩] (.var (.global "x") (.var beta)) =
      .error ⟨.global "x", .var beta⟩ := by
  simp [inst, owner, image, identifyTypes, typeAction, variableType, sourceVarSame, alpha, beta,
    Name.global, Ty.same]

/-- The types alone do not decide below a binder: no type of `x : B` is changed,
but the binder `x : A` becomes `x : B`. -/
theorem untouched_types_clash :
    EveryType (fun ty => typeAction identifyTypes ty = ty) (.var (.global "x") (.var beta)) ∧
      inst choose identifyTypes [⟨.global "x", .var alpha⟩] (.var (.global "x") (.var beta)) =
        .error ⟨.global "x", .var beta⟩ :=
  ⟨by simp [EveryType, identifyTypes, typeAction, variableType, alpha, beta, Name.global],
    body_clashes⟩

/-- The abstraction as a whole is instantiated, with a new binder. -/
theorem collision_renamed (fresh : Fresh choose) :
    ∃ target, inst choose identifyTypes [] collisionSource = .ok target ∧
      target.AlphaEq collisionSafe := by
  obtain ⟨target, done⟩ := inst_nil fresh identifyTypes collisionSource
  refine ⟨target, done, ?_⟩
  rw [SourceTerm.alphaEq_iff_toDB_eq]
  exact (inst_toDB fresh done).trans collision_safe_instantiation.toDB.symm

end Controls

end Mettapedia.Languages.HOLLight.SubstitutionProcedure
