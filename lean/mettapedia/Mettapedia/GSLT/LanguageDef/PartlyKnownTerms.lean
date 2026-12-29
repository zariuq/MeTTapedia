module

public import Mettapedia.GSLT.LanguageDef.CompiledTwoSidedHeadProgram
public import Mettapedia.Logic.LP.UnificationIdempotence

/-!
# Terms that are known in part

A term of which some parts were not looked at is a template: its slots stand for the parts. This
module matches such templates with the head of a clause, compares them, and builds new ones from
them. Each of these gives an answer that is right whatever the parts are, or it declines.

An answer is an `Option (Option E)`: `none` declines, `some none` says no, and `some (some e)` says
yes, and `e` is what is known then.

## What is proved

* `agree_yes`, `agree_no`: templates that are found to be the same, or to be different, are so for
  all values of the parts.
* `matchWith_yes`: if a template `p` over the variables of a clause was matched with a value `a`,
  then what is known afterwards is what was known before, and that `p` is `a`; nothing else.
* `matchWith_no`: if it does not match, then `p` is not `a`, whatever the parts are, and whatever
  values the variables have of which nothing is known.
* `build_right`: what is built from known variables has the right value.
* `closed_right`, `constant_right`: a template without parts is a term without variables, and the
  other way round.
* `instantiate_asTemplate`: a term may be read with its variables as the parts that are not known.
* `placesOf`: how the arguments of a call are read. A variable that occurs only once in the call,
  and is an argument itself, is a place for a result; the other variables are the parts.
  `resultVars_nodup`, `resultVars_apart`, `placesOf_used`: no two places are the same, none occurs in
  an input, and every part does.

## What is not covered

To decline is always right, and these functions decline more often than they would have to: a
template is matched from left to right, and the first part that would have to be looked at ends it,
even if there is a clash further on. When a declined comparison could have been decided is the
question whether two templates can be unified.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.PartlyKnownTerms

open Mettapedia.Logic.LP
open CompiledTwoSidedHeadProgram

universe r

/-! ## One after the other -/

section InTurn

variable {E : Type}

/-- **One after the other**, up to the first that does not say yes. -/
def inTurn : List (E → Option (Option E)) → E → Option (Option E)
  | [], e => some (some e)
  | f :: fs, e =>
      match f e with
      | some (some e') => inTurn fs e'
      | other => other

/-- If each of them adds one condition to what holds, all of them add all conditions. -/
theorem inTurn_yes {a : ℕ} {f : Fin a → E → Option (Option E)} {Holds : E → Prop}
    {Adds : Fin a → Prop}
    (each : ∀ i e e', f i e = some (some e') → (Holds e' ↔ Holds e ∧ Adds i)) {e e' : E}
    (all : inTurn (List.ofFn f) e = some (some e')) : Holds e' ↔ Holds e ∧ ∀ i, Adds i := by
  induction a generalizing e with
  | zero =>
      rw [List.ofFn_zero] at all
      obtain rfl := Option.some.inj (Option.some.inj all)
      exact ⟨fun holds => ⟨holds, nofun⟩, And.left⟩
  | succ a ih =>
      rw [List.ofFn_succ, inTurn] at all
      split at all
      · next e₁ first =>
          rw [ih (fun i => each i.succ) all, each 0 _ _ first, Fin.forall_fin_succ, and_assoc]
      · next other => exact absurd all (other e')

/-- If one of them says no, one of the conditions is excluded. -/
theorem inTurn_no {a : ℕ} {f : Fin a → E → Option (Option E)} {Holds : E → Prop}
    {Adds : Fin a → Prop}
    (each : ∀ i e e', f i e = some (some e') → (Holds e' ↔ Holds e ∧ Adds i))
    (excluded : ∀ i e, f i e = some none → Holds e → ¬ Adds i) {e : E}
    (all : inTurn (List.ofFn f) e = some none) (holds : Holds e) : ¬ ∀ i, Adds i := by
  induction a generalizing e with
  | zero =>
      rw [List.ofFn_zero] at all
      cases Option.some.inj all
  | succ a ih =>
      intro adds
      rw [List.ofFn_succ, inTurn] at all
      split at all
      · next e₁ first =>
          exact ih (fun i => each i.succ) (fun i => excluded i.succ) all
            ((each 0 _ _ first).mpr ⟨holds, adds 0⟩) fun i => adds i.succ
      · exact excluded 0 e all holds (adds 0)

end InTurn

/-! ## Two templates over the same parts -/

section Agree

variable {σ : LPSignature.{0, 0, r, 0}} [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
  {Slot : Type} [DecidableEq Slot]

/-- **Do two templates have the same value?** Yes, or no, whatever the parts are; or it depends on
them. -/
def agree : HeadPattern σ Slot → HeadPattern σ Slot → Unit → Option (Option Unit)
  | .var i, b, _ =>
      match b with
      | .var j => if i = j then some (some ()) else none
      | _ => none
  | .const c, b, _ =>
      match b with
      | .const c' => if c = c' then some (some ()) else some none
      | .app _ _ => some none
      | .var _ => none
  | .app f ts, b, _ =>
      match b with
      | .app g us =>
          if same : g = f then
            inTurn (List.ofFn fun i =>
              agree (ts i) (us (Fin.cast (congrArg σ.functionArity same.symm) i))) ()
          else some none
      | .const _ => some none
      | .var _ => none

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] [DecidableEq Slot] in
theorem instantiate_app_eq {Var : Type} {frame : Slot → Term σ} {frame' : Var → Term σ}
    {f : σ.functionSymbols} {ts : Fin (σ.functionArity f) → HeadPattern σ Var}
    {us : Fin (σ.functionArity f) → HeadPattern σ Slot} :
    instantiate frame' (.app (σ := slotSignature σ Var) f ts) =
        instantiate frame (.app (σ := slotSignature σ Slot) f us) ↔
      ∀ i, instantiate frame' (ts i) = instantiate frame (us i) := by
  simp only [instantiate, Term.app.injEq, heq_eq_eq, true_and]
  exact funext_iff

/-- **They are the same**, and so they have the same value. -/
theorem agree_yes {a b : HeadPattern σ Slot} (same : agree a b () = some (some ()))
    (frame : Slot → Term σ) : instantiate frame a = instantiate frame b := by
  induction a generalizing b with
  | var i =>
      cases b with
      | var j =>
          simp only [agree] at same
          split at same
          · next equal => rw [equal]
          · cases same
      | _ => cases same
  | const c =>
      cases b with
      | const c' =>
          simp only [agree] at same
          split at same
          · next equal => rw [equal]
          · cases same
      | _ => cases same
  | app f ts ih =>
      cases b with
      | app g us =>
          simp only [agree] at same
          split at same
          · next equal =>
              subst equal
              refine instantiate_app_eq.mpr ?_
              exact ((inTurn_yes (Holds := fun _ => True)
                (Adds := fun i => instantiate frame (ts i) = instantiate frame (us i))
                (fun i _ _ one => ⟨fun _ => ⟨trivial, ih i one⟩, fun _ => trivial⟩) same).mp
                  trivial).2
          · cases same
      | _ => cases same

/-- **They are different**, whatever the parts are. -/
theorem agree_no {a b : HeadPattern σ Slot} (different : agree a b () = some none)
    (frame : Slot → Term σ) : instantiate frame a ≠ instantiate frame b := by
  induction a generalizing b with
  | var i =>
      cases b with
      | var j =>
          simp only [agree] at different
          split at different <;> cases different
      | _ => cases different
  | const c =>
      cases b with
      | const c' =>
          simp only [agree] at different
          split at different
          · cases different
          · next unequal => exact fun same => unequal (Term.const.inj (σ := σ) same)
      | app g us => exact fun same => by cases same
      | var j => cases different
  | app f ts ih =>
      cases b with
      | app g us =>
          simp only [agree] at different
          split at different
          · next equal =>
              subst equal
              intro same
              exact inTurn_no (Holds := fun _ => True)
                (Adds := fun i => instantiate frame (ts i) = instantiate frame (us i))
                (fun i _ _ one => ⟨fun _ => ⟨trivial, agree_yes one frame⟩, fun _ => trivial⟩)
                (fun i _ one _ => ih i one) different trivial (instantiate_app_eq.mp same)
          · next unequal => exact fun same => unequal (Term.app.inj same).1.symm
      | const c' => exact fun same => by cases same
      | var j => cases different

end Agree

/-! ## Matching with a head, and building -/

section Match

variable {σ : LPSignature.{0, 0, r, 0}} [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
  {Var Slot : Type} [DecidableEq Var] [DecidableEq Slot]

/-- Values of the variables that agree with what is known of them, if the parts are those of
`frame`. -/
def Fit (env : Var → Option (HeadPattern σ Slot)) (frame : Slot → Term σ) (f : Var → Term σ) :
    Prop := ∀ x p, env x = some p → f x = instantiate frame p

/-- **Match a template over the variables of a clause with a value.** A variable of which nothing is
known takes the value that it meets; one that is known is compared. -/
def matchWith : HeadPattern σ Var → HeadPattern σ Slot → (Var → Option (HeadPattern σ Slot)) →
    Option (Option (Var → Option (HeadPattern σ Slot)))
  | .var x, a, env =>
      match env x with
      | none => some (some (Function.update env x (some a)))
      | some b => (agree b a ()).map (Option.map fun _ => env)
  | .const c, a, env =>
      match a with
      | .const c' => if c = c' then some (some env) else some none
      | .app _ _ => some none
      | .var _ => none
  | .app f ts, a, env =>
      match a with
      | .app g us =>
          if same : g = f then
            inTurn (List.ofFn fun i =>
              matchWith (ts i) (us (Fin.cast (congrArg σ.functionArity same.symm) i))) env
          else some none
      | .const _ => some none
      | .var _ => none

/-- **After a match exactly this is known**: what was known, and that the template has the value. -/
theorem matchWith_yes {p : HeadPattern σ Var} {a : HeadPattern σ Slot}
    {env env' : Var → Option (HeadPattern σ Slot)} (matched : matchWith p a env = some (some env'))
    (frame : Slot → Term σ) (f : Var → Term σ) :
    Fit env' frame f ↔ Fit env frame f ∧ instantiate f p = instantiate frame a := by
  induction p generalizing a env env' with
  | var x =>
      simp only [matchWith] at matched
      cases known : env x with
      | none =>
          rw [known] at matched
          obtain rfl := Option.some.inj (Option.some.inj matched)
          constructor
          · intro fits
            refine ⟨fun y p same => fits y p ?_, fits x a (Function.update_self ..)⟩
            have other : y ≠ x := fun equal => by
              rw [equal, known] at same
              cases same
            rwa [Function.update_of_ne other]
          · rintro ⟨fits, here⟩ y p same
            by_cases equal : y = x
            · subst equal
              rw [Function.update_self] at same
              exact Option.some.inj same ▸ here
            · rw [Function.update_of_ne equal] at same
              exact fits y p same
      | some b =>
          rw [known] at matched
          obtain ⟨answer, agrees, yes⟩ := Option.map_eq_some_iff.mp matched
          obtain ⟨⟨⟩, rfl, rfl⟩ := Option.map_eq_some_iff.mp yes
          exact ⟨fun fits => ⟨fits, (fits x b known).trans (agree_yes agrees frame)⟩, And.left⟩
  | const c =>
      cases a with
      | const c' =>
          simp only [matchWith] at matched
          split at matched
          · next equal =>
              obtain rfl := Option.some.inj (Option.some.inj matched)
              exact ⟨fun fits => ⟨fits, by rw [equal]; rfl⟩, And.left⟩
          · cases matched
      | _ => cases matched
  | app g ts ih =>
      cases a with
      | app h us =>
          simp only [matchWith] at matched
          split at matched
          · next equal =>
              subst equal
              rw [instantiate_app_eq]
              exact inTurn_yes (Holds := fun env => Fit env frame f)
                (Adds := fun i => instantiate f (ts i) = instantiate frame (us i))
                (fun i _ _ one => ih i one) matched
          · cases matched
      | _ => cases matched

/-- **If it does not match, the template does not have the value**, whatever the parts are and
whatever the variables are of which nothing is known. -/
theorem matchWith_no {p : HeadPattern σ Var} {a : HeadPattern σ Slot}
    {env : Var → Option (HeadPattern σ Slot)} (matched : matchWith p a env = some none)
    {frame : Slot → Term σ} {f : Var → Term σ} (fits : Fit env frame f) :
    instantiate f p ≠ instantiate frame a := by
  induction p generalizing a env with
  | var x =>
      simp only [matchWith] at matched
      cases known : env x with
      | none =>
          rw [known] at matched
          cases Option.some.inj matched
      | some b =>
          rw [known] at matched
          obtain ⟨answer, agrees, no⟩ := Option.map_eq_some_iff.mp matched
          obtain rfl := Option.map_eq_none_iff.mp no
          exact fun same => agree_no agrees frame ((fits x b known).symm.trans same)
  | const c =>
      cases a with
      | const c' =>
          simp only [matchWith] at matched
          split at matched
          · cases Option.some.inj matched
          · next unequal => exact fun same => unequal (Term.const.inj (σ := σ) same)
      | app h us => exact fun same => by cases same
      | var j => cases matched
  | app g ts ih =>
      cases a with
      | app h us =>
          simp only [matchWith] at matched
          split at matched
          · next equal =>
              subst equal
              intro same
              exact inTurn_no (Holds := fun env => Fit env frame f)
                (Adds := fun i => instantiate f (ts i) = instantiate frame (us i))
                (fun i _ _ one => matchWith_yes one frame f) (fun i _ one fits => ih i one fits)
                matched fits (instantiate_app_eq.mp same)
          · next unequal => exact fun same => unequal (Term.app.inj same).1.symm
      | const c' => exact fun same => by cases same
      | var j => cases matched

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] [DecidableEq Var]
  [DecidableEq Slot] in
/-- **Build a value from known variables.** It is `none` if one of them is not known. -/
def build : HeadPattern σ Var → (Var → Option (HeadPattern σ Slot)) → Option (HeadPattern σ Slot)
  | .var x, env => env x
  | .const c, _ => some (.const c)
  | .app f ts, env =>
      if all : ∀ i, (build (ts i) env).isSome then
        some (.app f fun i => (build (ts i) env).get (all i))
      else none

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] [DecidableEq Var]
  [DecidableEq Slot] in
/-- What was built has the value of the template. -/
theorem build_right {p : HeadPattern σ Var} {a : HeadPattern σ Slot}
    {env : Var → Option (HeadPattern σ Slot)} (built : build p env = some a) {frame : Slot → Term σ}
    {f : Var → Term σ} (fits : Fit env frame f) : instantiate f p = instantiate frame a := by
  induction p generalizing a with
  | var x => exact fits x a built
  | const c =>
      obtain rfl := Option.some.inj built
      rfl
  | app g ts ih =>
      simp only [build] at built
      split at built
      · next all =>
          obtain rfl := Option.some.inj built
          exact instantiate_app_eq.mpr fun i => ih i (Option.some_get (all i)).symm
      · cases built

end Match

/-! ## Closed templates are closed terms -/

section Closed

variable {σ : LPSignature.{0, 0, r, 0}} {Slot : Type}

/-- The term that a template is, if it has no parts. -/
def closed : HeadPattern σ Slot → Option (Term σ)
  | .var _ => none
  | .const c => some (.const c)
  | .app f ts =>
      if all : ∀ i, (closed (ts i)).isSome then some (.app f fun i => (closed (ts i)).get (all i))
      else none

theorem closed_right {p : HeadPattern σ Slot} {t : Term σ} (is : closed p = some t)
    (frame : Slot → Term σ) : instantiate frame p = t := by
  induction p generalizing t with
  | var x => cases is
  | const c =>
      obtain rfl := Option.some.inj is
      rfl
  | app f ts ih =>
      simp only [closed] at is
      split at is
      · next all =>
          obtain rfl := Option.some.inj is
          refine congrArg (Term.app (σ := σ) f) (funext fun i => ?_)
          exact ih i (Option.some_get (all i)).symm
      · cases is

/-- The template that a term is, if it has no variables. -/
def constant : Term σ → Option (HeadPattern σ Slot)
  | .var _ => none
  | .const c => some (.const c)
  | .app f ts =>
      if all : ∀ i, (constant (ts i)).isSome then
        some (.app f fun i => (constant (ts i)).get (all i))
      else none

theorem constant_right {t : Term σ} {p : HeadPattern σ Slot} (is : constant t = some p)
    (frame : Slot → Term σ) : instantiate frame p = t := by
  induction t generalizing p with
  | var x => cases is
  | const c =>
      obtain rfl := Option.some.inj is
      rfl
  | app f ts ih =>
      simp only [constant] at is
      split at is
      · next all =>
          obtain rfl := Option.some.inj is
          exact congrArg (Term.app f) (funext fun i => ih i (Option.some_get (all i)).symm)
      · cases is

/-- Several templates, if none of them has parts. -/
def allClosed : List (HeadPattern σ Slot) → Option (List (Term σ))
  | [] => some []
  | p :: ps =>
      match closed p, allClosed ps with
      | some t, some ts => some (t :: ts)
      | _, _ => none

theorem allClosed_right {ps : List (HeadPattern σ Slot)} {ts : List (Term σ)}
    (are : allClosed ps = some ts) (frame : Slot → Term σ) : ps.map (instantiate frame) = ts := by
  induction ps generalizing ts with
  | nil => exact Option.some.inj are
  | cons p ps ih =>
      simp only [allClosed] at are
      split at are
      · next t ts' one all =>
          obtain rfl := Option.some.inj are
          exact List.cons_eq_cons.mpr ⟨closed_right one frame, ih all⟩
      · cases are

end Closed

/-! ## A term, read with its variables as the parts -/

section Read

variable {σ : LPSignature.{0, 0, r, 0}}

/-- The variables of a term, from left to right, as often as they occur. -/
def varsOf : Term σ → List σ.vars
  | .var x => [x]
  | .const _ => []
  | .app _ ts => (List.ofFn fun i => varsOf (ts i)).flatten

theorem mem_varsOf_app {f : σ.functionSymbols} {ts : Fin (σ.functionArity f) → Term σ}
    {x : σ.vars} : x ∈ varsOf (.app f ts) ↔ ∃ i, x ∈ varsOf (ts i) := by
  simp only [varsOf, List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, member⟩
    exact ⟨i, member⟩
  · rintro ⟨i, member⟩
    exact ⟨_, ⟨i, rfl⟩, member⟩

variable [DecidableEq σ.vars]

theorem mem_varsOf {t : Term σ} {x : σ.vars} : x ∈ varsOf t ↔ x ∈ t.freeVars := by
  induction t with
  | var y => rw [varsOf, List.mem_singleton, Term.mem_freeVars_var]
  | const c => exact iff_of_false List.not_mem_nil Term.not_mem_freeVars_const
  | app f ts ih => rw [mem_varsOf_app, Term.mem_freeVars_app, exists_congr ih]

/-- **A term with its variables as the parts that are not known.** The variables are those of the
list `xs`; the slot of a variable is its place there. -/
def asTemplate (xs : List σ.vars) :
    (t : Term σ) → (∀ x ∈ varsOf t, x ∈ xs) → HeadPattern σ (Fin xs.length)
  | .var x, inside =>
      .var ⟨xs.idxOf x, List.idxOf_lt_length_iff.mpr (inside x (List.mem_singleton_self x))⟩
  | .const c, _ => .const c
  | .app f ts, inside => .app f fun i =>
      asTemplate xs (ts i) fun x member => inside x (mem_varsOf_app.mpr ⟨i, member⟩)

/-- Read in this way, the term is itself. -/
theorem instantiate_asTemplate {xs : List σ.vars} {t : Term σ} (inside : ∀ x ∈ varsOf t, x ∈ xs) :
    instantiate (fun i => .var (xs.get i)) (asTemplate xs t inside) = t := by
  induction t with
  | var x => exact congrArg Term.var (List.getElem_idxOf _)
  | const c => rfl
  | app f ts ih => exact congrArg (Term.app f) (funext fun i => ih i _)

/-- Every variable of the term has its slot in the template. -/
theorem slot_mem_asTemplate {xs : List σ.vars} {t : Term σ} (inside : ∀ x ∈ varsOf t, x ∈ xs)
    {i : Fin xs.length} (distinct : xs.Nodup) (occurs : xs.get i ∈ varsOf t) :
    i ∈ (asTemplate xs t inside).freeVars := by
  induction t with
  | var x =>
      obtain same := List.mem_singleton.mp occurs
      refine Term.mem_freeVars_var.mpr (Fin.ext ?_)
      change i.val = xs.idxOf x
      rw [← same, List.get_eq_getElem, distinct.idxOf_getElem]
  | const c => cases occurs
  | app f ts ih =>
      obtain ⟨j, member⟩ := mem_varsOf_app.mp occurs
      exact Term.mem_freeVars_app.mpr ⟨j, ih j _ member⟩

/-! ### The arguments of a call

A variable that occurs only once in the whole call, and is an argument itself, is a place for a
result. All other arguments are read as far as they go; their variables are the parts. -/

/-- The variables of some terms, as often as they occur. -/
def allVars (ts : List (Term σ)) : List σ.vars := ts.flatMap varsOf

/-- The variable that an argument is, if it occurs nowhere else in the call. `all` are the variables
of the call, as often as they occur. -/
def soleVar (all : List σ.vars) : Term σ → Option σ.vars
  | .var x => if all.count x = 1 then some x else none
  | _ => none

/-- The variables of the arguments that are no places for results. -/
def partsOf (ts : List (Term σ)) : List σ.vars :=
  ((ts.filter fun t => (soleVar (allVars ts) t).isNone).flatMap varsOf).dedup

/-- The variables of the arguments that are places for results. -/
def resultVars (ts : List (Term σ)) : List σ.vars := ts.filterMap (soleVar (allVars ts))

/-- How an argument is read: as a place for a result, or as a template over the parts. -/
def placeOf (all xs : List σ.vars) (t : Term σ) : Option (HeadPattern σ (Fin xs.length)) :=
  match soleVar all t with
  | some _ => none
  | none => if inside : ∀ x ∈ varsOf t, x ∈ xs then some (asTemplate xs t inside) else none

/-- **How a call is read.** -/
def placesOf (ts : List (Term σ)) : List (Option (HeadPattern σ (Fin (partsOf ts).length))) :=
  ts.map (placeOf (allVars ts) (partsOf ts))

theorem soleVar_eq_some {all : List σ.vars} {t : Term σ} {x : σ.vars} :
    soleVar all t = some x ↔ t = .var x ∧ all.count x = 1 := by
  cases t with
  | var y =>
      simp only [soleVar, Term.var.injEq]
      split
      · next once => exact ⟨fun same => by
          obtain rfl := Option.some.inj same
          exact ⟨rfl, once⟩, fun both => congrArg some both.1⟩
      · next more => exact ⟨nofun, fun both => absurd (both.1 ▸ both.2) more⟩
  | _ => exact ⟨nofun, fun both => by cases both.1⟩

/-- A variable that occurs in two arguments occurs twice in the call. -/
theorem two_le_count {ts : List (Term σ)} {t u : Term σ} (first : t ∈ ts) (second : u ∈ ts)
    (different : t ≠ u) {x : σ.vars} (inT : x ∈ varsOf t) (inU : x ∈ varsOf u) :
    2 ≤ (allVars ts).count x := by
  induction ts with
  | nil => cases first
  | cons s ts ih =>
      have parts : (allVars (s :: ts)).count x = (varsOf s).count x + (allVars ts).count x :=
        List.count_append
      have here : ∀ {v : Term σ}, x ∈ varsOf v → 0 < (varsOf v).count x := List.count_pos_iff.mpr
      have there : ∀ {v : Term σ}, v ∈ ts → x ∈ varsOf v → 0 < (allVars ts).count x :=
        fun member occurs => List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨_, member, occurs⟩)
      rcases List.mem_cons.mp first with rfl | later
      · rcases List.mem_cons.mp second with rfl | later'
        · exact absurd rfl different
        · have := here inT
          have := there later' inU
          omega
      · rcases List.mem_cons.mp second with rfl | later'
        · have := here inU
          have := there later inT
          omega
        · have := ih later later'
          omega

theorem resultVars_nodup (ts : List (Term σ)) : (resultVars ts).Nodup := by
  have fewer : ∀ (all : List σ.vars) (l : List (Term σ)),
      (l.filterMap (soleVar all)).Sublist (allVars l) := by
    intro all l
    induction l with
    | nil => exact .slnil
    | cons t l ih =>
        have whole : allVars (t :: l) = varsOf t ++ allVars l := rfl
        cases one : soleVar all t with
        | none =>
            rw [List.filterMap_cons_none one, whole]
            exact ih.trans (List.sublist_append_right ..)
        | some x =>
            obtain ⟨rfl, -⟩ := soleVar_eq_some.mp one
            rw [List.filterMap_cons_some one, whole]
            exact ih.cons_cons x
  refine List.nodup_iff_count_le_one.mpr fun x => ?_
  by_cases member : x ∈ resultVars ts
  · obtain ⟨t, -, one⟩ := List.mem_filterMap.mp member
    exact ((fewer _ ts).count_le x).trans (soleVar_eq_some.mp one).2.le
  · rw [List.count_eq_zero.mpr member]
    exact Nat.zero_le 1

/-- **No place for a result occurs in an input.** -/
theorem resultVars_apart {ts : List (Term σ)} {t : Term σ} (member : t ∈ ts)
    (input : soleVar (allVars ts) t = none) {x : σ.vars} (place : x ∈ resultVars ts) :
    x ∉ varsOf t := by
  intro occurs
  obtain ⟨u, there, one⟩ := List.mem_filterMap.mp place
  obtain ⟨rfl, once⟩ := soleVar_eq_some.mp one
  have different : t ≠ .var x := by
    rintro rfl
    rw [one] at input
    cases input
  have := two_le_count member there different occurs (List.mem_singleton_self x)
  omega

/-- **An input is read as a template over the parts.** -/
theorem placeOf_input {ts : List (Term σ)} {t : Term σ} (member : t ∈ ts)
    (input : soleVar (allVars ts) t = none) :
    ∃ inside, placeOf (allVars ts) (partsOf ts) t = some (asTemplate (partsOf ts) t inside) := by
  have inside : ∀ x ∈ varsOf t, x ∈ partsOf ts := fun x occurs =>
    List.mem_dedup.mpr (List.mem_flatMap.mpr
      ⟨t, List.mem_filter.mpr ⟨member, by rw [input]; rfl⟩, occurs⟩)
  exact ⟨inside, by simp only [placeOf, input, dite_eq_left inside]⟩

/-- **Every part is used** by one of the inputs. -/
theorem placesOf_used (ts : List (Term σ)) (i : Fin (partsOf ts).length) :
    ∃ p, some p ∈ placesOf ts ∧ i ∈ p.freeVars := by
  have member := List.get_mem (partsOf ts) i
  obtain ⟨t, listed, occurs⟩ := List.mem_flatMap.mp (List.mem_dedup.mp member)
  obtain ⟨there, input⟩ := List.mem_filter.mp listed
  obtain ⟨inside, read⟩ := placeOf_input there (Option.isNone_iff_eq_none.mp input)
  exact ⟨_, List.mem_map.mpr ⟨t, there, read⟩,
    slot_mem_asTemplate inside (List.nodup_dedup _) occurs⟩

end Read

/-! ## Axioms -/

#print axioms agree_yes
#print axioms agree_no
#print axioms matchWith_yes
#print axioms matchWith_no
#print axioms build_right
#print axioms closed_right
#print axioms constant_right
#print axioms instantiate_asTemplate
#print axioms resultVars_nodup
#print axioms resultVars_apart
#print axioms placesOf_used

end Mettapedia.GSLT.LanguageDef.PartlyKnownTerms
