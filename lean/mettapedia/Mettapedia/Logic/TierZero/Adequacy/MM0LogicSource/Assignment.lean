module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Avoidance

/-!
# Expressions for the variables of an axiom

An axiom of MM0 is applied to expressions for its variables. `assigned` builds them from a position for each
bound variable and an expression for each regular variable. They are admissible if different bound variables
get different positions, and if the expression for a regular variable does not mention the position of a bound
variable on which it does not depend (`assigned_admissible`).

`Places` says which positions are used for an instance on the page: the position of a parameter is the one of
the variable of the page that stands for it, and the other bound variables get new dummy variables
(`places_exist`). `Supplies` says which expressions are used for the regular variables: they have the value of
the term that is supplied (`supplies_exist`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (DummyAllowedVal GroundRegular)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding

/-! ## Positions for the bound variables and expressions for the others -/

/-- Expressions for the variables of a declaration. -/
def assigned (arguments : Context) (z : Nat → Nat) (E : Nat → Preterm) : List Preterm :=
  (List.range arguments.length).map fun u => if u ∈ boundPositions arguments then .var (z u) else E u

section
variable {arguments : Context} {z : Nat → Nat} {E : Nat → Preterm}

theorem assigned_at {u : Nat} (h : u < arguments.length) : (assigned arguments z E)[u]? =
    some (if u ∈ boundPositions arguments then .var (z u) else E u) := by
  simp [assigned, h]

theorem assigned_bound {u : Nat} (h : u ∈ boundPositions arguments) :
    (assigned arguments z E)[u]? = some (.var (z u)) := by
  obtain ⟨s, known⟩ := (mem_boundPositions_iff _ _).mp h
  rw [assigned_at (List.getElem?_eq_some_iff.mp known).1, ite_eq_left h]

theorem assigned_regular {u s : Nat} {deps : Finset Nat} (known : arguments[u]? = some (.regular s deps)) :
    (assigned arguments z E)[u]? = some (E u) := by
  rw [assigned_at (List.getElem?_eq_some_iff.mp known).1, ite_eq_right fun h => by
    obtain ⟨_, bound⟩ := (mem_boundPositions_iff _ _).mp h
    simp [known] at bound]

theorem names_assigned {u : Nat} (h : u ∈ boundPositions arguments) :
    namesOf (assigned arguments z E) u = some (z u) := by
  rw [namesOf, assigned_bound h]
  rfl

theorem names_assigned_on_stack {M : Stack} (proper : Proper arguments M) {v y : Nat} (hv : v ∈ keys M)
    (name : namesOf (assigned arguments z E) v = some y) : v ∈ boundPositions arguments ∧ y = z v := by
  have inside : v < arguments.length := by
    have := (List.getElem?_eq_some_iff.mp (namesOf_eq name)).1
    simpa [assigned] using this
  have member : v ∈ boundPositions arguments := by
    refine (mem_boundPositions_iff _ _).mpr ?_
    cases known : arguments[v]? with
    | none => simp at known; omega
    | some b =>
      cases b with
      | bound s => exact ⟨s, rfl⟩
      | regular s deps => exact absurd known (proper v hv s deps)
  exact ⟨member, Option.some.inj (name.symm.trans (names_assigned member))⟩

/-- A bound variable is looked up at its position. -/
theorem lookup_assigned (distinct : ∀ u ∈ boundPositions arguments, ∀ v ∈ boundPositions arguments, z u = z v → u = v)
    {M : Stack} (proper : Proper arguments M) (L : Stack) {u : Nat} (hu : u ∈ boundPositions arguments)
    (inside : u ∈ keys M) : lookup (z u) (enter (namesOf (assigned arguments z E)) M ++ L) = lookup u M :=
  lookup_enter_at L inside fun v hv => by
    constructor
    · intro name
      obtain ⟨member, same⟩ := names_assigned_on_stack proper hv name
      exact (distinct u hu v member same).symm
    · rintro rfl
      exact names_assigned hu

/-- Other positions are looked up in the rest of the stack. -/
theorem lookup_unassigned {M : Stack} (proper : Proper arguments M) (L : Stack) {y : Nat}
    (other : ∀ u ∈ boundPositions arguments, z u ≠ y) :
    lookup y (enter (namesOf (assigned arguments z E)) M ++ L) = lookup y L := by
  rw [lookup_append, ite_eq_right]
  intro member
  obtain ⟨v, hv, name⟩ := mem_keys_enter.mp member
  obtain ⟨inside, rfl⟩ := names_assigned_on_stack proper hv name
  exact other v inside rfl

/-- **The expressions are admissible** for the declaration. -/
theorem assigned_admissible {signature : TermSignature} {ctx : Context}
    (known : ∀ u ∈ boundPositions arguments, ctx[z u]? = some (.bound (sortAt arguments u)))
    (distinct : ∀ u ∈ boundPositions arguments, ∀ v ∈ boundPositions arguments, z u = z v → u = v)
    (typed : ∀ u s deps, arguments[u]? = some (.regular s deps) → HasType signature ctx (E u) [] s)
    (avoids : ∀ u ∈ regularPositions arguments, ∀ y ∈ boundPositions arguments, y ∉ scopeOf arguments u →
      ¬ HasVar ctx (z y) (E u)) : Substitution.Admissible signature arguments ctx (assigned arguments z E) where
  typed := by
    refine List.forall₂_iff_get.mpr ⟨by simp [assigned], fun u hu hu' => ?_⟩
    have at_u := assigned_at (z := z) (E := E) hu'
    rw [List.getElem?_eq_getElem hu, Option.some.injEq] at at_u
    rw [List.get_eq_getElem, List.get_eq_getElem, at_u]
    have here := List.getElem?_eq_getElem hu'
    generalize arguments[u] = b at here ⊢
    cases b with
    | bound s =>
      have member : u ∈ boundPositions arguments := (mem_boundPositions_iff _ _).mpr ⟨s, here⟩
      rw [ite_eq_left member]
      have found := known u member
      rw [sortAt_of here] at found
      exact .bound found
    | regular s deps =>
      rw [ite_eq_right fun member => by
        obtain ⟨_, bound⟩ := (mem_boundPositions_iff _ _).mp member
        simp [here] at bound]
      exact .regular (typed u s deps here)
  independent := by
    rintro ⟨⟨b, a⟩, u⟩ mem s image same ⟨⟨b', a'⟩, v⟩ mem' free occurs
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    have here := List.mem_zipIdx_iff_getElem?.mp mem
    have there := List.mem_zipIdx_iff_getElem?.mp mem'
    rw [List.getElem?_zip_eq_some] at here there
    simp only at here there free occurs
    have hu : u ∈ boundPositions arguments := (mem_boundPositions_iff _ _).mpr ⟨s, here.1⟩
    obtain rfl : image = z u := by simpa using (assigned_bound hu).symm.trans here.2 |>.symm
    cases b' with
    | bound s' =>
      have hv : v ∈ boundPositions arguments := (mem_boundPositions_iff _ _).mpr ⟨s', there.1⟩
      obtain rfl : a' = .var (z v) := by simpa using ((assigned_bound hv).symm.trans there.2).symm
      refine free ?_
      rcases (hasVar_var_iff _ _ _).mp occurs with ⟨_, _, same⟩ | ⟨_, _, found, _⟩
      · exact distinct u hu v hv same
      · simp [known v hv] at found
    | regular s' deps =>
      obtain rfl : a' = E v := by simpa using ((assigned_regular there.1).symm.trans there.2).symm
      refine avoids v ((mem_regularPositions_iff _ _).mpr ⟨s', deps, there.1⟩) u hu (fun inside => free ?_) occurs
      rw [scopeOf_regular there.1] at inside
      exact ((mem_boundDeps_iff _ _ _).mp inside).2
end

/-! ## Variables of a term as positions -/

/-- The same variable, also when the sorts are only known to be equal. -/
theorem sameVar_eq {S : Signature} : ∀ {Γ : Ctx S} {a b : S.Srt} (v : Var Γ a) (v' : Var Γ b), sameVar v v' = true →
    (⟨a, v⟩ : Σ s, Var Γ s) = ⟨b, v'⟩
  | _, _, _, .zero, .zero, _ => rfl
  | c :: Γ, _, _, .succ v, .succ v', h =>
    congrArg (fun p : Σ s, Var Γ s => (⟨p.1, .succ p.2⟩ : Σ s, Var (c :: Γ) s)) (sameVar_eq v v' h)
  | _, _, _, .zero, .succ _, h => by simp [sameVar] at h
  | _, _, _, .succ _, .zero, h => by simp [sameVar] at h

/-- A variable is one of those in front or an old one. -/
theorem front_cases {S : Signature} {Γ : Ctx S} {s : S.Srt} : ∀ (bs : List S.Srt) (v : Var (bs ++ Γ) s),
    (∃ j < bs.length, ∀ {α : Type} (zs : Nat → α) (w : (s : S.Srt) → Var Γ s → α), front bs zs w s v = zs j) ∨
      ∃ v' : Var Γ s, v = weakenVar bs v'
  | [], v => .inr ⟨v, rfl⟩
  | _ :: _, .zero => .inl ⟨0, by simp, fun _ _ => rfl⟩
  | _ :: bs, .succ v => match front_cases bs v with
    | .inl ⟨j, h, eq⟩ => .inl ⟨j + 1, by simpa using h, fun zs w => eq (fun i => zs (i + 1)) w⟩
    | .inr ⟨v', eq⟩ => .inr ⟨v', congrArg Var.succ eq⟩

theorem positioned_mem {arguments : Context} {xs : List Nat} (s : Nat) (v : Var (sorts arguments xs ++ []) s) :
    positioned arguments xs noPosition s v ∈ xs := by
  refine front_all (P := fun _ y => y ∈ xs) (fun _ v => nomatch (show Var [] _ from v)) (sorts arguments xs) _
    (fun j hj => ?_) s v
  have hj' : j < xs.length := by simpa using hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', List.getElem_mem]

/-- Every variable of the list is a variable of the term. -/
theorem positioned_at {arguments : Context} {x : Nat} : ∀ {xs : List Nat}, x ∈ xs →
    ∃ v : Var (sorts arguments xs ++ []) (sortAt arguments x), positioned arguments xs noPosition _ v = x
  | y :: xs, h => by
    by_cases same : x = y
    · subst same
      exact ⟨.zero, rfl⟩
    · obtain ⟨v, eq⟩ := positioned_at ((List.mem_cons.mp h).resolve_left same)
      exact ⟨.succ v, eq⟩

/-- Values for the variables of a term are values for their positions. -/
theorem values_at_positions {arguments : Context} {α : Type} [Inhabited α] : ∀ {xs : List Nat}, xs.Nodup →
    ∀ g : (s : Nat) → Var (sorts arguments xs ++ []) s → α,
      ∃ z : Nat → α, ∀ s v, z (positioned arguments xs noPosition s v) = g s v
  | [], _, _ => ⟨fun _ => default, fun _ v => nomatch (show Var [] _ from v)⟩
  | x :: xs, nodup, g => by
    obtain ⟨z, eq⟩ := values_at_positions (List.nodup_cons.mp nodup).2 fun s v => g s (.succ v)
    refine ⟨fun y => if y = x then g _ .zero else z y, fun s v => ?_⟩
    rcases var_cases (show Var (sortAt arguments x :: (sorts arguments xs ++ [])) s from v) with ⟨rfl, rfl⟩ | ⟨v, rfl⟩
    · exact ite_eq_left (show positioned arguments (x :: xs) noPosition _ .zero = x from rfl)
    · refine (ite_eq_right fun same => (List.nodup_cons.mp nodup).1 ?_).trans (eq s v)
      exact same ▸ positioned_mem s v

/-! ## Positions for an instance on the page -/

section
variable {H : Sorts} {V : Type} {T : Kernel.Theory} {cs : List (Scheme H Constructor)}
  {L : Layout T.termSignature cs V} {ctx arguments : Context} {parameters : List Nat} {Ω : List (Ty H V)}

variable (L) in
/-- **Positions for the bound variables of an axiom**: those of the parameters are given by the variables of the page
that stand for them, and the others are new. -/
structure Places (arguments : Context) (parameters : List Nat)
    (κ : VarMap L.map.sortMap (sorts arguments parameters ++ []) Ω) (w : (a : Ty H V) → Var Ω a → Nat) (start : Nat)
    (ctx' : Context) (z : Nat → Nat) : Prop where
  parameter : ∀ s v, z (positioned arguments parameters noPosition s v) = w _ (κ s v)
  fresh : ∀ x ∈ boundPositions arguments, x ∉ parameters → start ≤ z x
  old : ∀ s (v : Var Ω (L.srt s)), w _ v < start
  known : ∀ x ∈ boundPositions arguments, ctx'[z x]? = some (.bound (sortAt arguments x))
  distinct : ∀ x ∈ boundPositions arguments, ∀ y ∈ boundPositions arguments, z x = z y → x = y

theorem places_exist {κ : VarMap L.map.sortMap (sorts arguments parameters ++ []) Ω}
    {w : (a : Ty H V) → Var Ω a → Nat} {ctx' : Context} (fits : Fits L w ctx')
    (different : ∀ {s s' : Nat} (v : Var (sorts arguments parameters ++ []) s)
      (v' : Var (sorts arguments parameters ++ []) s'), sameVar (S := Constructor.signature (Terms cs) V) (κ s v) (κ s' v') =
        sameVar (S := tableSignature T.termSignature) v v')
    (nodup : parameters.Nodup)
    (allowed : ∀ x ∈ boundPositions arguments, x ∉ parameters → DummyAllowedVal T (sortAt arguments x)) :
    ∃ ctx'', Extended (DummyAllowedVal T) ctx' ctx'' ∧ ∃ z, Places L arguments parameters κ w ctx'.length ctx'' z := by
  obtain ⟨z₀, at_parameters⟩ := values_at_positions (arguments := arguments) nodup fun s v => w _ (κ s v)
  let others := (boundPositions arguments).filter fun x => x ∉ parameters
  have extended : Extended (DummyAllowedVal T) ctx' (ctx' ++ (others.map (sortAt arguments)).map .bound) :=
    .of_sorts fun s hs => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
      obtain ⟨bound, free⟩ := List.mem_filter.mp hx
      exact allowed x bound (by simpa using free)
  have old : ∀ s (v : Var Ω (L.srt s)), w _ v < ctx'.length := fun s v =>
    (List.getElem?_eq_some_iff.mp (fits.known s v)).1
  have other : ∀ {x}, x ∈ boundPositions arguments → x ∉ parameters → x ∈ others := fun hx free =>
    List.mem_filter.mpr ⟨hx, by simpa using free⟩
  refine ⟨_, extended, fun x => if x ∈ parameters then z₀ x else ctx'.length + others.idxOf x, ?_, ?_, old, ?_, ?_⟩
  · intro s v
    rw [ite_eq_left (positioned_mem s v), at_parameters]
  · intro x _ free
    rw [ite_eq_right free]
    omega
  · intro x hx
    by_cases parameter : x ∈ parameters
    · obtain ⟨v, eq⟩ := positioned_at (arguments := arguments) parameter
      have value := at_parameters _ v
      rw [eq] at value
      rw [ite_eq_left parameter, value]
      exact extended.at (fits.known _ _)
    · have hx := other hx parameter
      rw [ite_eq_right parameter, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      simp only [List.map_map, List.getElem?_map, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hx),
        List.getElem_idxOf, Option.map_some, Function.comp_apply]
  · intro x hx y hy same
    by_cases px : x ∈ parameters <;> by_cases py : y ∈ parameters
    · obtain ⟨v, eq⟩ := positioned_at (arguments := arguments) px
      obtain ⟨v', eq'⟩ := positioned_at (arguments := arguments) py
      have value := at_parameters _ v
      have value' := at_parameters _ v'
      rw [eq] at value
      rw [eq'] at value'
      rw [ite_eq_left px, ite_eq_left py, value, value'] at same
      have one := sameVar_eq (S := tableSignature T.termSignature) v v' ((different v v').symm.trans (fits.distinct _ _ same))
      exact eq.symm.trans ((congrArg (fun p : Σ s, Var (sorts arguments parameters ++ []) s =>
        positioned arguments parameters noPosition p.1 p.2) one).trans eq')
    · obtain ⟨v, eq⟩ := positioned_at (arguments := arguments) px
      have value := at_parameters _ v
      rw [eq] at value
      rw [ite_eq_left px, ite_eq_right py, value] at same
      exact absurd (lt_of_eq_of_lt same.symm (old _ (κ _ v))) (by omega)
    · obtain ⟨v, eq⟩ := positioned_at (arguments := arguments) py
      have value := at_parameters _ v
      rw [eq] at value
      rw [ite_eq_right px, ite_eq_left py, value] at same
      exact absurd (lt_of_eq_of_lt same (old _ (κ _ v))) (by omega)
    · rw [ite_eq_right px, ite_eq_right py] at same
      exact (List.idxOf_inj (other hx px)).mp (Nat.add_left_cancel same)

/-- An old variable has the position of a bound variable of the axiom only if it stands for a parameter. -/
theorem Places.reused {κ : VarMap L.map.sortMap (sorts arguments parameters ++ []) Ω}
    {w : (a : Ty H V) → Var Ω a → Nat} {start : Nat} {ctx' ctx'' : Context} {z : Nat → Nat}
    (places : Places L arguments parameters κ w start ctx'' z) (fits : Fits L w ctx') {x s : Nat}
    (hx : x ∈ boundPositions arguments) (v : Var Ω (L.srt s)) (same : z x = w _ v) :
    ∃ s₀ v₀, (⟨L.srt s₀, κ s₀ v₀⟩ : Σ a, Var Ω a) = ⟨L.srt s, v⟩ := by
  by_cases parameter : x ∈ parameters
  · obtain ⟨v₀, eq⟩ := positioned_at (arguments := arguments) parameter
    have value := places.parameter _ v₀
    rw [eq] at value
    exact ⟨_, v₀, sameVar_eq (S := Constructor.signature (Terms cs) V) _ _ (fits.distinct _ _ (value.symm.trans same))⟩
  · have := places.fresh x hx parameter
    have := places.old _ v
    omega
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
