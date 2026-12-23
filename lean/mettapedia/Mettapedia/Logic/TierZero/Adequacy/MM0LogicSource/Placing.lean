module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.EqualValues
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Provability
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Assignment

/-!
# Expressions of MM0 as terms of the page

Every typed expression is what a term of the table says (`written_exists`), with the bound variables that
occur in it as parameters. `Layout.Placing` says which variables of the page stand for the bound variables of
a context, and `Placing.new` puts some of them in front as new variables. With both, an argument of a theorem
becomes what is supplied for a regular variable (`supply_of`): a normal term with the value of the expression,
in which only the variables of the page occur that stand for variables of the expression.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding

section
variable {S : Nat → (Nat → Closure) → Value} {κ : Nat → Closure} {signature : TermSignature}
  {defs : List (Nat × Definition.Body)} {ctx : Context}

/-- A typed expression is in the scope of the bound variables that occur in it. -/
theorem scoped_of_occurs {g : Preterm} {s : Nat} (typed : HasType signature ctx g [] s) : ∀ X : List Nat,
    (∀ y s, ctx[y]? = some (.bound s) → HasVar ctx y g → y ∈ X) → Scoped signature ctx X g := by
  refine typed_induction (motive := fun g _ => ∀ X : List Nat,
    (∀ y s, ctx[y]? = some (.bound s) → HasVar ctx y g → y ∈ X) → Scoped signature ctx X g) ?_ ?_ typed
  · intro x b known X all
    refine .var known fun y hy => ?_
    cases b with
    | bound s =>
      rw [needs_bound known, List.mem_singleton] at hy
      subst hy
      exact all y s known (.bound known)
    | regular s deps =>
      rw [needs_regular known, mem_boundDeps_iff] at hy
      obtain ⟨⟨t, ht⟩, hd⟩ := hy
      exact all y t ht (.regular known hd)
  · intro f d as known fits ih X all
    exact .term known fits fun u a s deps ha hd => ih u a s deps ha hd _ fun y s' hy has => List.mem_append_right _
      (all y s' hy ((hasVar_applyArgs_iff ..).mpr (.inr ⟨a, List.mem_of_getElem? ha, has⟩)))

/-- **The value depends only on the variables in scope.** -/
theorem eval_scoped (faithful : Faithful ctx κ) (respects : ∀ f, Respects signature S f) {X : List Nat} {e : Preterm}
    (within : Scoped signature ctx X e) : ∀ {L L' : Stack}, (∀ y ∈ X, lookup y L = lookup y L') →
      eval S κ e [] L = eval S κ e [] L' := by
  induction within with
  | @var X x b known inside =>
    intro L L' same
    show κ x L = κ x L'
    cases b with
    | bound s =>
      rw [faithful.bound known]
      exact same x (inside x (by simp [needs_bound known]))
    | regular s deps => exact faithful.regular known fun y hy => same y (inside y (by rwa [needs_regular known]))
  | @term X f d as known fits _ ih =>
    intro L L' same
    rw [eval_spine, eval_spine]
    refine respects f d known _ _ fun u hu M _ covered => ?_
    obtain ⟨a, ha, fit⟩ := forall₂_right fits (List.getElem?_eq_getElem hu)
    rw [closures_at ha, closures_at ha]
    have hb := List.getElem?_eq_getElem hu
    generalize d.arguments[u] = b at fit hb
    cases fit with
    | @bound y s found =>
      have own : y ∈ keys (enter (namesOf as) M) :=
        mem_keys_enter.mpr ⟨u, covered u (by simp [needs_bound hb]), by simp [namesOf, ha, nameOf]⟩
      show κ y _ = κ y _
      rw [faithful.bound found, lookup_append, lookup_append, ite_eq_left own, ite_eq_left own]
    | @regular a s deps typed =>
      refine ih u a s deps ha hb fun y hy => ?_
      rw [lookup_append, lookup_append]
      by_cases own : y ∈ keys (enter (namesOf as) M)
      · rw [ite_eq_left own, ite_eq_left own]
      · rw [ite_eq_right own, ite_eq_right own]
        refine same y ((List.mem_append.mp hy).resolve_left fun hy => own ?_)
        obtain ⟨v, hv, name⟩ := List.mem_filterMap.mp hy
        exact mem_keys_enter.mpr ⟨v, covered v (needs_regular hb ▸ hv), name⟩

/-- An expression without free variables has one value. -/
theorem closed_value (defined : Defined signature defs) (faithful : Faithful ctx κ) {e : Preterm}
    (closed : FreeVars signature ctx e ∅) (L L' : Stack) :
    eval (symbolValue signature defs) κ e [] L = eval (symbolValue signature defs) κ e [] L' :=
  eval_scoped faithful (respects defined) (scoped_of_free closed .nil [] fun _ h => by simp at h) fun _ h => by simp at h

/-- **A typed expression as a term of the table**, for a list of bound variables in whose scope it is. -/
theorem written_exists {allowed : Nat → Prop} {c : Context} (defined : Defined signature defs)
    (ext : Extended allowed ctx c) (inside : Inside ctx) {ys : List Nat} (nodup : ys.Nodup)
    (bound : ∀ y ∈ ys, c[y]? = some (.bound (sortAt c y))) {g : Preterm} {s : Nat} (typed : HasType signature c g [] s)
    (scope : Scoped signature c ys g) :
    ∃ t : TableTerm (primitives signature defs) (unknowns ctx) (sorts c ys ++ []) s, ∀ names M,
      eval (symbolValue signature defs) (reading ctx (regularPositions ctx) names) g [] M =
        value (withNames (tableAlgebra (symbolValue signature defs)) names) t
          fun s v => lookup (positioned c ys noPosition s v) M := by
  have arity : nameArity c (regularPositions ctx) = unknowns ctx := by
    funext i
    obtain ⟨s, deps, known⟩ := (mem_regularPositions_iff _ _).mp (List.getElem_mem i.isLt)
    have scopes : scopeOf c (regularPositions ctx)[i.val] = scopeOf ctx (regularPositions ctx)[i.val] := by
      rw [scopeOf_regular known, scopeOf_regular (ext.at known)]
      exact ext.boundDeps (inside _ _ _ known)
    show ((scopeOf c _).map (sortAt c), sortAt c _) = ((scopeOf ctx _).map (sortAt ctx), sortAt ctx _)
    rw [scopes, sortAt_of known, sortAt_of (ext.at known)]
    refine congrArg (·, s) (List.map_congr_left fun y hy => ?_)
    exact sortAt_of (ext.at (bound_of_scope hy))
  have covered : ∀ x ∈ regularPositions c, x ∈ regularPositions ctx := fun x hx => (ext.regularPositions_iff x).mp hx
  have given := represented defined covered typed scope
    (newEntries (Fin (regularPositions ctx).length) (sortAt c) [] ys) (newEntries_good fun y hy => bound y hy)
    fun y hy => by
      rw [newEntries_keys _ (fun _ _ => junk) (fun _ _ => junk)]
      exact hy
  rw [arity] at given
  obtain ⟨t, ht⟩ := given
  refine ⟨t, fun names M => ?_⟩
  have places : (fun s v => lookup (positioned c ys noPosition s v) M) =
      under (sorts c ys) (fun j => lookup (ys.getD j 0) M) fun s v => lookup (noPosition s v) M := by
    rw [under_front]
    exact funext fun s => funext fun v => front_map (fun y => lookup y M) noPosition (sorts c ys) _ s v
  refine Eq.trans ?_ (ht names _).symm
  show _ = eval _ (reading c (regularPositions ctx) names) g [] _
  rw [ext.reading inside names, places, newEntries_under (sortAt c) names _ ys fun j => lookup (ys.getD j 0) M]
  refine eval_scoped (ext.reading inside names ▸ reading_faithful c names covered) (respects defined) scope fun y hy => ?_
  have here := lookup_stackOf nodup (fun j => lookup (ys.getD j 0) M) (List.idxOf_lt_length_of_mem hy)
  have at_y : ys.getD (ys.idxOf y) 0 = y := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hy)]
    exact List.getElem_idxOf _
  rw [at_y] at here
  exact here.symm
end

/-! ## The variables of the page for the bound variables of a context -/

section
variable {H : Sorts} {V : Type} {signature : TermSignature} {cs : List (Scheme H Constructor)}

/-- The variables of the page that stand for the bound variables of a context. -/
abbrev Layout.Placing (L : Layout signature cs V) (c : Context) (Ω : List (Ty H V)) : Type :=
  (y s : Nat) → c[y]? = some (.bound s) → Var Ω (L.srt s)

namespace Layout.Placing
variable {L : Layout signature cs V} {c : Context} {Ω : List (Ty H V)}

/-- Different bound variables have different variables of the page. -/
def Different (K : L.Placing c Ω) : Prop := ∀ y s h y' s' h',
  sameVar (S := Constructor.signature (Terms cs) V) (K y s h) (K y' s' h') = true → y = y'

/-- The stack gives every bound variable the value of its variable of the page. -/
def Agrees (K : L.Placing c Ω) (ν : Valuation Ω) (M : Stack) : Prop := ∀ y s h, lookup y M = ν (L.srt s) (K y s h)

/-- The variables `z u` stand for new variables of the page, and the others for those for which they stood. -/
def new (K : L.Placing c Ω) (srt z : Nat → Nat) : (xs : List Nat) → L.Placing c ((xs.map srt).map L.map.sortMap ++ Ω)
  | [] => K
  | u :: us => fun y s h => if e : y = z u ∧ s = srt u then e.2 ▸ .zero else .succ (new K srt z us y s h)

variable {K : L.Placing c Ω} {srt z : Nat → Nat}

theorem new_own {y s u : Nat} {us : List Nat} (h : c[y]? = some (.bound s)) (e : y = z u ∧ s = srt u) :
    K.new srt z (u :: us) y s h = e.2 ▸ .zero := dite_eq_left e

theorem new_next {y s u : Nat} {us : List Nat} (h : c[y]? = some (.bound s)) (e : ¬ (y = z u ∧ s = srt u)) :
    K.new srt z (u :: us) y s h = .succ (K.new srt z us y s h) := dite_eq_right e

/-- What `new` gives is a new variable for one of the variables of the list, or the old one. -/
theorem new_cases {y s : Nat} (h : c[y]? = some (.bound s)) : ∀ {xs : List Nat},
    (∀ u ∈ xs, c[z u]? = some (.bound (srt u))) → (∀ u ∈ xs, ∀ v ∈ xs, z u = z v → u = v) →
      (∃ u ∈ xs, y = z u ∧ (∀ (vs : Nat → Value) (ν : Valuation Ω), under ((xs.map srt).map L.map.sortMap) vs ν (L.srt s) (K.new srt z xs y s h) =
          vs (xs.idxOf u)) ∧ ∀ {a : Ty H V} (x : Var Ω a), sameVar (S := Constructor.signature (Terms cs) V)
            (weakenVar (S := Constructor.signature (Terms cs) V) _ x) (K.new srt z xs y s h) = false) ∨
        (∀ u ∈ xs, y ≠ z u) ∧ K.new srt z xs y s h = weakenVar (S := Constructor.signature (Terms cs) V) _ (K y s h)
  | [], _, _ => .inr ⟨fun _ h => by simp at h, rfl⟩
  | u :: us, known, distinct => by
    by_cases e : y = z u ∧ s = srt u
    · refine .inl ⟨u, List.mem_cons_self .., e.1, fun vs ν => ?_, fun x => ?_⟩
      · rw [new_own h e, List.idxOf_cons_self]
        obtain ⟨_, rfl⟩ := e
        rfl
      · rw [new_own h e]
        obtain ⟨_, rfl⟩ := e
        rfl
    · have unlike : y ≠ z u := fun same => e ⟨same, by simpa [same, known u (List.mem_cons_self ..)] using h.symm⟩
      rcases new_cases h (fun v hv => known v (List.mem_cons_of_mem _ hv))
          fun v hv w hw => distinct v (List.mem_cons_of_mem _ hv) w (List.mem_cons_of_mem _ hw) with
        ⟨v, hv, same, values, apart⟩ | ⟨other, eq⟩
      · refine .inl ⟨v, List.mem_cons_of_mem _ hv, same, fun vs ν => ?_, fun x => ?_⟩
        · rw [new_next h e]
          have ne : u ≠ v := fun eq => unlike (eq ▸ same)
          rw [List.idxOf_cons_ne _ ne]
          exact values (fun j => vs (j + 1)) ν
        · rw [new_next h e]
          exact apart x
      · refine .inr ⟨fun v hv => ?_, ?_⟩
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact unlike
          · exact other v hv
        · rw [new_next h e, eq]
          rfl

theorem new_different (different : K.Different) : ∀ xs : List Nat, (K.new srt z xs).Different
  | [] => different
  | u :: us => by
    intro y s h y' s' h' same
    by_cases e : y = z u ∧ s = srt u
    · by_cases e' : y' = z u ∧ s' = srt u
      · exact e.1.trans e'.1.symm
      · rw [new_own h e, new_next h' e'] at same
        obtain ⟨_, rfl⟩ := e
        exact absurd same (by simp [sameVar])
    · by_cases e' : y' = z u ∧ s' = srt u
      · rw [new_next h e, new_own h' e'] at same
        obtain ⟨_, rfl⟩ := e'
        exact absurd same (by simp [sameVar])
      · rw [new_next h e, new_next h' e'] at same
        exact new_different different us y s h y' s' h' same

/-- There is a stack for every valuation of the page. -/
theorem stack_exists (K : L.Placing c Ω) (ν : Valuation Ω) : ∃ M, Proper c M ∧ K.Agrees ν M := by
  classical
  let f : Nat → Value := fun y =>
    if h : ∃ s, c[y]? = some (.bound s) then ν (L.srt h.choose) (K y h.choose h.choose_spec) else junk
  refine ⟨(boundPositions c).map fun y => (y, f y), fun y hy s deps regular => ?_, fun y s h => ?_⟩
  · have member : y ∈ boundPositions c := by simpa [keys] using hy
    obtain ⟨_, bound⟩ := (mem_boundPositions_iff _ _).mp member
    simp [bound] at regular
  · rw [lookup_given f ((mem_boundPositions_iff _ _).mpr ⟨s, h⟩)]
    have found : ∃ s, c[y]? = some (.bound s) := ⟨s, h⟩
    have all : ∀ (s' : Nat) (h' : c[y]? = some (.bound s')), ν (L.srt s') (K y s' h') = ν (L.srt s) (K y s h) := by
      intro s' h'
      obtain rfl : s' = s := by simpa [h'] using h
      rfl
    show (if h : ∃ s, c[y]? = some (.bound s) then ν (L.srt h.choose) (K y h.choose h.choose_spec) else junk) = _
    rw [dite_eq_left found]
    exact all _ _
end Layout.Placing
end

/-! ## Variables that do not occur -/

/-- Names do not matter for variables. -/
theorem weakenVar_frame {S : Signature} {W : Type} {d : W → MetaArity S} : ∀ (bs : List S.Srt) {Δ : Ctx S} {a : S.Srt}
    (x : Var Δ a), weakenVar (S := ContextualFamily.signature S d) bs x = weakenVar (S := S) bs x
  | [], _, _, _ => rfl
  | _ :: bs, _, _, x => congrArg Var.succ (weakenVar_frame bs x)

theorem sameVar_frame {S : Signature} {W : Type} {d : W → MetaArity S} : ∀ {Δ : Ctx S} {a b : S.Srt} (x : Var Δ a)
    (y : Var Δ b), sameVar (S := ContextualFamily.signature S d) x y = sameVar (S := S) x y
  | _, _, _, .zero, .zero => rfl
  | _, _, _, .succ x, .succ y => sameVar_frame x y
  | _, _, _, .zero, .succ _ => rfl
  | _, _, _, .succ _, .zero => rfl

theorem sameVar_weakened {S : Signature} {W : Type} {d : W → MetaArity S} {Δ : Ctx S} {a b : S.Srt} (x : Var Δ a)
    (bs : List S.Srt) (y : Var (bs ++ Δ) b) : sameVar (S := ContextualFamily.signature S d)
      (weakenVar (S := ContextualFamily.signature S d) bs x) y = sameVar (S := S) (weakenVar (S := S) bs x) y :=
  (sameVar_frame _ y).trans (congrArg (fun w => sameVar (S := S) w y) (weakenVar_frame bs x))

section
variable {S T : Signature} (F : SigMor S T)

theorem sameVar_weaken {Δ : Ctx T} {a b : T.Srt} (x : Var Δ a) (y : Var Δ b) : ∀ bs : List T.Srt,
    sameVar (weakenVar bs x) (weakenVar bs y) = sameVar x y
  | [] => rfl
  | _ :: bs => sameVar_weaken x y bs

theorem sameVar_liftVarMap_of_miss {Γ : Ctx S} {Δ : Ctx T} {a : T.Srt} (ν : VarMap F.sortMap Γ Δ) (x : Var Δ a)
    (miss : ∀ s v, sameVar x (ν s v) = false) : ∀ (bs : List S.Srt) (s : S.Srt) (v : Var (bs ++ Γ) s),
      sameVar (weakenVar (S := T) (bs.map F.sortMap) x) (liftVarMap F.sortMap ν bs s v) = false
  | [], s, v => miss s v
  | _ :: _, _, .zero => rfl
  | _ :: bs, s, .succ v => sameVar_liftVarMap_of_miss ν x miss bs s v

mutual
/-- A variable that stands for none of the variables of the term does not occur in its translation. -/
theorem countVar_mapTerm_of_miss : ∀ {Γ : Ctx S} {Δ : Ctx T} {a : T.Srt} (ν : VarMap F.sortMap Γ Δ) (x : Var Δ a),
    (∀ s v, sameVar x (ν s v) = false) → ∀ {s : S.Srt} (t : Term S Γ s), countVar x (mapTerm F ν t) = 0
  | _, _, _, _, _, miss, _, .var v => by simp [mapTerm, countVar, miss]
  | _, _, _, ν, x, miss, _, .op o xs => by
    show countVarArgs x (castArgsArity (T := T) (F.carriesArity o).symm (mapArgs F ν xs)) = 0
    rw [countVarArgs_castArgsArity]
    exact countVarArgs_mapArgs_of_miss ν x miss xs

theorem countVarArgs_mapArgs_of_miss : ∀ {Γ : Ctx S} {Δ : Ctx T} {a : T.Srt} (ν : VarMap F.sortMap Γ Δ) (x : Var Δ a),
    (∀ s v, sameVar x (ν s v) = false) → ∀ {as : List (List S.Srt × S.Srt)} (xs : Args S as Γ),
      countVarArgs x (mapArgs F ν xs) = 0
  | _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, ν, x, miss, _, .cons (bs := bs) y ys => by
    show countVar (weakenVar (S := T) (bs.map F.sortMap) x) (mapTerm F (liftVarMap F.sortMap ν bs) y) +
      countVarArgs x (mapArgs F ν ys) = 0
    rw [countVar_mapTerm_of_miss (liftVarMap F.sortMap ν bs) _ (sameVar_liftVarMap_of_miss F ν x miss bs) y,
      countVarArgs_mapArgs_of_miss ν x miss ys]
end
end

/-! ## What is supplied for a regular variable -/

/-- The variables of a term stand for bound variables of their sorts. -/
theorem positioned_known {c : Context} {ys : List Nat} (bound : ∀ y ∈ ys, c[y]? = some (.bound (sortAt c y))) (s : Nat)
    (v : Var (sorts c ys ++ []) s) : c[positioned c ys noPosition s v]? = some (.bound s) := by
  refine front_all (P := fun (s y : Nat) => c[y]? = some (Binder.bound s))
    (fun _ v => nomatch (show Var [] _ from v)) (sorts c ys) (fun j => ys.getD j 0) (fun j hj => ?_) s v
  have hj' : j < ys.length := by simpa using hj
  have at_j : ys.getD j 0 = ys[j] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
  rw [at_j, List.getElem_map]
  exact bound _ (List.getElem_mem hj')

section
variable {H : Sorts} {V : Type} {signature : TermSignature} {defs : List (Nat × Definition.Body)}
  {cs : List (Scheme H Constructor)} (L : Layout signature cs V) {Ω : List (Ty H V)}

theorem Layout.normal_written {W : Type} {e : W → List Nat × Nat} {Γ : List Nat} {s : Nat}
    (μ : VarMap L.map.sortMap Γ Ω) (t : TableTerm (primitives signature defs) e Γ s) :
    L.Normal defs (e := e) (L.normal μ t) := by
  intro s' same Γ' μ' reach
  obtain rfl : s = s' := L.sorts same
  choose ρ hρ using fun s v => reach s (μ s v)
  refine ⟨rename (S := ContextualFamily.signature (tableSignature (primitives signature defs)) e) ρ t, ?_⟩
  refine (mapTerm_rename ((L.primitive defs).withFamily e) μ' ρ t).trans ?_
  exact congrArg (fun μ => L.normal μ t) (funext fun s => funext (hρ s))

/-- **An argument of a theorem, as what is supplied for a regular variable**: a normal term of the page with the
value of the expression. The variables `z u` of the expression are new variables of the page. -/
theorem Layout.supply_of {allowed : Nat → Prop} {ctx c : Context} (defined : Defined signature defs)
    (ext : Extended allowed ctx c) (inside : Inside ctx) {g : Preterm} {s : Nat} (typed : HasType signature c g [] s)
    (K : L.Placing c Ω) {srt z : Nat → Nat} {xs : List Nat} (known : ∀ u ∈ xs, c[z u]? = some (.bound (srt u)))
    (distinct : ∀ u ∈ xs, ∀ v ∈ xs, z u = z v → u = v) :
    ∃ q : Tm (L.names (unknowns ctx)) ((xs.map srt).map L.map.sortMap ++ Ω) (L.srt s), L.Normal defs q ∧
      (∀ (names : Names (Fin (regularPositions ctx).length)) vs ν M,
        (∀ u ∈ xs, HasVar c (z u) g → lookup (z u) M = vs (xs.idxOf u)) →
        (∀ y s h, HasVar c y g → (∀ u ∈ xs, y ≠ z u) → lookup y M = ν (L.srt s) (K y s h)) →
          value (withNames (d := (L.names (unknowns ctx)).arity) (L.algebra (symbolValue signature defs)) names) q
              (under _ vs ν) =
            eval (symbolValue signature defs) (reading ctx (regularPositions ctx) names) g [] M) ∧
      ∀ {a : Ty H V} (x : Var Ω a), (∀ y s h, HasVar c y g → (∀ u ∈ xs, y ≠ z u) →
          sameVar (S := Constructor.signature (Terms cs) V) x (K y s h) = false) →
        countVar (S := ParametricSource.ParameterTerms (Terms cs) (L.names (unknowns ctx)))
          (weakenVar (S := ParametricSource.ParameterTerms (Terms cs) (L.names (unknowns ctx))) _ x) q = 0 := by
  classical
  let ys := (boundPositions c).filter fun y => HasVar c y g
  have member : ∀ y ∈ ys, c[y]? = some (.bound (sortAt c y)) ∧ HasVar c y g := fun y hy => by
    obtain ⟨bound, occurs⟩ := List.mem_filter.mp hy
    obtain ⟨s, known⟩ := (mem_boundPositions_iff _ _).mp bound
    exact ⟨by rw [sortAt_of known]; exact known, by simpa using occurs⟩
  obtain ⟨t, ht⟩ := written_exists defined ext inside ((boundPositions_nodup c).filter _) (fun y hy => (member y hy).1)
    typed (scoped_of_occurs typed ys fun y s hy has => List.mem_filter.mpr
      ⟨(mem_boundPositions_iff _ _).mpr ⟨s, hy⟩, by simpa using has⟩)
  have place := positioned_known fun y hy => (member y hy).1
  let μ : VarMap L.map.sortMap (MM0LogicSource.sorts c ys ++ []) ((xs.map srt).map L.map.sortMap ++ Ω) :=
    fun s v => K.new srt z xs (positioned c ys noPosition s v) s (place s v)
  refine ⟨L.normal μ t, L.normal_written μ t, fun names vs ν M own old => ?_, fun x miss => ?_⟩
  · rw [L.value_normal, ht]
    refine congrArg (value _ t) (funext fun s => funext fun v => ?_)
    have occurs := (member _ (positioned_mem s v)).2
    rcases Placing.new_cases (K := K) (place s v) known distinct with ⟨u, hu, same, values, _⟩ | ⟨other, eq⟩
    · exact (values vs ν).trans ((congrArg (lookup · M) same).trans (own u hu (same ▸ occurs))).symm
    · show under _ vs ν _ (K.new srt z xs _ s (place s v)) = _
      rw [eq]
      exact (under_weakenVar (S := Constructor.signature (Terms cs) V) ν _ vs _ _).trans
        (old _ s (place s v) occurs other).symm
  · refine countVar_mapTerm_of_miss ((L.primitive defs).withFamily (unknowns ctx)) μ _ (fun s v => ?_) t
    have occurs := (member _ (positioned_mem s v)).2
    rcases Placing.new_cases (K := K) (place s v) known distinct with ⟨u, hu, same, _, apart⟩ | ⟨other, eq⟩
    · exact (sameVar_weakened (S := Constructor.signature (Terms cs) V) x _ _).trans (apart x)
    · refine (sameVar_weakened (S := Constructor.signature (Terms cs) V) x _ _).trans
        ((congrArg (sameVar (S := Constructor.signature (Terms cs) V) _) eq).trans ?_)
      exact (sameVar_weaken (T := Constructor.signature (Terms cs) V) x _ _).trans (miss _ s (place s v) occurs other)
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
