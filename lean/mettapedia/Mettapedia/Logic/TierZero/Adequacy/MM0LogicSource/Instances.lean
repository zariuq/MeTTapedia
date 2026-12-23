module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Placing
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Statements

/-!
# Instances of theorems on the page

The arguments of a theorem in MM0 are expressions that respect its disjoint variables. On the page they are
terms for the regular variables of the clause and variables for its parameters (`Represents`,
`represents_exists`). The clause with these terms says what the instance of the theorem says
(`Represents.expresses`), for the conclusion and for every premise, where the bound variables that the
premise binds stand for new variables of the page.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (DummyAllowedVal)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding

/-! ## Admissible arguments -/

/-- The bound variable that an argument names. -/
def nameAt (as : List Preterm) (u : Nat) : Nat := (namesOf as u).getD 0

section
variable {signature : TermSignature} {arguments c : Context} {as : List Preterm}
  (h : Substitution.Admissible signature arguments c as)
include h

theorem name_known {u : Nat} (hu : u ∈ boundPositions arguments) : as[u]? = some (.var (nameAt as u)) ∧
    namesOf as u = some (nameAt as u) ∧ c[nameAt as u]? = some (.bound (sortAt arguments u)) := by
  obtain ⟨s, known⟩ := (mem_boundPositions_iff _ _).mp hu
  obtain ⟨y, hy, name, bound⟩ := name_at_bound h.typed known
  have same : nameAt as u = y := by simp [nameAt, name]
  rw [same, sortAt_of known]
  exact ⟨hy, name, bound⟩

/-- An argument mentions the variables only on which it may depend. -/
theorem name_scope {u v : Nat} (hu : u ∈ boundPositions arguments) {b : Binder} (hb : arguments[v]? = some b)
    {a : Preterm} (ha : as[v]? = some a) (occurs : HasVar c (nameAt as u) a) : b.DependsOn v u := by
  obtain ⟨s, known⟩ := (mem_boundPositions_iff _ _).mp hu
  have entry : ∀ {v : Nat} {b : Binder} {a : Preterm}, arguments[v]? = some b → as[v]? = some a →
      ((b, a), v) ∈ Substitution.entries arguments as := fun hb ha =>
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_zip_eq_some.mpr ⟨hb, ha⟩)
  by_contra free
  exact h.independent _ (entry known (name_known h hu).1) s _ rfl _ (entry hb ha) free occurs

theorem name_distinct {u v : Nat} (hu : u ∈ boundPositions arguments) (hv : v ∈ boundPositions arguments)
    (same : nameAt as u = nameAt as v) : u = v := by
  obtain ⟨s, known⟩ := (mem_boundPositions_iff _ _).mp hv
  have := name_scope h hu known (name_known h hv).1 (by
    rw [same]
    exact .bound (name_known h hv).2.2)
  exact this

theorem name_regular {u x : Nat} (hu : u ∈ boundPositions arguments) (hx : x ∈ regularPositions arguments)
    {a : Preterm} (ha : as[x]? = some a) (occurs : HasVar c (nameAt as u) a) : u ∈ scopeOf arguments x := by
  obtain ⟨s, deps, known⟩ := (mem_regularPositions_iff _ _).mp hx
  rw [scopeOf_regular known, mem_boundDeps_iff]
  exact ⟨(mem_boundPositions_iff _ _).mp hu, name_scope h hu known ha occurs⟩
end

/-! ## Positions -/

/-- Different variables have different positions. -/
theorem positioned_injective {signature : TermSignature} {arguments : Context} : ∀ {xs : List Nat}, xs.Nodup → ∀ {s s' : Nat}
    (v : Var (sorts arguments xs ++ []) s) (v' : Var (sorts arguments xs ++ []) s'),
      positioned arguments xs noPosition s v = positioned arguments xs noPosition s' v' →
        sameVar (S := tableSignature signature) v v' = true
  | [], _, _, _, v, _, _ => nomatch (show Var [] _ from v)
  | _ :: _, _, _, _, .zero, .zero, _ => rfl
  | _ :: _, nodup, _, _, .succ v, .succ v', same => positioned_injective (List.nodup_cons.mp nodup).2 v v' same
  | _ :: xs, nodup, _, _, .zero, .succ v', same =>
    absurd (Eq.subst (motive := (· ∈ xs)) same.symm (positioned_mem (arguments := arguments) (xs := xs) _ v'))
      (List.nodup_cons.mp nodup).1
  | _ :: xs, nodup, _, _, .succ v, .zero, same =>
    absurd (Eq.subst (motive := (· ∈ xs)) same (positioned_mem (arguments := arguments) (xs := xs) _ v))
      (List.nodup_cons.mp nodup).1

section
variable {H : Sorts} {V : Type} {signature : TermSignature} {cs : List (Scheme H Constructor)}
  {L : Layout signature cs V} {c : Context} {Ω : List (Ty H V)}

/-- The variables of a term stand for the variables of the page that are given for their positions. -/
theorem new_positioned {K : L.Placing c Ω} {srt z : Nat → Nat} {Γ : List Nat} {κ : VarMap L.map.sortMap Γ Ω}
    {w : (s : Nat) → Var Γ s → Nat} (stands : ∀ s v h, K (z (w s v)) s h = κ s v) : ∀ {xs : List Nat}, xs.Nodup →
      (∀ u ∈ xs, ∀ v ∈ xs, z u = z v → u = v) → (∀ u ∈ xs, ∀ s v, z (w s v) ≠ z u) →
        ∀ (s : Nat) (v : Var (xs.map srt ++ Γ) s) h,
          K.new srt z xs (z (front (xs.map srt) (fun j => xs.getD j 0) w s v)) s h =
            liftVarMap L.map.sortMap κ (xs.map srt) s v
  | [], _, _, _, s, v, h => stands s v h
  | _ :: _, _, _, _, _, .zero, h => Layout.Placing.new_own h ⟨rfl, rfl⟩
  | u :: us, nodup, distinct, old, s, .succ v, h => by
    have other : z (front (us.map srt) (fun j => us.getD j 0) w s v) ≠ z u := by
      refine front_all (P := fun (_ : Nat) (y : Nat) => z y ≠ z u) (fun s v => old u (List.mem_cons_self ..) s v)
        (us.map srt) (fun j => us.getD j 0) (fun j hj => ?_) s v
      have hj' : j < us.length := by simpa using hj
      have at_j : us.getD j 0 = us[j] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
      rw [at_j]
      intro same
      have member := List.getElem_mem hj'
      exact (List.nodup_cons.mp nodup).1
        (distinct _ (List.mem_cons_of_mem _ member) u (List.mem_cons_self ..) same ▸ member)
    exact (Layout.Placing.new_next h fun e => other e.1).trans (congrArg Var.succ (new_positioned stands
      (List.nodup_cons.mp nodup).2 (fun a ha b hb => distinct a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (fun a ha => old a (List.mem_cons_of_mem _ ha)) s v h))
end

/-! ## Terms of the page for the arguments of a theorem -/

section
variable {H : Sorts} {V : Type} {T : Kernel.Theory} {cs : List (Scheme H Constructor)}
  {L : Layout T.termSignature cs V} {ctx c : Context} {Ω : List (Ty H V)}

variable (L ctx) in
/-- The value of a term of the page, with given values for the regular variables of the context. -/
noncomputable abbrev valueWith (names : Names (Fin (regularPositions ctx).length)) {a : Ty H V}
    (p : Tm (contextNames L ctx) Ω a) (ν : Valuation Ω) : Value :=
  value (withNames (d := (contextNames L ctx).arity) (L.algebra (symbolValue T.termSignature T.definitions)) names) p ν

variable (T ctx) in
/-- The value of an expression, with given values for the regular variables of the context. -/
noncomputable abbrev readWith (names : Names (Fin (regularPositions ctx).length)) (e : Preterm) (M : Stack) : Value :=
  eval (symbolValue T.termSignature T.definitions) (reading ctx (regularPositions ctx) names) e [] M

/-- The term of the page says what the expression says, if the bound variables stand for the variables given. -/
def Layout.Placing.Expresses (K : L.Placing c Ω) {s : Nat} (p : Tm (contextNames L ctx) Ω (L.srt s)) (e : Preterm) : Prop :=
  ∀ names (ν : Valuation Ω) (M : Stack), Proper c M → K.Agrees ν M → valueWith L ctx names p ν = readWith T ctx names e M

/-- **Terms of the page for the arguments of a theorem**: normal terms for the regular variables, and variables for the
parameters of the clause. -/
structure Represents (K : L.Placing c Ω) (arguments : Context) (parameters : List Nat) (as : List Preterm)
    (θ : Supply L arguments (contextNames L ctx) Ω) (κ : VarMap L.map.sortMap (sorts arguments parameters ++ []) Ω) :
    Prop where
  normal : ∀ i, L.Normal T.definitions (θ i)
  given : ∀ (i : Fin (regularPositions arguments).length) g, as[(regularPositions arguments)[i.val]]? = some g →
    ∀ names vs ν M,
      (∀ u ∈ scopeOf arguments (regularPositions arguments)[i.val], HasVar c (nameAt as u) g →
        lookup (nameAt as u) M = vs ((scopeOf arguments (regularPositions arguments)[i.val]).idxOf u)) →
      (∀ y s h, HasVar c y g → (∀ u ∈ scopeOf arguments (regularPositions arguments)[i.val], y ≠ nameAt as u) →
        lookup y M = ν (L.srt s) (K y s h)) →
          valueWith L ctx names (θ i) (under _ vs ν) = readWith T ctx names g M
  parameters : ∀ s v h, K (nameAt as (positioned arguments parameters noPosition s v)) s h = κ s v
  disjoint : Disjoint L θ κ

variable {allowed : Nat → Prop} (defined : Defined T.termSignature T.definitions) (ext : Extended allowed ctx c)
  (inside : Inside ctx) {arguments : Context} {parameters : List Nat} {as : List Preterm}
  (admissible : Substitution.Admissible T.termSignature arguments c as)
include defined ext inside admissible

omit defined ext inside in
theorem name_positioned (bound : ∀ x ∈ parameters, x ∈ boundPositions arguments) (s : Nat)
    (v : Var (sorts arguments parameters ++ []) s) :
    c[nameAt as (positioned arguments parameters noPosition s v)]? = some (.bound s) := by
  have here := positioned_known (c := arguments) (ys := parameters) (fun y hy => by
    obtain ⟨s, known⟩ := (mem_boundPositions_iff _ _).mp (bound y hy)
    rw [sortAt_of known]
    exact known) s v
  have := (name_known admissible (bound _ (positioned_mem s v))).2.2
  rwa [sortAt_of here] at this

theorem represents_exists (nodup : parameters.Nodup) (bound : ∀ x ∈ parameters, x ∈ boundPositions arguments)
    {K : L.Placing c Ω} (different : K.Different) :
    ∃ (θ : Supply L arguments (contextNames L ctx) Ω) (κ : _), Represents K arguments parameters as θ κ := by
  have binding : ∀ {x u : Nat}, u ∈ scopeOf arguments x → u ∈ boundPositions arguments := fun hu =>
    (mem_boundPositions_iff _ _).mpr ⟨_, bound_of_scope hu⟩
  have supply : ∀ i : Fin (regularPositions arguments).length, ∃ q : Tm (contextNames L ctx)
      ((nameArity arguments (regularPositions arguments) i).1.map L.map.sortMap ++ Ω)
      (L.srt (nameArity arguments (regularPositions arguments) i).2), L.Normal T.definitions q ∧
        ∃ g, as[(regularPositions arguments)[i.val]]? = some g ∧ (∀ names vs ν M,
          (∀ u ∈ scopeOf arguments (regularPositions arguments)[i.val], HasVar c (nameAt as u) g →
            lookup (nameAt as u) M = vs ((scopeOf arguments (regularPositions arguments)[i.val]).idxOf u)) →
          (∀ y s h, HasVar c y g → (∀ u ∈ scopeOf arguments (regularPositions arguments)[i.val], y ≠ nameAt as u) →
            lookup y M = ν (L.srt s) (K y s h)) →
              valueWith L ctx names q (under _ vs ν) = readWith T ctx names g M) ∧
          ∀ {a : Ty H V} (x : Var Ω a), (∀ y s h, HasVar c y g →
              (∀ u ∈ scopeOf arguments (regularPositions arguments)[i.val], y ≠ nameAt as u) →
                sameVar (S := Constructor.signature (Terms cs) V) x (K y s h) = false) →
            countVar (S := ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx))
              (weakenVar (S := ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx)) _ x) q = 0 := by
    intro i
    obtain ⟨s, deps, known⟩ := (mem_regularPositions_iff _ _).mp (List.getElem_mem i.isLt)
    obtain ⟨g, hg, typed⟩ := regular_at admissible.typed known
    have sort : sortAt arguments (regularPositions arguments)[i.val] = s := sortAt_of known
    subst sort
    obtain ⟨q, normal, values, absent⟩ := L.supply_of defined ext inside typed K (srt := sortAt arguments)
      (z := nameAt as) (xs := scopeOf arguments (regularPositions arguments)[i.val])
      (fun u hu => (name_known admissible (binding hu)).2.2)
      fun u hu v hv => name_distinct admissible (binding hu) (binding hv)
    exact ⟨q, normal, g, hg, values, absent⟩
  choose θ normal g hg given absent using supply
  refine ⟨θ, fun s v => K _ s (name_positioned admissible bound s v), normal, fun i g' hg' => ?_, fun _ _ _ => rfl, ?_, ?_⟩
  · obtain rfl := Option.some.inj ((hg i).symm.trans hg')
    exact given i
  · intro s s' v v'
    cases same : sameVar (S := tableSignature T.termSignature) v v' with
    | true =>
      cases sameVar_eq (S := tableSignature T.termSignature) v v' same
      exact sameVar_self _
    | false =>
      refine Bool.eq_false_iff.mpr fun equal => ?_
      have names := different _ _ _ _ _ _ equal
      have positions := name_distinct admissible (bound _ (positioned_mem s v)) (bound _ (positioned_mem s' v')) names
      exact Bool.false_ne_true (same.symm.trans (positioned_injective (signature := T.termSignature) nodup v v' positions))
  · intro i s v
    refine absent i _ fun y s' h occurs other => Bool.eq_false_iff.mpr fun equal => ?_
    obtain rfl := different _ _ _ _ _ _ equal
    exact other _ (name_regular admissible (bound _ (positioned_mem s v)) (List.getElem_mem i.isLt) (hg i) occurs) rfl

/-- **The clause with these terms says what the instance of the theorem says**, where the variables `xs` stand for new
variables of the page. -/
theorem Represents.expresses {K : L.Placing c Ω} {θ : Supply L arguments (contextNames L ctx) Ω}
    {κ : VarMap L.map.sortMap (sorts arguments parameters ++ []) Ω} (r : Represents K arguments parameters as θ κ)
    {xs : List Nat} (nodup : (xs ++ parameters).Nodup) (bound : ∀ x ∈ xs ++ parameters, x ∈ boundPositions arguments)
    {s : Nat} {t : TableTerm T.termSignature (unknowns arguments) (sorts arguments xs ++ (sorts arguments parameters ++ [])) s}
    {e e' : Preterm} (typed : HasType T.termSignature arguments e [] s)
    (substitutes : Substitutes (Substitution.ofList as) e e')
    (writes : Writes T.termSignature T.definitions arguments
      (positioned arguments xs (positioned arguments parameters noPosition)) t e) :
    (K.new (sortAt arguments) (nameAt as) xs).Expresses (ctx := ctx)
      (L.fill θ (fun _ v => weakenVar (S := Constructor.signature (Terms cs) V) _ v)
        (liftVarMap L.map.sortMap κ (sorts arguments xs)) t) e' := by
  intro names ν M proper agrees
  have covered : ∀ x ∈ regularPositions c, x ∈ regularPositions ctx := fun x hx => (ext.regularPositions_iff x).mp hx
  have faithful : Faithful c (reading ctx (regularPositions ctx) names) :=
    ext.reading inside names ▸ reading_faithful c names covered
  have own : ∀ u ∈ xs, u ∈ boundPositions arguments := fun u hu => bound u (List.mem_append_left _ hu)
  have positions : ∀ s v, positioned arguments xs (positioned arguments parameters noPosition) s v ∈ xs ++ parameters := by
    intro s v
    refine front_all (P := fun (_ : Nat) (y : Nat) => y ∈ xs ++ parameters)
      (fun s v => List.mem_append_right _ (positioned_mem s v)) (sorts arguments xs) (fun j => xs.getD j 0)
      (fun j hj => ?_) s v
    have hj' : j < xs.length := by simpa using hj
    have at_j : xs.getD j 0 = xs[j] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    rw [at_j]
    exact List.mem_append_left _ (List.getElem_mem hj')
  have place : ∀ s v, c[nameAt as (positioned arguments xs (positioned arguments parameters noPosition) s v)]? =
      some (.bound s) := by
    intro s v
    have sort : arguments[positioned arguments xs (positioned arguments parameters noPosition) s v]? = some (.bound s) := by
      have known : ∀ y ∈ xs ++ parameters, arguments[y]? = some (.bound (sortAt arguments y)) := fun y hy => by
        obtain ⟨s, known⟩ := (mem_boundPositions_iff _ _).mp (bound y hy)
        rw [sortAt_of known]
        exact known
      refine front_all (P := fun (s y : Nat) => arguments[y]? = some (Binder.bound s))
        (positioned_known fun y hy => known y (List.mem_append_right _ hy)) (sorts arguments xs) (fun j => xs.getD j 0)
        (fun j hj => ?_) s v
      have hj' : j < xs.length := by simpa using hj
      have at_j : xs.getD j 0 = xs[j] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
      rw [at_j, List.getElem_map]
      exact known _ (List.mem_append_left _ (List.getElem_mem hj'))
    have := (name_known admissible (bound _ (positions s v))).2.2
    rwa [sortAt_of sort] at this
  refine (L.value_fill _ names θ _ _ t ν).trans (Eq.trans ?_ (instantiated defined faithful admissible.typed
    (fun {u v y} hu hv name name' => name_distinct admissible hu hv ?_) M
    (supplied L (symbolValue T.termSignature T.definitions) names θ fun a v =>
      ν a (weakenVar (S := Constructor.signature (Terms cs) V) _ v)) ?_ typed
    (typed.substitute admissible.typed substitutes) substitutes (fun s v => bound _ (positions s v)) writes).symm)
  · refine congrArg (value _ t) (funext fun s => funext fun v => ?_)
    have stands := new_positioned (K := K) (srt := sortAt arguments) (z := nameAt as) (κ := κ)
      (w := positioned arguments parameters noPosition) r.parameters (List.nodup_append.mp nodup).1
      (fun u hu v hv => name_distinct admissible (own u hu) (own v hv))
      (fun u hu s v same => (List.nodup_append.mp nodup).2.2 u hu _ (positioned_mem s v)
        (name_distinct admissible (bound _ (List.mem_append_right _ (positioned_mem s v))) (own u hu) same).symm)
      s v (place s v)
    exact (congrArg (ν (L.srt s)) stands.symm).trans (agrees _ s (place s v)).symm
  · simp only [nameAt, name, name']
  · intro x hx a ha M' proper' present
    have all : ∀ i : Fin (regularPositions arguments).length, (regularPositions arguments)[i.val] = x →
        eval (symbolValue T.termSignature T.definitions) (reading ctx (regularPositions ctx) names) a []
            (enter (namesOf as) M' ++ M) =
          supplied L (symbolValue T.termSignature T.definitions) names θ
            (fun a v => ν a (weakenVar (S := Constructor.signature (Terms cs) V) _ v)) i
            ((scopeOf arguments x).map fun y => lookup y M') := by
      rintro i rfl
      refine (r.given i a ha names (fun j => ((scopeOf arguments (regularPositions arguments)[i.val]).map
        fun y => lookup y M').getD j junk) _ (enter (namesOf as) M' ++ M) (fun u hu _ => ?_)
        fun y s h occurs other => ?_).symm
      · have member : u ∈ boundPositions arguments := (mem_boundPositions_iff _ _).mpr ⟨_, bound_of_scope hu⟩
        rw [lookup_enter_at M (present u hu) fun u' hu' => ⟨fun name => ?_, fun same => same ▸ (name_known admissible member).2.1⟩]
        · have position := List.idxOf_lt_length_of_mem hu
          simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem position, List.getElem_idxOf]
        · obtain ⟨b, hb, fit⟩ := forall₂_left admissible.typed (namesOf_eq name)
          cases b with
          | regular s deps => exact absurd hb (proper' u' hu' s deps)
          | bound s =>
            refine name_distinct admissible ((mem_boundPositions_iff _ _).mpr ⟨s, hb⟩) member ?_
            simp only [nameAt, name, Option.getD_some]
      · have outside : y ∉ keys (enter (namesOf as) M') := fun member => by
          obtain ⟨u', hu', name⟩ := mem_keys_enter.mp member
          obtain ⟨b, hb, fit⟩ := forall₂_left admissible.typed (namesOf_eq name)
          cases b with
          | regular s deps => exact absurd hb (proper' u' hu' s deps)
          | bound s' =>
            have names : y = nameAt as u' := by simp [nameAt, name]
            subst names
            exact other u' (name_regular admissible ((mem_boundPositions_iff _ _).mpr ⟨s', hb⟩)
              (List.getElem_mem i.isLt) ha occurs) rfl
        rw [lookup_append, ite_eq_right outside, agrees y s h]
        rcases Layout.Placing.new_cases (K := K) h (fun u hu => (name_known admissible (own u hu)).2.2)
            fun u hu v hv => name_distinct admissible (own u hu) (own v hv) with ⟨u, hu, same, _⟩ | ⟨_, eq⟩
        · subst same
          exact absurd rfl (other u (name_regular admissible (own u hu) (List.getElem_mem i.isLt) ha occurs))
        · exact congrArg (ν (L.srt s)) eq
    exact all ⟨_, List.idxOf_lt_length_of_mem hx⟩ (List.getElem_idxOf _)
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
