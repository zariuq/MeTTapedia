module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Clauses

/-!
# The value of an instance of a clause

A clause's term with terms `θ` for its unknowns has the value of the clause's term, where each unknown is given
by the value of what is supplied for it (`Layout.value_fill`). So the two sides of an instance of a definition
have the same value (`definition_value`).

On the side of MM0, a statement of an axiom is instantiated by expressions for all the variables of the axiom.
`instantiated` compares the two: if each regular variable is given the same value on both sides, then the
instantiated expression has the value of the instance of the clause's term.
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
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)

/-! ## Values for variables in front -/

section
variable {Srt α β : Type} {Γ : List Srt}

theorem front_map (f : α → β) (w : (s : Srt) → Var Γ s → α) : ∀ (bs : List Srt) (zs : Nat → α) (s : Srt)
    (v : Var (bs ++ Γ) s), f (front bs zs w s v) = front bs (fun j => f (zs j)) (fun s v => f (w s v)) s v
  | [], _, _, _ => rfl
  | _ :: _, _, _, .zero => rfl
  | _ :: bs, zs, s, .succ v => front_map f w bs (fun i => zs (i + 1)) s v

theorem front_weaken {S : Signature} {Γ : Ctx S} (w : (s : S.Srt) → Var Γ s → α) : ∀ (bs : List S.Srt) (zs : Nat → α) (s : S.Srt)
    (v : Var Γ s), front bs zs w s (weakenVar (S := S) bs v) = w s v
  | [], _, _, _ => rfl
  | _ :: bs, zs, s, v => front_weaken w bs (fun i => zs (i + 1)) s v

theorem front_liftVarMap {Srt' : Type} {Δ : List Srt'} (f : Srt → Srt') (μ : VarMap f Γ Δ)
    (w : (s : Srt') → Var Δ s → α) : ∀ (bs : List Srt) (zs : Nat → α) (s : Srt) (v : Var (bs ++ Γ) s),
      front (bs.map f) zs w (f s) (liftVarMap f μ bs s v) = front bs zs (fun s v => w (f s) (μ s v)) s v
  | [], _, _, _ => rfl
  | _ :: _, _, _, .zero => rfl
  | _ :: bs, zs, s, .succ v => front_liftVarMap f μ w bs (fun i => zs (i + 1)) s v

theorem under_front (bs : List Srt) (vs : Nat → Value) (ν : Valuation Γ) : under bs vs ν = front bs vs ν := by
  induction bs generalizing vs with
  | nil => rfl
  | cons b bs ih =>
    funext s v
    cases v with
    | zero => rfl
    | succ v => exact congrFun (congrFun (ih _) s) v

/-- Every value is one in front or an old one. -/
theorem front_range (w : (s : Srt) → Var Γ s → α) : ∀ (bs : List Srt) (zs : Nat → α) (s : Srt)
    (v : Var (bs ++ Γ) s), (∃ j < bs.length, front bs zs w s v = zs j) ∨ ∃ v' : Var Γ s, front bs zs w s v = w s v'
  | [], _, _, v => .inr ⟨v, rfl⟩
  | _ :: _, _, _, .zero => .inl ⟨0, by simp, rfl⟩
  | _ :: bs, zs, s, .succ v => match front_range w bs (fun i => zs (i + 1)) s v with
    | .inl ⟨j, h, eq⟩ => .inl ⟨j + 1, by simpa using h, eq⟩
    | .inr ⟨v', eq⟩ => .inr ⟨v', eq⟩

/-- A property of the values in front and of the old values holds of all. -/
theorem front_all {P : Srt → α → Prop} {w : (s : Srt) → Var Γ s → α} (old : ∀ s v, P s (w s v)) :
    ∀ (bs : List Srt) (zs : Nat → α), (∀ j (h : j < bs.length), P bs[j] (zs j)) → ∀ (s : Srt) (v : Var (bs ++ Γ) s),
      P s (front bs zs w s v)
  | [], _, _, s, v => old s v
  | _ :: _, _, new, _, .zero => new 0 (by simp)
  | _ :: bs, _, new, s, .succ v =>
    front_all old bs _ (fun j h => new (j + 1) (by simpa using h)) s v
end

/-! ## Instances on the page -/

section
variable {H : Sorts} {V : Type} {signature : TermSignature} {defs : List (Nat × Definition.Body)}
  {cs : List (Scheme H Constructor)} (L : Layout signature cs V) {B : Frame (Constructor.signature (Terms cs) V)}
  {Ω Ω' : List (Ty H V)}

/-- The unknowns of a declaration as what is supplied for them. -/
noncomputable def supplied {arguments : Context} (S : Nat → (Nat → Closure) → Value) (names : Names B.Names)
    (θ : Supply L arguments B Ω) (ν : Valuation Ω) : Names (Fin (regularPositions arguments).length) :=
  suppliedNames (L.algebra S) names θ ν

theorem Layout.value_fill {arguments : Context} (S : Nat → (Nat → Closure) → Value) (names : Names B.Names)
    (θ : Supply L arguments B Ω) (ρ : (a : Ty H V) → Var Ω a → Var Ω' a) {Γ : List Nat}
    (κ : VarMap L.map.sortMap Γ Ω') {s : Nat} (t : TableTerm signature (unknowns arguments) Γ s) (ν : Valuation Ω') :
    value (withNames (L.algebra S) names) (L.fill θ ρ κ t) ν =
      value (withNames (tableAlgebra S) (supplied L S names θ fun a v => ν a (ρ a v))) t
        fun s v => ν (L.srt s) (κ s v) :=
  (value_act (L.algebra S) names θ (fun _ v => .var (ρ _ v)) (fun _ v => .var v) (L.embed κ t) ν).trans
    (L.value_embed S _ κ t ν)

theorem Layout.values_arguments {S : Nat → (Nat → Closure) → Value} {names : Names B.Names} {arguments : Context}
    (ν : Valuation Ω) : ∀ (us : List Nat)
      (θ : (i : Fin us.length) → Tm B ((nameArity arguments us i).1.map L.map.sortMap ++ Ω)
        (L.srt (nameArity arguments us i).2)) (i : Fin us.length),
      (values (withNames (L.algebra S) names) (L.arguments arguments us θ) ν).getD i.val (fun _ => junk) =
        fun vs => value (withNames (L.algebra S) names) (θ i) (under _ vs ν)
  | _ :: _, _, ⟨0, _⟩ => rfl
  | _ :: us, θ, ⟨i + 1, h⟩ =>
    Layout.values_arguments ν us (fun i => θ i.succ) ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Arguments of an operation as closures, and what is supplied for the unknowns, are the same reading of the
variables. -/
theorem Layout.formals_supplied {S : Nat → (Nat → Closure) → Value} {names : Names B.Names} {arguments : Context}
    (θ : Supply L arguments B Ω) (ν : Valuation Ω) :
    formals arguments (argumentClosures arguments
        (values (withNames (L.algebra S) names) (L.arguments arguments _ θ) ν)) =
      reading arguments (regularPositions arguments) (supplied L S names θ ν) := by
  funext x M
  by_cases hx : x ∈ regularPositions arguments
  · obtain ⟨s, deps, known⟩ := (mem_regularPositions_iff _ _).mp hx
    have inside : x < arguments.length := (List.getElem?_eq_some_iff.mp known).1
    rw [formals, ite_eq_left inside, argumentClosures, ite_eq_left hx, reading_regular _ hx hx,
      L.values_arguments ν (regularPositions arguments) θ ⟨_, List.idxOf_lt_length_of_mem hx⟩]
    refine congrArg (value (withNames (L.algebra S) names) (θ ⟨_, List.idxOf_lt_length_of_mem hx⟩))
      (under_congr ν _ fun j hj => ?_)
    have hj' : j < (scopeOf arguments x).length := by
      simpa [Layout.names, nameArity, argumentArity, List.getElem_idxOf] using hj
    simp [List.getD_eq_getElem?_getD, hj']
  · rw [reading_other hx, formals, argumentClosures, ite_eq_right hx, ite_self]

/-- **The two sides of an instance of a definition have the same value.** -/
theorem definition_value (defined : Defined signature defs) {c : DefinitionClause signature} (states : c.States defs)
    (names : Names B.Names) (θ : Supply L c.declaration.arguments B Ω) (ν : Valuation Ω) :
    value (withNames (L.algebra (symbolValue signature defs)) names)
        (L.applied ⟨c.symbol, c.declaration, c.known, rfl⟩ θ) ν =
      value (withNames (L.algebra (symbolValue signature defs)) names)
        (L.fill θ (fun _ v => v) noVariables c.right) ν := by
  obtain ⟨body, found, writes, _⟩ := states
  refine Eq.trans (L.algebra_image _ ⟨c.symbol, c.declaration, c.known, rfl⟩ _) ?_
  refine Eq.trans ?_ (L.value_fill (symbolValue signature defs) names θ _ _ c.right ν).symm
  refine Eq.trans ?_ ((writes _ []).trans (congrArg (value _ c.right) (funext fun s => funext fun v => nomatch v)))
  refine (symbolValue_defined defined.layered found _).trans ?_
  rw [argumentsOf_eq c.known, values_castArgsArity, L.formals_supplied]
end

/-! ## Instances in MM0 -/

section
variable {signature : TermSignature} {defs : List (Nat × Definition.Body)} {ctx arguments : Context}
  {κ : Nat → Closure} {as : List Preterm}

/-- Entries that repeat what a stack says change nothing. -/
theorem lookup_own {L : Stack} (y : Nat) : ∀ {M : Stack}, (∀ p ∈ M, p.2 = lookup p.1 L) →
    lookup y (M ++ L) = lookup y L
  | [], _ => rfl
  | p :: M, own => by
    rw [List.cons_append, lookup_cons, lookup_own y fun q hq => own q (List.mem_cons_of_mem _ hq)]
    split
    · next h => rw [own p (List.mem_cons_self ..), h]
    · rfl

theorem lookup_given (f : Nat → Value) {x : Nat} : ∀ {xs : List Nat}, x ∈ xs →
    lookup x (xs.map fun x => (x, f x)) = f x
  | y :: xs, h => by
    rw [List.map_cons, lookup_cons]
    split
    · next same => rw [same]
    · next other => exact lookup_given f ((List.mem_cons.mp h).resolve_left other)

/-- **An instance of a statement of an axiom.** The expressions `as` stand for the variables of the axiom, different
variables for different bound variables. If each regular variable has the value that `names` gives, then the
instance of `e` has the value of a term `t` that says what `e` says. -/
theorem instantiated (defined : Defined signature defs) (faithful : Faithful ctx κ)
    (fits : List.Forall₂ (FitsBinder signature ctx) as arguments)
    (distinct : ∀ {u v y : Nat}, u ∈ boundPositions arguments → v ∈ boundPositions arguments →
      namesOf as u = some y → namesOf as v = some y → u = v)
    (L : Stack) (names : Names (Fin (regularPositions arguments).length))
    (given : ∀ (x : Nat) (hx : x ∈ regularPositions arguments) (a : Preterm), as[x]? = some a → ∀ M, Proper arguments M →
      (∀ y ∈ scopeOf arguments x, y ∈ keys M) →
        eval (symbolValue signature defs) κ a [] (enter (namesOf as) M ++ L) =
          names ⟨(regularPositions arguments).idxOf x, List.idxOf_lt_length_of_mem hx⟩
            ((scopeOf arguments x).map fun y => lookup y M))
    {e e' : Preterm} {s : Nat} (typed : HasType signature arguments e [] s) (typed' : HasType signature ctx e' [] s)
    (h : Substitutes (Substitution.ofList as) e e') {Γ : List Nat} {w : (s : Nat) → Var Γ s → Nat}
    (bound : ∀ s v, w s v ∈ boundPositions arguments) {t : TableTerm signature (unknowns arguments) Γ s}
    (writes : Writes signature defs arguments w t e) :
    eval (symbolValue signature defs) κ e' [] L =
      value (withNames (tableAlgebra (symbolValue signature defs)) names) t
        fun s v => lookup ((namesOf as (w s v)).getD 0) L := by
  let M : Stack := (boundPositions arguments).map fun x => (x, lookup ((namesOf as x).getD 0) L)
  have inside : keys M = boundPositions arguments := by simp [M, keys, Function.comp_def]
  have own : ∀ p ∈ enter (namesOf as) M, p.2 = lookup p.1 L := by
    intro p hp
    simp only [enter, List.mem_filterMap, M, List.mem_map] at hp
    obtain ⟨_, ⟨x, _, rfl⟩, hp⟩ := hp
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hp
    simp [hy]
  have proper : Proper arguments M := by
    intro y hy s deps known
    rw [inside, mem_boundPositions_iff] at hy
    obtain ⟨_, hy⟩ := hy
    exact absurd (hy.symm.trans known) (by simp)
  have first := eval_local (S := symbolValue signature defs) faithful typed' (L := L) (L' := enter (namesOf as) M ++ L)
    fun y _ _ _ => (lookup_own y own).symm
  refine first.trans ((eval_substitute L typed h M).trans ?_)
  refine (eval_congr (κ' := reading arguments (regularPositions arguments) names)
    (scoped_all typed (boundPositions arguments) fun _ hy => hy) (symbolsWithin_all (respects defined) e) ?_ proper
    fun y hy => inside.symm ▸ hy).trans ((writes names M).trans (congrArg (value _ t) ?_))
  · intro x b known K properK insideK
    cases b with
    | bound s =>
      obtain ⟨y, at_x, name, in_ctx⟩ := name_at_bound fits known
      have here : x ∈ boundPositions arguments := (mem_boundPositions_iff _ _).mpr ⟨s, known⟩
      rw [reading_bound known]
      simp only [Substitution.ofList, at_x, Option.getD_some, eval, faithful.bound in_ctx]
      refine lookup_enter_at (names := namesOf as) L (insideK x (by simp [needs_bound known])) fun u hu => ⟨fun hy => ?_, ?_⟩
      · obtain ⟨c, hc, _⟩ := forall₂_left fits (namesOf_eq hy)
        cases c with
        | bound s' => exact distinct ((mem_boundPositions_iff _ _).mpr ⟨s', hc⟩) here hy name
        | regular s' deps => exact absurd hc (properK u hu s' deps)
      · rintro rfl
        exact name
    | regular s deps =>
      obtain ⟨a, at_x, _⟩ := regular_at fits known
      have hx := (mem_regularPositions_iff _ _).mpr ⟨s, deps, known⟩
      rw [reading_regular names hx hx]
      simp only [Substitution.ofList, at_x, Option.getD_some]
      exact given x hx a at_x K properK fun y hy => insideK y (scopeOf_eq_needs hx ▸ hy)
  · funext s v
    exact lookup_given (fun x => lookup ((namesOf as x).getD 0) L) (bound s v)
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
