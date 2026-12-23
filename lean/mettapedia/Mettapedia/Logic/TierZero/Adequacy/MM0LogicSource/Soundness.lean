module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.ClauseValues

/-!
# Sequents that hold in MM0

A sequent of a page is read in MM0 with respect to a context of a theorem and its hypotheses. The variables of
the page at sorts of the table stand for bound variables of MM0, different ones for different variables.
`theorem(p)` says that MM0 proves an expression with the value of `p`, in a context with as many dummy
variables as wanted. `l == r` says that both sides have the same value.

`Valid` is the meaning of a sequent. It is closed under the core of the page, under the inferences of equality,
under the definitions of the specification and under the inference for dummy variables. The axioms follow in
another file.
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
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open FamilyFormation (equation equations Equality)
open HypotheticalJudgments (JudgmentAt)

variable {H : Sorts} {V : Type} {T : Kernel.Theory} {cs : List (Scheme H Constructor)}
  (L : Layout T.termSignature cs V) (ctx : Context) (hyps : List Preterm) {Ω : List (Ty H V)}

/-- The names of a sequent: the regular variables of the context. -/
abbrev contextNames : Frame (Constructor.signature (Terms cs) V) := L.names (unknowns ctx)

/-- The value of a term of the page, with the regular variables of the context as themselves. -/
noncomputable abbrev meaning {a : Ty H V} (p : Tm (contextNames L ctx) Ω a) (ν : Valuation Ω) : Value :=
  value (withNames (d := (contextNames L ctx).arity) (L.algebra (symbolValue T.termSignature T.definitions))
    (distinctNames fun i : Fin (regularPositions ctx).length => (regularPositions ctx)[i.val])) p ν

/-- The values of arguments. -/
noncomputable abbrev meanings {as : List (List (Ty H V) × Ty H V)}
    (xs : Args (ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx)) as Ω) (ν : Valuation Ω) :
    List ((Nat → Value) → Value) :=
  values (withNames (d := (contextNames L ctx).arity) (L.algebra (symbolValue T.termSignature T.definitions))
    (distinctNames fun i : Fin (regularPositions ctx).length => (regularPositions ctx)[i.val])) xs ν

/-- The value of an argument without binders. -/
def valueAt (gs : List ((Nat → Value) → Value)) (j : Nat) : Value := gs.getD j (fun _ => junk) fun _ => junk

/-- **MM0 proves an expression with a given value**, in every context with further dummy variables, if it may add
dummy variables of its own. -/
def Provides (T : Kernel.Theory) (ctx : Context) (hyps : List Preterm) (c : Stack → Value) (s : Nat) (ctx' : Context) :
    Prop :=
  ∀ ctx₁, Extended (DummyAllowedVal T) ctx' ctx₁ → ∃ ctx₂, Extended (DummyAllowedVal T) ctx₁ ctx₂ ∧ ∃ e,
    HasType T.termSignature ctx₂ e [] s ∧
      (∀ M, eval (symbolValue T.termSignature T.definitions) (plainReading ctx (regularPositions ctx)) e [] M = c M) ∧
        Proves T ctx₂ hyps e

theorem Provides.extended {T : Kernel.Theory} {ctx : Context} {hyps : List Preterm} {c : Stack → Value} {s : Nat}
    {ctx' ctx'' : Context} (h : Provides T ctx hyps c s ctx') (more : Extended (DummyAllowedVal T) ctx' ctx'') :
    Provides T ctx hyps c s ctx'' := fun ctx₁ ext => h ctx₁ (more.trans ext)

/-! ## What a judgment says -/

/-- The variables of the page stand for these positions. -/
abbrev along (w : (a : Ty H V) → Var Ω a → Nat) (M : Stack) : Valuation Ω := fun a v => lookup (w a v) M

/-- The sort argument of the judgment. -/
abbrev sortOf (τ : Parameter ["S"] → Ty H V) : Ty H V := τ ⟨"S", by decide⟩

/-- An equation says that its sides have the same value. Other judgments say nothing here. -/
def Balanced : JudgmentAt (SortInstantiation.arities (Terms cs) Judged V) (contextNames L ctx) Ω → Prop
  | ⟨⟨.inl (0 : Fin 1), _⟩, _⟩ => True
  | ⟨⟨.inr (.holds .equation), _⟩, xs⟩ => ∀ ν, valueAt (meanings L ctx xs ν) 0 = valueAt (meanings L ctx xs ν) 1
  | ⟨⟨.inr (.holds .step), _⟩, _⟩ => True
  | ⟨⟨.inr .path, _⟩, _⟩ => True
  | ⟨⟨.inr .apart, _⟩, _⟩ => True

/-- **What a judgment says in MM0**, in a context, with positions for the variables of the page. -/
def Says (ctx' : Context) (w : (a : Ty H V) → Var Ω a → Nat) :
    JudgmentAt (SortInstantiation.arities (Terms cs) Judged V) (contextNames L ctx) Ω → Prop
  | ⟨⟨.inl (0 : Fin 1), τ⟩, xs⟩ => ∀ s, sortOf τ = L.srt s →
      Provides T ctx hyps (fun M => valueAt (meanings L ctx xs (along w M)) 0) s ctx'
  | ⟨⟨.inr (.holds .equation), _⟩, xs⟩ => ∀ ν, valueAt (meanings L ctx xs ν) 0 = valueAt (meanings L ctx xs ν) 1
  | ⟨⟨.inr (.holds .step), _⟩, _⟩ => True
  | ⟨⟨.inr .path, _⟩, _⟩ => True
  | ⟨⟨.inr .apart, _⟩, _⟩ => True

variable {L ctx hyps}

theorem says_theorem {ctx' : Context} {w : (a : Ty H V) → Var Ω a → Nat} {a : Ty H V}
    (p : Tm (contextNames L ctx) Ω a) : Says L ctx hyps ctx' w (theoremOf p) ↔
      ∀ s, a = L.srt s → Provides T ctx hyps (fun M => meaning L ctx p (along w M)) s ctx' := Iff.rfl

theorem balanced_equation {a : Ty H V} (l r : Tm (contextNames L ctx) Ω a) :
    Balanced L ctx (equation (js := coreJudgments) l r) ↔ ∀ ν, meaning L ctx l ν = meaning L ctx r ν := Iff.rfl

theorem says_balanced {ctx' : Context} {w : (a : Ty H V) → Var Ω a → Nat} :
    (j : JudgmentAt (SortInstantiation.arities (Terms cs) Judged V) (contextNames L ctx) Ω) →
      Says L ctx hyps ctx' w j → Balanced L ctx j
  | ⟨⟨.inl (0 : Fin 1), _⟩, _⟩, _ => trivial
  | ⟨⟨.inr (.holds .equation), _⟩, _⟩, h => h
  | ⟨⟨.inr (.holds .step), _⟩, _⟩, h => h
  | ⟨⟨.inr .path, _⟩, _⟩, h => h
  | ⟨⟨.inr .apart, _⟩, _⟩, h => h

theorem meanings_weaken (bs : List (Ty H V)) {as : List (List (Ty H V) × Ty H V)}
    (xs : Args (ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx)) as Ω) (ν : Valuation (bs ++ Ω)) :
    meanings L ctx (renameArgs (S := ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx))
        (fun _ v => weakenVar (S := Constructor.signature (Terms cs) V) bs v) xs) ν =
      meanings L ctx xs fun a v => ν a (weakenVar (S := Constructor.signature (Terms cs) V) bs v) :=
  values_rename _ _ xs ν

theorem balanced_weaken (bs : List (Ty H V)) :
    (j : JudgmentAt (SortInstantiation.arities (Terms cs) Judged V) (contextNames L ctx) Ω) →
      Balanced L ctx j → Balanced L ctx (j.weaken bs)
  | ⟨⟨.inl (0 : Fin 1), _⟩, _⟩, _ => trivial
  | ⟨⟨.inr (.holds .equation), _⟩, xs⟩, h => fun ν =>
    (congrArg (fun gs => valueAt gs 0) (meanings_weaken bs xs ν)).trans
      ((h _).trans (congrArg (fun gs => valueAt gs 1) (meanings_weaken bs xs ν)).symm)
  | ⟨⟨.inr (.holds .step), _⟩, _⟩, h => h
  | ⟨⟨.inr .path, _⟩, _⟩, h => h
  | ⟨⟨.inr .apart, _⟩, _⟩, h => h

/-- What is said remains true with more dummy variables in MM0. -/
theorem says_extended {ctx' ctx'' : Context} (more : Extended (DummyAllowedVal T) ctx' ctx'')
    {w : (a : Ty H V) → Var Ω a → Nat} :
    (j : JudgmentAt (SortInstantiation.arities (Terms cs) Judged V) (contextNames L ctx) Ω) →
      Says L ctx hyps ctx' w j → Says L ctx hyps ctx'' w j
  | ⟨⟨.inl (0 : Fin 1), _⟩, _⟩, h => fun s sort => (h s sort).extended more
  | ⟨⟨.inr (.holds .equation), _⟩, _⟩, h => h
  | ⟨⟨.inr (.holds .step), _⟩, _⟩, h => h
  | ⟨⟨.inr .path, _⟩, _⟩, h => h
  | ⟨⟨.inr .apart, _⟩, _⟩, h => h

/-- What is said remains true with more variables on the page and more dummy variables in MM0. -/
theorem says_weaken {ctx' ctx'' : Context} (more : Extended (DummyAllowedVal T) ctx' ctx'') (bs : List (Ty H V))
    {w : (a : Ty H V) → Var Ω a → Nat} (w' : (a : Ty H V) → Var (bs ++ Ω) a → Nat)
    (same : ∀ a (v : Var Ω a), w' a (weakenVar (S := Constructor.signature (Terms cs) V) bs v) = w a v) :
    (j : JudgmentAt (SortInstantiation.arities (Terms cs) Judged V) (contextNames L ctx) Ω) →
      Says L ctx hyps ctx' w j → Says L ctx hyps ctx'' w' (j.weaken bs)
  | ⟨⟨.inl (0 : Fin 1), τ⟩, xs⟩, h => fun s sort => by
    refine cast (congrArg (fun c => Provides T ctx hyps c s ctx'') (funext fun M => ?_)) ((h s sort).extended more)
    refine congrArg (fun gs => valueAt gs 0) (Eq.trans ?_ (meanings_weaken bs xs (along w' M)).symm)
    exact congrArg (meanings L ctx xs) (funext fun a => funext fun v => congrArg (lookup · M) (same a v).symm)
  | ⟨⟨.inr (.holds .equation), τ⟩, xs⟩, h => balanced_weaken bs ⟨⟨.inr (.holds .equation), τ⟩, xs⟩ h
  | ⟨⟨.inr (.holds .step), _⟩, _⟩, h => h
  | ⟨⟨.inr .path, _⟩, _⟩, h => h
  | ⟨⟨.inr .apart, _⟩, _⟩, h => h

/-! ## Sequents that hold -/

variable (L) in
/-- The variables of the page at sorts of the table stand for different bound variables of these sorts. -/
structure Fits (w : (a : Ty H V) → Var Ω a → Nat) (ctx' : Context) : Prop where
  known : ∀ s (v : Var Ω (L.srt s)), ctx'[w _ v]? = some (.bound s)
  distinct : ∀ {s s' : Nat} (v : Var Ω (L.srt s)) (v' : Var Ω (L.srt s')), w _ v = w _ v' →
    sameVar (S := Constructor.signature (Terms cs) V) v v' = true

variable (L ctx hyps) in
/-- **A sequent of the page holds in MM0**: whatever bound variables its variables stand for, in whatever context, the
conclusion is true if the hypotheses are. An equation is true independently of a context. -/
def Valid (q : Query Judged (contextNames L ctx)) : Prop :=
  ((∀ j ∈ q.hypotheses, Balanced L ctx j) → Balanced L ctx q.conclusion) ∧
    ∀ (ctx' : Context) (w : (a : Ty H V) → Var q.context a → Nat), Extended (DummyAllowedVal T) ctx ctx' →
      Fits L w ctx' → (∀ j ∈ q.hypotheses, Says L ctx hyps ctx' w j) → Says L ctx hyps ctx' w q.conclusion

variable {hs : Facts Judged (contextNames L ctx) Ω}

/-- For equations it is enough to compare values. -/
theorem valid_equation {a : Ty H V} {l r : Tm (contextNames L ctx) Ω a}
    (same : (∀ j ∈ hs, Balanced L ctx j) → ∀ ν, meaning L ctx l ν = meaning L ctx r ν) :
    Valid L ctx hyps ⟨Ω, hs, equation (js := coreJudgments) l r⟩ :=
  ⟨same, fun _ _ _ _ holds => same fun j mem => says_balanced j (holds j mem)⟩

theorem Valid.equal {a : Ty H V} {l r : Tm (contextNames L ctx) Ω a}
    (valid : Valid L ctx hyps ⟨Ω, hs, equation (js := coreJudgments) l r⟩) (holds : ∀ j ∈ hs, Balanced L ctx j) :
    ∀ ν, meaning L ctx l ν = meaning L ctx r ν := valid.1 holds

theorem valid_theorem {a : Ty H V} {p : Tm (contextNames L ctx) Ω a}
    (provides : ∀ (ctx' : Context) (w : (a : Ty H V) → Var Ω a → Nat), Extended (DummyAllowedVal T) ctx ctx' →
      Fits L w ctx' → (∀ j ∈ hs, Says L ctx hyps ctx' w j) → ∀ s, a = L.srt s →
        Provides T ctx hyps (fun M => meaning L ctx p (along w M)) s ctx') :
    Valid L ctx hyps ⟨Ω, hs, theoremOf p⟩ := ⟨fun _ => trivial, provides⟩

variable (L ctx hyps) in
/-- **The core holds in MM0.** -/
theorem valid_core : Closed (Valid L ctx hyps) where
  hypothesis mem := ⟨fun all => all _ mem, fun _ _ _ _ all => all _ mem⟩
  conversion := fun {_} _ {a} p q hp hq => valid_theorem fun ctx' w ext fits holds s sort => by
    have equal := hq.equal fun j mem => says_balanced j (holds j mem)
    exact cast (congrArg (fun c => Provides T ctx hyps c s ctx') (funext fun M => equal (along w M)))
      (hp.2 ctx' w ext fits holds s sort)

theorem balanced_below (bs : List (Ty H V)) (all : ∀ j ∈ hs, Balanced L ctx j) :
    ∀ j ∈ weakened bs hs, Balanced L ctx j := by
  intro j mem
  obtain ⟨i, original, rfl⟩ := List.mem_map.mp mem
  exact balanced_weaken bs i (all i original)

theorem meanings_equal (holds : ∀ j ∈ hs, Balanced L ctx j) : ∀ {places : List (List (Ty H V) × Ty H V)}
    (xs ys : Args (ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx)) places Ω),
    (∀ q ∈ equations (js := coreJudgments) hs xs ys, Valid L ctx hyps q) → ∀ ν, meanings L ctx xs ν = meanings L ctx ys ν
  | _, .nil, .nil, _, _ => rfl
  | _, .cons (bs := bs) x xs, .cons y ys, all, ν => by
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp all
    exact congrArg₂ List.cons (funext fun vs => Valid.equal first (balanced_below bs holds) (under bs vs ν))
      (meanings_equal holds xs ys rest ν)

variable (L ctx hyps) in
/-- **Having the same value has the inferences of equality.** -/
theorem valid_equality : Equality (js := coreJudgments) (Valid L ctx hyps) where
  refl _ _ _ := valid_equation fun _ _ => rfl
  symm h := valid_equation fun holds ν => (h.equal holds ν).symm
  trans h k := valid_equation fun holds ν => (h.equal holds ν).trans (k.equal holds ν)
  congr o xs ys all := valid_equation fun holds ν => congrArg (withNames (d := (contextNames L ctx).arity)
    (L.algebra (symbolValue T.termSignature T.definitions))
    (distinctNames fun i : Fin (regularPositions ctx).length => (regularPositions ctx)[i.val]) o)
      (meanings_equal holds xs ys all ν)

/-- Definitions hold. -/
theorem valid_definition (defined : Defined T.termSignature T.definitions) {c : DefinitionClause T.termSignature}
    (states : c.States T.definitions) (θ : Supply L c.declaration.arguments (contextNames L ctx) Ω) :
    Valid L ctx hyps ⟨Ω, hs, equation (js := coreJudgments) (L.applied ⟨c.symbol, c.declaration, c.known, rfl⟩ θ)
      (L.fill θ (fun _ v => v) noVariables c.right)⟩ :=
  valid_equation fun _ ν => definition_value L defined states _ θ ν

/-! ## New variables -/

/-- Positions for new variables of the page: the positions `zs` for the new ones, in front. -/
theorem Fits.front {ctx' ctx'' : Context} {w : (a : Ty H V) → Var Ω a → Nat} (fits : Fits L w ctx')
    (more : Extended (DummyAllowedVal T) ctx' ctx'') {bs : List Nat} {zs : Nat → Nat}
    (new : ∀ j (h : j < bs.length), ctx''[zs j]? = some (.bound bs[j]))
    (different : ∀ i j, i < bs.length → j < bs.length → zs i = zs j → i = j)
    (apart : ∀ j, j < bs.length → ∀ s (v : Var Ω (L.srt s)), zs j ≠ w _ v) :
    Fits L (Ω := bs.map L.map.sortMap ++ Ω) (MM0LogicSource.front (bs.map L.map.sortMap) zs w) ctx'' := by
  induction bs generalizing zs with
  | nil => exact ⟨fun s v => more.at (fits.known s v), fits.distinct⟩
  | cons b bs ih =>
    have rest := ih (zs := fun i => zs (i + 1)) (fun j h => new (j + 1) (by simpa using h))
      (fun i j hi hj same => Nat.succ.inj (different (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) same))
      (fun j h => apart (j + 1) (by simpa using h))
    have never : ∀ s (v : Var (bs.map L.map.sortMap ++ Ω) (L.srt s)),
        zs 0 ≠ MM0LogicSource.front (bs.map L.map.sortMap) (fun i => zs (i + 1)) w _ v := by
      intro s v same
      rcases front_range w (bs.map L.map.sortMap) (fun i => zs (i + 1)) _ v with ⟨j, h, eq⟩ | ⟨v', eq⟩
      · exact absurd (different 0 (j + 1) (by simp) (by simpa using h) (same.trans eq)) (by simp)
      · exact apart 0 (by simp) s v' (same.trans eq)
    constructor
    · intro s v
      rcases var_cases (show Var (L.srt b :: (bs.map L.map.sortMap ++ Ω)) (L.srt s) from v) with ⟨eq, rfl⟩ | ⟨v, rfl⟩
      · obtain rfl := L.sorts eq
        exact new 0 (by simp)
      · exact rest.known s v
    · intro s s' v v' same
      rcases var_cases (show Var (L.srt b :: (bs.map L.map.sortMap ++ Ω)) (L.srt s) from v) with ⟨eq, rfl⟩ | ⟨v, rfl⟩ <;>
        rcases var_cases (show Var (L.srt b :: (bs.map L.map.sortMap ++ Ω)) (L.srt s') from v') with ⟨eq', rfl⟩ | ⟨v', rfl⟩
      · obtain rfl := L.sorts eq
        obtain rfl := L.sorts eq'
        rfl
      · obtain rfl := L.sorts eq
        exact absurd same (never s' v')
      · obtain rfl := L.sorts eq'
        exact absurd same.symm (never s v)
      · exact rest.distinct v v' same

theorem Extended.one {T : Kernel.Theory} (ctx : Context) {s : Nat} (allowed : DummyAllowedVal T s) :
    Extended (DummyAllowedVal T) ctx (ctx ++ [.bound s]) :=
  Extended.of_sorts (ds := [s]) (by simpa using allowed)

theorem Extended.one_at (ctx : Context) (s : Nat) : (ctx ++ [Binder.bound s])[ctx.length]? = some (.bound s) := by simp

/-- **A dummy variable can be left out.** -/
theorem valid_dummy {s : Nat} (allowed : DummyAllowedVal T s) {a : Ty H V} (p : Tm (contextNames L ctx) Ω a)
    (h : Valid L ctx hyps ⟨[L.srt s] ++ Ω, weakened [L.srt s] hs, theoremOf
      (rename (S := ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx))
        (fun _ v => weakenVar (S := ParametricSource.ParameterTerms (Terms cs) (contextNames L ctx)) [L.srt s] v) p)⟩) :
    Valid L ctx hyps ⟨Ω, hs, theoremOf p⟩ := valid_theorem fun ctx' w ext fits holds r sort ctx₁ ext₁ => by
  have one := Extended.one ctx₁ allowed
  have new := Fits.front (bs := [s]) (zs := fun _ => ctx₁.length) fits (ext₁.trans one)
    (fun j hj => by simp only [List.length_singleton, Nat.lt_one_iff] at hj; subst hj; exact Extended.one_at ctx₁ s)
    (fun i j hi hj _ => by simp only [List.length_singleton, Nat.lt_one_iff] at hi hj; rw [hi, hj])
    (fun j _ s' v same => by
      have inside := (List.getElem?_eq_some_iff.mp (fits.known s' v)).1
      have := ext₁.length_le
      omega)
  have provided := h.2 _ (front [L.srt s] (fun _ => ctx₁.length) w) (ext.trans (ext₁.trans one)) new
    (fun j mem => by
      obtain ⟨i, original, rfl⟩ := List.mem_map.mp mem
      exact says_weaken (ext₁.trans one) [L.srt s] _ (fun _ v => front_weaken (S := Constructor.signature (Terms cs) V)
        w [L.srt s] _ _ v) i (holds i original))
    r sort _ (.refl _)
  obtain ⟨ctx₂, ext₂, e, typed, same, proves⟩ := provided
  refine ⟨ctx₂, one.trans ext₂, e, typed, fun M => (same M).trans ?_, proves⟩
  exact value_rename _ _ p _

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
