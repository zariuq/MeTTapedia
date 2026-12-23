module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.PeanoModel

/-!
# The Peano page is true of the natural numbers

`file_true`: whatever the theory of the file derives is true of the natural numbers, if its hypotheses are. So the theory
does not derive a statement that is false of them, and it does not derive everything.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open HypotheticalJudgments (JudgmentAt)
open FamilyFormation (Instances DerivesWith EqualityLaw Equality equation equations)
open Meaning (Of)

variable {V W : Type} {e : W → List Nat × Nat} {Ω : List (Ty H V)}

/-! ## The operations of the page -/

/-- **What the operations of the page mean.** -/
noncomputable def standardPage : Algebra (Constructor.signature (Terms constructors) V) Meaning := fun {_} o gs =>
  match o.1 with
  | .declared ⟨.inl i, _⟩ => standard i.val gs
  | .substitute _ _ => gs.getD 0 (fun _ => junk) fun _ => argument gs 1
  | _ => junk

theorem standardPage_image {s : Nat} (o : Operation peano.termSignature s) (gs : Arguments) :
    standardPage (Λ (V := V) |>.map.opMap o) gs = standardTable o gs := rfl

/-- The meaning of a term of the page. -/
noncomputable abbrev means (names : W → List Meaning → Meaning) {a : Ty H V} (p : Tm (Λ.names e) Ω a)
    (ν : Valuation Ω Meaning) : Meaning := value (withNames (d := (Λ.names (V := V) e).arity) standardPage names) p ν

theorem resultSorts : ∀ p ∈ peano.terms, p.1 < 18 ∧ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 1, 1, 1, 1].getD p.1 0 = p.2.resultSort := by
  decide +kernel

/-- A term of the table has a meaning of its sort. -/
theorem of_standard {f : Nat} {d : TermDecl} (known : peano.termSignature f = some d) (gs : Arguments) :
    Of d.resultSort (standard f gs) := by
  obtain ⟨small, sort⟩ := resultSorts _ (lookup_mem known)
  rw [← sort]
  clear sort known
  change f < 18 at small
  interval_cases f <;> exact ⟨_, rfl⟩

/-- Every variable of a sort of the table has a meaning of this sort. -/
def Good (ν : Valuation Ω Meaning) : Prop := ∀ (s : Nat) (v : Var Ω (Λ.srt s)), Of s (ν _ v)

theorem Good.under {ν : Valuation Ω Meaning} (good : Good ν) {b : Ty H V} {m : Meaning}
    (of : ∀ s, b = Λ.srt s → Of s m) : Good (MM0LogicSource.under [b] (fun _ => m) ν) := by
  intro s' v
  rcases var_cases v with ⟨same, rfl⟩ | ⟨w, rfl⟩
  · subst same
    exact of s' rfl
  · exact good s' w

theorem substitution_arguments {S : Signature} {Γ : List S.Srt} {a b : S.Srt} :
    (xs : Args S [([a], b), ([], a)] Γ) → ∃ (x : Term S (a :: Γ) b) (y : Term S Γ a), xs = .cons (bs := [a]) x (.cons (bs := []) y .nil)
  | .cons x (.cons y .nil) => ⟨x, y, rfl⟩

theorem name_value {S : Signature} {U : Type} {d : U → MetaArity S} {a : S.Srt} (o : ContextualFamily.Operator d a) :
    ∃ i, (d i).2 = a ∧ ∀ (A : Algebra S Meaning) (names : U → List Meaning → Meaning) (gs : Arguments),
      withNames (d := d) A names (.inr o) gs = names i (gs.map fun g => g fun _ => junk) := by
  cases o with
  | mk i => exact ⟨i, rfl, fun _ _ _ => rfl⟩

/-- **Every term of the page has a meaning of its sort.** -/
theorem of_means {names : W → List Meaning → Meaning} (named : ∀ i vs, Of (e i).2 (names i vs)) {a : Ty H V}
    (p : Tm (Λ.names e) Ω a) : ∀ ν, Good ν → ∀ s, a = Λ.srt s → Of s (means names p ν) := by
  refine termInduction (P := fun {Ω a} (p : Tm (Λ.names e) Ω a) => ∀ ν, Good ν → ∀ s, a = Λ.srt s → Of s (means names p ν))
    (fun v ν good s same => ?_) (fun {Ω a} o xs each ν good s same => ?_) p
  · subst same
    exact good s v
  · cases o with
    | inl o =>
      subst same
      rcases Λ.complete o with ⟨o', rfl⟩ | ⟨a, b, h⟩
      · have of := of_standard o'.known (values (withNames (d := (Λ.names (V := V) e).arity) standardPage names) xs ν)
        rw [o'.result] at of
        exact of
      · obtain ⟨o, sort⟩ := o
        change o = _ at h
        subst h
        change b = _ at sort
        subst sort
        obtain ⟨x, y, rfl⟩ := substitution_arguments xs
        exact each.1 _ (good.under fun s same => each.2.1 ν good s same) s rfl
    | inr o =>
      obtain ⟨i, sort, eq⟩ := name_value o
      obtain rfl : (e i).2 = s := Λ.sorts (sort.trans same)
      exact (congrArg (Of (e i).2) (eq standardPage names _)).mpr (named i _)

/-! ## What a judgment says -/

/-- An equation says that its sides have the same meaning. Other judgments say nothing here. -/
def Equated (names : W → List Meaning → Meaning) :
    JudgmentAt (SortInstantiation.arities (Terms constructors) Judged V) (Λ.names e) Ω → Prop
  | ⟨⟨.inl (0 : Fin 1), _⟩, _⟩ => True
  | ⟨⟨.inr (.holds .equation), _⟩, xs⟩ => ∀ ν,
      argument (values (withNames (d := (Λ.names (V := V) e).arity) standardPage names) xs ν) 0 =
        argument (values (withNames (d := (Λ.names (V := V) e).arity) standardPage names) xs ν) 1
  | ⟨⟨.inr (.holds .step), _⟩, _⟩ => True
  | ⟨⟨.inr .path, _⟩, _⟩ => True
  | ⟨⟨.inr .apart, _⟩, _⟩ => True

/-- **What a judgment says of the natural numbers.** -/
def Says' (names : W → List Meaning → Meaning) (ν : Valuation Ω Meaning) :
    JudgmentAt (SortInstantiation.arities (Terms constructors) Judged V) (Λ.names e) Ω → Prop
  | ⟨⟨.inl (0 : Fin 1), _⟩, xs⟩ =>
      (argument (values (withNames (d := (Λ.names (V := V) e).arity) standardPage names) xs ν) 0).holds
  | ⟨⟨.inr (.holds .equation), _⟩, xs⟩ => ∀ ν,
      argument (values (withNames (d := (Λ.names (V := V) e).arity) standardPage names) xs ν) 0 =
        argument (values (withNames (d := (Λ.names (V := V) e).arity) standardPage names) xs ν) 1
  | ⟨⟨.inr (.holds .step), _⟩, _⟩ => True
  | ⟨⟨.inr .path, _⟩, _⟩ => True
  | ⟨⟨.inr .apart, _⟩, _⟩ => True

theorem says_equated {names : W → List Meaning → Meaning} {ν : Valuation Ω Meaning} :
    (j : JudgmentAt (SortInstantiation.arities (Terms constructors) Judged V) (Λ.names e) Ω) →
      Says' names ν j → Equated names j
  | ⟨⟨.inl (0 : Fin 1), _⟩, _⟩, _ => trivial
  | ⟨⟨.inr (.holds .equation), _⟩, _⟩, h => h
  | ⟨⟨.inr (.holds .step), _⟩, _⟩, h => h
  | ⟨⟨.inr .path, _⟩, _⟩, h => h
  | ⟨⟨.inr .apart, _⟩, _⟩, h => h

theorem values_weaken (names : W → List Meaning → Meaning) (bs : List (Ty H V)) {as : List (List (Ty H V) × Ty H V)}
    (xs : Args (ParametricSource.ParameterTerms (Terms constructors) (Λ.names e)) as Ω) (ν : Valuation (bs ++ Ω) Meaning) :
    values (withNames (d := (Λ.names (V := V) e).arity) standardPage names)
        (renameArgs (S := ParametricSource.ParameterTerms (Terms constructors) (Λ.names e))
          (fun _ v => weakenVar (S := Constructor.signature (Terms constructors) V) bs v) xs) ν =
      values (withNames (d := (Λ.names (V := V) e).arity) standardPage names) xs
        fun a v => ν a (weakenVar (S := Constructor.signature (Terms constructors) V) bs v) :=
  values_rename _ _ xs ν

theorem equated_weaken {names : W → List Meaning → Meaning} (bs : List (Ty H V)) :
    (j : JudgmentAt (SortInstantiation.arities (Terms constructors) Judged V) (Λ.names e) Ω) →
      Equated names j → Equated names (j.weaken bs)
  | ⟨⟨.inl (0 : Fin 1), _⟩, _⟩, _ => trivial
  | ⟨⟨.inr (.holds .equation), _⟩, xs⟩, h => fun ν =>
    (congrArg (fun gs => argument gs 0) (values_weaken names bs xs ν)).trans
      ((h _).trans (congrArg (fun gs => argument gs 1) (values_weaken names bs xs ν)).symm)
  | ⟨⟨.inr (.holds .step), _⟩, _⟩, h => h
  | ⟨⟨.inr .path, _⟩, _⟩, h => h
  | ⟨⟨.inr .apart, _⟩, _⟩, h => h

theorem says_weaken' {names : W → List Meaning → Meaning} (bs : List (Ty H V)) (vs : Nat → Meaning) {ν : Valuation Ω Meaning} :
    (j : JudgmentAt (SortInstantiation.arities (Terms constructors) Judged V) (Λ.names e) Ω) →
      Says' names ν j → Says' names (MM0LogicSource.under bs vs ν) (j.weaken bs)
  | ⟨⟨.inl (0 : Fin 1), _⟩, xs⟩, h => by
    refine cast (congrArg (fun gs => (argument gs 0).holds) ?_) h
    refine Eq.trans ?_ (values_weaken names bs xs _).symm
    exact congrArg (values _ xs) (funext fun a => funext fun v =>
      (under_weakenVar (S := Constructor.signature (Terms constructors) V) ν bs vs a v).symm)
  | ⟨⟨.inr (.holds .equation), τ⟩, xs⟩, h => equated_weaken bs ⟨⟨.inr (.holds .equation), τ⟩, xs⟩ h
  | ⟨⟨.inr (.holds .step), _⟩, _⟩, h => h
  | ⟨⟨.inr .path, _⟩, _⟩, h => h
  | ⟨⟨.inr .apart, _⟩, _⟩, h => h

/-! ## Sequents that are true -/

/-- **A sequent of the page is true of the natural numbers**: for all numbers, sets and propositions that its variables
stand for, the conclusion is true if the hypotheses are. -/
def TrueOf (names : W → List Meaning → Meaning) (q : Query Judged (Λ.names (V := V) e)) : Prop :=
  ((∀ j ∈ q.hypotheses, Equated names j) → Equated names q.conclusion) ∧
    ∀ ν, Good ν → (∀ j ∈ q.hypotheses, Says' names ν j) → Says' names ν q.conclusion

section
variable {names : W → List Meaning → Meaning} {hs : Facts Judged (Λ.names (V := V) e) Ω}

theorem true_equation {a : Ty H V} {l r : Tm (Λ.names e) Ω a}
    (same : (∀ j ∈ hs, Equated names j) → ∀ ν, means names l ν = means names r ν) :
    TrueOf names ⟨Ω, hs, equation (js := coreJudgments) l r⟩ :=
  ⟨same, fun _ _ holds => same fun j mem => says_equated j (holds j mem)⟩

theorem TrueOf.equal {a : Ty H V} {l r : Tm (Λ.names e) Ω a}
    (h : TrueOf names ⟨Ω, hs, equation (js := coreJudgments) l r⟩) (holds : ∀ j ∈ hs, Equated names j) :
    ∀ ν, means names l ν = means names r ν := h.1 holds

theorem true_theorem {a : Ty H V} {p : Tm (Λ.names e) Ω a}
    (h : ∀ ν, Good ν → (∀ j ∈ hs, Says' names ν j) → (means names p ν).holds) :
    TrueOf names ⟨Ω, hs, theoremOf p⟩ := ⟨fun _ => trivial, h⟩

/-- **The core is true.** -/
theorem true_core : Closed (TrueOf (V := V) (e := e) names) where
  hypothesis mem := ⟨fun all => all _ mem, fun _ _ all => all _ mem⟩
  conversion := fun {_} _ {_} _ _ hp hq => true_theorem fun ν good holds =>
    cast (congrArg Meaning.holds (hq.equal (fun j mem => says_equated j (holds j mem)) ν)) (hp.2 ν good holds)

theorem equated_below (bs : List (Ty H V)) (all : ∀ j ∈ hs, Equated names j) : ∀ j ∈ weakened bs hs, Equated names j := by
  intro j mem
  obtain ⟨i, original, rfl⟩ := List.mem_map.mp mem
  exact equated_weaken bs i (all i original)

theorem values_equal (holds : ∀ j ∈ hs, Equated names j) : ∀ {places : List (List (Ty H V) × Ty H V)}
    (xs ys : Args (ParametricSource.ParameterTerms (Terms constructors) (Λ.names e)) places Ω),
    (∀ q ∈ equations (js := coreJudgments) hs xs ys, TrueOf names q) → ∀ ν,
      values (withNames (d := (Λ.names (V := V) e).arity) standardPage names) xs ν =
        values (withNames (d := (Λ.names (V := V) e).arity) standardPage names) ys ν
  | _, .nil, .nil, _, _ => rfl
  | _, .cons (bs := bs) x xs, .cons y ys, all, ν => by
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp all
    exact congrArg₂ List.cons (funext fun vs => TrueOf.equal first (equated_below bs holds) (MM0LogicSource.under bs vs ν))
      (values_equal holds xs ys rest ν)

theorem true_equality : Equality (js := coreJudgments) (TrueOf (V := V) (e := e) names) where
  refl _ _ _ := true_equation fun _ _ => rfl
  symm h := true_equation fun holds ν => (h.equal holds ν).symm
  trans h k := true_equation fun holds ν => (h.equal holds ν).trans (k.equal holds ν)
  congr o xs ys all := true_equation fun holds ν =>
    congrArg (withNames (d := (Λ.names (V := V) e).arity) standardPage names o) (values_equal holds xs ys all ν)

/-! ## Instances of clauses -/

variable (names) in
/-- The meanings of what is supplied for the unknowns of a clause. -/
noncomputable def unknownOf {arguments : Context} (θ : Supply Λ arguments (Λ.names (V := V) e) Ω)
    (ν : Valuation Ω Meaning) : Unknown := fun i vs =>
  if h : i < (regularPositions arguments).length then suppliedNames standardPage names θ ν ⟨i, h⟩ vs else junk

theorem unknownOf_at {arguments : Context} (θ : Supply Λ arguments (Λ.names (V := V) e) Ω) (ν : Valuation Ω Meaning)
    (i : Fin (regularPositions arguments).length) : unknownOf names θ ν i.val = suppliedNames standardPage names θ ν i :=
  funext fun _ => dite_eq_left i.isLt

theorem means_fill {arguments : Context} (θ : Supply Λ arguments (Λ.names (V := V) e) Ω) {Ω' : List (Ty H V)}
    (ρ : (a : Ty H V) → Var Ω a → Var Ω' a) {Γ : List Nat} (κ : VarMap Λ.map.sortMap Γ Ω') {s : Nat}
    (t : TableTerm peano.termSignature (unknowns arguments) Γ s) (ν : Valuation Ω' Meaning) :
    means names (Λ.fill θ ρ κ t) ν =
      clauseMeaning (unknownOf names θ fun a v => ν a (ρ a v)) t fun s v => ν (Λ.srt s) (κ s v) := by
  refine (value_act standardPage names θ (fun _ v => .var (ρ _ v)) (fun _ v => .var v) (Λ.embed κ t) ν).trans ?_
  refine (value_mapTerm (A := withNames standardTable (suppliedNames standardPage names θ fun a v => ν a (ρ a v)))
    (Λ.map.withFamily (unknowns arguments)) (fun {s} o gs => match s, o with
      | _, .inl _ => rfl
      | _, .inr (.mk _) => rfl) κ t ν).trans ?_
  exact congrArg (fun T => value (withNames standardTable T) t _) (funext fun i => (unknownOf_at θ _ i).symm)

theorem values_own {arguments : Context} (ν : Valuation Ω Meaning) : ∀ (us : List Nat)
    (θ : (i : Fin us.length) → Tm (Λ.names (V := V) e) ((nameArity arguments us i).1.map Λ.map.sortMap ++ Ω)
      (Λ.srt (nameArity arguments us i).2)),
    values (withNames (d := (Λ.names (V := V) e).arity) standardPage names) (Λ.arguments arguments us θ) ν =
      List.ofFn fun i => fun vs => means names (θ i) (MM0LogicSource.under _ vs ν)
  | [], _ => rfl
  | u :: us, θ => (congrArg (List.cons _) (values_own ν us fun i => θ i.succ)).trans
      (List.ofFn_succ (f := fun i : Fin (us.length + 1) => fun vs => means names (θ i) (MM0LogicSource.under
        ((nameArity arguments (u :: us) i).1.map Λ.map.sortMap) vs ν))).symm

theorem means_applied {s : Nat} (o : Operation peano.termSignature s) (θ : Supply Λ o.declaration.arguments (Λ.names (V := V) e) Ω)
    (ν : Valuation Ω Meaning) :
    means names (Λ.applied o θ) ν = standard o.symbol (ownArguments (unknownOf names θ ν) o.declaration.arguments) := by
  refine congrArg (standard o.symbol) (Eq.trans (values_castArgsArity
    (withNames (d := (Λ.names (V := V) e).arity) standardPage names) _ _ ν) ((values_own ν _ θ).trans ?_))
  refine congrArg List.ofFn (funext fun i => funext fun vs => ?_)
  rw [unknownOf_at]
  refine congrArg (means names (θ i)) (under_congr ν _ fun j hj => ?_)
  have inside : j < (unknowns o.declaration.arguments i).1.length := by
    simpa [Layout.names, unknowns] using hj
  simp [List.getD_eq_getElem?_getD, inside]

theorem Good.list {ν : Valuation Ω Meaning} (good : Good ν) : ∀ (us : List Nat) (vs : Nat → Meaning),
    (∀ j s, us[j]? = some s → Of s (vs j)) → Good (MM0LogicSource.under ((us.map Λ.map.sortMap : List (Ty H V))) vs ν)
  | [], _, _ => good
  | u :: us, vs, of => by
      have first : ∀ s, (Λ.srt u : Ty H V) = Λ.srt s → Of s (vs 0) := by
        intro s same
        obtain rfl : u = s := Λ.sorts same
        exact of 0 u rfl
      have rest := Good.list good us (fun i => vs (i + 1)) fun j s known => of (j + 1) s known
      exact kernel! rest.under (b := Λ.srt u) first

/-- **The definitions and the axioms of the file are true.** -/
theorem written_true (named : ∀ i vs, Of (e i).2 (names i vs)) :
    (filePage.Written Λ (Λ.names (V := V) e)).Holds (TrueOf names) := by
  intro premises conclusion written all
  cases written with
  | definition mem hs θ =>
    obtain ⟨j, found⟩ := mem_definitions.mp mem
    refine true_equation fun _ ν => ?_
    refine (means_applied ⟨_, _, DefinitionClause.known _, rfl⟩ θ ν).trans ?_
    refine (termMeaning_eq (unknownOf names θ ν) j found).trans ((definitions_true _ j).trans ?_)
    exact (definedMeaning_eq _ j found _).symm.trans (means_fill θ (fun _ v => v) noVariables _ ν).symm
  | @«axiom» c mem Ω hs θ κ _ =>
    obtain ⟨k, found⟩ := mem_axioms.mp mem
    refine true_theorem fun ν good holds => ?_
    refine (congrArg Meaning.holds (means_fill θ (fun _ v => v) κ c.conclusion ν)).mpr ?_
    refine (congrArg id (axiomMeaning_eq _ k found _)).mpr ?_
    refine axioms_true _ k (fun twelve => ?_) ?_
    · obtain rfl : k = 12 := Fin.ext twelve
      obtain rfl := Option.some.inj found
      refine (congrArg (Of nat) (congrFun (unknownOf_at (names := names) θ ν (0 : Fin 3)) [])).mpr ?_
      exact of_means named (θ (0 : Fin 3)) ν good nat rfl
    · obtain ⟨numbers, meanings⟩ := premiseMeanings_eq (unknownOf names θ ν) k found
      rw [← meanings fun s v => ν (Λ.srt s) (κ s v)]
      intro P mem
      obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
      intro x
      have sequent := (all _ (List.mem_map.mpr ⟨p, inside, rfl⟩)).2
        (MM0LogicSource.under (((sorts c.arguments p.binders).map Λ.map.sortMap : List (Ty H V))) (fun _ => .number x) ν)
        (good.list _ _ fun j s known => by
          obtain rfl : s = nat := by
            simpa using List.all_eq_true.mp (List.all_eq_true.mp numbers p inside) s (List.mem_of_getElem? known)
          exact ⟨x, rfl⟩)
        fun j below => by
          obtain ⟨i, original, rfl⟩ := List.mem_map.mp below
          exact says_weaken' _ _ i (holds i original)
      refine (congrArg Meaning.holds (Eq.trans (means_fill θ _ _ p.statement _) ?_)).mp sequent
      refine congrArg₂ (fun T ν => clauseMeaning T p.statement ν) (congrArg (unknownOf names θ) ?_) ?_
      · exact funext fun a => funext fun v => under_weakenVar (S := Constructor.signature (Terms constructors) V) ν _ _ a v
      · exact funext fun s => funext fun v => under_liftVarMap Λ.map.sortMap κ ν _ _ s v

/-- **What the theory of the file derives is true of the natural numbers**, whatever its names stand for. -/
theorem file_true [DecidableEq V] (named : ∀ i vs, Of (e i).2 (names i vs))
    {C : GuardedPremises.Interpretation (Λ.names (V := V) e)} {q : Query Judged (Λ.names (V := V) e)}
    (derived : DerivesWith (FamilyFormation.reconstructed signature) (Λ.names e) C EqualityLaw q) : TrueOf names q :=
  (derives_iff _ q).mp ((file_theory _ q).mp derived) _ true_core
    ((Instances.holds_sup _ _ _).mpr ⟨(FamilyFormation.equality_iff _).mpr true_equality, written_true named⟩)
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
