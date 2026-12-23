module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Page
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Clauses
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.TableLayout

/-!
# Comparing the inferences of a page with clauses

The inferences of a specification's theory are written in the notation of the page, and Lean reads them with
their unknowns, premises and conclusion (`Reading`). An axiom of the table is a clause: a term of the table
over the unknowns of a declaration.

`SameAxiom` lists what the kernel has to compare for a clause without parameters, at any terms: the unknowns have
the same sorts, the premises are the same sequents and the conclusions are the same judgments. Each of its fields
is an equation between terms that compute to the same. `SameAxiom.holds` concludes that the inference of the page
holds of a set of sequents exactly when the instances of the clause do. `SameDefinition` is the same for equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Requires supply unit empty request)
open SortInstantiation (strictAt strictUnder atContext)
open FamilyFormation (Reading equation)
open ParametricSource (frame)

variable {H : Sorts} {V : Type}

/-! ## Families given by equal lists of types -/

section
variable {n m : Nat} {P : Fin n → Type} {Q : Fin m → Type}

theorem length_of (h : List.ofFn P = List.ofFn Q) : n = m := by
  simpa using congrArg List.length h

theorem type_at (h : List.ofFn P = List.ofFn Q) (i : Fin m) : P (i.cast (length_of h).symm) = Q i := by
  obtain rfl := length_of h
  exact congrFun (List.ofFn_injective h) i

/-- A family read at equal types. -/
def carry (h : List.ofFn P = List.ofFn Q) (f : ∀ i, P i) (i : Fin m) : Q i :=
  cast (type_at h i) (f (i.cast (length_of h).symm))

theorem carry_symm (h : List.ofFn P = List.ofFn Q) (f : ∀ i, Q i) : carry h (carry h.symm f) = f := by
  obtain rfl := length_of h
  obtain rfl := List.ofFn_injective h
  rfl
end

/-! ## Inferences without sort parameters -/

/-- An inference without sort parameters, as it is read. -/
structure PlainReading (d : ParametricDecode.Declarations H) where
  scope : ParametricSource.Environment d (Parameter [])
  body : ParametricSource.RuleBody scope

namespace PlainReading
variable {d : ParametricDecode.Declarations H}

def toReading (r : PlainReading d) : Reading d := ⟨[], r.scope, r.body⟩

def of? : Reading d → Option (PlainReading d)
  | ⟨[], scope, body⟩ => some ⟨scope, body⟩
  | ⟨_ :: _, _, _⟩ => none

theorem of?_eq {r : Reading d} {p : PlainReading d} (h : of? r = some p) : r = p.toReading := by
  obtain ⟨names, scope, body⟩ := r
  cases names with
  | nil => cases h; rfl
  | cons _ _ => exact nomatch h

/-- The inference at one position, if it has no sort parameters. -/
def at? (d : ParametricDecode.Declarations H) (i : FamilyFormation.Position d) : Option (PlainReading d) :=
  (FamilyFormation.reading d i).toOption.bind of?

theorem reading_eq {i : FamilyFormation.Position d} {p : PlainReading d} (h : at? d i = some p) :
    FamilyFormation.reading d i = .ok p.toReading := by
  unfold at? at h
  cases read : FamilyFormation.reading d i with
  | error _ => rw [read] at h; exact nomatch h
  | ok r => rw [read] at h; exact congrArg _ (of?_eq h)
end PlainReading

/-! ## At sorts and terms -/

section
variable {cs : List (Scheme H Constructor)} {rs : List (Scheme H ParametricDecode.Rule)}

/-- What a name of a frame stands for. -/
abbrev Stands (F B : Frame (Constructor.signature (Terms cs) V)) (Ω : List (Ty H V)) (i : F.Names) : Type :=
  Tm (cs := cs) B ((F.arity i).1 ++ Ω) (F.arity i).2

variable (r : PlainReading (extended cs rs)) (σ : Parameter [] → Ty H V)

/-- The unknowns of an inference, as a frame. -/
abbrev PlainReading.unknowns : Frame (Constructor.signature (Terms cs) V) :=
  (SortInstantiation.change (Terms cs) Judged σ).frame (frame r.scope)

/-- What is supplied for the unknown at a position. -/
abbrev PlainReading.Given (B : Frame (Constructor.signature (Terms cs) V)) (Ω : List (Ty H V))
    (i : Fin r.scope.context.length) : Type := Stands (r.unknowns σ) B Ω i

variable {B : Frame (Constructor.signature (Terms cs) V)} {Ω : List (Ty H V)}

/-- The sequent that a premise asks for, if it is a judgment. -/
def PlainReading.asked (θ : (i : Fin r.scope.context.length) → r.Given σ B Ω i) (hs : Facts Judged B Ω)
    (p : ParametricSource.Condition (Terms cs) Judged (frame r.scope) []) : Option (Query Judged B) :=
  p.sequent.map fun q => request (rs := Judged) (F := r.unknowns σ) θ (unit B) (empty B) hs (strictUnder σ q)

/-- The judgment that is concluded. -/
def PlainReading.concluded (θ : (i : Fin r.scope.context.length) → r.Given σ B Ω i) : J (cs := cs) B Ω :=
  supply (rs := Judged) (F := r.unknowns σ) θ (unit B) (empty B) (strictAt σ r.body.2)

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

theorem PlainReading.requires_iff (θ : (i : Fin r.scope.context.length) → r.Given σ B Ω i) (hs : Facts Judged B Ω)
    {ps : List (ParametricSource.Condition (Terms cs) Judged (frame r.scope) [])} {qs : List (Query Judged B)}
    (same : ps.map (r.asked σ θ hs) = qs.map some) :
    (∀ p ∈ ps, Requires C σ θ D p (unit B) (empty B) hs) ↔ ∀ q ∈ qs, D q := by
  induction ps generalizing qs with
  | nil => cases qs with
    | nil => simp
    | cons _ _ => exact nomatch same
  | cons p ps ih => cases qs with
    | nil => exact nomatch same
    | cons q qs =>
      simp only [List.map_cons, List.cons.injEq] at same
      rw [List.forall_mem_cons, List.forall_mem_cons, ih same.2]
      refine and_congr ?_ Iff.rfl
      obtain ⟨claim, sequent, asked⟩ := Option.map_eq_some_iff.mp same.1
      obtain rfl := (ParametricSource.Condition.sequent_iff _ _).mp sequent
      exact FamilyFormation.premise_strict σ θ hs claim asked

theorem PlainReading.holds_iff : r.toReading.Holds B C D ↔ ∀ (Ω : List (Ty H V)) (σ : Parameter [] → Ty H V)
    (θ : (i : Fin r.scope.context.length) → r.Given σ B Ω i) (hs : Facts Judged B Ω),
      (∀ p ∈ r.body.1, Requires C σ θ D p (unit B) (empty B) hs) → D ⟨Ω, hs, r.concluded σ θ⟩ :=
  forall_congr' fun _ => forall_congr' fun σ => forall_congr' fun θ => forall_congr' fun hs =>
    imp_congr Iff.rfl (FamilyFormation.conclusion_strict σ θ hs r.body.2 rfl)
end

/-! ## An unknown applied to the variables of its binders -/

section
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub)

/-- Variables as arguments. -/
def variableArgs {S : Signature} : {bs : Ctx S} → {Δ : Ctx S} → Ren S bs Δ → Args S (bs.map fun b => ([], b)) Δ
  | [], _, _ => .nil
  | _ :: _, _, ρ => .cons (bs := []) (.var (ρ _ .zero)) (variableArgs fun _ v => ρ _ v.succ)

theorem joined_variables {S : Signature} {Γ Δ : Ctx S} : ∀ (bs : Ctx S) (ρ : Ren S bs Δ) (ambient : Sub S Γ Δ)
    (target : Ren S (bs ++ Γ) Δ), (∀ s v, target s (injPrefix bs v) = ρ s v) →
      (∀ s v, ambient s v = .var (target s (weakenVar bs v))) →
        joinSub (argsToSub (variableArgs ρ)) ambient = fun s v => .var (target s v)
  | [], _, _, _, _, rest => funext fun s => funext fun v => rest s v
  | _ :: bs, ρ, ambient, target, front, rest => funext fun s => funext fun v => match v with
    | .zero => congrArg Term.var (front _ .zero).symm
    | .succ v => congrFun (congrFun (joined_variables bs (fun _ v => ρ _ v.succ) ambient (fun _ v => target _ v.succ)
        (fun s v => front s v.succ) rest) s) v

variable {cs : List (Scheme H Constructor)} {B : Frame (Constructor.signature (Terms cs) V)} {Ω : List (Ty H V)}

/-- What is supplied for an unknown, where the page applies the unknown to the variables of its binders. -/
def ownUse {bs : List (Ty H V)} {a : Ty H V} (t : Tm B (bs ++ Ω) a) : Tm B (bs ++ Ω) a :=
  bind (joinSub (S := ParametricSource.ParameterTerms (Terms cs) B) (dependencies := bs)
    (argsToSub (variableArgs (S := ParametricSource.ParameterTerms (Terms cs) B)
      fun _ v => injPrefix (S := ParametricSource.ParameterTerms (Terms cs) B) bs v))
    (GuardedPremises.liftCaller bs (unit (Δ := Ω) B))) t

theorem ownUse_eq {bs : List (Ty H V)} {a : Ty H V} (t : Tm B (bs ++ Ω) a) : ownUse t = t :=
  (congrArg (fun κ => bind κ t) (joined_variables (S := ParametricSource.ParameterTerms (Terms cs) B) bs _ _
    (fun _ v => v) (fun _ _ => rfl) fun _ _ => rfl)).trans (bind_id t)
end

/-! ## Clauses as the page writes them -/

section
variable {N : SortNames H} {signature : TermSignature} {cs : List (Scheme H Constructor)} {place : Nat → Nat}
  (listed : Listed N signature cs place) {rs : List (Scheme H ParametricDecode.Rule)} (σ : Parameter [] → Ty H V)
  {B : Frame (Constructor.signature (Terms cs) V)} {Ω : List (Ty H V)}

/-- `theorem(p)` with the sort argument that the reader finds. -/
def theoremRead {s : Nat} (p : Tm B Ω ((Layout.ofList listed σ).srt s)) : J B Ω :=
  theoremAt (fun x => (sortArgument (N.sort s : Ty H (Parameter [])) x).subst σ) (kernel! p)

theorem theoremRead_eq {s : Nat} (p : Tm B Ω ((Layout.ofList listed σ).srt s)) :
    theoremRead listed σ p = theoremOf p :=
  theoremAt_eq _ ((only_sort _).trans (by kernel_rfl)) _ _ (kernel! HEq.refl p)

/-- `l == r` with the sort arguments that the reader finds. -/
def equationRead {s : Nat} (l r : Tm B Ω ((Layout.ofList listed σ).srt s)) : J B Ω :=
  equationAt (fun x => (if x.val = "A" then (N.sort s : Ty H (Parameter [])) else N.sort s).subst σ)
    (kernel! l) (kernel! r)

theorem equationRead_eq {s : Nat} (l r : Tm B Ω ((Layout.ofList listed σ).srt s)) :
    equationRead listed σ l r = equation (js := coreJudgments) l r := by
  have same : (fun x : Parameter ["A", "B"] =>
      (if x.val = "A" then (N.sort s : Ty H (Parameter [])) else N.sort s).subst σ) =
      fun _ => (N.sort s : Ty H (Parameter [])).subst σ :=
    funext fun x => congrArg (Ty.subst σ) (ite_self (c := x.val = "A") _)
  exact equationAt_eq _ same _ _ _ _ (kernel! HEq.refl l) (kernel! HEq.refl r)

/-- A map from the variables of no parameters. -/
def noneOf {arguments : Context} {parameters : List Nat} (none : parameters = []) {A : Type} {f : Nat → A} {Δ : List A} :
    VarMap f (sorts arguments parameters ++ []) Δ :=
  fun _ v => (show False by subst none; exact nomatch v).elim

theorem noneOf_eq {arguments : Context} {parameters : List Nat} (none : parameters = []) {A : Type} {f : Nat → A}
    {Δ : List A} (κ : VarMap f (sorts arguments parameters ++ []) Δ) : κ = noneOf none := by
  subst none
  exact funext fun _ => funext fun v => nomatch v

/-- The sequent of a premise as the page writes it. -/
def premiseRead {arguments : Context} {parameters : List Nat} (p : Premise signature arguments parameters)
    (hs : Facts Judged B Ω) (θ : Supply (Layout.ofList listed σ) arguments B Ω)
    (κ : VarMap (Layout.ofList listed σ).map.sortMap (sorts arguments parameters ++ []) Ω) : Query Judged B :=
  ⟨(sorts arguments p.binders).map (Layout.ofList listed σ).map.sortMap ++ Ω, weakened _ hs,
    theoremRead listed σ ((Layout.ofList listed σ).fill θ
      (fun _ v => weakenVar (S := Constructor.signature (Terms cs) V) _ v)
      (liftVarMap (Layout.ofList listed σ).map.sortMap κ (sorts arguments p.binders)) p.statement)⟩

theorem premiseRead_eq {arguments : Context} {parameters : List Nat} (p : Premise signature arguments parameters)
    (hs : Facts Judged B Ω) (θ : Supply (Layout.ofList listed σ) arguments B Ω)
    (κ : VarMap (Layout.ofList listed σ).map.sortMap (sorts arguments parameters ++ []) Ω) :
    premiseRead listed σ p hs θ κ = p.sequent (Layout.ofList listed σ) hs θ κ :=
  congrArg (HypotheticalJudgments.Sequent.mk _ _) (theoremRead_eq listed σ _)

/-- **An inference of the page says what a clause without parameters says**, at all sorts and terms. -/
structure SameAxiom (r : PlainReading (extended cs rs)) (c : AxiomClause signature) : Prop where
  none : c.parameters = []
  unknowns : ∀ {V : Type} (σ : Parameter [] → Ty H V) (B : Frame (Constructor.signature (Terms cs) V)) (Ω : List (Ty H V)),
    List.ofFn (r.Given σ B Ω) = List.ofFn fun i : Fin (regularPositions c.arguments).length =>
      Stands ((Layout.ofList listed σ).names (unknowns c.arguments)) B Ω i
  premises : ∀ {V : Type} (σ : Parameter [] → Ty H V) (B : Frame (Constructor.signature (Terms cs) V)) (Ω : List (Ty H V))
    (θ : (i : Fin r.scope.context.length) → r.Given σ B Ω i) (hs : Facts Judged B Ω),
      r.body.1.map (r.asked σ θ hs) =
        (c.premises.map fun p => premiseRead listed σ p hs (carry (unknowns σ B Ω) θ) (noneOf none)).map some
  conclusion : ∀ {V : Type} (σ : Parameter [] → Ty H V) (B : Frame (Constructor.signature (Terms cs) V)) (Ω : List (Ty H V))
    (θ : (i : Fin r.scope.context.length) → r.Given σ B Ω i),
      r.concluded σ θ = theoremRead listed σ
        ((Layout.ofList listed σ).fill (carry (unknowns σ B Ω) θ) (fun _ v => v) (noneOf none) c.conclusion)

/-- **An equation of the page is the definition that a clause states.** -/
structure SameDefinition (r : PlainReading (extended cs rs)) (c : DefinitionClause signature) : Prop where
  unknowns : ∀ {V : Type} (σ : Parameter [] → Ty H V) (B : Frame (Constructor.signature (Terms cs) V)) (Ω : List (Ty H V)),
    List.ofFn (r.Given σ B Ω) = List.ofFn fun i : Fin (regularPositions c.declaration.arguments).length =>
      Stands ((Layout.ofList listed σ).names (unknowns c.declaration.arguments)) B Ω i
  premises : r.body.1 = []
  conclusion : ∀ {V : Type} (σ : Parameter [] → Ty H V) (B : Frame (Constructor.signature (Terms cs) V)) (Ω : List (Ty H V))
    (θ : (i : Fin r.scope.context.length) → r.Given σ B Ω i),
      r.concluded σ θ = equationRead listed σ
        ((Layout.ofList listed σ).applied ⟨c.symbol, c.declaration, c.known, rfl⟩
          fun i => ownUse (carry (unknowns σ B Ω) θ i))
        ((Layout.ofList listed σ).fill (carry (unknowns σ B Ω) θ) (fun _ v => v) noVariables c.right)

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

theorem SameAxiom.holds {r : PlainReading (extended cs rs)} {c : AxiomClause signature} (same : SameAxiom listed r c) :
    r.toReading.Holds B C D ↔ ∀ (Ω : List (Ty H V)) (σ : Parameter [] → Ty H V) (hs : Facts Judged B Ω)
      (θ : Supply (Layout.ofList listed σ) c.arguments B Ω)
      (κ : VarMap (Layout.ofList listed σ).map.sortMap (sorts c.arguments c.parameters ++ []) Ω),
        (∀ q ∈ c.premises.map fun p => p.sequent (Layout.ofList listed σ) hs θ κ, D q) →
          D ⟨Ω, hs, theoremOf ((Layout.ofList listed σ).fill θ (fun _ v => v) κ c.conclusion)⟩ := by
  refine r.holds_iff.trans (forall_congr' fun Ω => forall_congr' fun σ => ?_)
  constructor
  · intro holds hs θ κ premises
    obtain rfl := noneOf_eq same.none κ
    obtain ⟨θ, rfl⟩ : ∃ θ', carry (same.unknowns σ B Ω) θ' = θ := ⟨_, carry_symm _ θ⟩
    have here := holds θ hs
    rw [r.requires_iff σ _ hs (same.premises σ B Ω _ hs), same.conclusion, theoremRead_eq] at here
    exact here fun q mem => premises q
      ((congrArg (q ∈ ·) (List.map_congr_left fun p _ => premiseRead_eq listed σ p hs _ _)).mp mem)
  · intro holds θ hs
    rw [r.requires_iff σ _ hs (same.premises σ B Ω _ hs), same.conclusion, theoremRead_eq]
    intro premises
    exact holds hs _ _ fun q mem => premises q
      ((congrArg (q ∈ ·) (List.map_congr_left fun p _ => premiseRead_eq listed σ p hs _ _)).mpr mem)

theorem SameDefinition.holds {r : PlainReading (extended cs rs)} {c : DefinitionClause signature}
    (same : SameDefinition listed r c) :
    r.toReading.Holds B C D ↔ ∀ (Ω : List (Ty H V)) (σ : Parameter [] → Ty H V) (hs : Facts Judged B Ω)
      (θ : Supply (Layout.ofList listed σ) c.declaration.arguments B Ω),
        D ⟨Ω, hs, equation (js := coreJudgments)
          ((Layout.ofList listed σ).applied ⟨c.symbol, c.declaration, c.known, rfl⟩ θ)
          ((Layout.ofList listed σ).fill θ (fun _ v => v) noVariables c.right)⟩ := by
  refine r.holds_iff.trans (forall_congr' fun Ω => forall_congr' fun σ => ?_)
  rw [same.premises]
  simp only [List.not_mem_nil, false_implies, implies_true, true_implies, same.conclusion, equationRead_eq, ownUse_eq]
  constructor
  · intro holds hs θ
    obtain ⟨θ, rfl⟩ : ∃ θ', carry (same.unknowns σ B Ω) θ' = θ := ⟨_, carry_symm _ θ⟩
    exact holds θ hs
  · exact fun holds θ hs => holds hs _
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
