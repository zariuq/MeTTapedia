module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Inferences
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypesPage

/-!
# The inferences of the page's example, carried out

Which sequents the equations and the inferences of `SimpleTypeTheory` relate, once terms are supplied for their
unknowns: β and the five inferences of the core, the four equations of simple type theory, and the types of its nine
constants. `derives_iff` is the outcome: with any further inferences, the derivable sequents are the least set that
contains the hypotheses and is closed under these and the further ones, written with the page's own term formers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Requires supply unit empty request)
open SortInstantiation (atContext under)
open FamilyFormation (Reading two three four forall_nil forall_two forall_three written_eq
  writtenAt_eq writtenAtVar_eq writtenBelow_eq writtenHyps_eq below query conclusion_strict premise_strict
  equation Instances DerivesWith)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

/-- The unknowns of a reading, supplied at sorts. -/
abbrev Supplied (r : Reading signature) (σ : Parameter r.names → Ty H V) (B : Frame (Constructor.signature Terms V))
    (Ω : List (Ty H V)) :=
  OpenAssignment ((SortInstantiation.change Terms Judged σ).frame (ParametricSource.frame r.scope)).arity B.arity Ω

/-! ## Term formers at any choice of sort arguments -/

section
variable {U : Type} {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty H U)}

def typeAt (τ : Parameter [] → Ty H U) : T F Γ univ := .op (.inl ⟨.declared ⟨.inl (0 : Fin 15), τ⟩, rfl⟩) .nil
def kindAt (τ : Parameter [] → Ty H U) : T F Γ univ := .op (.inl ⟨.declared ⟨.inl (1 : Fin 15), τ⟩, rfl⟩) .nil
def sortAt (τ : Parameter [] → Ty H U) (s : T F Γ univ) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (2 : Fin 15), τ⟩, rfl⟩) (.cons s .nil)
def PiAt (τ : Parameter [] → Ty H U) (A : T F Γ expr) (B : T F (expr :: Γ) expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (3 : Fin 15), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], expr), ([expr], expr)] Γ from
      .cons (bs := []) A (.cons B .nil))
def LamAt (τ : Parameter [] → Ty H U) (A : T F Γ expr) (t : T F (expr :: Γ) expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (4 : Fin 15), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], expr), ([expr], expr)] Γ from
      .cons (bs := []) A (.cons t .nil))
def AppAt (τ : Parameter [] → Ty H U) (f a : T F Γ expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (5 : Fin 15), τ⟩, rfl⟩) (.cons f (.cons a .nil))
def propAt (τ : Parameter [] → Ty H U) : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (6 : Fin 15), τ⟩, rfl⟩) .nil
def prfAt (τ : Parameter [] → Ty H U) : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (7 : Fin 15), τ⟩, rfl⟩) .nil
def impAt (τ : Parameter [] → Ty H U) : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (8 : Fin 15), τ⟩, rfl⟩) .nil
def allAt (τ : Parameter [] → Ty H U) : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (9 : Fin 15), τ⟩, rfl⟩) .nil
def setAt (τ : Parameter [] → Ty H U) : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (10 : Fin 15), τ⟩, rfl⟩) .nil
def elAt (τ : Parameter [] → Ty H U) : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (11 : Fin 15), τ⟩, rfl⟩) .nil
def iAt (τ : Parameter [] → Ty H U) : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (12 : Fin 15), τ⟩, rfl⟩) .nil
def oAt (τ : Parameter [] → Ty H U) : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (13 : Fin 15), τ⟩, rfl⟩) .nil
def arrAt (τ : Parameter [] → Ty H U) : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (14 : Fin 15), τ⟩, rfl⟩) .nil
def typedAt (τ : Parameter [] → Ty H U) (t A : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (0 : Fin 1), τ⟩, .cons t (.cons A .nil)⟩
def equationAt (τ : Parameter ["A", "B"] → Ty H U)
    (l : T F Γ (τ ⟨"A", by decide⟩)) (r : T F Γ (τ ⟨"B", by decide⟩)) : J F Γ :=
  ⟨⟨.inr (.holds .equation), τ⟩, .cons l (.cons r .nil)⟩

/-! The formers of an inference after a change of sorts, with their parts computed. -/

section
variable {P : Type} (σ : P → Ty H U)

theorem type_at : typeAt (F := F) (Γ := Γ) (image σ) = type := by rw [sorts_none (image σ)]; kernel_rfl
theorem kind_at : kindAt (F := F) (Γ := Γ) (image σ) = kind := by rw [sorts_none (image σ)]; kernel_rfl
theorem prop_at : propAt (F := F) (Γ := Γ) (image σ) = prop := by rw [sorts_none (image σ)]; kernel_rfl
theorem prf_at : prfAt (F := F) (Γ := Γ) (image σ) = prf := by rw [sorts_none (image σ)]; kernel_rfl
theorem imp_at : impAt (F := F) (Γ := Γ) (image σ) = imp := by rw [sorts_none (image σ)]; kernel_rfl
theorem all_at : allAt (F := F) (Γ := Γ) (image σ) = all := by rw [sorts_none (image σ)]; kernel_rfl
theorem set_at : setAt (F := F) (Γ := Γ) (image σ) = set := by rw [sorts_none (image σ)]; kernel_rfl
theorem el_at : elAt (F := F) (Γ := Γ) (image σ) = el := by rw [sorts_none (image σ)]; kernel_rfl
theorem i_at : iAt (F := F) (Γ := Γ) (image σ) = i := by rw [sorts_none (image σ)]; kernel_rfl
theorem o_at : oAt (F := F) (Γ := Γ) (image σ) = o := by rw [sorts_none (image σ)]; kernel_rfl
theorem arr_at : arrAt (F := F) (Γ := Γ) (image σ) = arr := by rw [sorts_none (image σ)]; kernel_rfl

theorem sort_at {s s' : T F Γ univ} (h : s = s') : sortAt (image σ) s = sort s' := by
  subst h; rw [sorts_none (image σ)]; kernel_rfl

theorem Pi_at {A A' : T F Γ expr} {C C' : T F (expr :: Γ) expr} (h : A = A') (k : C = C') :
    PiAt (image σ) A C = Pi A' C' := by
  subst h k; rw [sorts_none (image σ)]; kernel_rfl

theorem Lam_at {A A' : T F Γ expr} {t t' : T F (expr :: Γ) expr} (h : A = A') (k : t = t') :
    LamAt (image σ) A t = Lam A' t' := by
  subst h k; rw [sorts_none (image σ)]; kernel_rfl

theorem App_at {f f' a a' : T F Γ expr} (h : f = f') (k : a = a') : AppAt (image σ) f a = App f' a' := by
  subst h k; rw [sorts_none (image σ)]; kernel_rfl

theorem typed_at {t t' A A' : T F Γ expr} (h : t = t') (k : A = A') :
    typedAt (image σ) t A = typed t' A' := by
  subst h k; rw [sorts_none (image σ)]; kernel_rfl

theorem equation_at_same (τ : Parameter ["A", "B"] → Ty H U) (h : τ = fun _ => expr) (l r : T F Γ expr) :
    equationAt τ (cast (by rw [h]) l) (cast (by rw [h]) r) = equation (js := judgments) l r := by
  subst h; rfl

theorem equation_at {l l' r r' : T F Γ expr} (h : l = l') (k : r = r') :
    equationAt (ends σ) (kernel! l) (kernel! r) = equation (js := judgments) l' r' := by
  subst h k
  have same : ends σ = fun _ => expr := funext fun x =>
    congrArg (Ty.subst σ) (ite_self (c := x.val = "A") (expr : Ty H P))
  exact .trans (by kernel_rfl) (equation_at_same (ends σ) same l r)
end
end

/-! The types of the constants, with their parts computed. -/

section
open SortInstantiation (strictAt)
variable (σ : Parameter [] → Ty H V)

theorem propType_same (θ : Supplied propType σ B Ω) :
    supply θ (unit B) (empty B) (strictAt σ propType.body.2) = typed prop (sort type) :=
  .trans (by kernel_rfl) (typed_at σ (prop_at σ) (sort_at σ (type_at σ)))

theorem prfType_same (θ : Supplied prfType σ B Ω) :
    supply θ (unit B) (empty B) (strictAt σ prfType.body.2) = typed prf (Pi prop (sort type)) :=
  .trans (by kernel_rfl) (typed_at σ (prf_at σ) (Pi_at σ (prop_at σ) (sort_at σ (type_at σ))))

theorem impType_same (θ : Supplied impType σ B Ω) :
    supply θ (unit B) (empty B) (strictAt σ impType.body.2) = typed imp (Pi prop (Pi prop prop)) :=
  .trans (by kernel_rfl) (typed_at σ (imp_at σ) (Pi_at σ (prop_at σ) (Pi_at σ (prop_at σ) (prop_at σ))))

theorem allType_same (θ : Supplied allType σ B Ω) :
    supply θ (unit B) (empty B) (strictAt σ allType.body.2) =
      typed all (Pi set (Pi (Pi (App el (.var .zero)) prop) prop)) :=
  .trans (by kernel_rfl) (typed_at σ (all_at σ) (Pi_at σ (set_at σ)
    (Pi_at σ (Pi_at σ (App_at σ (el_at σ) rfl) (prop_at σ)) (prop_at σ))))

theorem setType_same (θ : Supplied setType σ B Ω) :
    supply θ (unit B) (empty B) (strictAt σ setType.body.2) = typed set (sort type) :=
  .trans (by kernel_rfl) (typed_at σ (set_at σ) (sort_at σ (type_at σ)))

theorem elType_same (θ : Supplied elType σ B Ω) :
    supply θ (unit B) (empty B) (strictAt σ elType.body.2) = typed el (Pi set (sort type)) :=
  .trans (by kernel_rfl) (typed_at σ (el_at σ) (Pi_at σ (set_at σ) (sort_at σ (type_at σ))))

theorem iType_same (θ : Supplied iType σ B Ω) :
    supply θ (unit B) (empty B) (strictAt σ iType.body.2) = typed i set :=
  .trans (by kernel_rfl) (typed_at σ (i_at σ) (set_at σ))

theorem oType_same (θ : Supplied oType σ B Ω) :
    supply θ (unit B) (empty B) (strictAt σ oType.body.2) = typed o set :=
  .trans (by kernel_rfl) (typed_at σ (o_at σ) (set_at σ))

theorem arrType_same (θ : Supplied arrType σ B Ω) :
    supply θ (unit B) (empty B) (strictAt σ arrType.body.2) = typed arr (Pi set (Pi set set)) :=
  .trans (by kernel_rfl) (typed_at σ (arr_at σ) (Pi_at σ (set_at σ) (Pi_at σ (set_at σ) (set_at σ))))
end

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

/-- The hypothesis `x ∈ A` for a new variable `x`, in front of the others. -/
def assuming (A : T B Ω expr) (hs : Facts Judged B Ω) : Facts Judged B (expr :: Ω) :=
  typed (.var .zero) (weaken (S := ParametricSource.ParameterTerms Terms B) A) :: below expr hs

section
variable (hs : Facts Judged B Ω)

/-! ### The inferences of the core at chosen terms -/

theorem beta_use (σ : Parameter [] → Ty H V) (θ : Supplied beta σ B Ω) :
    let A : T B Ω expr := kernel! θ (0 : Fin 3)
    let t : T B (expr :: Ω) expr := kernel! θ (1 : Fin 3)
    let a : T B Ω expr := kernel! θ (2 : Fin 3)
    ((∀ p ∈ beta.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ beta.body.2)⟩) ↔
    (True → D ⟨Ω, hs, equation (js := judgments) (App (Lam A t) a)
      (inst (S := ParametricSource.ParameterTerms Terms B) t a)⟩) := by
  intro A t a
  refine imp_congr forall_nil (conclusion_strict σ θ hs _ ?_)
  exact .trans (by kernel_rfl) (equation_at σ
    (App_at σ (Lam_at σ (written_eq A) (writtenAtVar_eq t)) (written_eq a))
    ((writtenAt_eq (FamilyFormation.written a) t).trans
      (congrArg (inst (S := ParametricSource.ParameterTerms Terms B) t) (written_eq a))))

theorem universe_use (σ : Parameter [] → Ty H V) (θ : Supplied «universe» σ B Ω) :
    ((∀ p ∈ «universe».body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ «universe».body.2)⟩) ↔
    (True → D ⟨Ω, hs, typed (sort type) (sort kind)⟩) := by
  refine imp_congr forall_nil (conclusion_strict σ θ hs _ ?_)
  exact .trans (by kernel_rfl) (typed_at σ (sort_at σ (type_at σ)) (sort_at σ (kind_at σ)))

theorem product_use (σ : Parameter [] → Ty H V) (θ : Supplied product σ B Ω) :
    let A : T B Ω expr := kernel! θ (0 : Fin 3)
    let P : T B (expr :: Ω) expr := kernel! θ (1 : Fin 3)
    let s : T B Ω univ := kernel! θ (2 : Fin 3)
    ((∀ p ∈ product.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ product.body.2)⟩) ↔
    (D ⟨Ω, hs, typed A (sort type)⟩ ∧
        D ⟨expr :: Ω, assuming A hs, typed P (sort (weaken (S := ParametricSource.ParameterTerms Terms B) s))⟩ →
      D ⟨Ω, hs, typed (Pi A P) (sort s)⟩) := by
  intro A P s
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (typed_at σ (written_eq A) (sort_at σ (type_at σ))))
  · exact .trans (by kernel_rfl)
      (query (congrArg (· :: below expr hs) (typed_at σ (rfl : (.var .zero : T B (expr :: Ω) expr) = _)
          (writtenBelow_eq expr A)))
        (typed_at σ (writtenAtVar_eq P) (sort_at σ (writtenBelow_eq expr s))))
  · exact .trans (by kernel_rfl)
      (typed_at σ (Pi_at σ (written_eq A) (writtenAtVar_eq P)) (sort_at σ (written_eq s)))

theorem abstraction_use (σ : Parameter [] → Ty H V) (θ : Supplied abstraction σ B Ω) :
    let A : T B Ω expr := kernel! θ (0 : Fin 4)
    let t : T B (expr :: Ω) expr := kernel! θ (1 : Fin 4)
    let P : T B (expr :: Ω) expr := kernel! θ (2 : Fin 4)
    let s : T B Ω univ := kernel! θ (3 : Fin 4)
    ((∀ p ∈ abstraction.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ abstraction.body.2)⟩) ↔
    (D ⟨Ω, hs, typed A (sort type)⟩ ∧
        D ⟨expr :: Ω, assuming A hs, typed P (sort (weaken (S := ParametricSource.ParameterTerms Terms B) s))⟩ ∧
        D ⟨expr :: Ω, assuming A hs, typed t P⟩ →
      D ⟨Ω, hs, typed (Lam A t) (Pi A P)⟩) := by
  intro A t P s
  have new : ∀ {q : T B (expr :: Ω) expr}, q = weaken (S := ParametricSource.ParameterTerms Terms B) A →
      typedAt (image σ) (.var .zero) q :: below expr hs = assuming A hs :=
    fun h => congrArg (· :: below expr hs) (typed_at σ rfl h)
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
      (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (typed_at σ (written_eq A) (sort_at σ (type_at σ))))
  · exact .trans (by kernel_rfl)
      (query (new (writtenBelow_eq expr A)) (typed_at σ (writtenAtVar_eq P) (sort_at σ (writtenBelow_eq expr s))))
  · exact .trans (by kernel_rfl)
      (query (new (writtenBelow_eq expr A)) (typed_at σ (writtenAtVar_eq t) (writtenAtVar_eq P)))
  · exact .trans (by kernel_rfl)
      (typed_at σ (Lam_at σ (written_eq A) (writtenAtVar_eq t)) (Pi_at σ (written_eq A) (writtenAtVar_eq P)))

theorem application_use (σ : Parameter [] → Ty H V) (θ : Supplied application σ B Ω) :
    let f : T B Ω expr := kernel! θ (0 : Fin 4)
    let a : T B Ω expr := kernel! θ (1 : Fin 4)
    let A : T B Ω expr := kernel! θ (2 : Fin 4)
    let P : T B (expr :: Ω) expr := kernel! θ (3 : Fin 4)
    ((∀ p ∈ application.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ application.body.2)⟩) ↔
    (D ⟨Ω, hs, typed f (Pi A P)⟩ ∧ D ⟨Ω, hs, typed a A⟩ →
      D ⟨Ω, hs, typed (App f a) (inst (S := ParametricSource.ParameterTerms Terms B) P a)⟩) := by
  intro f a A P
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs)
      (typed_at σ (written_eq f) (Pi_at σ (written_eq A) (writtenAtVar_eq P))))
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (typed_at σ (written_eq a) (written_eq A)))
  · exact .trans (by kernel_rfl) (typed_at σ (App_at σ (written_eq f) (written_eq a))
      ((writtenAt_eq (FamilyFormation.written a) P).trans
        (congrArg (inst (S := ParametricSource.ParameterTerms Terms B) P) (written_eq a))))

theorem conversion_use (σ : Parameter [] → Ty H V) (θ : Supplied conversion σ B Ω) :
    let t : T B Ω expr := kernel! θ (0 : Fin 4)
    let A : T B Ω expr := kernel! θ (1 : Fin 4)
    let A' : T B Ω expr := kernel! θ (2 : Fin 4)
    let s : T B Ω univ := kernel! θ (3 : Fin 4)
    ((∀ p ∈ conversion.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ conversion.body.2)⟩) ↔
    (D ⟨Ω, hs, typed t A⟩ ∧ D ⟨Ω, hs, equation (js := judgments) A A'⟩ ∧ D ⟨Ω, hs, typed A' (sort s)⟩ →
      D ⟨Ω, hs, typed t A'⟩) := by
  intro t A A' s
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
      (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (typed_at σ (written_eq t) (written_eq A)))
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (equation_at σ (written_eq A) (written_eq A')))
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (typed_at σ (written_eq A') (sort_at σ (written_eq s))))
  · exact .trans (by kernel_rfl) (typed_at σ (written_eq t) (written_eq A'))

/-! ### The equations at chosen terms -/

theorem prfImp_use (σ : Parameter [] → Ty H V) (θ : Supplied prfImp σ B Ω) :
    let p : T B Ω expr := kernel! θ (0 : Fin 2)
    let q : T B Ω expr := kernel! θ (1 : Fin 2)
    ((∀ c ∈ prfImp.body.1, Requires C σ θ D c (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ prfImp.body.2)⟩) ↔
    (True → D ⟨Ω, hs, equation (js := judgments) (App prf (App (App imp p) q))
      (Pi (App prf p) (App prf (weaken (S := ParametricSource.ParameterTerms Terms B) q)))⟩) := by
  intro p q
  refine imp_congr forall_nil (conclusion_strict σ θ hs _ ?_)
  exact .trans (by kernel_rfl) (equation_at σ
    (App_at σ (prf_at σ) (App_at σ (App_at σ (imp_at σ) (written_eq p)) (written_eq q)))
    (Pi_at σ (App_at σ (prf_at σ) (written_eq p)) (App_at σ (prf_at σ) (writtenBelow_eq expr q))))

theorem prfAll_use (σ : Parameter [] → Ty H V) (θ : Supplied prfAll σ B Ω) :
    let a : T B Ω expr := kernel! θ (0 : Fin 2)
    let p : T B Ω expr := kernel! θ (1 : Fin 2)
    ((∀ c ∈ prfAll.body.1, Requires C σ θ D c (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ prfAll.body.2)⟩) ↔
    (True → D ⟨Ω, hs, equation (js := judgments) (App prf (App (App all a) p))
      (Pi (App el a) (App prf (App (weaken (S := ParametricSource.ParameterTerms Terms B) p) (.var .zero))))⟩) := by
  intro a p
  refine imp_congr forall_nil (conclusion_strict σ θ hs _ ?_)
  exact .trans (by kernel_rfl) (equation_at σ
    (App_at σ (prf_at σ) (App_at σ (App_at σ (all_at σ) (written_eq a)) (written_eq p)))
    (Pi_at σ (App_at σ (el_at σ) (written_eq a))
      (App_at σ (prf_at σ) (App_at σ (writtenBelow_eq expr p) rfl))))

theorem elO_use (σ : Parameter [] → Ty H V) (θ : Supplied elO σ B Ω) :
    ((∀ c ∈ elO.body.1, Requires C σ θ D c (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ elO.body.2)⟩) ↔
    (True → D ⟨Ω, hs, equation (js := judgments) (App el o) prop⟩) := by
  refine imp_congr forall_nil (conclusion_strict σ θ hs _ ?_)
  exact .trans (by kernel_rfl) (equation_at σ (App_at σ (el_at σ) (o_at σ)) (prop_at σ))

theorem elArr_use (σ : Parameter [] → Ty H V) (θ : Supplied elArr σ B Ω) :
    let a : T B Ω expr := kernel! θ (0 : Fin 2)
    let b : T B Ω expr := kernel! θ (1 : Fin 2)
    ((∀ c ∈ elArr.body.1, Requires C σ θ D c (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ elArr.body.2)⟩) ↔
    (True → D ⟨Ω, hs, equation (js := judgments) (App el (App (App arr a) b))
      (Pi (App el a) (App el (weaken (S := ParametricSource.ParameterTerms Terms B) b)))⟩) := by
  intro a b
  refine imp_congr forall_nil (conclusion_strict σ θ hs _ ?_)
  exact .trans (by kernel_rfl) (equation_at σ
    (App_at σ (el_at σ) (App_at σ (App_at σ (arr_at σ) (written_eq a)) (written_eq b)))
    (Pi_at σ (App_at σ (el_at σ) (written_eq a)) (App_at σ (el_at σ) (writtenBelow_eq expr b))))

/-! ### The types of the constants -/

/-- An inference without premises says that its conclusion holds. -/
theorem fact_use {r : Reading signature} (none : r.body.1 = []) (σ : Parameter r.names → Ty H V)
    (θ : Supplied r σ B Ω) {k : J B Ω}
    (same : supply θ (unit B) (empty B) (SortInstantiation.strictAt σ r.body.2) = k) :
    ((∀ c ∈ r.body.1, Requires C σ θ D c (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ r.body.2)⟩) ↔ (True → D ⟨Ω, hs, k⟩) := by
  rw [none]
  exact imp_congr forall_nil (conclusion_strict σ θ hs _ same)
end

/-! ### The example as closure conditions -/

/-- A predicate on sequents of the example that contains the hypotheses and is closed under its equations and its
inferences, in ordinary terms. -/
structure Closed (D : Query Judged B → Prop) : Prop where
  hypothesis : ∀ {Ω} {hs : Facts Judged B Ω} {j}, j ∈ hs → D ⟨Ω, hs, j⟩
  beta : ∀ {Ω} (hs : Facts Judged B Ω) (A : T B Ω expr) (t : T B (expr :: Ω) expr) (a : T B Ω expr),
    D ⟨Ω, hs, equation (js := judgments) (App (Lam A t) a)
      (inst (S := ParametricSource.ParameterTerms Terms B) t a)⟩
  «universe» : ∀ {Ω} (hs : Facts Judged B Ω), D ⟨Ω, hs, typed (sort type) (sort kind)⟩
  product : ∀ {Ω} (hs : Facts Judged B Ω) (A : T B Ω expr) (P : T B (expr :: Ω) expr) (s : T B Ω univ),
    D ⟨Ω, hs, typed A (sort type)⟩ →
      D ⟨expr :: Ω, assuming A hs, typed P (sort (weaken (S := ParametricSource.ParameterTerms Terms B) s))⟩ →
        D ⟨Ω, hs, typed (Pi A P) (sort s)⟩
  abstraction : ∀ {Ω} (hs : Facts Judged B Ω) (A : T B Ω expr) (t P : T B (expr :: Ω) expr) (s : T B Ω univ),
    D ⟨Ω, hs, typed A (sort type)⟩ →
      D ⟨expr :: Ω, assuming A hs, typed P (sort (weaken (S := ParametricSource.ParameterTerms Terms B) s))⟩ →
        D ⟨expr :: Ω, assuming A hs, typed t P⟩ → D ⟨Ω, hs, typed (Lam A t) (Pi A P)⟩
  application : ∀ {Ω} (hs : Facts Judged B Ω) (f a A : T B Ω expr) (P : T B (expr :: Ω) expr),
    D ⟨Ω, hs, typed f (Pi A P)⟩ → D ⟨Ω, hs, typed a A⟩ →
      D ⟨Ω, hs, typed (App f a) (inst (S := ParametricSource.ParameterTerms Terms B) P a)⟩
  conversion : ∀ {Ω} (hs : Facts Judged B Ω) (t A A' : T B Ω expr) (s : T B Ω univ),
    D ⟨Ω, hs, typed t A⟩ → D ⟨Ω, hs, equation (js := judgments) A A'⟩ → D ⟨Ω, hs, typed A' (sort s)⟩ →
      D ⟨Ω, hs, typed t A'⟩
  prfImp : ∀ {Ω} (hs : Facts Judged B Ω) (p q : T B Ω expr),
    D ⟨Ω, hs, equation (js := judgments) (App prf (App (App imp p) q))
      (Pi (App prf p) (App prf (weaken (S := ParametricSource.ParameterTerms Terms B) q)))⟩
  prfAll : ∀ {Ω} (hs : Facts Judged B Ω) (a p : T B Ω expr),
    D ⟨Ω, hs, equation (js := judgments) (App prf (App (App all a) p))
      (Pi (App el a) (App prf (App (weaken (S := ParametricSource.ParameterTerms Terms B) p) (.var .zero))))⟩
  elO : ∀ {Ω} (hs : Facts Judged B Ω), D ⟨Ω, hs, equation (js := judgments) (App el o) prop⟩
  elArr : ∀ {Ω} (hs : Facts Judged B Ω) (a b : T B Ω expr),
    D ⟨Ω, hs, equation (js := judgments) (App el (App (App arr a) b))
      (Pi (App el a) (App el (weaken (S := ParametricSource.ParameterTerms Terms B) b)))⟩
  propType : ∀ {Ω} (hs : Facts Judged B Ω), D ⟨Ω, hs, typed prop (sort type)⟩
  prfType : ∀ {Ω} (hs : Facts Judged B Ω), D ⟨Ω, hs, typed prf (Pi prop (sort type))⟩
  impType : ∀ {Ω} (hs : Facts Judged B Ω), D ⟨Ω, hs, typed imp (Pi prop (Pi prop prop))⟩
  allType : ∀ {Ω} (hs : Facts Judged B Ω),
    D ⟨Ω, hs, typed all (Pi set (Pi (Pi (App el (.var .zero)) prop) prop))⟩
  setType : ∀ {Ω} (hs : Facts Judged B Ω), D ⟨Ω, hs, typed set (sort type)⟩
  elType : ∀ {Ω} (hs : Facts Judged B Ω), D ⟨Ω, hs, typed el (Pi set (sort type))⟩
  iType : ∀ {Ω} (hs : Facts Judged B Ω), D ⟨Ω, hs, typed i set⟩
  oType : ∀ {Ω} (hs : Facts Judged B Ω), D ⟨Ω, hs, typed o set⟩
  arrType : ∀ {Ω} (hs : Facts Judged B Ω), D ⟨Ω, hs, typed arr (Pi set (Pi set set))⟩

/-- **Being closed under what the example writes**, stated for terms. -/
theorem closed_iff :
    ((∀ {Γ} {hs : Facts Judged B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩) ∧ ∀ r ∈ inferences, r.Holds B C D) ↔
      Closed D := by
  constructor
  · rintro ⟨hypothesis, holds⟩
    simp only [inferences, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at holds
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := holds
    exact {
      hypothesis
      beta := fun hs A t a =>
        (beta_use hs noSorts (three (kernel! A) (kernel! t) (kernel! a))).mp (h0 _ _ _ hs) trivial
      «universe» := fun hs => (universe_use hs noSorts (fun x => x.elim0)).mp (h1 _ _ _ hs) trivial
      product := fun hs A P s f g =>
        (product_use hs noSorts (three (kernel! A) (kernel! P) (kernel! s))).mp (h2 _ _ _ hs) ⟨f, g⟩
      abstraction := fun hs A t P s f g h =>
        (abstraction_use hs noSorts (four (kernel! A) (kernel! t) (kernel! P) (kernel! s))).mp
          (h3 _ _ _ hs) ⟨f, g, h⟩
      application := fun hs f a A P g h =>
        (application_use hs noSorts (four (kernel! f) (kernel! a) (kernel! A) (kernel! P))).mp
          (h4 _ _ _ hs) ⟨g, h⟩
      conversion := fun hs t A A' s f g h =>
        (conversion_use hs noSorts (four (kernel! t) (kernel! A) (kernel! A') (kernel! s))).mp
          (h5 _ _ _ hs) ⟨f, g, h⟩
      prfImp := fun hs p q =>
        (prfImp_use hs noSorts (two (kernel! p) (kernel! q))).mp (h6 _ _ _ hs) trivial
      prfAll := fun hs a p =>
        (prfAll_use hs noSorts (two (kernel! a) (kernel! p))).mp (h7 _ _ _ hs) trivial
      elO := fun hs => (elO_use hs noSorts (fun x => x.elim0)).mp (h8 _ _ _ hs) trivial
      elArr := fun hs a b =>
        (elArr_use hs noSorts (two (kernel! a) (kernel! b))).mp (h9 _ _ _ hs) trivial
      propType := fun hs =>
        (fact_use (r := propType) hs rfl noSorts (fun x => x.elim0) (propType_same _ _)).mp (h10 _ _ _ hs) trivial
      prfType := fun hs =>
        (fact_use (r := prfType) hs rfl noSorts (fun x => x.elim0) (prfType_same _ _)).mp (h11 _ _ _ hs) trivial
      impType := fun hs =>
        (fact_use (r := impType) hs rfl noSorts (fun x => x.elim0) (impType_same _ _)).mp (h12 _ _ _ hs) trivial
      allType := fun hs =>
        (fact_use (r := allType) hs rfl noSorts (fun x => x.elim0) (allType_same _ _)).mp (h13 _ _ _ hs) trivial
      setType := fun hs =>
        (fact_use (r := setType) hs rfl noSorts (fun x => x.elim0) (setType_same _ _)).mp (h14 _ _ _ hs) trivial
      elType := fun hs =>
        (fact_use (r := elType) hs rfl noSorts (fun x => x.elim0) (elType_same _ _)).mp (h15 _ _ _ hs) trivial
      iType := fun hs =>
        (fact_use (r := iType) hs rfl noSorts (fun x => x.elim0) (iType_same _ _)).mp (h16 _ _ _ hs) trivial
      oType := fun hs =>
        (fact_use (r := oType) hs rfl noSorts (fun x => x.elim0) (oType_same _ _)).mp (h17 _ _ _ hs) trivial
      arrType := fun hs =>
        (fact_use (r := arrType) hs rfl noSorts (fun x => x.elim0) (arrType_same _ _)).mp (h18 _ _ _ hs) trivial }
  · intro closed
    refine ⟨closed.hypothesis, ?_⟩
    simp only [inferences, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ σ θ hs => (beta_use hs σ θ).mpr fun _ => closed.beta hs _ _ _,
      fun _ σ θ hs => (universe_use hs σ θ).mpr fun _ => closed.universe hs,
      fun _ σ θ hs => (product_use hs σ θ).mpr fun h => closed.product hs _ _ _ h.1 h.2,
      fun _ σ θ hs => (abstraction_use hs σ θ).mpr fun h => closed.abstraction hs _ _ _ _ h.1 h.2.1 h.2.2,
      fun _ σ θ hs => (application_use hs σ θ).mpr fun h => closed.application hs _ _ _ _ h.1 h.2,
      fun _ σ θ hs => (conversion_use hs σ θ).mpr fun h => closed.conversion hs _ _ _ _ h.1 h.2.1 h.2.2,
      fun _ σ θ hs => (prfImp_use hs σ θ).mpr fun _ => closed.prfImp hs _ _,
      fun _ σ θ hs => (prfAll_use hs σ θ).mpr fun _ => closed.prfAll hs _ _,
      fun _ σ θ hs => (elO_use hs σ θ).mpr fun _ => closed.elO hs,
      fun _ σ θ hs => (elArr_use hs σ θ).mpr fun _ => closed.elArr hs _ _,
      fun _ σ θ hs => (fact_use hs rfl σ θ (propType_same σ θ)).mpr fun _ => closed.propType hs,
      fun _ σ θ hs => (fact_use hs rfl σ θ (prfType_same σ θ)).mpr fun _ => closed.prfType hs,
      fun _ σ θ hs => (fact_use hs rfl σ θ (impType_same σ θ)).mpr fun _ => closed.impType hs,
      fun _ σ θ hs => (fact_use hs rfl σ θ (allType_same σ θ)).mpr fun _ => closed.allType hs,
      fun _ σ θ hs => (fact_use hs rfl σ θ (setType_same σ θ)).mpr fun _ => closed.setType hs,
      fun _ σ θ hs => (fact_use hs rfl σ θ (elType_same σ θ)).mpr fun _ => closed.elType hs,
      fun _ σ θ hs => (fact_use hs rfl σ θ (iType_same σ θ)).mpr fun _ => closed.iType hs,
      fun _ σ θ hs => (fact_use hs rfl σ θ (oType_same σ θ)).mpr fun _ => closed.oType hs,
      fun _ σ θ hs => (fact_use hs rfl σ θ (arrType_same σ θ)).mpr fun _ => closed.arrType hs⟩

/-- **What the example derives, together with further inferences**: the least set of sequents that contains the
hypotheses and is closed under its equations, its inferences and the further ones. -/
theorem derives_iff (I : Instances Judged B) (q : Query Judged B) :
    DerivesWith (FamilyFormation.reconstructed signature) B C I q ↔
      ∀ D : Query Judged B → Prop, Closed D → I.Holds D → D q := by
  refine (FamilyFormation.derivesWith_iff_readings inferences_read B C I q).trans ⟨?_, ?_⟩
  · intro least D closed
    exact least D (closed_iff (C := C).mpr closed).1 (closed_iff (C := C).mpr closed).2
  · intro least D hypothesis holds
    exact least D (closed_iff.mp ⟨hypothesis, holds⟩)

theorem derives_closed (I : Instances Judged B) :
    Closed (DerivesWith (FamilyFormation.reconstructed signature) B C I) ∧
      I.Holds (DerivesWith (FamilyFormation.reconstructed signature) B C I) := by
  obtain ⟨closed, further⟩ :=
    FamilyFormation.derivesWith_closed (FamilyFormation.reconstructed signature) B C I
  exact ⟨closed_iff (C := C).mp ((FamilyFormation.closed_iff_readings inferences_read B C _).mp closed), further⟩

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
