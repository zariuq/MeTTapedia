module

public import Mettapedia.GSLT.Compilation.Correctness.MemberClasses
public import Mettapedia.OSLF.Syntax.OpenAssignmentClosed
public import Mettapedia.GSLT.Compilation.Hosting.Premises.LeastModel

/-!
# Interpreting a guarded premise under a telescope

There are three independent substitutions when an inference fires. A
sort assignment fixes the signature, a contextual assignment supplies
the formal parameters, and a substitution of object terms supplies
the members of enclosing iterations. Fresh object binders lift this
last substitution. The member itself disappears from the context
of the request. The caller's hypotheses are always weakened across
the actual binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.GuardedPremises

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment OpenAssignment)
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricSource (ParameterTerms Condition)
open CollectionSplices (extend)
open PremiseValues (Item Any Fresh members Equalities)
open SortInstantiation (arities change under)
open HypotheticalJudgments (Sequent JudgmentAt HypotheticalPremise)
open Hosting.Premises

variable {H : Sorts} {U V : Type} {cs : Schemes H Constructor}
  {rs : Schemes H Relation}
  {A : Frame (Constructor.signature cs U)}
  {B : Frame (Constructor.signature cs V)}
  {Γ : List (Ty H U)} {Ω Δ Ξ : List (Ty H V)}

abbrev Local (B : Frame (Constructor.signature cs V)) (Γ Δ : List (Ty H V)) :=
  Sub (ParameterTerms cs B) Γ Δ

abbrev Facts (rs : Schemes H Relation) (B : Frame (Constructor.signature cs V))
    (Δ : List (Ty H V)) := List (JudgmentAt (arities cs rs V) B Δ)


abbrev unit (B : Frame (Constructor.signature cs V)) {Δ : List (Ty H V)} :
    Local B Δ Δ := fun _ x => .var x

abbrev empty (B : Frame (Constructor.signature cs V)) {Δ : List (Ty H V)} :
    Local B [] Δ := fun _ x => nomatch x

def liftCaller (bs : List (Ty H V)) (ρ : Local B Ω Δ) : Local B Ω (bs ++ Δ) :=
  ContextualAssignment.weakenSub (S := ParameterTerms cs B) bs ρ

theorem empty_id : empty B (Δ := []) = unit B := by
  funext _ x
  cases x

section
variable {F : Frame (Constructor.signature cs V)}
  (θ : OpenAssignment F.arity B.arity Ω)

def supply (ρ : Local B Ω Δ) (κ : Local B Ξ Δ)
    (j : JudgmentAt (arities cs rs V) F Ξ) :
    JudgmentAt (arities cs rs V) B Δ :=
  ⟨j.head,OpenAssignment.actArgs θ ρ κ j.arguments⟩

theorem supply_id (v : Assignment F.arity B.arity) (ρ : Local B Ω Δ)
    (j : JudgmentAt (arities cs rs V) F Δ) :
    supply (OpenAssignment.ofClosed v Ω) ρ (unit B) j = j.instantiate v := by
  simp only [supply,OpenAssignment.actArgs_ofClosed,bindArgs_id,JudgmentAt.instantiate]

def request (ρ : Local B Ω Δ) (κ : Local B Ξ Δ) (hs : Facts rs B Δ)
    (p : HypotheticalPremise (arities cs rs V) F Ξ) : Sequent (arities cs rs V) B :=
  let lowered := supply (rs := rs) θ (liftCaller p.binders ρ) (liftSub κ p.binders)
  Sequent.mk (p.binders ++ Δ) (p.hypotheses.map lowered ++ hs.map (·.weaken p.binders))
    (lowered p.judgment)

theorem request_id (v : Assignment F.arity B.arity) (ρ : Local B Ω Δ)
    (hs : Facts rs B Δ) (p : HypotheticalPremise (arities cs rs V) F Δ) :
    request (OpenAssignment.ofClosed v Ω) ρ (unit B) hs p = p.sequent v hs := by
  have act : supply (rs := rs) (OpenAssignment.ofClosed v Ω) (liftCaller p.binders ρ)
      (liftSub (unit B) p.binders) = JudgmentAt.instantiate v := by
    funext j
    rw [show liftSub (unit B (Δ := Δ)) p.binders = unit B from
      liftSub_var (S := ParameterTerms cs B) (Γ := Δ) p.binders]
    exact supply_id v _ _
  simp only [request,HypotheticalPremise.sequent,act]

end

/-- Substitution for the member, retaining every enclosing binding. -/
def push {a : Ty H V} (t : Item B Δ a) (κ : Local B Ξ Δ) :
    Local B (a :: Ξ) Δ
  | _,.zero => t
  | s,.succ v => κ s v

variable (σ : U → Ty H V)
  (θ : OpenAssignment ((change cs rs σ).frame A).arity B.arity Ω)

/-- The member remains an object term, possibly open in all the
current binders. It is never an extra name in the ambient signature. -/
def inside (κ : Local B (Γ.map (Ty.subst σ)) Δ) (bs : List (Ty H U))
    (a : Ty H U) (x : Item B (bs.map (Ty.subst σ) ++ Δ) (a.subst σ)) :
    Local B ((a :: (bs ++ Γ)).map (Ty.subst σ)) (bs.map (Ty.subst σ) ++ Δ) :=
  push x (List.map_append (f := Ty.subst σ) (l₁ := bs) (l₂ := Γ) ▸
    liftSub κ (bs.map (Ty.subst σ)))

def value (ρ : Local B Ω Δ) (κ : Local B (Γ.map (Ty.subst σ)) Δ) (bs : List (Ty H U))
    {a : Ty H U} (t : Item A (bs ++ Γ) a) :
    Item B (bs.map (Ty.subst σ) ++ Δ) (a.subst σ) :=
  let mapped := (change cs rs σ).morphism.mapTerm A.arity (mapVar (Ty.subst σ)) t
  OpenAssignment.act θ (liftCaller (bs.map (Ty.subst σ)) ρ) (liftSub κ (bs.map (Ty.subst σ)))
    (castTermCtx (T := ParameterTerms cs ((change cs rs σ).frame A))
      (List.map_append (f := Ty.subst σ) (l₁ := bs) (l₂ := Γ)) mapped)

def actual (ρ : Local B Ω Δ) (κ : Local B (Γ.map (Ty.subst σ)) Δ) (bs : List (Ty H U))
    (t : Any A (bs ++ Γ)) : Any B (bs.map (Ty.subst σ) ++ Δ) :=
  ⟨t.1.subst σ,value (rs := rs) σ θ ρ κ bs t.2⟩


/-- Interpreting a guard requires the equality of each set carrier and
the meaning of each free name. Parameters and binder names are resolved
before looking up a literal in the ambient signature. -/
structure Interpretation (B : Frame (Constructor.signature cs V)) where
  elements : Equalities B
  atom : String → Option (PremiseValues.Atom B)

inductive Test (B : Frame (Constructor.signature cs V)) where
  | fresh (scope : List (Ty H V)) (name term : Any B scope)
  | literal (scope : List (Ty H V)) (spelling : String)
      (name : Option (PremiseValues.Atom B)) (term : Any B scope)

def Test.holds : Test B → Prop
  | .fresh _ x t => Fresh x t
  | .literal _ _ i t => PremiseValues.Absent i t

def Test.decide [DecidableEq B.Names] : Test B → Bool
  | .fresh _ x t => PremiseValues.fresh x t
  | .literal _ _ i t => PremiseValues.absent i t

theorem Test.decide_iff [DecidableEq B.Names] (t : Test B) :
    t.decide ↔ t.holds := by
  cases t with
  | fresh => exact PremiseValues.fresh_iff _ _
  | literal => exact PremiseValues.absent_iff _ _

abbrev Query (rs : Schemes H Relation) (B : Frame (Constructor.signature cs V)) :=
  Sequent (arities cs rs V) B

abbrev Code (rs : Schemes H Relation) (B : Frame (Constructor.signature cs V)) :=
  CallReturn.Body (Query rs B) Unit (Test B)

def Holds (D : Query rs B → Prop) (b : Option (Code rs B)) : Prop :=
  ∃ body, b = some body ∧
    (CallReturn.withoutFresh body).holdsIn Test.holds (fun q _ => D q) ()

theorem holds_request (D : Query rs B → Prop) (q : Query rs B) (tail : Option (Code rs B)) :
    Holds D (tail.map fun k => .invoke q fun _ => k) ↔ D q ∧ Holds D tail := by
  cases tail <;> simp [Holds,CallReturn.withoutFresh,CallReturn.Body.holdsIn]

theorem holds_test (D : Query rs B → Prop) (test : Test B) (tail : Option (Code rs B)) :
    Holds D (tail.map fun k => .check test k) ↔ test.holds ∧ Holds D tail := by
  cases tail <;> simp [Holds,CallReturn.withoutFresh,CallReturn.Body.holdsIn]

theorem holds_all (D : Query rs B → Prop) {α : Type} (P : α → Prop)
    (f : α → Option (Code rs B) → Option (Code rs B))
    (ok : ∀ a t, Holds D (f a t) ↔ P a ∧ Holds D t)
    (xs : List α) (tail : Option (Code rs B)) :
    Holds D (xs.foldr f tail) ↔ (∀ x ∈ xs, P x) ∧ Holds D tail := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons,ok,ih,List.forall_mem_cons,and_assoc]

section Iteration
variable {A : Frame (Constructor.signature (extend cs) U)}
  {B : Frame (Constructor.signature (extend cs) V)} [DecidableEq V]
  (C : Interpretation B) (σ : U → Ty H V)
  (θ : OpenAssignment ((change (extend cs) rs σ).frame A).arity B.arity Ω)
  (D : Query rs B → Prop)

/-- What a source premise asks of a predicate on sequents. The
declaration of a set fixes the equality used at the instantiated sort.
A member supplies one variable local to that particular branch. -/
def Requires : {Γ : List (Ty H U)} → {Δ : List (Ty H V)} →
    (p : Condition (extend cs) rs A Γ) →
    Local B Ω Δ → Local B (Γ.map (Ty.subst σ)) Δ → Facts rs B Δ → Prop
  | _,_,.claim q,ρ,κ,hs => D (request θ ρ κ hs (under σ q))
  | _,_,.fresh bs x t,ρ,κ,_ =>
    Fresh (actual (rs := rs) σ θ ρ κ bs x) (actual (rs := rs) σ θ ρ κ bs t)
  | _,_,.literal bs name t,ρ,κ,_ =>
    PremiseValues.Absent (C.atom name) (actual (rs := rs) σ θ ρ κ bs t)
  | _,_,.each bs k a xs n body,ρ,κ,hs =>
    ∃ ys, members C.elements k (a.subst σ) (value (rs := rs) σ θ ρ κ bs xs) = some ys ∧
      ∀ y ∈ ys, ∀ i : Fin n,
        Requires (body i) (liftCaller (bs.map (Ty.subst σ)) ρ) (inside σ κ bs a y) (hs.map (·.weaken (bs.map (Ty.subst σ))))

/-- Expand a premise at a particular firing. A missing carrier yields
no instance. An empty carrier yields precisely the unmodified suffix. -/
def emit : {Γ : List (Ty H U)} → {Δ : List (Ty H V)} →
    (p : Condition (extend cs) rs A Γ) →
    Local B Ω Δ → Local B (Γ.map (Ty.subst σ)) Δ → Facts rs B Δ →
    Option (Code rs B) → Option (Code rs B)
  | _,_,.claim q,ρ,κ,hs,tail =>
    tail.map fun rest => .invoke (request θ ρ κ hs (under σ q)) fun _ => rest
  | _,_,.fresh bs x t,ρ,κ,_,tail =>
    tail.map fun rest => .check
      (.fresh _ (actual (rs := rs) σ θ ρ κ bs x) (actual (rs := rs) σ θ ρ κ bs t)) rest
  | _,_,.literal bs name t,ρ,κ,_,tail =>
    tail.map fun rest => .check
      (.literal _ name (C.atom name) (actual (rs := rs) σ θ ρ κ bs t)) rest
  | _,_,.each bs k a xs n body,ρ,κ,hs,tail => do
    let ys ← members C.elements k (a.subst σ) (value (rs := rs) σ θ ρ κ bs xs)
    ys.foldr (fun y rest =>
      (List.finRange n).foldr (fun i =>
        emit (body i) (liftCaller (bs.map (Ty.subst σ)) ρ) (inside σ κ bs a y) (hs.map (·.weaken (bs.map (Ty.subst σ))))) rest) tail


theorem emit_iff (p : Condition (extend cs) rs A Γ)
    (ρ : Local B Ω Δ) (κ : Local B (Γ.map (Ty.subst σ)) Δ) (hs : Facts rs B Δ) (tail : Option (Code rs B)) :
    Holds D (emit C σ θ p ρ κ hs tail) ↔ Requires C σ θ D p ρ κ hs ∧ Holds D tail := by
  induction p generalizing Δ tail with
  | claim q => rw [emit,Requires,holds_request]
  | fresh bs x t | literal bs x t => rw [emit,Requires,holds_test]; rfl
  | each bs k a xs n body ih =>
    rw [emit,Requires]
    cases h : members C.elements k (a.subst σ) (value (rs := rs) σ θ ρ κ bs xs) with
    | none => simp [Holds]
    | some ys =>
      simp only [Option.some.injEq,exists_eq_left']
      apply holds_all
      intro y t
      have inside_ok := holds_all D
        (fun i => Requires C σ θ D (body i) (liftCaller (bs.map (Ty.subst σ)) ρ) (inside σ κ bs a y)
          (hs.map (·.weaken (bs.map (Ty.subst σ)))))
        _ (fun i t => ih i _ _ _ t) (List.finRange n) t
      simpa only [List.mem_finRange,forall_const] using inside_ok

def compile (ps : List (Condition (extend cs) rs A [])) (hs : Facts rs B Ω) :
    Option (Code rs B) :=
  ps.foldr (fun p => emit (Γ := []) C σ θ p (unit B) (empty B) hs) (some (.yield ()))

theorem compile_iff (ps : List (Condition (extend cs) rs A [])) (hs : Facts rs B Ω) :
    Holds D (compile C σ θ ps hs) ↔
      ∀ p ∈ ps, Requires C σ θ D p (unit B) (empty B) hs := by
  unfold compile
  rw [holds_all D _ _ (fun p => emit_iff (Γ := []) C σ θ D p (unit B) (empty B) hs)]
  simp [Holds,CallReturn.withoutFresh,CallReturn.Body.holdsIn]

theorem ordinary (v : Assignment ((change (extend cs) rs σ).frame A).arity B.arity)
    (ps : List (HypotheticalPremise (arities (extend cs) rs U) A []))
    (hs : Facts rs B []) :
    Holds D (compile C σ (OpenAssignment.ofClosed v []) (ps.map .claim) hs) ↔
      ∀ p ∈ ps, D ((under σ p).sequent v hs) := by
  simp only [compile_iff,List.forall_mem_map,Requires,empty_id,request_id]

end Iteration

end Mettapedia.GSLT.Compilation.Correctness.GuardedPremises
