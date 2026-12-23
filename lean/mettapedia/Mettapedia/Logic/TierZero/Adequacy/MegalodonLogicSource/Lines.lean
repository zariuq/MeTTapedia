module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Telescopes
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Theories

/-!
# The page's definitions and axioms as closed statements

A line without premises states an equation or a theorem about its unknowns, for all sorts, contexts and terms. With
the core's inferences and those of equality it says the same as one closed statement at each choice of sorts: the
equation between the two sides abstracted over the unknowns (`equational_iff`), or the theorem with a quantifier for
each unknown (`axiomatic_iff`).

A theory whose further lines have no premises derives with a sequent all its instances, under more hypotheses if
wanted (`derives_stable`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts supply unit empty)
open SortInstantiation (strictAt)
open ParametricSource (frame)
open FamilyFormation (Reading Equality equation equations below forall_nil conclusion_strict DerivesWith EqualityLaw
  Instances)

variable {ks : List (Scheme H Constructor)} {rs : List (Scheme H ParametricDecode.Rule)} {V : Type}
  {B : Frame (Constructor.signature (Terms ks) V)} {Γ Δ Ω : List (Ty H V)} {a b : Ty H V}

/-! ## The two sides of a line at chosen sorts -/

section
variable {names : List String} (E : ParametricSource.Environment (extension ks rs) (Parameter names))
  (σ : Parameter names → Ty H V)

/-- The sorts of the arguments and of the value of an unknown. -/
def unknown (p : String × Ty H (Parameter names)) : List (Ty H V) × Ty H V :=
  ((ParametricSource.arity E p).1.map (Ty.subst σ), (ParametricSource.arity E p).2.subst σ)

/-- A term over the unknowns, with sorts for the sort parameters. -/
def atSorts {a : Ty H (Parameter names)} (t : T (frame E) [] a) :
    Term (ContextualFamily.signature (Constructor.signature (Terms ks) V) fun i : Fin E.context.length =>
      unknown E σ (E.context.get i)) [] (a.subst σ) :=
  mapTerm ((Constructor.change (Terms ks) σ).withFamily (frame E).arity) (mapVar (Ty.subst σ)) t

variable (B) in
/-- The term with a variable for each unknown. -/
def opened {a : Ty H (Parameter names)} (Ω : List (Ty H V)) (t : T (frame E) [] a) :
    T B (telescope (unknown E σ) E.context Ω) (a.subst σ) :=
  OpenAssignment.act (memberTerms B (unknown E σ) E.context Ω) (unit B) (empty B) (atSorts E σ t)

variable (B) in
/-- The term abstracted over its unknowns. -/
def closedSide {a : Ty H (Parameter names)} (Ω : List (Ty H V)) (t : T (frame E) [] a) :
    T B Ω (funs (unknown E σ) E.context (a.subst σ)) := LamP (unknown E σ) E.context (opened B E σ Ω t)

variable (B) in
/-- The proposition with a quantifier for each unknown. -/
def closedStatement (Ω : List (Ty H V)) (p : T (frame E) [] prop) : T B Ω prop :=
  AllP (unknown E σ) E.context (opened B E σ Ω p)

theorem equational_conclusion {a : Ty H (Parameter names)} (l r : T (frame E) [] a)
    (θ : Members B (unknown E σ) E.context Ω) :
    supply (rs := Judged) (F := (SortInstantiation.change (Terms ks) Judged σ).frame (frame E)) θ (unit B) (empty B)
        (strictAt σ (written l r)) =
      equation (js := judgments) (OpenAssignment.act θ (unit B) (empty B) (atSorts E σ l))
        (OpenAssignment.act θ (unit B) (empty B) (atSorts E σ r)) :=
  .trans (by kernel_rfl) (equated σ a rfl rfl)

theorem axiomatic_conclusion (p : T (frame E) [] prop) (θ : Members B (unknown E σ) E.context Ω) :
    supply (rs := Judged) (F := (SortInstantiation.change (Terms ks) Judged σ).frame (frame E)) θ (unit B) (empty B)
        (strictAt σ («theorem» p)) =
      «theorem» (OpenAssignment.act θ (unit B) (empty B) (atSorts E σ p)) :=
  .trans (by kernel_rfl) (proved σ rfl)
end

/-! ## A line and its closed statement -/

section
variable {D : Query Judged B → Prop} {A : Type} {f : A → List (Ty H V) × Ty H V}

theorem LamP_equal (equality : Equality (js := judgments) D) : ∀ {xs : List A} {Γ : List (Ty H V)} {b : Ty H V}
    {t t' : T B (telescope f xs Γ) b}, (∀ hs, D ⟨telescope f xs Γ, hs, equation (js := judgments) t t'⟩) →
      ∀ hs, D ⟨Γ, hs, equation (js := judgments) (LamP f xs t) (LamP f xs t')⟩
  | [], _, _, _, _, h => h
  | _ :: xs, _, _, _, _, h => fun hs => Lam_equal equality (LamP_equal equality (xs := xs) h (below _ hs))

theorem AppP_same (equality : Equality (js := judgments) D) : ∀ {xs : List A} {Γ : List (Ty H V)} {b : Ty H V}
    {g g' : T B Γ (funs f xs b)} (θ : Members B f xs Γ) {hs : Facts Judged B Γ},
      D ⟨Γ, hs, equation (js := judgments) g g'⟩ → D ⟨Γ, hs, equation (js := judgments) (AppP g θ) (AppP g' θ)⟩
  | [], _, _, _, _, _, _, h => h
  | _ :: xs, _, _, _, _, θ, _, h =>
    AppP_same equality (xs := xs) (fun i => θ i.succ) (Ap_equal equality h (equality.refl _ _))

theorem AllP_intro (closed : Closed D) : ∀ {xs : List A} {Γ : List (Ty H V)} {p : T B (telescope f xs Γ) prop},
    (∀ hs, D ⟨telescope f xs Γ, hs, «theorem» p⟩) → ∀ hs, D ⟨Γ, hs, «theorem» (AllP f xs p)⟩
  | [], _, _, h => h
  | _ :: xs, _, _, h => fun hs => closed.termLam hs _ (AllP_intro closed (xs := xs) h (below _ hs))

theorem AllP_elim (closed : Closed D) : ∀ {xs : List A} {Γ Δ : List (Ty H V)} (ρ : Sub (Ops B) Γ Δ)
    (θ : Members B f xs Δ) {p : T B (telescope f xs Γ) prop} {hs : Facts Judged B Δ},
      D ⟨Δ, hs, «theorem» (bind ρ (AllP f xs p))⟩ → D ⟨Δ, hs, «theorem» (bind (assign ρ θ) p)⟩
  | [], _, _, _, _, _, _, h => h
  | x :: xs, _, Δ, ρ, θ, p, hs, h =>
    AllP_elim closed (xs := xs) (put (LamB (f x).1 (θ ⟨0, Nat.succ_pos _⟩)) ρ) (fun i => θ i.succ) (by
      have applied := closed.termApp hs _ (LamB (f x).1 (θ ⟨0, Nat.succ_pos _⟩))
        ((congrArg (fun p => D ⟨Δ, hs, «theorem» p⟩) (bind_All ρ (AllP f xs p))).mp h)
      exact (congrArg (fun p => D ⟨Δ, hs, «theorem» p⟩) (inst_lift ρ (AllP f xs p) _)).mp applied)

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {names : List String}
  (E : ParametricSource.Environment (extension ks rs) (Parameter names))

theorem equational_holds {a : Ty H (Parameter names)} (l r : T (frame E) [] a) :
    (equational E l r).Holds B C D ↔ ∀ (Ω : List (Ty H V)) (σ : Parameter names → Ty H V)
      (θ : Members B (unknown E σ) E.context Ω) (hs : Facts Judged B Ω),
        D ⟨Ω, hs, equation (js := judgments) (OpenAssignment.act θ (unit B) (empty B) (atSorts E σ l))
          (OpenAssignment.act θ (unit B) (empty B) (atSorts E σ r))⟩ :=
  forall_congr' fun _ => forall_congr' fun σ => forall_congr' fun θ => forall_congr' fun hs =>
    (imp_congr forall_nil (conclusion_strict σ θ hs _ (equational_conclusion E σ l r θ))).trans true_imp_iff

theorem axiomatic_holds (p : T (frame E) [] prop) :
    (axiomatic E p).Holds B C D ↔ ∀ (Ω : List (Ty H V)) (σ : Parameter names → Ty H V)
      (θ : Members B (unknown E σ) E.context Ω) (hs : Facts Judged B Ω),
        D ⟨Ω, hs, «theorem» (OpenAssignment.act θ (unit B) (empty B) (atSorts E σ p))⟩ :=
  forall_congr' fun _ => forall_congr' fun σ => forall_congr' fun θ => forall_congr' fun hs =>
    (imp_congr forall_nil (conclusion_strict σ θ hs _ (axiomatic_conclusion E σ p θ))).trans true_imp_iff

variable (closed : Closed D) (equality : Equality (js := judgments) D)
include closed equality

/-- **A definition says that its two sides, abstracted over the unknowns, are equal.** -/
theorem equational_iff {a : Ty H (Parameter names)} (l r : T (frame E) [] a) :
    (equational E l r).Holds B C D ↔ ∀ (σ : Parameter names → Ty H V) (Ω : List (Ty H V)) (hs : Facts Judged B Ω),
      D ⟨Ω, hs, equation (js := judgments) (closedSide B E σ Ω l) (closedSide B E σ Ω r)⟩ := by
  refine (equational_holds E l r).trans ⟨fun holds σ Ω => ?_, fun same Ω σ θ hs => ?_⟩
  · exact LamP_equal equality (holds _ σ (memberTerms B (unknown E σ) E.context Ω))
  · exact equality.trans (equality.symm ((supplied closed equality θ (atSorts E σ l)).here hs))
      (equality.trans (AppP_same equality θ (same σ Ω hs)) ((supplied closed equality θ (atSorts E σ r)).here hs))

/-- **An axiom says what it says with a quantifier for each unknown.** -/
theorem axiomatic_iff (p : T (frame E) [] prop) :
    (axiomatic E p).Holds B C D ↔ ∀ (σ : Parameter names → Ty H V) (Ω : List (Ty H V)) (hs : Facts Judged B Ω),
      D ⟨Ω, hs, «theorem» (closedStatement B E σ Ω p)⟩ := by
  refine (axiomatic_holds E p).trans ⟨fun holds σ Ω => ?_, fun all Ω σ θ hs => ?_⟩
  · exact AllP_intro closed (holds _ σ (memberTerms B (unknown E σ) E.context Ω))
  · have applied := AllP_elim closed (fun _ v => .var v) θ
      ((congrArg (fun p => D ⟨Ω, hs, «theorem» p⟩) (bind_id (S := Ops B) (closedStatement B E σ Ω p))).mpr (all σ Ω hs))
    exact closed.conversion hs _ _ applied ((put_supplied closed equality θ (atSorts E σ p)).here hs)
end

/-! ## Instances of derivable sequents -/

section
variable (κ : Sub (Ops B) Γ Δ)

/-- A judgment with terms for its variables. -/
def bound (j : J B Γ) : J B Δ := ⟨j.head, bindArgs (S := Ops B) κ j.arguments⟩

theorem bound_weaken (bs : List (Ty H V)) (j : J B Γ) :
    bound (liftSub (S := Ops B) κ bs) (j.weaken bs) = (bound κ j).weaken bs := by
  refine congrArg (HypotheticalJudgments.JudgmentAt.mk j.head) ?_
  refine (bindArgs_rename (S := Ops B) _ _ j.arguments).trans
    (Eq.trans ?_ (renameArgs_bind (S := Ops B) _ _ j.arguments).symm)
  refine congrArg (fun σ => bindArgs (S := Ops B) σ j.arguments) ?_
  funext s v
  exact kernel! Mettapedia.OSLF.Binding.liftSub_weakenVar (S := Ops B) κ v bs
end

/-- The set contains the instances of the sequent, also under more hypotheses. -/
def Stable (D : Query Judged B → Prop) (q : Query Judged B) : Prop :=
  ∀ (Δ : List (Ty H V)) (κ : Sub (Ops B) q.context Δ) (hs : Facts Judged B Δ),
    (∀ j ∈ q.hypotheses, bound κ j ∈ hs) → D ⟨Δ, hs, bound κ q.conclusion⟩

section
variable {D : Query Judged B → Prop}

theorem mem_weakened {κ : Sub (Ops B) Γ Δ} {hs : Facts Judged B Γ} {hs' : Facts Judged B Δ}
    (all : ∀ j ∈ hs, bound κ j ∈ hs') (bs : List (Ty H V)) :
    ∀ j ∈ hs.map (·.weaken bs), bound (liftSub (S := Ops B) κ bs) j ∈ hs'.map (·.weaken bs) := by
  intro j mem
  obtain ⟨i, member, rfl⟩ := List.mem_map.mp mem
  rw [bound_weaken]
  exact List.mem_map_of_mem (all i member)

theorem stable_closed (closed : Closed D) : Closed (Stable D) where
  hypothesis mem _ _ _ all := closed.hypothesis (all _ mem)
  beta _ _ _ t x _ κ hs _ := by
    have same : bound κ (equation (js := judgments) (Ap (Lam t) x) (inst (S := Ops B) t x)) =
        equation (js := judgments) (Ap (Lam (bind (S := Ops B) (Δ := _ :: _) (liftSub κ [_]) t)) (bind κ x))
          (inst (S := Ops B) (bind (S := Ops B) (Δ := _ :: _) (liftSub κ [_]) t) (bind κ x)) :=
      congrArg₂ (equation (js := judgments)) ((bind_Ap κ _ _).trans (congrArg (Ap · _) (bind_Lam κ t)))
        (bind_inst κ t x)
    exact same ▸ closed.beta hs _ _
  eta _ a _ g _ κ hs _ := by
    have same : bound κ (equation (js := judgments) (Lam (Ap (weaken (S := Ops B) (t := a) g) (.var .zero))) g) =
        equation (js := judgments) (Lam (Ap (weaken (S := Ops B) (t := a) (bind κ g)) (.var .zero))) (bind κ g) :=
      congrArg (equation (js := judgments) · (bind κ g)) ((bind_Lam κ _).trans (congrArg Lam
        ((bind_Ap (liftSub (S := Ops B) κ [a]) _ _).trans (congrArg (Ap · _) (bind_weaken κ a g)))))
    exact same ▸ closed.eta hs _
  proofLam _ p q h _ κ hs all := by
    refine (congrArg (fun p => D ⟨_, hs, «theorem» p⟩) (bind_Imp κ p q)).mpr (closed.proofLam hs _ _ ?_)
    exact h _ κ (_ :: hs) (List.forall_mem_cons.mpr ⟨.head _, fun j mem => .tail _ (all j mem)⟩)
  proofApp _ p q h h' _ κ hs all := closed.proofApp hs (bind κ p) (bind κ q)
    ((congrArg (fun p => D ⟨_, hs, «theorem» p⟩) (bind_Imp κ p q)).mp (h _ κ hs all)) (h' _ κ hs all)
  termLam _ a p h _ κ hs all := by
    refine (congrArg (fun p => D ⟨_, hs, «theorem» p⟩) (bind_All κ p)).mpr (closed.termLam hs _ ?_)
    exact h (a :: _) (liftSub (S := Ops B) κ [a]) (below a hs) (mem_weakened all [a])
  termApp _ _ p x h _ κ hs all :=
    (congrArg (fun p => D ⟨_, hs, «theorem» p⟩) (bind_inst κ p x)).mpr (closed.termApp hs _ (bind κ x)
      ((congrArg (fun p => D ⟨_, hs, «theorem» p⟩) (bind_All κ p)).mp (h _ κ hs all)))
  conversion _ p q h h' _ κ hs all := closed.conversion hs (bind κ p) (bind κ q) (h _ κ hs all) (h' _ κ hs all)

theorem stable_equations (κ : Sub (Ops B) Γ Δ) {hs : Facts Judged B Γ} {hs' : Facts Judged B Δ}
    (all : ∀ j ∈ hs, bound κ j ∈ hs') : ∀ {places : List (List (Ty H V) × Ty H V)} (xs ys : Args (Ops B) places Γ),
    (∀ q ∈ equations (js := judgments) hs xs ys, Stable D q) →
      ∀ q ∈ equations (js := judgments) hs' (bindArgs κ xs) (bindArgs κ ys), D q
  | _, .nil, .nil, _ => fun _ mem => nomatch mem
  | _, .cons (bs := bs) _ xs, .cons _ ys, stable => by
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp stable
    exact List.forall_mem_cons.mpr ⟨first _ (liftSub (S := Ops B) κ bs) _ (mem_weakened all bs),
      stable_equations κ all xs ys rest⟩

theorem stable_equality (equality : Equality (js := judgments) D) : Equality (js := judgments) (Stable D) where
  refl _ _ t _ κ hs _ := equality.refl hs (bind κ t)
  symm h _ κ hs all := equality.symm (h _ κ hs all)
  trans h k _ κ hs all := equality.trans (h _ κ hs all) (k _ κ hs all)
  congr o xs ys all _ κ _ more := equality.congr o (stable_equations κ more xs ys all)

/-- The laws of equality go along with instances. -/
theorem stable_equalityLaw (holds : (EqualityLaw : Instances Judged B).Holds D) : EqualityLaw.Holds (Stable D) :=
  (FamilyFormation.equality_iff _).mpr (stable_equality ((FamilyFormation.equality_iff _).mp holds))

variable [DecidableEq V] {C : GuardedPremises.Interpretation B}

theorem stable_holds {r : Reading (extension ks rs)} (none : r.body.1 = []) (holds : r.Holds B C D) :
    r.Holds B C (Stable D) := by
  intro Ω σ θ hs _ Δ κ hs' _
  have here := holds Δ σ (OpenAssignment.push κ θ) hs' (by rw [none]; exact fun _ mem => nomatch mem)
  refine (congrArg (fun j => D ⟨Δ, hs', j⟩) ?_).mpr here
  refine congrArg (HypotheticalJudgments.JudgmentAt.mk _) ?_
  refine (OpenAssignment.bindArgs_actArgs θ (unit B) (empty B) κ _).trans
    (Eq.trans ?_ (OpenAssignment.actArgs_push κ θ (unit B) (empty B) _).symm)
  exact congrArg₂ (fun ρ σ => OpenAssignment.actArgs θ ρ σ _)
    (funext fun _ => funext fun v => (bind_id (S := Ops B) _).symm) (funext fun _ => funext fun v => nomatch v)

/-- **A theory whose further lines have no premises derives the instances of what it derives**, also under more
hypotheses, and with further inferences that go along with instances. -/
theorem derives_stable {lines : List (Reading (extension ks rs))}
    (read : FamilyFormation.readings (extension ks rs) = .ok (inferences ++ lines))
    (plain : ∀ r ∈ lines, r.body.1 = []) {I : Instances Judged B}
    (stable : ∀ {D : Query Judged B → Prop}, I.Holds D → I.Holds (Stable D)) {q : Query Judged B}
    (h : DerivesWith (FamilyFormation.reconstructed (extension ks rs)) B C I q) :
    Stable (DerivesWith (FamilyFormation.reconstructed (extension ks rs)) B C I) q := by
  obtain ⟨closed, holds, further⟩ := derives_closed (B := B) (C := C) read I
  exact (derives_iff read I q).mp h _ (stable_closed closed) (fun r mem => stable_holds (plain r mem) (holds r mem))
    (stable further)
end

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
