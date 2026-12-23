module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Placing

/-!
# Terms for the variables of a sequent

`Specification.Written` lists the instances of the definitions and axioms of a specification: what
`Specification.Added` lists, without the inferences for dummy variables.

If no axiom has a parameter, every derivable sequent remains derivable when terms are put for the variables of its
context (`substituted`). A dummy variable whose sort has a term can then be left out: put this term for it
(`dummy_admissible`). This is why a page needs the inference `dummy` only for sorts without a term.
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
open Mettapedia.OSLF.Binding.ContextualAssignment (weakenSub)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open FamilyFormation (Instances DerivesWith EqualityLaw equation equations)

/-- **The definitions and axioms of a specification as inferences** of its page. -/
inductive Specification.Written {H : Sorts} {V : Type} {signature : TermSignature} {cs : List (Scheme H Constructor)}
    (P : Specification signature) (L : Layout signature cs V)
    (B : Frame (Constructor.signature (Terms cs) V)) : Instances Judged B
  | definition {c : DefinitionClause signature} (mem : c ∈ P.definitions) {Ω : List (Ty H V)}
      (hs : Facts Judged B Ω) (θ : Supply L c.declaration.arguments B Ω) :
      Specification.Written P L B [] ⟨Ω, hs, equation (js := coreJudgments)
        (L.applied ⟨c.symbol, c.declaration, c.known, rfl⟩ θ)
        (L.fill θ (fun _ v => v) noVariables c.right)⟩
  | «axiom» {c : AxiomClause signature} (mem : c ∈ P.axioms) {Ω : List (Ty H V)} (hs : Facts Judged B Ω)
      (θ : Supply L c.arguments B Ω) (κ : VarMap L.map.sortMap (sorts c.arguments c.parameters ++ []) Ω)
      (disjoint : Disjoint L θ κ) :
      Specification.Written P L B (c.premises.map fun p => p.sequent L hs θ κ)
        ⟨Ω, hs, theoremOf (L.fill θ (fun _ v => v) κ c.conclusion)⟩

/-! ## Substitution in what is supplied -/

section
variable {S : Signature} {A W : Type} {d : A → MetaArity S} {e : W → MetaArity S} {Γ Γ' : Ctx S}
  (a : OpenAssignment d e Γ) (ρ : Sub (ContextualFamily.signature S e) Γ Γ')

mutual
/-- Terms for the variables of what is supplied, or for the variables that are given. -/
theorem act_supplied : ∀ {Ξ Δ : Ctx S} {s : S.Srt} (τ : Sub (ContextualFamily.signature S e) Γ' Δ)
    (σ : Sub (ContextualFamily.signature S e) Ξ Δ) (x : Term (ContextualFamily.signature S d) Ξ s),
    OpenAssignment.act (fun i => bind (S := ContextualFamily.signature S e) (liftSub ρ (d i).1) (a i)) τ σ x =
      OpenAssignment.act a (fun s v => bind τ (ρ s v)) σ x
  | _, _, _, _, _, .var _ => rfl
  | _, _, _, τ, σ, .op (.inl o) xs => congrArg (Term.op (S := ContextualFamily.signature S e) (.inl o))
    (actArgs_supplied τ σ xs)
  | _, _, _, τ, σ, .op (.inr (.mk i)) xs => by
    refine (bind_comp (S := ContextualFamily.signature S e) _ _ (a i)).trans ?_
    rw [actArgs_supplied τ σ xs]
    exact congrArg (fun σ => bind (S := ContextualFamily.signature S e) σ (a i))
      (ContextualAssignment.joinSub_liftSub (S := ContextualFamily.signature S e) ρ (d i).1 _ τ)

theorem actArgs_supplied : ∀ {as : List (MetaArity S)} {Ξ Δ : Ctx S} (τ : Sub (ContextualFamily.signature S e) Γ' Δ)
    (σ : Sub (ContextualFamily.signature S e) Ξ Δ) (xs : Args (ContextualFamily.signature S d) as Ξ),
    OpenAssignment.actArgs (fun i => bind (S := ContextualFamily.signature S e) (liftSub ρ (d i).1) (a i)) τ σ xs =
      OpenAssignment.actArgs a (fun s v => bind τ (ρ s v)) σ xs
  | _, _, _, _, _, .nil => rfl
  | _, _, _, τ, σ, .cons (bs := bs) x xs => congrArg₂ Args.cons
    ((act_supplied (weakenSub (S := ContextualFamily.signature S e) bs τ) (liftSub σ bs) x).trans
      (congrArg (fun ρ => OpenAssignment.act a ρ (liftSub σ bs) x)
        (ContextualAssignment.weakenSub_comp (S := ContextualFamily.signature S e) ρ τ bs)))
    (actArgs_supplied τ σ xs)
end
end

variable {H : Sorts} {V : Type} {signature : TermSignature} {cs : List (Scheme H Constructor)}
  (L : Layout signature cs V) {B : Frame (Constructor.signature (Terms cs) V)} {Ω Ω' : List (Ty H V)}

/-- Terms of the page for variables. -/
abbrev PageSub (B : Frame (Constructor.signature (Terms cs) V)) (Ω Ω' : List (Ty H V)) :=
  Sub (ParametricSource.ParameterTerms (Terms cs) B) Ω Ω'

variable (τ : PageSub B Ω Ω')

/-- What is supplied, with terms for its variables. -/
abbrev Supply.bound {arguments : Context} (θ : Supply L arguments B Ω) : Supply L arguments B Ω' :=
  fun i => bind (S := ParametricSource.ParameterTerms (Terms cs) B) (liftSub τ _) (θ i)

theorem Layout.arguments_bind (arguments : Context) : ∀ (us : List Nat)
      (θ : (i : Fin us.length) → Tm B ((nameArity arguments us i).1.map L.map.sortMap ++ Ω)
        (L.srt (nameArity arguments us i).2)),
      bindArgs (S := ParametricSource.ParameterTerms (Terms cs) B) τ (L.arguments arguments us θ) =
        L.arguments arguments us fun i =>
          bind (S := ParametricSource.ParameterTerms (Terms cs) B) (liftSub τ _) (θ i)
  | [], _ => rfl
  | _ :: us, θ => congrArg (Args.cons _) (Layout.arguments_bind arguments us fun i => θ i.succ)

theorem Layout.applied_bind {s : Nat} (o : Operation signature s) (θ : Supply L o.declaration.arguments B Ω) :
    bind (S := ParametricSource.ParameterTerms (Terms cs) B) τ (L.applied o θ) = L.applied o (θ.bound L τ) := by
  refine congrArg (Term.op (S := ParametricSource.ParameterTerms (Terms cs) B) (.inl (L.map.opMap o))) ?_
  rw [bindArgs_castArgsArity (T := ParametricSource.ParameterTerms (Terms cs) B)]
  exact congrArg _ (L.arguments_bind τ _ _ θ)

/-- The new variables of a premise, in a context without other variables. -/
theorem lift_none (bs : List Nat) : ∀ {s : Nat} (v : Var (bs ++ []) s),
    liftVarMap L.map.sortMap (noVariables (Δ := Ω)) bs s v =
      reScope (S := Constructor.signature (Terms cs) V) (Γ := Ω) (bs.map L.map.sortMap)
        (liftVarMap L.map.sortMap (noVariables (Δ := [])) bs s v) := by
  induction bs with
  | nil => exact fun v => nomatch v
  | cons b bs ih =>
    intro s v
    cases v with
    | zero => rfl
    | succ v => exact congrArg Var.succ (ih v)

theorem liftSub_new {S : Signature} {Γ Δ : Ctx S} (σ : Sub S Γ Δ) : ∀ (bs : List S.Srt) (s : S.Srt) (v : Var (bs ++ []) s),
    liftSub σ bs s (reScope bs v) = .var (reScope bs v)
  | [], _, v => nomatch v
  | _ :: _, _, .zero => rfl
  | _ :: bs, _, .succ v => congrArg weaken (liftSub_new σ bs _ v)

theorem reScope_frame {S : Signature} {W : Type} {d : W → MetaArity S} : ∀ (bs : List S.Srt) {Γ : Ctx S} {a : S.Srt}
    (v : Var (bs ++ []) a), reScope (S := ContextualFamily.signature S d) (Γ := Γ) bs v = reScope (S := S) bs v
  | [], _, _, v => nomatch v
  | _ :: _, _, _, .zero => rfl
  | _ :: bs, _, _, .succ v => congrArg Var.succ (reScope_frame bs v)

/-- **Substitution in a clause's term with what is supplied for its unknowns**, below new variables. -/
theorem Layout.fill_bind {arguments : Context} (θ : Supply L arguments B Ω) (bs : List Nat) {s : Nat}
    (t : TableTerm signature (unknowns arguments) (bs ++ []) s) :
    bind (S := ParametricSource.ParameterTerms (Terms cs) B) (liftSub τ (bs.map L.map.sortMap))
        (L.fill θ (fun _ v => weakenVar (S := Constructor.signature (Terms cs) V) (bs.map L.map.sortMap) v)
          (liftVarMap L.map.sortMap noVariables bs) t) =
      L.fill (θ.bound L τ) (fun _ v => weakenVar (S := Constructor.signature (Terms cs) V) (bs.map L.map.sortMap) v)
        (liftVarMap L.map.sortMap noVariables bs) t := by
  have embedded : ∀ Δ : List (Ty H V), L.embed (Ω := bs.map L.map.sortMap ++ Δ) (liftVarMap L.map.sortMap noVariables bs) t =
      rename (S := ParametricSource.ParameterTerms (Terms cs) (L.names (unknowns arguments)))
        (fun _ v => reScope (S := Constructor.signature (Terms cs) V) (Γ := Δ) (bs.map L.map.sortMap) v)
        (L.embed (Ω := bs.map L.map.sortMap ++ []) (liftVarMap L.map.sortMap noVariables bs) t) := fun Δ =>
    (congrArg (fun κ => L.embed κ t) (funext fun _ => funext fun v => lift_none L bs v)).trans
      (rename_mapTerm (L.map.withFamily (unknowns arguments)) _ _ t).symm
  refine (OpenAssignment.bind_act θ _ _ _ _).trans (Eq.trans ?_ (act_supplied θ τ _ _ _).symm)
  rw [embedded Ω, embedded Ω', OpenAssignment.act_rename, OpenAssignment.act_rename]
  refine congrArg₂ (fun ρ σ => OpenAssignment.act θ ρ σ _) ?_ ?_
  · funext a v
    refine Eq.trans (congrArg (liftSub τ (bs.map L.map.sortMap) a)
      (weakenVar_frame (d := B.arity) (bs.map L.map.sortMap) v).symm) ?_
    refine (liftSub_weakenVar (S := ParametricSource.ParameterTerms (Terms cs) B) τ v (bs.map L.map.sortMap)).trans ?_
    refine (bind_var_eq_rename _ _).symm.trans ?_
    exact congrArg (fun σ => bind (S := ParametricSource.ParameterTerms (Terms cs) B) σ (τ a v))
      (funext fun _ => funext fun v => congrArg Term.var (weakenVar_frame (d := B.arity) (bs.map L.map.sortMap) v))
  · funext a v
    refine Eq.trans (congrArg (liftSub τ (bs.map L.map.sortMap) a)
      (reScope_frame (d := B.arity) (bs.map L.map.sortMap) v).symm) ?_
    exact (liftSub_new τ (bs.map L.map.sortMap) a v).trans
      (congrArg Term.var (reScope_frame (d := B.arity) (bs.map L.map.sortMap) v))

theorem Layout.fill_bind_here {arguments : Context} (θ : Supply L arguments B Ω) {s : Nat}
    (t : TableTerm signature (unknowns arguments) [] s) :
    bind (S := ParametricSource.ParameterTerms (Terms cs) B) τ (L.fill θ (fun _ v => v) noVariables t) =
      L.fill (θ.bound L τ) (fun _ v => v) noVariables t := L.fill_bind τ θ [] t

/-! ## Substitution in sequents -/

/-- A judgment with terms for its variables. -/
def bound (j : J B Ω) : J B Ω' := ⟨j.head, bindArgs (S := ParametricSource.ParameterTerms (Terms cs) B) τ j.arguments⟩

theorem bound_weaken (bs : List (Ty H V)) (j : J B Ω) :
    bound (liftSub τ bs) (j.weaken bs) = (bound τ j).weaken bs := by
  refine congrArg (HypotheticalJudgments.JudgmentAt.mk j.head) ?_
  refine (bindArgs_rename (S := ParametricSource.ParameterTerms (Terms cs) B) _ _ j.arguments).trans
    (Eq.trans ?_ (renameArgs_bind (S := ParametricSource.ParameterTerms (Terms cs) B) _ _ j.arguments).symm)
  refine congrArg (fun σ => bindArgs (S := ParametricSource.ParameterTerms (Terms cs) B) σ j.arguments) ?_
  funext a v
  refine (congrArg (liftSub τ bs a) (weakenVar_frame (d := B.arity) bs v).symm).trans
    ((liftSub_weakenVar (S := ParametricSource.ParameterTerms (Terms cs) B) τ v bs).trans ?_)
  exact congrArg (fun ρ : Ren (ParametricSource.ParameterTerms (Terms cs) B) Ω' (bs ++ Ω') => rename ρ (τ a v))
    (funext fun _ => funext fun v => weakenVar_frame (d := B.arity) bs v)

theorem bound_id (j : J B Ω) :
    bound (fun _ v => .var v) j = j :=
  congrArg (HypotheticalJudgments.JudgmentAt.mk j.head) (bindArgs_id j.arguments)

theorem weakened_bound (bs : List (Ty H V)) (hs : Facts Judged B Ω) :
    (weakened bs hs).map (bound (liftSub τ bs)) = weakened bs (hs.map (bound τ)) := by
  simp only [weakened, List.map_map]
  exact List.map_congr_left fun j _ => bound_weaken τ bs j

/-- The sequent remains in a set whatever terms are put for its variables. -/
def Stable (D : Query Judged B → Prop) (q : Query Judged B) : Prop :=
  ∀ (Ω' : List (Ty H V)) (τ : PageSub B q.context Ω'),
    D ⟨Ω', q.hypotheses.map (bound τ), bound τ q.conclusion⟩

variable {D : Query Judged B → Prop}

theorem stable_closed (closed : Closed D) : Closed (Stable D) where
  hypothesis mem _ _ := closed.hypothesis (List.mem_map_of_mem mem)
  conversion _ _ p q hp hq _ τ := closed.conversion _ (bind τ p) (bind τ q) (hp _ τ) (hq _ τ)

theorem stable_equations {hs : Facts Judged B Ω} : ∀ {places : List (List (Ty H V) × Ty H V)}
    (xs ys : Args (ParametricSource.ParameterTerms (Terms cs) B) places Ω),
    (∀ q ∈ equations (js := coreJudgments) hs xs ys, Stable D q) →
      ∀ q ∈ equations (js := coreJudgments) (hs.map (bound τ)) (bindArgs τ xs) (bindArgs τ ys), D q
  | _, .nil, .nil, _ => fun _ mem => nomatch mem
  | _, .cons (bs := bs) x xs, .cons y ys, all => by
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp all
    refine List.forall_mem_cons.mpr ⟨?_, stable_equations xs ys rest⟩
    have here := first _ (liftSub τ bs)
    exact cast (congrArg (fun hs => D ⟨bs ++ Ω', hs, equation (js := coreJudgments)
      (bind (liftSub τ bs) x) (bind (liftSub τ bs) y)⟩) (weakened_bound τ bs hs)) here

theorem stable_equality (equality : FamilyFormation.Equality (js := coreJudgments) D) :
    FamilyFormation.Equality (js := coreJudgments) (Stable D) where
  refl _ _ t _ τ := equality.refl _ (bind τ t)
  symm h _ τ := equality.symm (h _ τ)
  trans h k _ τ := equality.trans (h _ τ) (k _ τ)
  congr o xs ys all _ τ := equality.congr o (stable_equations τ xs ys all)

theorem stable_written {P : Specification signature} (plain : ∀ c ∈ P.axioms, c.parameters = [])
    (written : (P.Written L B).Holds D) : (P.Written L B).Holds (Stable D) := by
  intro ps q rule all Ω' τ
  cases rule with
  | definition mem hs θ =>
    have here := written _ _ (.definition mem (hs.map (bound τ)) (θ.bound L τ)) (by simp)
    rw [← L.applied_bind, ← L.fill_bind_here] at here
    exact here
  | @«axiom» c mem Ω hs θ κ disjoint =>
    have none := plain c mem
    obtain ⟨arguments, parameters, premises, sort, conclusion⟩ := c
    obtain rfl : parameters = [] := none
    obtain rfl : κ = noVariables := funext fun _ => funext fun v => nomatch (show Var [] _ from v)
    have here := written _ _ (.axiom mem (hs.map (bound τ)) (θ.bound L τ) noVariables
      ⟨fun v => (nomatch (show Var [] _ from v)), fun _ _ v => (nomatch (show Var [] _ from v))⟩) (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have premise := all _ (List.mem_map_of_mem hp) _ (liftSub τ ((sorts arguments p.binders).map L.map.sortMap))
        refine cast (congrArg₂ (fun hs j => D ⟨_, hs, j⟩) (weakened_bound τ _ hs) ?_) premise
        exact congrArg theoremOf (L.fill_bind τ θ (sorts arguments p.binders) p.statement))
    exact cast (congrArg (fun p => D ⟨Ω', hs.map (bound τ), theoremOf p⟩) (L.fill_bind_here τ θ conclusion).symm) here

/-! ## Derivable sequents -/

section
variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {I : Instances Judged B}

/-- What is derived is closed under the inferences. -/
theorem derives_closed : Closed (fun q => DerivesWith (FamilyFormation.reconstructed (page cs)) B C I q) ∧
    I.Holds fun q => DerivesWith (FamilyFormation.reconstructed (page cs)) B C I q := by
  refine ⟨⟨fun mem => (derives_iff _ _).mpr fun D closed _ => closed.hypothesis mem, fun hs _ p q hp hq =>
    (derives_iff _ _).mpr fun D closed holds => closed.conversion hs p q ((derives_iff _ _).mp hp D closed holds)
      ((derives_iff _ _).mp hq D closed holds)⟩, fun ps q rule all => (derives_iff _ _).mpr fun D closed holds =>
    holds ps q rule fun p mem => (derives_iff _ _).mp (all p mem) D closed holds⟩

variable {P : Specification signature}

/-- **A derivable sequent remains derivable when terms are put for its variables**, if no axiom has a parameter. -/
theorem substituted (plain : ∀ c ∈ P.axioms, c.parameters = []) {q : Query Judged B}
    (h : DerivesWith (FamilyFormation.reconstructed (page cs)) B C (EqualityLaw ⊔ P.Written L B) q) :
    Stable (fun q => DerivesWith (FamilyFormation.reconstructed (page cs)) B C (EqualityLaw ⊔ P.Written L B) q) q := by
  obtain ⟨closed, holds⟩ := derives_closed (B := B) (C := C) (cs := cs) (I := EqualityLaw ⊔ P.Written L B)
  obtain ⟨equality, written⟩ := (Instances.holds_sup _ _ _).mp holds
  exact (derives_iff _ _).mp h _ (stable_closed closed) ((Instances.holds_sup _ _ _).mpr
    ⟨(FamilyFormation.equality_iff _).mpr (stable_equality ((FamilyFormation.equality_iff _).mp equality)),
      stable_written L plain written⟩)

/-- **A variable that a derived theorem does not mention can be left out**, if its sort has a term. -/
theorem dummy_admissible (plain : ∀ c ∈ P.axioms, c.parameters = []) {hs : Facts Judged B Ω} {a b : Ty H V}
    (p : Tm B Ω a) (t : Tm B Ω b)
    (h : DerivesWith (FamilyFormation.reconstructed (page cs)) B C (EqualityLaw ⊔ P.Written L B)
      ⟨[b] ++ Ω, weakened [b] hs, theoremOf (rename (S := ParametricSource.ParameterTerms (Terms cs) B)
        (fun _ v => weakenVar (S := ParametricSource.ParameterTerms (Terms cs) B) [b] v) p)⟩) :
    DerivesWith (FamilyFormation.reconstructed (page cs)) B C (EqualityLaw ⊔ P.Written L B) ⟨Ω, hs, theoremOf p⟩ := by
  have here := substituted L plain h Ω (extend (S := ParametricSource.ParameterTerms (Terms cs) B) t)
  refine cast (congrArg₂ (fun hs j => DerivesWith (FamilyFormation.reconstructed (page cs)) B C
    (EqualityLaw ⊔ P.Written L B) ⟨Ω, hs, j⟩) ?_ ?_) here
  · simp only [weakened, List.map_map]
    refine (List.map_congr_left fun j _ => ?_).trans (List.map_id hs)
    refine congrArg (HypotheticalJudgments.JudgmentAt.mk j.head) ?_
    refine (bindArgs_rename (S := ParametricSource.ParameterTerms (Terms cs) B) _ _ j.arguments).trans ?_
    exact bindArgs_id j.arguments
  · refine congrArg theoremOf ?_
    exact (bind_rename (S := ParametricSource.ParameterTerms (Terms cs) B) _ _ p).trans (bind_id p)
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
