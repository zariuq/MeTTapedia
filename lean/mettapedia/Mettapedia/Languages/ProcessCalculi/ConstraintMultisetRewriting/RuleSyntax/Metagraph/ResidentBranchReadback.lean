module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagReadback

/-! # What one branch materializes: an unordered store and ordered caller terms
Apply one solution across *both*. A successful fresh principal solution
and a successful extension of an entry solution need not choose the same
residual variable names, but present precisely the original observations.
Solving two alternatives does not conjoin their equations. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ResidentBranchReadback
open Mettapedia.Logic.LP ConjunctiveUnification UnificationRenaming NameAlignment OpenBagVariants PrincipalPart
variable {σ : LPSignature}

structure State (σ : LPSignature) where
  roots : List (Term σ)
  caller : List (Term σ)

def materialize (δ : Subst σ) (s : State σ) : State σ :=
  ⟨s.roots.map δ.applyTerm,s.caller.map δ.applyTerm⟩

def observe (δ : Subst σ) (s : State σ) : Multiset (Term σ) × List (Term σ) :=
  ((materialize δ s).roots,(materialize δ s).caller)

def observations (s : State σ) (k : Knowledge σ) :=
  {v | ∃ δ, Unifies δ k ∧ observe δ s = v}

theorem applied (θ η : Subst σ) (s : State σ) :
    observe η (materialize θ s) = observe (η ∘ₛ θ) s := by
  have eq : η.applyTerm ∘ θ.applyTerm = (η ∘ₛ θ).applyTerm :=
    funext (fun t => (Subst.applyTerm_comp η θ t).symm)
  simp only [observe,materialize,List.map_map,eq]

/-- Variables not mentioned by a stored atom may still be observable in
a caller return term; the image of that term must be retained too. -/
theorem models_exact {θ : Subst σ} {k : Knowledge σ} (mgu : IsMGU θ k) (s : State σ) :
    observations (materialize θ s) [] = observations s k := by
  ext v
  constructor
  · rintro ⟨η,_,obs⟩
    refine ⟨η ∘ₛ θ,?_,(applied θ η s).symm.trans obs⟩
    intro e mem; simp only [Subst.applyTerm_comp,mgu.1 e mem]
  · rintro ⟨δ,model,obs⟩
    obtain ⟨η,rfl⟩ := moreGeneral_iff.mp (mgu.2 δ model)
    exact ⟨η,by simp [Unifies],(applied θ η s).trans obs⟩

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

def branch (s : State σ) (θ : Subst σ) (edits : Knowledge σ) :=
  (IncrementalPartAdmission.extend θ edits).map (fun m => materialize m s)

theorem branch_exact (s : State σ) {θ : Subst σ} {k : Knowledge σ} (mgu : IsMGU θ k) (edits : Knowledge σ) :
    (branch s θ edits = none ↔ ¬Unifiable (k++edits)) ∧
    ∀ result, branch s θ edits = some result → observations result [] = observations s (k++edits) := by
  constructor
  · simp only [branch,Option.map_eq_none_iff,IncrementalPartAdmission.no_extension mgu,
      unifyTotalStructural_eq_unifyTotal,unifyTotal_eq_none_iff]
  · intro result h
    obtain ⟨μ,ok,rfl⟩ := Option.map_eq_some_iff.mp h
    exact models_exact (IncrementalPartAdmission.extended mgu ok) s

def oldNames (s : State σ) := (s.caller.flatMap occurrences).toFinset

def liveNames (s : State σ) := ((s.roots ++ s.caller).flatMap occurrences).toFinset

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem term_read_exact (t : Term σ) (θ η : Subst σ) :
    θ.applyTerm t = η.applyTerm t ↔ ∀ v ∈ t.freeVars, θ v = η v := by
  refine ⟨?_,Subst.applyTerm_congr⟩
  induction t with
  | var x => simp [Subst.applyTerm,Term.freeVars]
  | const => simp [Term.freeVars]
  | app f args ih =>
    intro eq v mem
    obtain ⟨j,h⟩ := (by simpa [Term.freeVars] using mem : ∃ j, v ∈ (args j).freeVars)
    exact ih j (congrFun (eq_of_heq (Term.app.inj eq).2) j) v h

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
/-- For exact per-occurrence readback, not merely bag equivalence, the
images of the names in survivors and caller returns are necessary and
sufficient. No images of consumed-only locals are required. -/
theorem live_images_exact (s : State σ) (θ η : Subst σ) :
    materialize θ s = materialize η s ↔ ∀ v ∈ liveNames s, θ v = η v := by
  have root_eq : materialize θ s = materialize η s ↔
      ∀ t ∈ s.roots++s.caller, θ.applyTerm t = η.applyTerm t := by
    simp [materialize,State.mk.injEq,List.map_inj_left,List.mem_append,or_imp,forall_and]
  rw [root_eq]
  constructor
  · intro h v mem
    obtain ⟨t,mt,used_⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp mem)
    exact (term_read_exact t θ η).mp (h t mt) v ((used t v).mp used_)
  · intro h t mt; apply (term_read_exact ..).mpr
    intro v used_
    exact h v (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t,mt,(used t v).mpr used_⟩))

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem rigid_of_unchanged (e : Equiv.Perm σ.vars) (t : Term σ)
    (same : rename e t = t) : ∀ v ∈ t.freeVars, e v = v := by
  induction t with
  | var x => simpa [Term.freeVars,rename] using (Term.var.inj (show Term.var (σ := σ) (e x) = .var x from same))
  | const => simp [Term.freeVars]
  | app f args ih =>
    have child := eq_of_heq (Term.app.inj same).2
    intro v used_
    obtain ⟨j,h⟩ := (by simpa [Term.freeVars] using used_ : ∃ j, v ∈ (args j).freeVars)
    exact ih j (congrFun child j) v h

/-- One witness for both observations, not two separately existential witnesses. -/
def Carries (F : Finset σ.vars) (s t : State σ) (e : Equiv.Perm σ.vars) :=
  Transports F s.roots t.roots e ∧ s.caller.map (rename e) = t.caller

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem words_append (xs ys : Word σ.vars) : perm (xs++ys) = (perm xs).trans (perm ys) := by
  induction xs with
  | nil => ext; rfl
  | cons p xs ih => obtain ⟨a,b⟩ := p; simp only [List.cons_append,perm,ih]; ext; rfl

/-- Align the labelled caller results first. All their target names now
become rigid for the remaining unordered comparison. No extra term tag
or public API is required for the different collection disciplines. -/
def solve (F : Finset σ.vars) (s t : State σ) : Option (Word σ.vars) := do
  let common ← ProtectedTermVariants.align F s.caller t.caller
  let rest ← OpenBagAlignment.solve (F ∪ oldNames t) (s.roots.map (rename (perm common))) t.roots
  return common ++ rest

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
private theorem join_names {F : Finset σ.vars} {s t : State σ} {a b : Equiv.Perm σ.vars}
    (fixed : Fixes a F) (pins : s.caller.map (rename a) = t.caller)
    (rows : Transports (F ∪ oldNames t) (s.roots.map (rename a)) t.roots b) :
    Carries F s t (a.trans b) := by
  refine ⟨compose (show Transports F s.roots (s.roots.map (rename a)) a from ⟨fixed,.refl _⟩)
    ⟨fun v h => rows.1 v (Finset.mem_union_left _ h),rows.2⟩,?_⟩
  have kept : t.caller.map (rename b) = t.caller := by
    conv_rhs => rw [← List.map_id (l := t.caller)]
    apply List.map_congr_left; intro term mem
    exact ProtectedTermVariants.fixes_terms b term (fun v h => rows.1 v (Finset.mem_union_right _
      (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨term,mem,(used ..).mpr h⟩))))
  simpa only [←pins,List.map_map,Function.comp_def,rename_comp,Equiv.coe_trans] using kept

theorem sound (F : Finset σ.vars) (s t : State σ) {w} (h : solve F s t = some w) :
    Carries F s t (perm w) := by
  obtain ⟨ms,first,next⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ns,second,done_⟩ := Option.bind_eq_some_iff.mp next
  obtain rfl : ms++ns = w := Option.some.inj done_
  obtain ⟨pins,fix⟩ := ProtectedTermVariants.sound _ _ _ first
  rw [words_append]
  exact join_names fix pins (OpenBagAlignment.sound _ _ _ second)

theorem exact (F : Finset σ.vars) (s t : State σ) :
    (solve F s t).isSome = true ↔ ∃ e, Carries F s t e := by
  constructor
  · intro h; obtain ⟨ms,ok⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,sound _ _ _ ok⟩
  · rintro ⟨e,rows,caller⟩
    obtain ⟨ms,first⟩ := Option.isSome_iff_exists.mp ((ProtectedTermVariants.exact_alignment ..).mpr ⟨e,caller,rows.1⟩)
    obtain ⟨pins,fix⟩ := ProtectedTermVariants.sound _ _ _ first
    let a := perm ms
    let b := a.symm.trans e
    have comp_eq : a.trans b = e := by ext v; simp [b]
    have unchanged : t.caller.map (rename b) = t.caller := by
      conv_lhs => rw [←pins,List.map_map]
      have f : rename (σ := σ) b ∘ rename a = rename e := by
        funext x; simpa only [Function.comp_apply,rename_comp,Equiv.coe_trans] using congrArg (fun p : Equiv.Perm σ.vars => rename p x) comp_eq
      rw [show rename (σ := σ) b ∘ rename (perm ms) = rename e from f,caller]
    have points : ∀ x ∈ t.caller, rename b x = x := by
      conv_rhs at unchanged => rw [← List.map_id (l := t.caller)]
      exact List.map_inj_left.mp unchanged
    have fixes : Fixes b (F ∪ oldNames t) := by
      intro v member; rcases Finset.mem_union.mp member with rigid | live
      · change e (a.symm v) = v
        have stay : a.symm v = v := a.injective (by simpa using (fix v rigid).symm)
        rw [stay,rows.1 v rigid]
      · obtain ⟨term,seen,h⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp live)
        exact rigid_of_unchanged b term (points _ seen) v ((used ..).mp h)
    have back := compose (inverse (show Transports F s.roots (s.roots.map (rename a)) a from ⟨fix,.refl _⟩)) rows
    have ok := (OpenBagAlignment.exact (F ∪ oldNames t) _ _).mpr ⟨b,fixes,back.2⟩
    obtain ⟨ns,second⟩ := Option.isSome_iff_exists.mp ok
    dsimp only [a] at second
    simp [solve,first,second]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ResidentBranchReadback
