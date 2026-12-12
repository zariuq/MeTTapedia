module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ResidentBranchReadback

/-! # Closed survivors, rigid candidates and the need for solver readback
The exact index may omit a resident whose outer shape can still unify with
a ground query. A conservative shape screen rejects rigid clashes; it
need not decide whether repeated variables have a consistent assignment.
Ground survivors can stay in their counted space across a scoped commit.
-/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenResidentProjection
open Mettapedia.Logic.LP OpenBagVariants OpenBagProfiles ResidentBranchReadback
variable {σ : LPSignature}

def possible [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] : Term σ → Term σ → Bool
  | .var _, _ | _, .var _ => true
  | .const a,.const b => decide (a=b)
  | .app f as,.app g bs =>
    if h : f = g then (List.finRange _).all fun i => possible (as i) (bs (Fin.cast (congrArg σ.functionArity h) i))
    else false
  | _,_ => false

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

omit [DecidableEq σ.vars] in
theorem no_lost_match (δ θ : Subst σ) (q t : Term σ) (m : δ.applyTerm q = θ.applyTerm t) :
    possible q t = true := by
  induction q generalizing t with
  | var x => rfl
  | const x =>
    cases t with
    | var => rfl
    | const y => exact decide_eq_true (Term.const.inj m)
    | app => cases m
  | app f as ih =>
    cases t with
    | var => rfl
    | const => cases m
    | app g bs =>
      obtain ⟨eq,ch⟩ := Term.app.inj m
      subst g
      have child := eq_of_heq ch
      simp [possible,fun i => ih i _ (congrFun child i)]

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem closed_image (θ : Subst σ) (t : Term σ) (ht : closed t = true) : θ.applyTerm t = t := by
  refine Eq.trans ?_ (Subst.applyTerm_id t)
  apply (term_read_exact ..).mpr
  intro x member
  have used_ := (used t x).mpr member
  rw [List.isEmpty_iff.mp ht] at used_
  contradiction

def candidate (q t : Term σ) :=
  if closed q && closed t then decide (q=t) else possible q t

/-- At every solver reading, even one obtained only after further tells,
pre-screening returns the same ordered occurrences (including duplicates). -/
theorem answers (δ θ : Subst σ) (q : Term σ) (xs : List (Term σ)) :
    ((xs.filter (candidate q)).filter (fun t => decide (δ.applyTerm q = θ.applyTerm t))) =
      xs.filter (fun t => decide (δ.applyTerm q = θ.applyTerm t)) := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    by_cases m : δ.applyTerm q = θ.applyTerm t
    · have yes : candidate q t = true := by
        unfold candidate; split
        · rename_i h
          obtain ⟨hq,ht⟩ : closed q = true ∧ closed t = true := by simpa using h
          exact decide_eq_true ((closed_image δ q hq).symm.trans (m.trans (closed_image θ t ht)))
        · exact no_lost_match δ θ q t m
      simp only [List.filter_cons,yes,ite_true,decide_eq_true m,ih]
    · cases h : candidate q t <;> simp only [List.filter_cons,h,decide_eq_false m,ite_false,ite_true,
        Bool.false_eq_true,ih]

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
/-- Bag readback at commit, not order-preserving publication to a dialect
which observes order. Made atoms have already been closed by the decision. -/
theorem split_publish (θ : Subst σ) (survivors made : List (Term σ)) :
    ((survivors.filter closed ++ (survivors.filter (fun t => !closed t)).map θ.applyTerm) ++ made).Perm
      (survivors.map θ.applyTerm ++ made) := by
  have untouched : (survivors.filter closed).map θ.applyTerm = survivors.filter closed := by
    conv_rhs => rw [← List.map_id (l := survivors.filter closed)]
    exact List.map_congr_left fun t m => closed_image θ t (List.mem_filter.mp m).2
  have order := (List.filter_append_perm (p := closed) survivors).map θ.applyTerm
  exact (by simpa only [List.map_append,untouched] using order : List.Perm _ _).append_right made

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
/-- Without at least two distinguishable values it would be unsound to
infer an observable difference merely from the presence of a variable. -/
theorem no_readback_iff (s : ResidentBranchReadback.State σ) {a b : Term σ} (ne : a ≠ b) :
    (∀ δ θ : Subst σ, materialize δ s = materialize θ s) ↔ liveNames s = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact ne ((live_images_exact s (fun _ => a) (fun _ => b)).mp (h _ _) x hx)
  · intro h δ θ
    apply (live_images_exact ..).mpr
    simp [h]

/-- A limited rigid-clash probe can give up and return "candidate". Fuel
counts pair inspections, not the cost of constructing a list of children.
The indexed reader may visit fewer nodes if term handles already agree. -/
def limited : Nat → List (Term σ × Term σ) → Bool
  | 0,_ | _+1,[] => true
  | n+1,(.var _,_) :: rest | n+1,(_, .var _) :: rest => limited n rest
  | n+1,(.const a,.const b) :: rest => decide (a=b) && limited n rest
  | n+1,(.app f as,.app g bs) :: rest =>
    if h : f=g then limited n (((List.finRange _).map
      (fun i => (as i,bs (Fin.cast (congrArg σ.functionArity h) i)))) ++ rest)
    else false
  | _+1,_ => false

omit [DecidableEq σ.vars] in
theorem limited_preserves (δ θ : Subst σ) (n : ℕ) (ps : List (Term σ × Term σ))
    (ok : ∀ p ∈ ps, δ.applyTerm p.1 = θ.applyTerm p.2) : limited n ps = true := by
  induction n generalizing ps with
  | zero => rfl
  | succ n ih =>
    cases ps with
    | nil => rfl
    | cons p rest =>
      obtain ⟨q,t⟩ := p
      have m := ok _ (.head _)
      have next := ih rest (fun p h => ok p (.tail _ h))
      cases q with
      | var => cases t <;> exact next
      | const a =>
        cases t with
        | var => exact next
        | const b =>
          have eq := Term.const.inj m
          simpa [limited,eq] using next
        | app => cases m
      | app f as =>
        cases t with
        | var => exact next
        | const => cases m
        | app g bs =>
          obtain ⟨eq,ch⟩ := Term.app.inj m
          subst g
          simp [limited]
          apply ih
          intro p mem
          rcases List.mem_append.mp mem with child | other
          · obtain ⟨i,_,rfl⟩ := List.mem_map.mp child
            exact congrFun (eq_of_heq ch) i
          · exact ok p (.tail _ other)

abbrev S : LPSignature := ⟨Nat,Nat,Empty,Empty.elim,Unit,fun _ => 2⟩
def pair (x y : Term S) : Term S := .app () (fun i => if i.val=0 then x else y)

theorem repeated_variable_control :
    possible (pair (.var 0) (.var 0)) (pair (.const 1) (.const 2)) = true ∧
      ¬ ∃ δ θ : Subst S, δ.applyTerm (pair (.var 0) (.var 0)) = θ.applyTerm (pair (.const 1) (.const 2)) := by
  refine ⟨by decide +kernel,?_⟩
  rintro ⟨δ,θ,eq⟩
  have ch := eq_of_heq (Term.app.inj eq).2
  have l := congrFun ch (0 : Fin 2)
  have r := congrFun ch (1 : Fin 2)
  change δ 0 = .const 1 at l
  change δ 0 = .const 2 at r
  exact (by decide : (1 : Nat) ≠ 2) (Term.const.inj (l.symm.trans r))

/-- Cutting the filter short does not mean that a genuine mismatch
disappeared. The solver must still check an offered candidate. -/
theorem budget_control :
    limited (σ := S) 1 [(pair (.const 0) (.const 1),pair (.const 0) (.const 2))] = true ∧
    limited (σ := S) 3 [(pair (.const 0) (.const 1),pair (.const 0) (.const 2))] = false := by
  decide +kernel

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenResidentProjection
