module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointPortPossibility

/-! # A finite constructor vocabulary for a finite joint query
Unmentioned constructor names in a model of *positive* equations are
not observations. Replace them by one legal constructor wide enough
for the demanded ports, keeping its observed children at their old
indices. Named heads stay fixed. This is a witness transformation, not
an identification of stored atoms or of all models. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortConstructorSupport
open Mettapedia.Logic.LP PrincipalPart JointPartRequests SharedPortSkeleton
variable {σ : LPSignature} {O : Type}

def symbols : Term σ → List σ.functionSymbols
  | .var _ | .const _ => []
  | .app f args => f :: (List.finRange _).flatMap (fun j => symbols (args j))

def Named (fs : List σ.functionSymbols) (t : Term σ) := ∀ f ∈ symbols t, f ∈ fs

theorem app_named (fs : List σ.functionSymbols) (f : σ.functionSymbols)
    (args : Fin (σ.functionArity f) → Term σ) :
    Named fs (.app f args) ↔ f ∈ fs ∧ ∀ j, Named fs (args j) := by
  simp [Named,symbols]; grind

theorem walk_named (fs : List σ.functionSymbols) {t u : Term σ} (p : List Nat)
    (well : Named fs t) (hit : walk t p = some u) : Named fs u := by
  induction p generalizing t with
  | nil => cases hit; exact well
  | cons i p ih =>
    cases t with
    | const | var => simp [walk,atPort] at hit
    | app f args =>
      by_cases h : i < σ.functionArity f
      · exact ih (((app_named ..).mp well).2 ⟨i,h⟩) (by simpa [walk,atPort,h] using hit)
      · simp [walk,atPort,h] at hit

variable [DecidableEq σ.functionSymbols]

def squash (fs : List σ.functionSymbols) (spare : σ.functionSymbols) (pad : Term σ) : Term σ → Term σ
  | .var v => .var v
  | .const c => .const c
  | .app f args =>
    if f ∈ fs then .app f (fun j => squash fs spare pad (args j)) else
      .app spare (fun j => if h : j.val < σ.functionArity f then
        squash fs spare pad (args ⟨j.val,h⟩) else pad)

theorem image_named (fs : List σ.functionSymbols) {spare : σ.functionSymbols} {pad : Term σ}
    (room : spare ∈ fs) (base : Named fs pad) (t : Term σ) : Named fs (squash fs spare pad t) := by
  induction t with
  | var | const => simp [squash,Named,symbols]
  | app f args ih =>
    rw [squash]; split
    · exact (app_named ..).mpr ⟨‹_›,ih⟩
    · apply (app_named ..).mpr
      refine ⟨room,fun j => ?_⟩
      split
      · exact ih _
      · exact base

theorem commute (fs : List σ.functionSymbols) (spare : σ.functionSymbols) (pad : Term σ)
    (δ : Subst σ) (t : Term σ) (well : Named fs t) :
    squash fs spare pad (δ.applyTerm t) = Subst.applyTerm (fun x => squash fs spare pad (δ x)) t := by
  induction t with
  | var | const => rfl
  | app f args ih =>
    obtain ⟨head_,kids⟩ := (app_named ..).mp well
    simp only [Subst.applyTerm_app,squash,head_,ite_true]
    congr 1; funext j; exact ih j (kids j)

theorem preserves_walk (fs : List σ.functionSymbols) (spare : σ.functionSymbols) (pad : Term σ)
    (t u : Term σ) (p : List Nat) (room : ∀ i ∈ p, i < σ.functionArity spare)
    (hit : walk t p = some u) :
    walk (squash fs spare pad t) p = some (squash fs spare pad u) := by
  induction p generalizing t with
  | nil => cases hit; rfl
  | cons i p ih =>
    cases t with
    | var | const => simp [walk,atPort] at hit
    | app f args =>
      by_cases good : i < σ.functionArity f
      · have tail : walk (args ⟨i,good⟩) p = some u := by simpa [walk,atPort,good] using hit
        have result := ih _ (fun j m => room j (.tail _ m)) tail
        have wide := room i (.head _)
        by_cases listed : f ∈ fs <;> simpa [squash,listed,walk,atPort,good,wide] using result
      · simp [walk,atPort,good] at hit

def inputs (w : World σ O) (k : Knowledge σ) (qs : List (Request σ O)) :=
  k.flatMap (fun (t,u) => [t,u]) ++ qs.flatMap (fun q => q.wanted :: (w q.occurrence).toList)

def catalogue (spare : σ.functionSymbols) (w : World σ O) (k : Knowledge σ) (qs : List (Request σ O)) :=
  (spare :: (inputs w k qs).flatMap symbols).dedup

theorem input_named (spare : σ.functionSymbols) (w : World σ O) (k : Knowledge σ) (qs : List (Request σ O))
    {t} (used : t ∈ inputs w k qs) : Named (catalogue spare w k qs) t :=
  fun _ h => List.mem_dedup.mpr (.tail _ (List.mem_flatMap.mpr ⟨t,used,h⟩))

private theorem source_of_edge {a : Addr O} {p : List Nat} {e : Edge O} (h : e ∈ demands a p) :
    e.1.1 = a.1 := by
  induction p generalizing a with
  | nil => simp [demands] at h
  | cons i p ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · rfl
    · exact ih (a := child a i) tail

/-- Recover a satisfying model whose constructor names at the queried
parents are all available to the finite plan. Original variables need
not have ground values, and the original signature may be infinite. -/
theorem finite_witness (spare : σ.functionSymbols) (w : World σ O) (k : Knowledge σ)
    (qs : List (Request σ O)) (wide : ∀ q ∈ qs, ∀ i ∈ q.path, i < σ.functionArity spare)
    (pad : Term σ) (base : pad ∈ inputs w k qs) {δ : Subst σ} (ok : Unifies δ k)
    (sat : JointPartWaiting.Satisfies w qs δ) :
    let fs := catalogue spare w k qs
    ∃ η, Unifies η k ∧ JointPartWaiting.Satisfies w qs η ∧ JointPortPossibility.listed (fun _ => fs) w η qs := by
  let fs := catalogue spare w k qs
  let change := squash fs spare pad
  let η : Subst σ := fun v => change (δ v)
  have readTerm (t : Term σ) (h : t ∈ inputs w k qs) : change (δ.applyTerm t) = η.applyTerm t :=
    commute fs spare pad δ t (input_named spare w k qs h)
  have usedRoot {q : Request σ O} {t : Term σ} (h : q ∈ qs) (here : w q.occurrence = some t) :
      t ∈ inputs w k qs :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,h,.tail _ (by rw [here]; exact .head _)⟩)
  have valid : Unifies η k := by
    rintro ⟨s,t⟩ m
    rw [← readTerm s (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(s,t),m,.head _⟩)),
      ← readTerm t (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(s,t),m,.tail _ (.head _)⟩))]
    exact congrArg change (ok (s,t) m)
  have later : JointPartWaiting.Satisfies w qs η := by
    intro q h
    obtain ⟨t,here,hit⟩ := sat q h
    refine ⟨t,here,(walk_hit ..).mp ?_⟩
    have target := readTerm q.wanted (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,h,.head _⟩))
    rw [← readTerm t (usedRoot h here),← target]
    exact preserves_walk fs spare pad _ _ _ (wide q h) ((walk_hit ..).mpr hit)
  refine ⟨η,valid,later,?_⟩
  intro e m
  obtain ⟨q,hq,need⟩ := List.mem_flatMap.mp m
  obtain ⟨t,here,_⟩ := sat q hq
  obtain ⟨f,args,seen,_⟩ := JointPortPossibility.parent_of_satisfied later m
  have rootEq : e.1.1 = q.occurrence := source_of_edge need
  have path : walk (η.applyTerm t) e.1.2 = some (.app f args) := by simpa [lookup,rootEq,here] using seen
  have img : Named fs (η.applyTerm t) := by
    rw [← readTerm t (usedRoot hq here)]
    exact image_named fs (List.mem_dedup.mpr (.head _)) (input_named spare w k qs base) _
  exact ⟨f,((app_named ..).mp (walk_named fs _ img path)).1,args,seen⟩

variable [DecidableEq O] [DecidableEq σ.vars] [DecidableEq σ.constants]

theorem exact (spare : σ.functionSymbols) (w : World σ O) (k : Knowledge σ) (qs : List (Request σ O))
    (wide : ∀ q ∈ qs, ∀ i ∈ q.path, i < σ.functionArity spare) :
    JointPortPossibility.check (fun _ => catalogue spare w k qs) w k qs = true ↔ JointPortPossibility.possible w k qs := by
  refine ⟨JointPortPossibility.sound _ _ _ _,?_⟩
  rintro ⟨δ,model,sat⟩
  cases qs with
  | nil => simpa [JointPortPossibility.check] using (JointPortPossibility.succeeds k).mpr ⟨δ,model⟩
  | cons q qs =>
    have pad : q.wanted ∈ inputs w k (q::qs) :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,.head _,.head _⟩)
    obtain ⟨η,m,asks,listed⟩ := finite_witness spare w k (q::qs) wide q.wanted pad model sat
    exact JointPortPossibility.complete_on _ _ _ _ m asks listed

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortConstructorSupport
