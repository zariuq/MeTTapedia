module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortChoiceSearch

/-! # Waiting for a conjunction without repeatedly solving the entry knowledge
Only blocked queries require constructor search. A head already exposed by
the principal solution fixes the constructor at its address. New guesses
are private to the existential ask; the result contains no substitution. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrincipalPortWaiting
open Mettapedia.Logic.LP ConjunctiveUnification PrincipalPart JointPartRequests SharedPortSkeleton
open JointPortPossibility (possible)
variable {σ : LPSignature} {O : Type}

def world (w : World σ O) (θ : Subst σ) : World σ O := fun o => (w o).map θ.applyTerm
def request (θ : Subst σ) (q : Request σ O) := {q with wanted := θ.applyTerm q.wanted}

theorem holds (w : World σ O) (θ η : Subst σ) (q : Request σ O) :
    Holds (world w θ) η (request θ q) ↔ Holds w (η ∘ₛ θ) q := by
  cases h : w q.occurrence <;> simp [Holds,world,request,h,Subst.applyTerm_comp]

theorem joint (w : World σ O) (θ η : Subst σ) (qs : List (Request σ O)) :
    JointPartWaiting.Satisfies (world w θ) (qs.map (request θ)) η ↔
      JointPartWaiting.Satisfies w qs (η ∘ₛ θ) := by
  simp [JointPartWaiting.Satisfies,holds]

theorem residual (w : World σ O) {θ : Subst σ} {k : Knowledge σ} (mgu : IsMGU θ k)
    (qs : List (Request σ O)) :
    possible (world w θ) [] (qs.map (request θ)) ↔ possible w k qs := by
  constructor
  · rintro ⟨η,_,sat⟩
    refine ⟨η ∘ₛ θ,?_,(joint ..).mp sat⟩
    intro e mem; simp only [Subst.applyTerm_comp,mgu.1 e mem]
  · rintro ⟨δ,model,sat⟩
    obtain ⟨η,rfl⟩ := moreGeneral_iff.mp (mgu.2 δ model)
    exact ⟨η,by simp [Unifies],(joint ..).mpr sat⟩

/-- An empty catalogue is fine at a rigid application. It is not a
certificate of absence at an unknown. -/
def menu (fs : List σ.functionSymbols) (w : World σ O) (a : Addr O) :=
  match lookup w (Subst.id σ) a with
  | some (.app f _) => [f]
  | some (.const _) => []
  | _ => fs

private theorem specializes (w : World σ O) (δ : Subst σ) (a : Addr O) {t : Term σ}
    (seen : lookup w (Subst.id σ) a = some t) : lookup w δ a = some (δ.applyTerm t) := by
  cases h : w a.1 with
  | none => simp [lookup,h] at seen
  | some root =>
    have got : walk root a.2 = some t := by simpa [lookup,h,Subst.applyTerm_id] using seen
    simp only [lookup,h,Option.bind_some]
    apply (walk_hit ..).mpr
    rw [transport,(walk_hit ..).mp got]; rfl

theorem restrict_menu (fs : List σ.functionSymbols)
    (w : World σ O) (qs : List (Request σ O)) (δ : Subst σ) (names : JointPortPossibility.listed (fun _ => fs) w δ qs) :
    JointPortPossibility.listed (menu fs w) w δ qs := by
  intro e mem
  obtain ⟨f,listed,args,real⟩ := names e mem
  refine ⟨f,?_,args,real⟩
  unfold menu
  cases h : lookup w (Subst.id σ) e.1 with
  | none => exact listed
  | some t =>
    have eq := (Option.some.inj ((specializes w δ e.1 h).symm.trans real))
    cases t with
    | var => exact listed
    | const => cases eq
    | app g cs => cases eq; simp

variable [DecidableEq O] [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

private theorem residual_candidates (fs : List σ.functionSymbols) (all : ∀ f, f ∈ fs)
    (w : World σ O) (qs : List (Request σ O)) :
    JointPortPossibility.check (menu fs w) w [] qs = true ↔ possible w [] qs := by
  refine ⟨JointPortPossibility.sound _ _ _ _,?_⟩
  rintro ⟨δ,m,s⟩
  exact JointPortPossibility.complete_on _ _ _ _ m s (restrict_menu fs w qs δ (JointPortPossibility.covered (fun _ f => all f) s))

def search (fs : List σ.functionSymbols) (w : World σ O) (θ : Subst σ) (qs : List (Request σ O)) :=
  match prepare w θ qs with
  | .ok eqs => (IncrementalPartAdmission.extend θ eqs).isSome
  | .error _ =>
    let w' := world w θ
    (PortChoiceSearch.inspect (menu fs w') w' [] (qs.map (request θ))).found

theorem search_exact (fs : List σ.functionSymbols) (all : ∀ f, f ∈ fs)
    (w : World σ O) {k : Knowledge σ} {θ : Subst σ}
    (principal : unifyTotalStructural k = some θ) (qs : List (Request σ O)) :
    search fs w θ qs = true ↔ possible w k qs := by
  have known := isMGU_of_unifyTotal ((unifyTotalStructural_eq_unifyTotal _).symm.trans principal)
  cases prep : prepare w θ qs with
  | ok eqs =>
    simp only [search,prep]
    rw [← Option.ne_none_iff_isSome]
    have no := IncrementalPartAdmission.no_extension (es := eqs) known
    rw [unifyTotalStructural_eq_unifyTotal,unifyTotal_eq_none_iff] at no
    exact (not_congr no).trans (not_not.trans (exists_congr fun δ => publication principal prep δ))
  | error err => simp only [search,prep,PortChoiceSearch.agrees,residual_candidates fs all,residual w known]

/-- With a partial catalogue a positive result is still sound, but a miss
is not necessarily separation. -/
theorem search_sound (fs : List σ.functionSymbols) (w : World σ O) {k : Knowledge σ} {θ : Subst σ}
    (principal : unifyTotalStructural k = some θ) (qs : List (Request σ O))
    (ok : search fs w θ qs = true) : possible w k qs := by
  have known := isMGU_of_unifyTotal ((unifyTotalStructural_eq_unifyTotal _).symm.trans principal)
  cases prep : prepare w θ qs with
  | ok eqs =>
    simp only [search,prep] at ok
    obtain ⟨μ,solved⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨model,yes⟩ := (publication principal prep μ).mp (IncrementalPartAdmission.extended known solved).1
    exact ⟨μ,model,yes⟩
  | error err =>
    exact (residual w known qs).mp (JointPortPossibility.sound _ _ _ _ (by simpa [search,prep,PortChoiceSearch.agrees] using ok))

inductive Verdict where
  | inconsistent | entailed | possibleOnly | unwitnessed
  deriving DecidableEq, Repr

def observe (fs : List σ.functionSymbols) (w : World σ O) (k : Knowledge σ)
    (qs : List (Request σ O)) : Verdict :=
  match unifyTotalStructural k with
  | none => .inconsistent
  | some θ => if qs.all (ask w θ) then .entailed else
      if search fs w θ qs then .possibleOnly else .unwitnessed

theorem verdicts (fs : List σ.functionSymbols) (all : ∀ f, f ∈ fs) (w : World σ O)
    {k : Knowledge σ} {θ : Subst σ} (principal : unifyTotalStructural k = some θ) (qs : List (Request σ O)) :
    (observe fs w k qs = .entailed ↔ ∀ δ, Unifies δ k → JointPartWaiting.Satisfies w qs δ) ∧
    (observe fs w k qs = .possibleOnly ↔ possible w k qs ∧ ∃ δ, Unifies δ k ∧ ¬JointPartWaiting.Satisfies w qs δ) ∧
    (observe fs w k qs = .unwitnessed ↔ ¬ possible w k qs) := by
  have yes := asks_exact (w := w) principal qs
  change qs.all (ask w θ) = true ↔ ∀ δ, Unifies δ k → JointPartWaiting.Satisfies w qs δ at yes
  have maybe_ := search_exact fs all w principal qs
  have someOfAll : qs.all (ask w θ) = true → search fs w θ qs = true :=
    fun h => maybe_.mpr ⟨θ,unifyTotal_sound _ _ ((unifyTotalStructural_eq_unifyTotal _).symm.trans principal),
      yes.mp h θ (unifyTotal_sound _ _ ((unifyTotalStructural_eq_unifyTotal _).symm.trans principal))⟩
  have negative : (∃ δ, Unifies δ k ∧ ¬JointPartWaiting.Satisfies w qs δ) ↔
      ¬ ∀ δ, Unifies δ k → JointPartWaiting.Satisfies w qs δ := by classical simp
  rw [negative,← yes,← maybe_]
  cases a : qs.all (ask w θ) <;> cases b : search fs w θ qs <;> simp [observe,principal,a,b] at someOfAll ⊢

theorem inconsistent (fs : List σ.functionSymbols) (w : World σ O) (k : Knowledge σ)
    (qs : List (Request σ O)) : observe fs w k qs = .inconsistent ↔ ¬ ∃ δ, Unifies δ k := by
  cases h : unifyTotalStructural k with
  | none =>
    have no := unifyTotal_eq_none_iff.mp ((unifyTotalStructural_eq_unifyTotal _).symm.trans h)
    exact ⟨fun _ => no,fun _ => by simp [observe,h]⟩
  | some θ =>
    have model := unifyTotal_sound _ _ ((unifyTotalStructural_eq_unifyTotal _).symm.trans h)
    simp [observe,h,show ∃ δ, Unifies δ k from ⟨θ,model⟩]; split <;> simp_all; split <;> simp

/-- No assumption that the earlier paths had already reached their
leaves. A negative result certified on a complete catalogue survives
additional consistent knowledge while the occurrences stay fixed. -/
theorem permanent_separation (fs : List σ.functionSymbols) (all : ∀ f, f ∈ fs)
    (w : World σ O) {k more : Knowledge σ} {θ μ : Subst σ}
    (old : unifyTotalStructural k = some θ) (next : unifyTotalStructural (k++more) = some μ)
    (qs : List (Request σ O)) (no : observe fs w k qs = .unwitnessed) :
    observe fs w (k++more) qs = .unwitnessed := by
  apply (verdicts fs all w next qs).2.2.mpr
  rintro ⟨δ,model,sat⟩
  exact (verdicts fs all w old qs).2.2.mp no ⟨δ,(unifies_append.mp model).1,sat⟩

theorem permanent_entailment (fs : List σ.functionSymbols) (w : World σ O) {k more : Knowledge σ}
    {θ μ : Subst σ} (old : unifyTotalStructural k = some θ)
    (next : unifyTotalStructural (k++more) = some μ) (qs : List (Request σ O))
    (yes : observe fs w k qs = .entailed) : observe fs w (k++more) qs = .entailed := by
  have hit : qs.all (ask w θ) = true := by
    by_contra h; simp [observe,old,h] at yes; split at yes <;> contradiction
  have after := (asks_exact (w := w) next qs).mpr fun δ model =>
    (asks_exact old qs).mp hit δ (unifies_append.mp model).1
  simp [observe,next,after]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrincipalPortWaiting
