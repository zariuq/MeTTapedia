module

public import Mettapedia.Logic.LP.FiniteClauseModels
public import Mettapedia.Logic.LP.FirstOrderRewriting
public import Mettapedia.Logic.LP.TotalUnificationStructural

/-!
# Consequence for occurrence-addressed inferences with equality

Each premise may first be instantiated independently. The final unifier
acts on every residual literal, not just the two selected sites. A term
context in a predicate or either side of an equation designates exactly
one location. No search schedule or reduction ordering enters soundness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.ClauseModels

open FirstOrderBridge FirstOrderRewriting

abbrev Signed (σ : LPSignature) := Lit (Test σ)
abbrev Row (σ : LPSignature) := List (Signed σ)

variable {σ : LPSignature} {D : Type*} [(language σ).Structure D]

def instTest (θ : Subst σ) : Test σ → Test σ
  | .inl a => .inl (θ.applyAtom a)
  | .inr (s,t) => .inr (θ.applyTerm s, θ.applyTerm t)

def inst (θ : Subst σ) : Signed σ → Signed σ
  | .pos a => .pos (instTest θ a)
  | .neg a => .neg (instTest θ a)

def AnyAt (ρ : σ.vars → D) (c : Row σ) : Prop := ∃ l ∈ c, TrueAt ρ l

theorem instTest_iff (ρ : σ.vars → D) (θ : Subst σ) (p : Test σ) :
    Holds ρ (instTest θ p) ↔ Holds (fun x => realizeTerm ρ (θ x)) p := by
  rcases p with a | ⟨s,t⟩ <;> simp only [Holds, instTest, realizeAtom_applyAtom, realizeTerm_applyTerm]

theorem inst_iff (ρ : σ.vars → D) (θ : Subst σ) (l : Signed σ) :
    TrueAt ρ (inst θ l) ↔ TrueAt (fun x => realizeTerm ρ (θ x)) l := by
  cases l <;> simp only [TrueAt, inst, instTest_iff]

theorem map_iff (ρ : σ.vars → D) (θ : Subst σ) (c : Row σ) :
    AnyAt ρ (c.map (inst θ)) ↔ AnyAt (fun x => realizeTerm ρ (θ x)) c := by
  simp [AnyAt, inst_iff]

theorem cons_iff (ρ : σ.vars → D) (l : Signed σ) (c : Row σ) :
    AnyAt ρ (l :: c) ↔ TrueAt ρ l ∨ AnyAt ρ c := by simp [AnyAt, or_and_right, exists_or]

theorem append_iff (ρ : σ.vars → D) (c d : Row σ) :
    AnyAt ρ (c ++ d) ↔ AnyAt ρ c ∨ AnyAt ρ d := by simp [AnyAt, or_and_right, exists_or]

/-- Every context chooses one occurrence, never an arbitrary function on literals. -/
inductive Position (σ : LPSignature) where
  | argument (atom : Atom σ) (i : Fin (σ.relationArity atom.symbol)) (inner : Context σ)
  | left (inner : Context σ) (other : Term σ)
  | right (other : Term σ) (inner : Context σ)

def Position.plug : Position σ → Term σ → Test σ
  | .argument atom i inner, x =>
    .inl ⟨atom.symbol,Function.update atom.args i (inner.fill x)⟩
  | .left inner other, x => .inr (inner.fill x,other)
  | .right other inner, x => .inr (other,inner.fill x)

theorem Position.congr (site : Position σ) (ρ : σ.vars → D) {s t : Term σ}
    (same : realizeTerm ρ s = realizeTerm ρ t) :
    Holds ρ (site.plug s) ↔ Holds ρ (site.plug t) := by
  cases site with
  | argument a i inner =>
    have eq := inner.realize_congr ρ same
    let updated : Atom σ := ⟨a.symbol,Function.update a.args i (inner.fill s)⟩
    have result := realizeAtom_update_iff updated i (inner.fill t) ρ
      (by change realizeTerm ρ (Function.update a.args i (inner.fill s) i) = _
          rw [Function.update_self]
          exact eq)
    simpa only [updated, Function.update_idem, Position.plug, Holds] using result
  | left inner other | right other inner =>
    simp only [Position.plug, Holds, inner.realize_congr ρ same]

def signed (positive : Bool) (t : Test σ) : Signed σ := if positive then .pos t else .neg t

theorem Position.signed_congr (site : Position σ) (ρ : σ.vars → D) {s t : Term σ}
    (same : realizeTerm ρ s = realizeTerm ρ t) (positive : Bool) :
    TrueAt ρ (signed positive (site.plug s)) ↔ TrueAt ρ (signed positive (site.plug t)) := by
  cases positive <;> simp [signed, TrueAt, site.congr ρ same]

def equation (left right : Term σ) : Test σ := .inr (left,right)

inductive Inference (σ : LPSignature) : Problem σ → Row σ → Prop where
  | resolve (p : Test σ) (c d : Row σ) :
    Inference σ [.pos p :: c,.neg p :: d] (c ++ d)
  | resolveNeg (p : Test σ) (c d : Row σ) :
    Inference σ [.neg p :: c,.pos p :: d] (c ++ d)
  | factor (l : Signed σ) (c : Row σ) : Inference σ [l :: l :: c] (l :: c)
  | remove (s : Term σ) (c : Row σ) :
    Inference σ [.neg (equation s s) :: c] c
  | merge (s t u : Term σ) (c : Row σ) :
    Inference σ [.pos (equation s t) :: .pos (equation s u) :: c]
      (.neg (equation t u) :: .pos (equation s u) :: c)
  | rewrite (s t : Term σ) (p : Position σ) (positive : Bool) (c d : Row σ) :
    Inference σ [.pos (equation s t) :: c, signed positive (p.plug s) :: d]
      (signed positive (p.plug t) :: (c ++ d))

theorem Inference.sound {parents : Problem σ} {child : Row σ}
    (step : Inference σ parents child) (ρ : σ.vars → D)
    (premises : ∀ c ∈ parents, AnyAt ρ c) : AnyAt ρ child := by
  cases step with
  | resolve | resolveNeg =>
    simp [cons_iff, append_iff, TrueAt] at premises ⊢
    tauto
  | factor =>
    simpa [cons_iff, or_self_left] using premises
  | remove =>
    simpa [cons_iff, TrueAt, Holds, equation] using premises
  | merge =>
    simp [cons_iff, TrueAt, Holds, equation] at premises ⊢
    grind
  | rewrite s t position positive c d =>
    have eq := (cons_iff ..).mp (premises _ List.mem_cons_self)
    have main := (cons_iff ..).mp (premises _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [cons_iff, append_iff]
    rcases eq with e | old
    · rcases main with literal | old
      · exact .inl ((position.signed_congr ρ (s := s) (t := t) e positive).mp literal)
      · exact .inr (.inr old)
    · exact .inr (.inl old)

/-- Each premise of a line is read separately. These transformations
are available only on previously supported clauses. A fresh variant
is a special case of substitution. -/
inductive From (known : Problem σ) : Row σ → Prop where
  | read {c} (mem : c ∈ known) : From known c
  | instantiate {c} (θ : Subst σ) : From known c → From known (c.map (inst θ))
  | permute {c d} (order : c.Perm d) : From known c → From known d
  | orient {s t : Term σ} {c : Row σ} :
    From known (.pos (equation s t) :: c) → From known (.pos (equation t s) :: c)

theorem From.sound {known : Problem σ} {c : Row σ} (step : From known c)
    (m : Models known D) (ρ : σ.vars → D) : AnyAt ρ c := by
  induction step generalizing ρ with
  | read mem => exact m _ mem ρ
  | instantiate θ _ ih => exact (map_iff ..).mpr (ih _)
  | permute order _ ih =>
    obtain ⟨l,hl,trueAt⟩ := ih ρ
    exact ⟨l,order.mem_iff.mp hl,trueAt⟩
  | orient _ ih =>
    rw [cons_iff]
    exact (cons_iff ..).mp (ih ρ) |>.imp (fun e => Eq.symm e) id

/-- A line cites only earlier rows and retains every other occurrence. -/
inductive Line (known : Problem σ) (c : Row σ) : Prop where
  | infer {ps : Problem σ} (access : ∀ p ∈ ps, From known p)
      (step : Inference σ ps c) : Line known c

theorem Line.sound {known : Problem σ} {c : Row σ} (line : Line known c)
    (m : Models known D) (ρ : σ.vars → D) : AnyAt ρ c := by
  obtain ⟨access, step⟩ := line
  exact step.sound ρ (fun p hp => (access p hp).sound m ρ)

inductive Replay (inputs : Problem σ) : Problem σ → Prop where
  | start : Replay inputs inputs
  | add {known c} : Replay inputs known → Line known c → Replay inputs (known ++ [c])

theorem Replay.preserves {inputs known : Problem σ} (proof : Replay inputs known)
    (m : Models inputs D) : Models known D := by
  induction proof with
  | start => exact m
  | add _ line ih =>
    intro d member ρ
    rcases List.mem_append.mp member with old | new
    · exact ih d old ρ
    · obtain rfl := List.mem_singleton.mp new
      exact line.sound ih ρ

theorem Replay.refutes {inputs known : Problem σ} (proof : Replay inputs known)
    (empty : [] ∈ known) [Nonempty D] : ¬ Models inputs D := by
  intro m
  obtain ⟨x⟩ := ‹Nonempty D›
  obtain ⟨_,bad,_⟩ := proof.preserves m _ empty (fun _ => x)
  exact List.not_mem_nil bad

/-- A checked model and a replay reaching the empty clause are
incompatible, independently of the selection policy. -/
theorem incompatible [Fintype σ.vars] [DecidableEq σ.vars]
    {inputs known : Problem σ} {k : ℕ} (T : Tables σ k)
    (accepted : check T inputs = true) (proof : Replay inputs known) :
    [] ∉ known := by
  obtain ⟨pos,model⟩ := (check_iff T inputs).mp accepted
  have inhabited : Nonempty (Fin k) := ⟨⟨0,pos⟩⟩
  let _ := T.structureOf
  exact fun empty => proof.refutes empty model

inductive Discard (known : Problem σ) (c : Row σ) : Prop where
  | tautology {p} : .pos p ∈ c → .neg p ∈ c → Discard known c
  | reflexive {s} : .pos (equation s s) ∈ c → Discard known c
  | symmetric {s t} : .pos (equation s t) ∈ c → .neg (equation t s) ∈ c → Discard known c
  | subsumed {d} : From known d → (∀ l ∈ d, l ∈ c) → Discard known c

theorem Discard.sound {known : Problem σ} {c : Row σ} (reason : Discard known c) :
    Models known D ↔ Models (known ++ [c]) D := by
  refine ⟨?_, fun m row h => m row (List.mem_append_left _ h)⟩
  intro m row h ρ
  rcases List.mem_append.mp h with old | new
  · exact m _ old ρ
  obtain rfl := List.mem_singleton.mp new
  cases reason with
  | @tautology p l r =>
    by_cases yes : Holds ρ p
    · exact ⟨_,l,yes⟩
    exact ⟨_,r,yes⟩
  | reflexive mem => exact ⟨_,mem,Eq.refl _⟩
  | @symmetric s t l r =>
    by_cases yes : realizeTerm ρ s = realizeTerm ρ t
    · exact ⟨_,l,yes⟩
    exact ⟨_,r,Ne.symm yes⟩
  | subsumed source all =>
    obtain ⟨l,hl,e⟩ := source.sound m ρ
    exact ⟨_,all l hl,e⟩

end Mettapedia.Logic.LP.ClauseModels
