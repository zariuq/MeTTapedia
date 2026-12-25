module

public import Mettapedia.Logic.SaturatedModels.SaturationReadout.Narrowing

/-!
# Every step of the clause check keeps the solutions covered

`Narrowing.lean` proves that one finished search covers every solution of its goals. The clause check puts such
searches together. It starts with the identity and solves the conditions of a clause one after another: an
equation by one search, an atom by one search for each fact with its predicate. It drops instances of other
solutions, and it splits a variable by the head symbol of its value when no conclusion can be shown yet. Each
of these steps is a theorem here about `Covers`.

`truth rules facts`: the instances of the facts, modulo the rules. `checked_model`: if every clause has been
found to hold in this way, the closed terms modulo the rules with these atoms are a model of all clauses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.SaturationReadout.Narrowing

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.Relation

universe u v

variable {σ : LPSignature.{u, u, v, u}} {rules : Set (Equation σ)} {facts : Set (Atom σ)} {names : Set σ.vars}
  {out out' : Set (Subst σ)} {C C' : Grounding σ → Prop}

/-! ## The steps -/

/-- The start: no condition has been solved. -/
theorem Covers.start (hc : Convergent rules) : Covers rules names {Subst.id σ} (fun _ => True) := by
  intro s _
  choose n hn hnn using fun x => hc.exists_normal (s x)
  exact ⟨_, rfl, n, hnn, fun x _ => (hn x).symm⟩

theorem Covers.imp (h : Covers rules names out C) (hi : ∀ g, C' g → C g) : Covers rules names out C' :=
  fun s hs => h s (hi s hs)

/-- A substitution may be dropped if it is an instance of one that is kept. -/
theorem Covers.subsume (hc : Convergent rules) (h : Covers rules names out C)
    (hd : ∀ θ ∈ out, ∃ θ' ∈ out', ∃ δ : Subst σ, ∀ x ∈ names, θ x = δ.applyTerm (θ' x)) :
    Covers rules names out' C := by
  intro s hs
  obtain ⟨θ, hθ, ρ, _, hx⟩ := h s hs
  obtain ⟨θ', hθ', δ, hδ⟩ := hd θ hθ
  choose n hn hnn using fun x => hc.exists_normal (ρ.groundTerm (δ x))
  refine ⟨θ', hθ', n, hnn, fun x hxn => ?_⟩
  have e := hx x hxn
  rw [hδ x hxn, ground_subst] at e
  exact (congr_ground (θ' x) fun z _ => (hn z).symm).trans e

/-- What covers a closed substitution gives equal values to all terms over `names`. -/
theorem transfer {θ : Subst σ} {ρ s : Grounding σ}
    (hx : ∀ x ∈ names, GroundCongruent rules (ρ.groundTerm (θ x)) (s x)) (t : Term σ) (ht : ∀ x ∈ occ t, x ∈ names) :
    GroundCongruent rules (ρ.groundTerm (θ.applyTerm t)) (s.groundTerm t) := by
  rw [ground_subst]
  exact congr_ground t fun x hxt => hx x (ht x hxt)

/-- An equation is solved under each substitution so far. -/
theorem Covers.equation {l r : Term σ} (h : Covers rules names out C) (hl : ∀ x ∈ occ l, x ∈ names)
    (hr : ∀ x ∈ occ r, x ∈ names)
    (next : ∀ θ ∈ out, ∃ (live : Set σ.vars) (mid : Set (Subst σ)), (∀ x ∈ names, ∀ y ∈ occ (θ x), y ∈ live) ∧
      Covers rules live mid (fun g => Solves rules g [(θ.applyTerm l, θ.applyTerm r)]) ∧ ∀ μ ∈ mid, μ.comp θ ∈ out') :
    Covers rules names out' (fun g => C g ∧ GroundCongruent rules (g.groundTerm l) (g.groundTerm r)) := by
  intro s ⟨hs, hlr⟩
  obtain ⟨θ, hθ, ρ, _, hx⟩ := h s hs
  obtain ⟨live, mid, hlive, hcov, hout⟩ := next θ hθ
  have hsol : Solves rules ρ [(θ.applyTerm l, θ.applyTerm r)] := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ((transfer hx l hl).trans hlr).trans (transfer hx r hr).symm
  obtain ⟨μ, hμ, ρ', hρ', hy⟩ := hcov ρ hsol
  refine ⟨_, hout μ hμ, ρ', hρ', fun x hxn => ?_⟩
  exact (transfer hy (θ x) (hlive x hxn)).trans (hx x hxn)

/-- The atoms that hold in the model: the instances of the facts, modulo the rules. -/
def truth (rules : Set (Equation σ)) (facts : Set (Atom σ)) : Interpretation σ :=
  {b | ∃ args, (⟨b.symbol, args⟩ : Atom σ) ∈ facts ∧
    ∃ γ : Grounding σ, ∀ i, GroundCongruent rules (γ.groundTerm (args i)) (b.args i)}

theorem truth_respects (rules : Set (Equation σ)) (facts : Set (Atom σ)) : Respects rules (truth rules facts) := by
  intro a b h ⟨args, hf, γ, hg⟩
  cases h with
  | arguments symbol pointwise => exact ⟨args, hf, γ, fun i => (hg i).trans (pointwise i)⟩

/-- It is the least interpretation that respects the rules and contains every instance of a fact. -/
theorem truth_least {I : Interpretation σ} (hI : Respects rules I)
    (hf : ∀ f ∈ facts, ∀ γ : Grounding σ, γ.groundAtom f ∈ I) : truth rules facts ⊆ I := by
  rintro ⟨p, bs⟩ ⟨args, h, γ, hg⟩
  exact hI (.arguments p hg) (hf _ h γ)

/-- An atom is solved under each substitution so far: one search for each fact with its predicate, whose
variables have been renamed. -/
theorem Covers.atom {a : Atom σ} (h : Covers rules names out C) (ha : ∀ i, ∀ x ∈ occ (a.args i), x ∈ names)
    (next : ∀ θ ∈ out, ∀ args, (⟨a.symbol, args⟩ : Atom σ) ∈ facts →
      ∃ (r : σ.vars → σ.vars) (live : Set σ.vars) (mid : Set (Subst σ)),
        (∀ x ∈ names, ∀ y ∈ occ (θ x), y ∈ live ∧ ∀ i, ∀ z ∈ occ (args i), r z ≠ y) ∧
        (∀ i j, ∀ y ∈ occ (args i), ∀ z ∈ occ (args j), r y = r z → y = z) ∧
        Covers rules live mid (fun g => Solves rules g
          ((List.finRange _).map fun i => (θ.applyTerm (a.args i), rename r (args i)))) ∧
        ∀ μ ∈ mid, μ.comp θ ∈ out') :
    Covers rules names out' (fun g => C g ∧ g.groundAtom a ∈ truth rules facts) := by
  classical
  intro s ⟨hs, args, hf, γ, hg⟩
  obtain ⟨θ, hθ, ρ, _, hx⟩ := h s hs
  obtain ⟨r, live, mid, hlive, inj, hcov, hout⟩ := next θ hθ args hf
  let δ : Grounding σ := fun z => if hz : ∃ y, (∃ i, y ∈ occ (args i)) ∧ r y = z then γ hz.choose else ρ z
  have hδr : ∀ i, ∀ y ∈ occ (args i), δ (r y) = γ y := by
    intro i y hy
    have hz : ∃ y', (∃ i, y' ∈ occ (args i)) ∧ r y' = r y := ⟨y, ⟨i, hy⟩, rfl⟩
    have e : hz.choose = y := by
      obtain ⟨j, hj⟩ := hz.choose_spec.1
      exact inj j i _ hj y hy hz.choose_spec.2
    simp only [δ, hz, ↓reduceDIte, e]
  have hδθ : ∀ x ∈ names, δ.groundTerm (θ x) = ρ.groundTerm (θ x) := by
    intro x hxn
    refine groundTerm_congr (θ x) fun y hy => ?_
    have : ¬ ∃ z, (∃ i, z ∈ occ (args i)) ∧ r z = y := fun ⟨z, ⟨i, hz⟩, e⟩ => (hlive x hxn y hy).2 i z hz e
    simp only [δ, this, ↓reduceDIte]
  have hx' : ∀ x ∈ names, GroundCongruent rules (δ.groundTerm (θ x)) (s x) := fun x hxn => by
    rw [hδθ x hxn]; exact hx x hxn
  have hsol : Solves rules δ ((List.finRange _).map fun i => (θ.applyTerm (a.args i), rename r (args i))) := by
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨i, _, rfl⟩ := hp
    have e : δ.groundTerm (rename r (args i)) = γ.groundTerm (args i) :=
      (ground_rename δ r (args i)).trans (groundTerm_congr (args i) (hδr i))
    rw [e]
    exact (transfer hx' (a.args i) (ha i)).trans (hg i).symm
  obtain ⟨μ, hμ, ρ', hρ', hy⟩ := hcov δ hsol
  refine ⟨_, hout μ hμ, ρ', hρ', fun x hxn => ?_⟩
  exact (transfer hy (θ x) fun y hyx => (hlive x hxn y hyx).1).trans (hx' x hxn)

/-- A variable may be split by the head symbol of its value. -/
theorem Covers.split [DecidableEq σ.vars] (h : Covers rules names out C)
    (next : ∀ θ ∈ out, θ ∈ out' ∨ ∃ x, (∀ c, (Subst.single x (.const c)).comp θ ∈ out') ∧
      ∀ f, ∃ v : Fin (σ.functionArity f) → σ.vars, Function.Injective v ∧ (∀ i, ∀ y ∈ names, v i ∉ occ (θ y)) ∧
        (Subst.single x (.app f fun i => .var (v i))).comp θ ∈ out') : Covers rules names out' C := by
  classical
  intro s hs
  obtain ⟨θ, hθ, ρ, hρ, hx⟩ := h s hs
  rcases next θ hθ with hin | ⟨x, hconst, happ⟩
  · exact ⟨θ, hin, ρ, hρ, hx⟩
  · cases hv : ρ x with
    | const c =>
      refine ⟨_, hconst c, ρ, hρ, fun y hy => ?_⟩
      have e : ρ.groundTerm ((Subst.single x (.const c)).comp θ y) = ρ.groundTerm (θ y) := by
        refine (ground_subst ρ _ (θ y)).trans (groundTerm_congr (θ y) fun z _ => ?_)
        by_cases hz : z = x
        · subst hz; rw [Subst.single_eq, hv]; rfl
        · rw [Subst.single_ne _ hz]; rfl
      rw [e]
      exact hx y hy
    | app f ts =>
      obtain ⟨v, hinj, hfresh, hin⟩ := happ f
      let ρ' : Grounding σ := fun z => if hz : ∃ i, v i = z then ts hz.choose else ρ z
      have hv' : ∀ i, ρ' (v i) = ts i := by
        intro i
        have hz : ∃ j, v j = v i := ⟨i, rfl⟩
        have e : hz.choose = i := hinj hz.choose_spec
        simp only [ρ', hz, ↓reduceDIte, e]
      have hn : Normal rules ρ' := by
        intro z
        by_cases hz : ∃ i, v i = z
        · simp only [ρ', hz, ↓reduceDIte]
          intro w hw
          have := hρ x
          rw [hv] at this
          exact this _ (GroundStep.app_update f ts hz.choose hw)
        · simp only [ρ', hz, ↓reduceDIte]
          exact hρ z
      refine ⟨_, hin, ρ', hn, fun y hy => ?_⟩
      have e : ρ'.groundTerm ((Subst.single x (.app f fun i => .var (v i))).comp θ y) = ρ.groundTerm (θ y) := by
        refine (ground_subst ρ' _ (θ y)).trans (groundTerm_congr (θ y) fun z hz => ?_)
        by_cases hzx : z = x
        · subst hzx
          rw [Subst.single_eq, hv]
          simp only [Grounding.groundTerm, hv']
        · rw [Subst.single_ne _ hzx]
          have : ¬ ∃ i, v i = z := fun ⟨i, e⟩ => hfresh i y hy (e ▸ hz)
          simp only [Grounding.groundTerm, ρ', this, ↓reduceDIte]
      rw [e]
      exact hx y hy

/-! ## A checked clause holds in the model -/

/-- Truth of an atom or an equation at a closed substitution. -/
def TrueIn (rules : Set (Equation σ)) (facts : Set (Atom σ)) (g : Grounding σ) : Test σ → Prop
  | .inl p => g.groundAtom p ∈ truth rules facts
  | .inr (s, t) => GroundCongruent rules (g.groundTerm s) (g.groundTerm t)

/-- All variables are in `names`. -/
def Within (names : Set σ.vars) : Test σ → Prop
  | .inl p => ∀ i, ∀ x ∈ occ (p.args i), x ∈ names
  | .inr (s, t) => (∀ x ∈ occ s, x ∈ names) ∧ ∀ x ∈ occ t, x ∈ names

/-- A conclusion shown under `θ` for all instances at once: the sides of an equation rewrite to one term, and so
do the arguments of an atom and those of an instance of a fact. -/
def Shown (rules : Set (Equation σ)) (facts : Set (Atom σ)) (θ : Subst σ) : Test σ → Prop
  | .inl p => ∃ args, (⟨p.symbol, args⟩ : Atom σ) ∈ facts ∧
      ∃ δ : Subst σ, ∀ i, ∃ u, Rewrites rules (θ.applyTerm (p.args i)) u ∧ Rewrites rules (δ.applyTerm (args i)) u
  | .inr (s, t) => ∃ u, Rewrites rules (θ.applyTerm s) u ∧ Rewrites rules (θ.applyTerm t) u

theorem Shown.true {θ : Subst σ} {e : Test σ} (h : Shown rules facts θ e) (hw : Within names e)
    {ρ s : Grounding σ} (hx : ∀ x ∈ names, GroundCongruent rules (ρ.groundTerm (θ x)) (s x)) :
    TrueIn rules facts s e := by
  rcases e with p | ⟨l, r⟩
  · obtain ⟨args, hf, δ, hr⟩ := h
    refine ⟨args, hf, fun z => ρ.groundTerm (δ z), fun i => ?_⟩
    obtain ⟨u, h1, h2⟩ := hr i
    rw [← ground_subst]
    exact ((h2.groundCongruent ρ).trans (h1.groundCongruent ρ).symm).trans (transfer hx (p.args i) (hw i))
  · obtain ⟨u, h1, h2⟩ := h
    exact ((transfer hx l hw.1).symm.trans ((h1.groundCongruent ρ).trans (h2.groundCongruent ρ).symm)).trans
      (transfer hx r hw.2)

/-- **A checked problem has a model.** If the solutions of the conditions of every clause are covered, and under
each covering substitution some conclusion is shown, the closed terms modulo the rules with the instances of
the facts are a model of all clauses. -/
theorem checked_model {cs : Problem σ}
    (h : ∀ c ∈ cs, ∃ (names : Set σ.vars) (out : Set (Subst σ)), (∀ e, .pos e ∈ c → Within names e) ∧
      Covers rules names out (fun g => ∀ e, .neg e ∈ c → TrueIn rules facts g e) ∧
      ∀ θ ∈ out, ∃ e, .pos e ∈ c ∧ Shown rules facts θ e) :
    @Models σ cs (TermModel rules) (termModelStructure (truth_respects rules facts)) := by
  refine termModel_models_clauses (truth_respects rules facts) fun c hcs γ => ?_
  obtain ⟨names, out, hw, hcov, hsh⟩ := h c hcs
  by_cases hall : ∀ e, .neg e ∈ c → TrueIn rules facts γ e
  · obtain ⟨θ, hθ, ρ, _, hx⟩ := hcov γ hall
    obtain ⟨e, he, hs⟩ := hsh θ hθ
    have ht := hs.true (hw e he) hx
    refine ⟨.pos e, he, ?_⟩
    rcases e with p | ⟨s, t⟩ <;> exact ht
  · push Not at hall
    obtain ⟨e, he, hn⟩ := hall
    refine ⟨.neg e, he, ?_⟩
    rcases e with p | ⟨s, t⟩ <;> exact hn

end Mettapedia.Logic.SaturatedModels.SaturationReadout.Narrowing
