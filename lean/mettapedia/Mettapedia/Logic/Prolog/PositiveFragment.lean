module

public import Mettapedia.Logic.LP.RangeRestriction
public import Mettapedia.Logic.LP.FunctionFreeEvaluation
public import Mettapedia.Logic.Prolog.RuntimeControlSoundness

/-!
# Positive, function-free Prolog and Datalog

Ground inputs may be supplied as ordered unit clauses or as a base set.
The least model is the same. The ordered embedding preserves occurrences.
Every grounding of an answer from the pure control machine appears after
finitely many delta rounds. Finiteness of the active domain follows from
range restriction, even when the signature has infinitely many constants.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Prolog.PositiveFragment

open Mettapedia.Logic
variable {σ : LP.LPSignature}

private theorem reground (g : LP.Grounding σ) (a : LP.GroundAtom σ) :
    g.groundAtom a.toAtom = a := by
  have term (t : LP.GroundTerm σ) : g.groundTerm t.toTerm = t := by
    induction t with
    | const _ => rfl
    | app f args ih => simp only [LP.GroundTerm.toTerm, LP.Grounding.groundTerm, ih]
  simp only [LP.GroundAtom.toAtom, LP.Grounding.groundAtom, term]

def unitClause (a : LP.GroundAtom σ) : LP.Clause σ := ⟨a.toAtom, []⟩

def asClauses (inputs : List (LP.GroundAtom σ)) (rules : LP.Program σ) : LP.KnowledgeBase σ :=
  ⟨inputs.map unitClause ++ rules, ∅⟩

def asDatabase (inputs : List (LP.GroundAtom σ)) (rules : LP.Program σ) : LP.KnowledgeBase σ :=
  ⟨rules, {x | x ∈ inputs}⟩

theorem sameConsequences (g₀ : LP.Grounding σ)
    (inputs : List (LP.GroundAtom σ)) (rules : LP.Program σ) (i : LP.Interpretation σ) :
    LP.T_P_LP (asClauses inputs rules) i = LP.T_P_LP (asDatabase inputs rules) i := by
  ext a
  constructor
  · rintro (impossible | ⟨c, g, hc, head, body⟩)
    · exact False.elim impossible
    rcases List.mem_append.mp hc with left | right
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp left
      have self : g.groundAtom (unitClause x).head = x := reground g x
      exact Or.inl ((self.symm.trans head) ▸ hx : a ∈ inputs)
    · exact Or.inr ⟨c, g, right, head, body⟩
  · rintro (member | ⟨c, g, hc, head, body⟩)
    · exact Or.inr ⟨unitClause a, g₀, List.mem_append.mpr (.inl (List.mem_map_of_mem member)),
        reground g₀ a, by simp [unitClause]⟩
    · exact Or.inr ⟨c, g, List.mem_append.mpr (.inr hc), head, body⟩

theorem sameLeastModel (g₀ : LP.Grounding σ)
    (inputs : List (LP.GroundAtom σ)) (rules : LP.Program σ) :
    LP.leastHerbrandModel (asClauses inputs rules) = LP.leastHerbrandModel (asDatabase inputs rules) := by
  apply Set.Subset.antisymm
  · apply LP.leastHerbrandModel_least
    rw [sameConsequences g₀, LP.leastHerbrandModel_fixpoint]
  · apply LP.leastHerbrandModel_least
    rw [← sameConsequences g₀, LP.leastHerbrandModel_fixpoint]

/-- Consecutive rounds of semi-naive evaluation, starting at the base facts. -/
noncomputable def rounds (kb : LP.KnowledgeBase σ) :
    Nat → LP.Interpretation σ × LP.Interpretation σ
  | 0 => (kb.db, LP.T_P_LP kb kb.db)
  | n + 1 =>
    let (old, now) := rounds kb n
    (now, now ∪ LP.T_P_LP_delta kb now (now \ old))

theorem rounds_exact (kb : LP.KnowledgeBase σ) (n : Nat) :
    rounds kb n = (LP.T_P_LP_iter kb n, LP.T_P_LP_iter kb (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rounds, ih, LP.T_P_LP_iter_delta]

theorem finite_stage (kb : LP.KnowledgeBase σ) (s : Set (LP.GroundAtom σ)) (fin : s.Finite)
    (inModel : s ⊆ LP.leastHerbrandModel kb) : ∃ n, s ⊆ (rounds kb n).1 := by
  simp only [rounds_exact]
  rw [LP.leastHerbrandModel_eq_iter_sup] at inModel
  induction s, fin using Set.Finite.induction_on with
  | empty => exact ⟨0, Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨ha, hs⟩ := Set.insert_subset_iff.mp inModel
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
    obtain ⟨n, hn⟩ := ih hs
    exact ⟨max m n, Set.insert_subset_iff.mpr ⟨LP.T_P_LP_iter_mono kb m _ (Nat.le_max_left m n) hm,
      hn.trans (LP.T_P_LP_iter_mono kb n _ (Nat.le_max_right m n))⟩⟩

theorem finite_complete (g₀ : LP.Grounding σ)
    (inputs : List (LP.GroundAtom σ)) (rules : LP.Program σ)
    (fin : (LP.leastHerbrandModel (asDatabase inputs rules)).Finite) :
    ∃ n, (rounds (asDatabase inputs rules) n).1 = LP.leastHerbrandModel (asClauses inputs rules) := by
  obtain ⟨n, h⟩ := finite_stage (asDatabase inputs rules) _ fin (Set.Subset.refl _)
  rw [sameLeastModel g₀]
  refine ⟨n, Set.Subset.antisymm ?_ h⟩
  rw [rounds_exact]
  exact LP.T_P_LP_iter_le_leastHerbrandModel _ _

/-- A finite input and safe heads suffice even over infinite types of
    constants and relation symbols. The auxiliary grounding is used to
    collect all literals in heads, never to restrict actual substitutions. -/
theorem finite_active_model (g₀ : LP.Grounding σ)
    [IsEmpty σ.functionSymbols] [DecidableEq σ.vars]
    (inputs : List (LP.GroundAtom σ)) (rules : LP.Program σ)
    (safe : ∀ c ∈ rules, c.isRangeRestricted) :
    (LP.leastHerbrandModel (asDatabase inputs rules)).Finite := by
  classical
  let samples := (inputs ++ rules.map (fun c => g₀.groundAtom c.head)).toFinset
  let names := samples.image LP.GroundAtom.symbol
  let domain := samples.biUnion fun a => Finset.univ.image a.args
  let allowed : LP.Interpretation σ :=
    {a | a.symbol ∈ names ∧ ∀ j, a.args j ∈ domain}
  have known : ∀ a ∈ samples, a ∈ allowed := by
    intro a ha
    exact ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      fun j => Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩⟩
  have bounded : allowed.Finite := by
    let cover : Finset (LP.GroundAtom σ) := names.biUnion fun r =>
      (Fintype.piFinset (fun _ : Fin (σ.relationArity r) => domain)).image
        (fun args => ⟨r, args⟩)
    apply Set.Finite.subset (Finset.finite_toSet cover)
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨a.symbol, ha.1, Finset.mem_image.mpr
      ⟨a.args, Fintype.mem_piFinset.mpr ha.2, rfl⟩⟩
  apply bounded.subset
  apply LP.leastHerbrandModel_least
  rintro a (member | ⟨c, g, hc, rfl, body⟩)
  · exact known _ (List.mem_toFinset.mpr (List.mem_append.mpr (.inl member)))
  have present : g₀.groundAtom c.head ∈ allowed :=
    known _ (List.mem_toFinset.mpr (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨c, hc, rfl⟩))))
  refine ⟨present.1, ?_⟩
  intro j
  change g.groundTerm (c.head.args j) ∈ domain
  rcases LP.Term.cases_functionFree (c.head.args j) with ⟨v, hv⟩ | ⟨k, hk⟩
  · have inHead : v ∈ c.head.freeVars := by
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp [hv, LP.Term.freeVars]⟩
    obtain ⟨b, hb, occurs⟩ := safe c hc v inHead
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp occurs
    have old := (body b hb).2 i
    change g.groundTerm (b.args i) ∈ domain at old
    rcases LP.Term.cases_functionFree (b.args i) with ⟨w, hw⟩ | ⟨_, hk⟩
    · have eq : v = w := by simpa [hw, LP.Term.freeVars] using hi
      rw [hv, eq]
      exact hw ▸ old
    · simp [hk, LP.Term.freeVars] at hi
  · have fromHead := present.2 j
    change g₀.groundTerm (c.head.args j) ∈ domain at fromHead
    rw [hk] at fromHead ⊢
    exact fromHead

theorem safe_complete (g₀ : LP.Grounding σ)
    [IsEmpty σ.functionSymbols] [DecidableEq σ.vars]
    (inputs : List (LP.GroundAtom σ)) (rules : LP.Program σ)
    (safe : ∀ c ∈ rules, c.isRangeRestricted) :
    ∃ n, (rounds (asDatabase inputs rules) n).1 = LP.leastHerbrandModel (asClauses inputs rules) :=
  finite_complete g₀ inputs rules (finite_active_model g₀ inputs rules safe)

theorem finite_signature_complete (g₀ : LP.Grounding σ)
    [IsEmpty σ.functionSymbols]
    [Fintype σ.constants] [DecidableEq σ.constants]
    [Fintype σ.relationSymbols] [DecidableEq σ.relationSymbols]
    (inputs : List (LP.GroundAtom σ)) (rules : LP.Program σ) :
    ∃ n, (rounds (asDatabase inputs rules) n).1 = LP.leastHerbrandModel (asClauses inputs rules) :=
  finite_complete g₀ inputs rules (LP.leastHerbrandModel_finite _)

open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.RuntimeControl

/-- This direction requires only a returned answer. A finite closure need
not give a terminating ordered depth-first enumeration. -/
theorem returned_instance (g₀ : LP.Grounding σ)
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    [DecidableEq σ.relationSymbols] [IsEmpty σ.functionSymbols]
    (inputs : List (LP.GroundAtom σ)) (rules : LP.Program σ)
    (goals : List (LP.Atom σ)) (state : State σ) (fuel : Nat)
    (answer : LP.RuntimeQuery.Answer σ) (resumed : State σ)
    (opened : openQuery (LP.RuntimeTerm.Memory.empty σ.scoped) 0 1 (Goal.calls goals) = .ok state)
    (answered : pull (Program.ofLP (asClauses inputs rules).prog) fuel state = .answer answer resumed) :
    ∃ θ : LP.Subst σ.scoped,
      (∀ pair ∈ answer.queryVarMap, ∀ term,
        LP.RuntimeReadback.Heap.readTerm answer.memory.heap pair.2 = .ok term → θ pair.1 = term) ∧
      ∀ g : LP.Grounding σ.scoped, ∃ n, ∀ a ∈ LP.queryAtScope 0 goals,
        ((g.compSubst θ).groundAtom a).unscope ∈ (rounds (asDatabase inputs rules) n).1 := by
  obtain ⟨θ, _, readback, sound⟩ := pureCallAnswer_leastModel (asClauses inputs rules) goals
    state fuel answer resumed opened answered
  refine ⟨θ, readback,?_⟩
  intro g
  let facts := (LP.queryAtScope 0 goals).map fun a => ((g.compSubst θ).groundAtom a).unscope
  have subset : {x | x ∈ facts} ⊆ LP.leastHerbrandModel (asDatabase inputs rules) := by
    rw [← sameLeastModel g₀]
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact sound g a ha
  obtain ⟨n, hn⟩ := finite_stage _ _ (List.finite_toSet facts) subset
  refine ⟨n, ?_⟩
  intro a ha
  apply hn
  change ((g.compSubst θ).groundAtom a).unscope ∈ facts
  exact List.mem_map.mpr ⟨a, ha, rfl⟩

/-- The core contains ordinary ordered clauses. Profiles and declarations are
    external. Keeping occurrences here allows the Prolog observer to see them. -/
def PositiveCore (σ : LP.LPSignature) [IsEmpty σ.functionSymbols] [DecidableEq σ.vars] :=
  { rules : LP.Program σ // ∀ c ∈ rules, c.isRangeRestricted }

namespace PositiveCore
variable [IsEmpty σ.functionSymbols] [DecidableEq σ.vars]

def embed : PositiveCore σ ↪ Program σ where
  toFun p := Program.ofLP p.val
  inj' := by
    intro p q eq
    exact Subtype.ext (Program.ofLP_injective eq)

def check (rules : LP.Program σ) : Bool :=
  rules.all fun c => decide (∀ x ∈ c.head.freeVars, ∃ b ∈ c.body, x ∈ b.freeVars)

omit [IsEmpty σ.functionSymbols] in
theorem check_exact (rules : LP.Program σ) :
    check rules = true ↔ ∀ c ∈ rules, c.isRangeRestricted := by
  simp [check, LP.Clause.isRangeRestricted, List.all_eq_true]

/-- Recognize the pure fragment of a function-free signature. The reader
    separately resolves callable symbols before this semantic projection. -/
def recognize (program : Program σ) : Option (PositiveCore σ) := do
  let rules ← program.toLP?
  if h : check rules then some ⟨rules, (check_exact rules).mp h⟩ else none

theorem recover (p : PositiveCore σ) : recognize (embed p) = some p := by
  obtain ⟨rules, safe⟩ := p
  have yes := (check_exact rules).mpr safe
  change recognize (Program.ofLP rules) = _
  simp [recognize, yes]

theorem cut_rejected (head : LP.Atom σ) :
    recognize [{head, body := .cut}] = none := by
  simp [recognize, Program.toLP?, Clause.toLP?, Goal.toAtoms?]

theorem unsafe_rejected (c : LP.Clause σ) (unsafeHead : ¬ c.isRangeRestricted) :
    recognize (Program.ofLP [c]) = none := by
  have no : check [c] ≠ true := by simpa [check_exact] using unsafeHead
  simp [recognize, no]

theorem saturate (p : PositiveCore σ) (g₀ : LP.Grounding σ) (inputs : List (LP.GroundAtom σ)) :
    ∃ n, (rounds (asDatabase inputs p.val) n).1 =
      LP.leastHerbrandModel (asClauses inputs p.val) :=
  safe_complete g₀ inputs p.val p.property

end PositiveCore

end Mettapedia.Logic.Prolog.PositiveFragment
