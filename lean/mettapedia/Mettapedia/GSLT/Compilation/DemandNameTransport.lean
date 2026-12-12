module

public import Mettapedia.GSLT.Compilation.CommittedStopping

/-! # Effective transport of demand clauses across relation namespaces

Defined relations and provider relations have independent name maps. The
ordered goal spine, input/output terms and their logic variables are retained.
At every derivation depth, mapped predicates have exactly their old answers
when defined names embed, providers agree on image queries, and extra clauses
define only fresh predicates. This transports the actual committed-row words
of the demand compiler.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DemandNameTransport
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Relations)
open RuleSyntax.Presentation.Schematic (Tm inst SState)
open RuleSyntax.Machines (ReadsBag unknowns)
open Uniform.DemandTransformation

structure Names where
  defined : ℕ → ℕ
  externalName : ℕ → ℕ

def Names.goal (f : Names) : Goal → Goal
  | .ask rel input output => .ask (f.defined rel) input output
  | .query c => .query {c with name := f.externalName c.name}

def Names.clause (f : Names) (c : Clause) : Clause :=
  {c with relation := f.defined c.relation, body := c.body.map f.goal}

def Names.comp (f g : Names) : Names := ⟨g.defined ∘ f.defined,g.externalName ∘ f.externalName⟩

theorem clause_comp (f g : Names) (c : Clause) : (f.comp g).clause c = g.clause (f.clause c) := by
  suffices same : (f.comp g).goal = g.goal ∘ f.goal by
    unfold Names.clause
    rw [List.map_map,same]
    rfl
  funext goal; cases goal <;> rfl

variable (f : Names) {R R' : Relations} (P extra : List Clause)

def Agrees (f : Names) (R R' : Relations) : Prop :=
  ∀ relation args value, R' (f.externalName relation) args value ↔ R relation args value

def Fresh (f : Names) (extra : List Clause) : Prop :=
  ∀ c ∈ extra, ∀ rel, c.relation ≠ f.defined rel

theorem derivesAt_iff (injective : Function.Injective f.defined) (fresh : Fresh f extra)
    (env : Agrees f R R') (depth rel : ℕ) (x y : Expr) :
    DerivesAt R' (P.map f.clause ++ extra) depth (f.defined rel) x y ↔ DerivesAt R P depth rel x y := by
  induction depth generalizing rel x y with
  | zero => rfl
  | succ depth ih =>
    have goals (g : Goal) (θ : ℕ → Expr) :
        goalHolds R' (DerivesAt R' (P.map f.clause ++ extra) depth) θ (f.goal g) ↔
          goalHolds R (DerivesAt R P depth) θ g := by
      cases g with
      | ask n i o => exact ih n _ _
      | query c => exact env c.name _ _
    constructor
    · rintro ⟨c,mem,relation,θ,input,output,body⟩
      rcases List.mem_append.mp mem with source | other
      · obtain ⟨orig,inside,rfl⟩ := List.mem_map.mp source
        exact ⟨orig,inside,injective relation,θ,input,output,fun g hg =>
          (goals g θ).mp (body _ (List.mem_map_of_mem hg))⟩
      · exact (fresh c other rel relation).elim
    · rintro ⟨c,mem,relation,θ,input,output,body⟩
      refine ⟨f.clause c,List.mem_append_left _ (List.mem_map_of_mem mem),congrArg f.defined relation,θ,input,output,?_⟩
      rintro _ hg
      obtain ⟨g,inside,rfl⟩ := List.mem_map.mp hg
      exact (goals g θ).mpr (body g inside)

theorem moves_iff (injective : Function.Injective f.defined) (fresh : Fresh f extra)
    (env : Agrees f R R') (moves : List ℕ) (x y : Expr) :
    Moves R' (P.map f.clause ++ extra) (moves.map f.defined) x y ↔ Moves R P moves x y := by
  constructor
  · rintro ⟨_,mem,n,proof⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    exact ⟨r,hr,n,(derivesAt_iff f P extra injective fresh env ..).mp proof⟩
  · rintro ⟨r,hr,n,proof⟩
    exact ⟨_,List.mem_map_of_mem hr,n,(derivesAt_iff f P extra injective fresh env ..).mpr proof⟩

theorem rowPath_iff (injective : Function.Injective f.defined) (fresh : Fresh f extra)
    (env : Agrees f R R') (moves : List ℕ) (x : Expr) (word : List Expr) (y : Expr) :
    DemandCommitTraces.RowPath R' (P.map f.clause ++ extra) (moves.map f.defined) x word y ↔
      DemandCommitTraces.RowPath R P moves x word y := by
  have edges : (fun z a b => Moves R' (P.map f.clause ++ extra) (moves.map f.defined) a b ∧ b = z) =
      fun z a b => Moves R P moves a b ∧ b = z := by
    funext z a b; exact propext (and_congr (moves_iff f P extra injective fresh env moves a b) Iff.rfl)
  unfold DemandCommitTraces.RowPath
  rw [edges]

theorem goal_unknowns (g : Goal) : goalUnknowns (f.goal g) = goalUnknowns g := by cases g <;> rfl
theorem goal_inputs (g : Goal) : goalInputs (f.goal g) = goalInputs g := by cases g <;> rfl

theorem boundAt_map (c : Clause) (passed : ℕ) : boundAt (f.clause c) passed = boundAt c passed := by
  simp [boundAt,Names.clause,← List.map_take,List.flatMap_map,goal_unknowns]

theorem modedCheck_map (c : Clause) : modedCheck (f.clause c) = modedCheck c := by
  unfold modedCheck
  have len : (f.clause c).body.length = c.body.length := List.length_map f.goal
  rw [len]
  congr 1
  · apply List.all_congr rfl
    intro i
    change (match (c.body.map f.goal)[i]? with
      | some g => (goalInputs g).all (fun x => (boundAt (f.clause c) i).contains x)
      | none => true) = _
    rw [List.getElem?_map,boundAt_map]
    cases h : c.body[i]? <;> simp [goal_inputs]
  · change (unknowns c.output).all (fun x => (boundAt (f.clause c) c.body.length).contains x) = _
    rw [boundAt_map]

theorem moded_map (c : Clause) (h : Moded c) : Moded (f.clause c) := by
  refine ⟨?_,?_⟩
  · intro i g found x inside
    change (c.body.map f.goal)[i]? = some g at found
    rw [List.getElem?_map] at found
    cases hg : c.body[i]? with
    | none => simp [hg] at found
    | some old =>
      have eq : f.goal old = g := by simpa [hg] using found
      subst g
      rw [boundAt_map]
      exact h.1 i old hg x ((goal_inputs f old) ▸ inside)
  · simpa only [Names.clause,List.length_map] using
      (show ∀ x ∈ unknowns c.output, x ∈ boundAt (f.clause c) c.body.length from
        by rw [boundAt_map]; exact h.2)

theorem program_moded (sourceMode : ∀ c ∈ P, Moded c) (extraMode : ∀ c ∈ extra, Moded c) :
    ∀ c ∈ P.map f.clause ++ extra, Moded c := by
  intro c inside
  rcases List.mem_append.mp inside with left | right
  · obtain ⟨old,mem,rfl⟩ := List.mem_map.mp left
    exact moded_map f old (sourceMode old mem)
  · exact extraMode c right

/-- The observable word is the list of committed rows, with all internal
demand firings silent. Source and target may use different physical objects. -/
theorem physical_word_iff {O O' : Type} [DecidableEq O] [Infinite O] [DecidableEq O'] [Infinite O']
    (injective : Function.Injective f.defined) (fresh : Fresh f extra) (env : Agrees f R R')
    (sourceMode : ∀ c ∈ P, Moded c) (extraMode : ∀ c ∈ extra, Moded c)
    (moves : List ℕ) (x y : Expr) (word : List Expr)
    {s : SState O} {s' : SState O'} {b b' : Multiset Expr}
    (read : ReadsBag s b) (atRow : AtRow R P x b)
    (read' : ReadsBag s' b') (atRow' : AtRow R' (P.map f.clause ++ extra) x b') :
    (∃ finish t, DemandCommitTraces.Occurrences.Observed R' (P.map f.clause ++ extra) (moves.map f.defined)
      s' word finish ∧ ReadsBag finish t ∧ AtRow R' (P.map f.clause ++ extra) y t) ↔
    ∃ finish t, DemandCommitTraces.Occurrences.Observed R P moves s word finish ∧ ReadsBag finish t ∧ AtRow R P y t := by
  exact (DemandCommitTraces.Occurrences.trace_iff (program_moded f P extra sourceMode extraMode) read' atRow' word y).symm.trans
    ((rowPath_iff f P extra injective fresh env moves x word y).trans
      (DemandCommitTraces.Occurrences.trace_iff sourceMode read atRow word y))

namespace Controls
def identityFact (r : Nat) : Clause := ⟨r,.var 0,.var 0,[]⟩
def noneProvided : Relations := fun _ _ _ => False
def collapsed : Names := ⟨fun _ => 0,id⟩

/-- Merging two defined names admits an answer to a formerly empty predicate. -/
theorem alias_creates_an_answer (x : Expr) :
    DerivesAt noneProvided ([identityFact 0].map collapsed.clause) 1 (collapsed.defined 1) x x ∧
    ¬ Derives noneProvided [identityFact 0] 1 x x := by
  constructor
  · exact ⟨_,List.mem_cons_self,rfl,fun _ => x,rfl,rfl,by simp [collapsed,Names.clause,identityFact]⟩
  · rintro ⟨n,h⟩
    cases n with
    | zero => exact h
    | succ n =>
      obtain ⟨c,mem,rel,_⟩ := h
      obtain rfl := List.mem_singleton.mp mem
      exact Nat.zero_ne_one rel

/-- Exact answer transport uniformly over all programs already forces
injectivity on defined names, even with no provider facts and no additions. -/
theorem uniform_exactness_iff (f : Names) :
    (∀ (P : List Clause) (n r : Nat) (x y : Expr),
      DerivesAt noneProvided (P.map f.clause) n (f.defined r) x y ↔ DerivesAt noneProvided P n r x y) ↔
    Function.Injective f.defined := by
  constructor
  · intro every a b same
    have answer : DerivesAt noneProvided ([identityFact a].map f.clause) 1 (f.defined b) (.sym 0) (.sym 0) :=
      ⟨_,List.mem_cons_self,same,fun _ => .sym 0,rfl,rfl,by simp [Names.clause,identityFact]⟩
    obtain ⟨c,mem,rel,_⟩ := (every _ _ _ _ _).mp answer
    obtain rfl := List.mem_singleton.mp mem
    exact rel
  · intro inj P n r x y
    simpa using derivesAt_iff f P [] inj (by intro c h; cases h)
      (R := noneProvided) (R' := noneProvided) (fun _ _ _ => Iff.rfl) n r x y

end Controls
end Mettapedia.GSLT.Compilation.DemandNameTransport
