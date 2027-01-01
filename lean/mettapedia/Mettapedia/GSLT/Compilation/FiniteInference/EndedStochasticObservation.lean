module

public import Mettapedia.GSLT.Compilation.FiniteInference.RegularObservationLaw
public import Mettapedia.GSLT.Compilation.CommittedStopping

/-! # Finite-word observations of a subprocess that can terminate

State zero in the enlarged alphabet is a cemetery. A live state's missing
row mass goes there, and it is absorbing. A finite observation consists
of the initial live letter and later live arrivals up to termination.
The cemetery cannot supply an ordinary letter to the query.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.FiniteInference.EndedStochasticObservation
open Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.Hypercube
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel (markovSequenceMeasure)
open ExactFirstPassage (Table Stochastic Represents realRows)
open ObserverPathMeasure (wordAt)
open scoped BigOperators Matrix ENNReal
variable {n m : Nat}

/-- Rational subprobability rows include the identically zero terminal row. -/
def Substochastic (a : Table n) : Prop := ∀ x, (∀ y, 0 ≤ a x y) ∧ ∑ y, a x y ≤ 1

def complete (a : Table n) : Table (n+1) :=
  Fin.cases (Fin.cases 1 (fun _ => 0)) (fun x => Fin.cases (1 - ∑ y, a x y) (a x))

theorem live_step (a : Table n) (x y : Fin n) : complete a x.succ y.succ = a x y := rfl
theorem end_probability (a : Table n) (x : Fin n) : complete a x.succ 0 = 1 - ∑ y, a x y := rfl
theorem absorbed (a : Table n) : complete a 0 0 = 1 ∧ ∀ x : Fin n, complete a 0 x.succ = 0 := ⟨rfl,fun _ => rfl⟩

theorem row_total (a : Table n) (x : Fin (n+1)) : ∑ y, complete a x y = 1 := by
  induction x using Fin.cases with
  | zero => simp [complete,Fin.sum_univ_succ]
  | succ x => simp [Fin.sum_univ_succ,live_step,end_probability]

theorem stochastic_iff (a : Table n) : Stochastic (complete a) ↔ Substochastic a := by
  constructor
  · intro whole x
    exact ⟨fun y => (whole x.succ).1 y.succ,sub_nonneg.mp ((whole x.succ).1 0)⟩
  · intro small x
    refine ⟨?_,row_total a x⟩
    induction x using Fin.cases with
    | zero => intro y; exact Fin.cases (by decide : (0 : ℚ) ≤ 1) (fun _ => le_rfl) y
    | succ x => intro y; exact Fin.cases (sub_nonneg.mpr (small x).2) ((small x).1) y

theorem terminal_row (a : Table n) (x : Fin n) (terminal : ∀ y, a x y = 0) :
    complete a x.succ 0 = 1 ∧ ∀ y : Fin n, complete a x.succ y.succ = 0 := by
  simp [end_probability,live_step,terminal]

/-- The monitor's extra, rejecting state remembers that ordinary input
has ended, even on an arbitrary word supplied to the automaton. -/
def advance (δ : Fin m → Fin n → Fin m) : Fin (m+1) → Fin (n+1) → Fin (m+1) :=
  Fin.cases (fun _ => 0) (fun q => Fin.cases 0 (fun y => (δ q y).succ))

def accepting (accept : Fin m → Bool) : Fin (m+1) → Bool := Fin.cases false accept

private theorem sink_fold (δ : Fin m → Fin n → Fin m) (letters : List (Fin (n+1))) :
    letters.foldl (advance δ) 0 = 0 := by
  induction letters with
  | nil => rfl
  | cons a rest ih => exact ih

private theorem live_fold (δ : Fin m → Fin n → Fin m) (q r : Fin m) (letters : List (Fin (n+1))) :
    letters.foldl (advance δ) q.succ = r.succ ↔
      ∃ w : List (Fin n), letters = w.map Fin.succ ∧ w.foldl δ q = r := by
  induction letters generalizing q with
  | nil =>
    constructor
    · intro h; exact ⟨[],rfl,Fin.succ_injective _ h⟩
    · rintro ⟨_ | ⟨_,_⟩,eq,ok⟩
      · exact congrArg Fin.succ ok
      · contradiction
  | cons z rest ih =>
    induction z using Fin.cases with
    | zero =>
      change rest.foldl (advance δ) 0 = r.succ ↔ _
      rw [sink_fold]
      constructor
      · intro h; exact (Fin.succ_ne_zero _ h.symm).elim
      · rintro ⟨_ | ⟨_,_⟩,eq,_⟩
        · cases eq
        · exact (Fin.succ_ne_zero _ (List.cons.inj eq).1.symm).elim
    | succ x =>
      change rest.foldl (advance δ) (δ q x).succ = r.succ ↔ _
      rw [ih]
      constructor
      · rintro ⟨w,rfl,last⟩
        exact ⟨x::w,rfl,last⟩
      · rintro ⟨_ | ⟨y,w⟩,eq,last⟩
        · cases eq
        · obtain ⟨same,rfl⟩ := List.cons.inj eq
          obtain rfl := Fin.succ_injective _ same
          exact ⟨w,rfl,last⟩

theorem accepted_fold (δ : Fin m → Fin n → Fin m) (q : Fin m) (accept : Fin m → Bool)
    (letters : List (Fin (n+1))) :
    accepting accept (letters.foldl (advance δ) q.succ) = true ↔
      ∃ w : List (Fin n), letters = w.map Fin.succ ∧ accept (w.foldl δ q) = true := by
  constructor
  · intro yes
    have shape : ∃ r, letters.foldl (advance δ) q.succ = Fin.succ r := by
      generalize eq : letters.foldl (advance δ) q.succ = z at yes ⊢
      induction z using Fin.cases with
      | zero => contradiction
      | succ r => exact ⟨r,rfl⟩
    obtain ⟨r,hr⟩ := shape
    obtain ⟨w,all,last⟩ := (live_fold δ q r letters).mp hr
    rw [hr] at yes
    exact ⟨w,all,last ▸ yes⟩
  · rintro ⟨w,all,yes⟩
    rw [(live_fold δ q (w.foldl δ q) letters).mpr ⟨w,all,rfl⟩]
    exact yes

def LiveHit (δ : Fin m → Fin n → Fin m) (q : Fin m) (accept : Fin m → Bool) (raw : Nat → Fin (n+1)) : Prop :=
  ∃ (t : Nat) (w : List (Fin n)), wordAt raw (t+1) = w.map Fin.succ ∧ accept (w.foldl δ q) = true

def compile? (a : Table n) (δ : Fin m → Fin n → Fin m) (q : Fin m) (s : Fin n) (accept : Fin m → Bool) :=
  RegularFirstPassage.compile? (complete a) (advance δ) q.succ s.succ (accepting accept)

theorem accepts_iff (a : Table n) (δ : Fin m → Fin n → Fin m) (q : Fin m) (s : Fin n) (accept : Fin m → Bool) :
    (compile? a δ q s accept).isSome = true ↔ Substochastic a :=
  (RegularFirstPassage.accepts_iff ..).trans (stochastic_iff a)

/-- Exact arithmetic for a regular prefix observed before the cemetery.
The starting state itself is the first letter at time zero. -/
theorem compiled (a : Table n) (small : Substochastic a) (δ : Fin m → Fin n → Fin m) (q : Fin m) (s : Fin n) (accept : Fin m → Bool) :
    ∃ program, compile? a δ q s accept = some program ∧ ∀ v : ℚ,
      Relation.ReflTransGen Transform.Firing {Transform.Fact.running program []} {.answer (.value v)} ↔
      (v : ℝ) = (markovSequenceMeasure (FirstPassagePathLaw.model (realRows (complete a) ((stochastic_iff a).mpr small)) s.succ)
        {w | LiveHit δ q accept w}).toReal := by
  let K := realRows (complete a) ((stochastic_iff a).mpr small)
  have law := RegularObservationLaw.compiled (complete a) K (fun _ _ => rfl) (advance δ) q.succ s.succ (accepting accept)
  have event : {raw | ∃ t, accepting accept ((wordAt raw (t+1)).foldl (advance δ) q.succ) = true} =
      {raw | LiveHit δ q accept raw} := Set.ext fun _ => exists_congr (fun _ => accepted_fold ..)
  rw [event] at law
  exact law

/-- A DFA reads only the projected live observations of the substochastic
process. Acceptance at the empty word is outside this initial-letter query. -/
theorem dfa {A : Type} (a : Table n) (small : Substochastic a) (monitor : DFA A (Fin m))
    [DecidablePred (· ∈ monitor.accept)] (read : Fin n → A) (s : Fin n) :
    ∃ program, compile? a (fun q x => monitor.step q (read x)) monitor.start s (fun q => decide (q ∈ monitor.accept)) = some program ∧
      ∀ v : ℚ, Relation.ReflTransGen Transform.Firing {Transform.Fact.running program []} {.answer (.value v)} ↔
        (v : ℝ) = (markovSequenceMeasure (FirstPassagePathLaw.model (realRows (complete a) ((stochastic_iff a).mpr small)) s.succ)
          {raw | ∃ (t : Nat) (w : List (Fin n)), wordAt raw (t+1) = w.map Fin.succ ∧ w.map read ∈ monitor.accepts}).toReal := by
  have labels (w : List (Fin n)) (q : Fin m) :
      w.foldl (fun q x => monitor.step q (read x)) q = monitor.evalFrom q (w.map read) := by
    induction w generalizing q with
    | nil => rfl
    | cons _ _ ih => exact ih _
  simpa only [LiveHit,labels,decide_eq_true_eq,DFA.mem_accepts,DFA.eval] using
    compiled a small (fun q x => monitor.step q (read x)) monitor.start s (fun q => decide (q ∈ monitor.accept))

section Support
open MeasureTheory
open RectangularPathLaw.Stream (cylinder)
variable (a : Table n) (small : Substochastic a) (s : Fin n)

noncomputable abbrev sourceLaw :=
  markovSequenceMeasure (FirstPassagePathLaw.model (realRows (complete a) ((stochastic_iff a).mpr small)) s.succ)

private theorem extend_live (past : List (Fin n)) (x y : Fin n) :
    sourceLaw a small s (cylinder (((past++[x])++[y]).map Fin.succ)) =
      sourceLaw a small s (cylinder ((past++[x]).map Fin.succ)) * ENNReal.ofReal (a x y) := by
  let K := realRows (complete a) ((stochastic_iff a).mpr small)
  let h := MarkovObserverProduct.homogeneous K s.succ
  rw [sourceLaw,← MarkovObserverProduct.chain_law]
  have mass : (K x.succ).1 y.succ = (a x y : ℝ) := rfl
  simpa only [h,List.map_append,List.map_cons,List.map_nil,MarkovObserverProduct.homogeneous_snoc,mass] using
    RectangularPathLaw.Stream.extend h ((past++[x]).map Fin.succ) y.succ

private theorem live_chain (past : List (Fin n)) (x : Fin n) (rest : List (Fin n)) :
    0 < sourceLaw a small s (cylinder (((past++[x])++rest).map Fin.succ)) ↔
    0 < sourceLaw a small s (cylinder ((past++[x]).map Fin.succ)) ∧ (x::rest).IsChain (fun i j => 0 < a i j) := by
  induction rest generalizing x past with
  | nil => simp
  | cons y tail ih =>
    rw [show (past++[x])++y::tail = (((past++[x])++[y])++tail) by simp,
      ih,extend_live,ENNReal.mul_pos_iff,ENNReal.ofReal_pos,Rat.cast_pos,List.isChain_cons_cons,and_assoc]

private theorem first_positive (x : Fin n) :
    0 < sourceLaw a small s (cylinder [x.succ]) ↔ x = s := by
  let K := realRows (complete a) ((stochastic_iff a).mpr small)
  let h := MarkovObserverProduct.homogeneous K s.succ
  have tick := RectangularPathLaw.Stream.extend h [] x.succ
  rw [sourceLaw,← MarkovObserverProduct.chain_law]
  change 0 < RectangularPathLaw.Stream.law h (cylinder [x.succ]) ↔ x = s
  rw [show [x.succ] = [] ++ [x.succ] by rfl,tick]
  by_cases eq : x = s
  · simp [h,RectangularPathLaw.Stream.cylinder_nil,eq]
  · simp [h,RectangularPathLaw.Stream.cylinder_nil,eq]

/-- Strict positivity characterizes a finite path in the original live
support graph. Its endpoint may have an empty successor row. -/
theorem positive_iff (δ : Fin m → Fin n → Fin m) (q : Fin m) (accept : Fin m → Bool) :
    0 < sourceLaw a small s {raw | LiveHit δ q accept raw} ↔
      ∃ rest : List (Fin n), (s::rest).IsChain (fun i j => 0 < a i j) ∧ accept ((s::rest).foldl δ q) = true := by
  let W := {w : List (Fin n) // w ≠ [] ∧ accept (w.foldl δ q) = true}
  have unionEq : {raw | LiveHit δ q accept raw} = ⋃ w : W, cylinder (w.val.map Fin.succ) := by
    ext raw
    constructor
    · rintro ⟨t,w,eq,ok⟩
      have len : t+1 = w.length := by simpa using congrArg List.length eq
      have nz : w ≠ [] := by rintro rfl; simp at len
      refine Set.mem_iUnion.mpr ⟨⟨w,nz,ok⟩,(ObserverPathMeasure.cylinder_prefix ..).mpr ?_⟩
      simpa [len.symm] using eq
    · intro inside
      obtain ⟨⟨w,nz,ok⟩,mem⟩ := Set.mem_iUnion.mp inside
      cases w with
      | nil => contradiction
      | cons x tail => exact ⟨tail.length,x::tail,by simpa using (ObserverPathMeasure.cylinder_prefix ..).mp mem,ok⟩
  rw [unionEq]
  constructor
  · intro pos
    obtain ⟨⟨w,nz,ok⟩,hit⟩ := exists_measure_pos_of_not_measure_iUnion_null pos.ne'
    cases w with
    | nil => contradiction
    | cons x tail =>
      obtain ⟨first,chain⟩ := (live_chain a small s [] x tail).mp hit
      obtain rfl := (first_positive a small s x).mp first
      exact ⟨tail,chain,ok⟩
  · rintro ⟨tail,chain,ok⟩
    let w : W := ⟨s::tail,by simp,ok⟩
    have hit := (live_chain a small s [] s tail).mpr ⟨(first_positive a small s s).mpr rfl,chain⟩
    exact hit.trans_le (measure_mono (Set.subset_iUnion (fun u : W => cylinder (u.val.map Fin.succ)) w))

end Support

section Physical
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Relations)
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open Uniform.DemandTransformation
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open CompiledMoveObservations (reading)
open StoppingMonitor (letters)
variable {A O : Type} [DecidableEq O] [Infinite O]

private theorem chain_trace {X : Type} (edge : X → X → Prop) (x : X) (tail : List X) :
    (x::tail).IsChain edge ↔ ∃ y, ComputationQuotient.Split.Trace (fun l a b => edge a b ∧ b = l) x tail y := by
  induction tail generalizing x with
  | nil => exact ⟨fun _ => ⟨_,.nil x⟩,fun _ => .singleton x⟩
  | cons start rest ih =>
    rw [List.isChain_cons_cons,ih]
    constructor
    · rintro ⟨one,t,run⟩
      exact ⟨t,.cons ⟨one,rfl⟩ run⟩
    · rintro ⟨t,trace⟩
      cases trace with
      | cons first later => obtain ⟨edge,rfl⟩ := first; exact ⟨edge,t,later⟩

private theorem source_acceptance (a : Table n) (read : Fin n → A) (monitor : DFA A (Fin m)) (s : Fin n) :
    (∃ tail : List (Fin n), (s::tail).IsChain (fun i j => 0 < a i j) ∧ (s::tail).map read ∈ monitor.accepts) ↔
    CommittedStopping.sourceAccepts (fun i j => 0 < a i j) read monitor s := by
  let edge := fun i j => 0 < a i j
  have traces (tail : List (Fin n)) :
      (s::tail).IsChain edge ↔ ∃ (t : Fin n) (p : IndexedOperational.ExecutionPath (equalityGSLT _ edge) s t),
        letters (reading edge id) p = tail := by
    rw [chain_trace]
    exact exists_congr (fun y => CompiledMoveObservations.records edge id s y tail)
  refine Iff.trans ?_ (StoppingMonitor.stopped_iff (reading edge read) monitor s).symm
  constructor
  · rintro ⟨tail,chain,found⟩
    obtain ⟨t,p,rfl⟩ := (traces tail).mp chain
    refine ⟨t,p,?_⟩
    change read s :: letters (reading edge read) p ∈ monitor.accepts
    have eq : (letters (reading edge id) p).map read = letters (reading edge read) p :=
      CompiledMoveObservations.map_letters edge id read p
    rw [← eq]
    exact found
  · rintro ⟨t,p,found⟩
    refine ⟨letters (reading edge id) p,(traces _).mpr ⟨t,p,rfl⟩,?_⟩
    change read s :: (letters (reading edge id) p).map read ∈ monitor.accepts
    have eq : (letters (reading edge id) p).map read = letters (reading edge read) p :=
      CompiledMoveObservations.map_letters edge id read p
    rw [eq]
    exact found

/-- Positive mass of a finite live-prefix query equals existence of
an accepting execution of the installed physical rules. Exact move
coverage only concerns positive live-to-live entries of the subtable. -/
theorem physical_positive_iff {R : Relations} {p : List Clause} {moves : List Nat} (moded : ∀ c ∈ p, Moded c)
    (a : Table n) (small : Substochastic a) (s : Fin n) (encode : Fin n → Expr)
    (covers : ∀ x out, Moves R p moves (encode x) out ↔ ∃ y, out = encode y ∧ 0 < a x y)
    (read : Expr → A) (monitor : DFA A (Fin m)) [DecidablePred (· ∈ monitor.accept)]
    (physical : SState O) {b : Multiset Expr} (view : ReadsBag physical b) (row : AtRow R p (encode s) b) :
    0 < sourceLaw a small s {raw | ∃ (t : Nat) (w : List (Fin n)),
      wordAt raw (t+1) = w.map Fin.succ ∧ w.map (read ∘ encode) ∈ monitor.accepts} ↔
      CommittedStopping.physicalAccepts R p moves physical (encode s) read monitor := by
  let δ (q : Fin m) (x : Fin n) := monitor.step q (read (encode x))
  let accept (q : Fin m) := decide (q ∈ monitor.accept)
  have evalWord (w : List (Fin n)) (q : Fin m) : w.foldl δ q = monitor.evalFrom q (w.map (read ∘ encode)) := by
    induction w generalizing q with
    | nil => rfl
    | cons x rest ih => exact ih _
  have positive := positive_iff a small s δ monitor.start accept
  have live : 0 < sourceLaw a small s {raw | ∃ (t : Nat) (w : List (Fin n)),
      wordAt raw (t+1) = w.map Fin.succ ∧ w.map (read ∘ encode) ∈ monitor.accepts} ↔
      ∃ rest : List (Fin n), (s::rest).IsChain (fun i j => 0 < a i j) ∧ (s::rest).map (read ∘ encode) ∈ monitor.accepts := by
    simpa only [DFA.mem_accepts,DFA.eval,LiveHit,evalWord,accept,decide_eq_true_eq] using positive
  exact live.trans ((source_acceptance a _ monitor s).trans
    ((CommittedStopping.monitor_iff _ encode covers read monitor s b row).symm.trans
      (CommittedStopping.physical_iff moded view row read monitor).symm))

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open Mettapedia.GSLT.Compilation.Uniform
open CompiledMoveObservations.Language (row)

/-- Public object compilation and the substochastic observer compiler
agree on existence of an accepted physical prefix, including in regions
whose object graph has true deadlocks. No cemetery move is installed. -/
theorem compiled_physical {env : RelationEnv} {authored canonical : LanguageDef.Source} {type : TypeExpr} {supply : List String}
    (verified : CompiledGSLT.RunsAsSortedGSLT env authored canonical type supply)
    (bound : List TypeExpr) (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (code : Fin n → ObjectTerm canonical bound type) (a : Table n) (small : Substochastic a)
    (covers : ∀ x v, TypedEquations.ObjectMove env canonical bound type (code x) v ↔ ∃ y, 0 < a x y ∧ code y = v)
    (read : Expr → A) (monitor : DFA A (Fin m)) [DecidablePred (· ∈ monitor.accept)] (s : Fin n) :
    ∃ program arithmetic, EquationRules.compile authored supply = .ok (runRules program EquationRules.moves) ∧
      compile? a (fun q x => monitor.step q (read (row canonical bound type (code x)))) monitor.start s
        (fun q => decide (q ∈ monitor.accept)) = some arithmetic ∧
      ∀ (physical : SState O), ReadsBag physical {current (row canonical bound type (code s))} → ∀ v : ℚ,
        Relation.ReflTransGen Transform.Firing {Transform.Fact.running arithmetic []} {.answer (.value v)} →
        (0 < v ↔ CommittedStopping.physicalAccepts (DemandRules.premiseRelations env canonical)
          program EquationRules.moves physical (row canonical bound type (code s)) read monitor) := by
  obtain ⟨p,clauses,out,sem⟩ := verified
  let encode (x : Fin n) := row canonical bound type (code x)
  obtain ⟨ar,created,number⟩ := dfa a small monitor (read ∘ encode) s
  refine ⟨p,ar,out,created,?_⟩
  intro physical represented v run
  have exactMoves (x : Fin n) (z : Expr) : Moves (DemandRules.premiseRelations env canonical) p EquationRules.moves (encode x) z ↔
      ∃ y, z = encode y ∧ 0 < a x y := by
    refine ((sem legal).1 (code x) z).trans ?_
    constructor
    · rintro ⟨obj,same,move⟩
      obtain ⟨y,pos,rfl⟩ := (covers x _).mp move
      exact ⟨y,same,pos⟩
    · rintro ⟨y,rfl,pos⟩
      exact ⟨code y,rfl,(covers x _).mpr ⟨y,pos,rfl⟩⟩
  rw [← Rat.cast_pos (K := ℝ),(number v).mp run,ENNReal.toReal_pos_iff,and_iff_left (MeasureTheory.measure_lt_top _ _)]
  exact physical_positive_iff (EquationRules.clausesOf_spec clauses).2.2.2 a small s encode exactMoves read monitor
    physical represented (CommittedStopping.initialized ..)

end Physical

namespace Controls

/-- There is one live letter. Each step repeats it with weight r, and
the remaining mass terminates the observed word. -/
def oneLetter (r : ℚ) : Table 1 := fun _ _ => r
def count (q : Fin 3) (_ : Fin 1) : Fin 3 := if q = 0 then 1 else 2
def threshold (n : Fin 3) (q : Fin 3) := decide (n ≤ q)

def score (r : ℚ) (n : Fin 3) :=
  let a := RegularFirstPassage.table (complete (oneLetter r)) (advance count)
  let test := RegularFirstPassage.goal (n := 2) (accepting (threshold n))
  let first := RegularFirstPassage.start (advance count) (Fin.succ (0 : Fin 3)) (Fin.succ (0 : Fin 1))
  (GaussianFirstPassage.answer? a test).map (fun v => v.get first)

set_option maxRecDepth 8192 in
/-- One live state is already observed at a true terminal. The probability
of a second letter is zero there, one half under half termination, and one
under the untagged convention of repeating the live state forever. -/
theorem repeated_letter :
    score 0 1 = some 1 ∧ score 0 2 = some 0 ∧ score (1/2) 2 = some (1/2) ∧ score 1 2 = some 1 := by decide +kernel

theorem admissible (r : ℚ) : Substochastic (oneLetter r) ↔ 0 ≤ r ∧ r ≤ 1 := by
  simp [Substochastic,oneLetter]

/-- Every score above is achieved by the actual emitted arithmetic code. -/
theorem emitted (r : ℚ) (valid : 0 ≤ r ∧ r ≤ 1) (n : Fin 3) (v : ℚ) (found : score r n = some v) :
    ∃ code, compile? (oneLetter r) count 0 0 (threshold n) = some code ∧
      Relation.ReflTransGen Transform.Firing {Transform.Fact.running code []} {.answer (.value v)} := by
  have whole := (stochastic_iff _).mpr ((admissible r).mpr valid)
  let first := RegularFirstPassage.start (advance count) (Fin.succ (0 : Fin 3)) (Fin.succ (0 : Fin 1))
  let test := RegularFirstPassage.goal (n := 2) (accepting (threshold n))
  let a := RegularFirstPassage.table (complete (oneLetter r)) (advance count)
  refine ⟨Instruction.compile (ExactFirstPassage.request a test first),?_,?_⟩
  · simp [compile?,RegularFirstPassage.compile?,ExactFirstPassage.compile?,RegularFirstPassage.stochastic _ _ whole,a,test,first]
  · exact (GaussianFirstPassage.agrees_transform _ _ (RegularFirstPassage.stochastic _ _ whole) _ v).mp found

theorem rejects :
    (compile? (oneLetter (-1/2)) count 0 0 (threshold 2)).isSome = false ∧
    (compile? (oneLetter (3/2)) count 0 0 (threshold 2)).isSome = false := by
  constructor <;> apply Bool.eq_false_iff.mpr <;> intro ok <;> rw [accepts_iff,admissible] at ok <;> norm_num at ok

end Controls
end Mettapedia.GSLT.Compilation.FiniteInference.EndedStochasticObservation
