module

public import Mettapedia.GSLT.Compilation.ProductiveCommitStreams
public import Mettapedia.GSLT.Compilation.FiniteTemporalEnds
public import Mettapedia.GSLT.Compilation.TemporalPrefixVerdicts

/-! # Finite terminal and productive infinite executions of the installed rules

A finite observation includes its initial row and ends at a physical state
from which no finite continuation can commit. Silent firings can remain
enabled. Infinite observations come from the single firing runs of
`ProductiveCommitStreams.PhysicalWord`.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.MaximalCommitExecutions

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Relations)
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open Uniform.DemandTransformation
open DemandCommitTraces.Occurrences (Observed)
open FiniteTemporalEnds (Execution)
open Mettapedia.Logic.FutureLTL (Formula Holds)

variable {X O P : Type} [DecidableEq O] {R : Relations} {p : List Clause} {moves : List Nat}

/-- Allow arbitrary silent firings before and after the proposed next commit. -/
def NoNext (R : Relations) (p : List Clause) (moves : List Nat) (s : SState O) : Prop :=
  ¬ ∃ (out : Expr) (t : SState O), Observed R p moves s [out] t

theorem noNext_iff [Infinite O] (moded : ∀ c ∈ p, Moded c) {s : SState O} {b : Multiset Expr}
    {x : Expr} (reads : ReadsBag s b) (row : AtRow R p x b) :
    NoNext R p moves s ↔ ¬∃ out, Moves R p moves x out := by
  apply not_congr
  constructor
  · rintro ⟨out,t,physical⟩
    obtain ⟨_,word,_⟩ := DemandCommitTraces.Occurrences.read_observed moded reads row physical
    obtain ⟨_,path,_⟩ := DemandCommitTraces.read_word row word
    cases path with
    | cons head _ => exact ⟨_,head.1⟩
  · rintro ⟨y,move⟩
    obtain ⟨t,_,seen,_,_⟩ := (DemandCommitTraces.Occurrences.trace_iff moded reads row [y] y).mp
      (.cons ⟨move,rfl⟩ (.nil _))
    exact ⟨y,t,seen⟩

def Physical (R : Relations) (p : List Clause) (moves : List Nat) (start : SState O)
    (initial : Expr) : Execution Expr → Prop
  | .finite n w => w 0 = initial ∧ ∃ t,
      Observed R p moves start (List.ofFn (fun i : Fin n => w i.succ)) t ∧ NoNext R p moves t
  | .infinite w => ProductiveCommitStreams.PhysicalWord R p moves start initial w

def Source (step : X → X → Prop) (s : X) : Execution X → Prop
  | .finite n q => q 0 = s ∧ (∀ i : Fin n, step (q i.castSucc) (q i.succ)) ∧ ¬∃ y, step (q (Fin.last n)) y
  | .infinite q => q 0 = s ∧ ∀ i, step (q i) (q (i+1))

def image {A B : Type} (encode : A → B) : Execution A → Execution B
  | .finite n q => .finite n (encode ∘ q)
  | .infinite q => .infinite (encode ∘ q)

private theorem trace_positions {S L : Type} (step : L → S → S → Prop) {n : Nat}
    (ls : Fin n → L) (x y : S) :
    ComputationQuotient.Split.Trace step x (List.ofFn ls) y ↔ ∃ q : Fin (n+1) → S, q 0 = x ∧ q (Fin.last n) = y ∧
      ∀ i : Fin n, step (ls i) (q i.castSucc) (q i.succ) := by
  induction n generalizing x with
  | zero =>
    simp only [List.ofFn_zero]
    constructor
    · intro trace
      cases trace
      exact ⟨fun _ => y,rfl,rfl,fun i => i.elim0⟩
    · rintro ⟨q,rfl,rfl,_⟩
      exact .nil _
  | succ n ih =>
    rw [List.ofFn_succ]
    constructor
    · intro trace
      cases trace with
      | cons head tail =>
        obtain ⟨q,rfl,last,steps⟩ := (ih (fun i => ls i.succ) _).mp tail
        refine ⟨Fin.cons x q,rfl,last,?_⟩
        intro i
        exact Fin.cases head (fun j => steps j) i
    · rintro ⟨q,rfl,last,steps⟩
      exact .cons (steps 0) ((ih _ _).mpr ⟨fun i => q i.succ,rfl,last,fun i => steps i.succ⟩)

private theorem finite_iff [Infinite O] (moded : ∀ c ∈ p, Moded c)
    (step : X → X → Prop) (encode : X → Expr)
    (movesExact : ∀ s out, Moves R p moves (encode s) out ↔ ∃ t, out = encode t ∧ step s t)
    (s : X) (physical : SState O) {b : Multiset Expr} (reads : ReadsBag physical b)
    (start : AtRow R p (encode s) b) {n : Nat} (w : Fin (n+1) → Expr) :
    Physical R p moves physical (encode s) (.finite n w) ↔
      ∃ q : Fin (n+1) → X, Source step s (.finite n q) ∧ ∀ i, encode (q i) = w i := by
  let labels (i : Fin n) := w i.succ
  have readback := CompiledMoveObservations.readback step _ encode movesExact s (List.ofFn labels)
  have dead (t : X) : (¬ ∃ out, Moves R p moves (encode t) out) ↔ ¬∃ y, step t y := by
    apply not_congr
    constructor
    · rintro ⟨out,m⟩
      obtain ⟨y,_,e⟩ := (movesExact t _).mp m
      exact ⟨y,e⟩
    · rintro ⟨y,e⟩
      exact ⟨_,(movesExact t _).mpr ⟨y,rfl,e⟩⟩
  constructor
  · rintro ⟨first,finish,events,done⟩
    obtain ⟨bag,word,view⟩ := DemandCommitTraces.Occurrences.read_observed moded reads start events
    obtain ⟨out,trace,row⟩ := DemandCommitTraces.read_word start word
    obtain ⟨t,decoded,rfl⟩ := (readback out).mp trace
    obtain ⟨q,q0,qn,edges⟩ := (trace_positions (fun l x y => step x y ∧ encode y = l) labels s t).mp decoded
    refine ⟨q,⟨q0,fun i => (edges i).1,qn ▸ (dead t).mp ((noNext_iff moded view row).mp done)⟩,?_⟩
    exact Fin.cases (q0 ▸ first.symm) (fun i => (edges i).2)
  · rintro ⟨q,⟨q0,edges,done⟩,same⟩
    have sourceTrace := (trace_positions (fun l x y => step x y ∧ encode y = l) labels s (q (Fin.last n))).mpr
      ⟨q,q0,rfl,fun i => ⟨edges i,same i.succ⟩⟩
    have rows := (readback _).mpr ⟨_,sourceTrace,rfl⟩
    obtain ⟨t,_,events,view,last⟩ := (DemandCommitTraces.Occurrences.trace_iff moded reads start _ _).mp rows
    exact ⟨(same 0).symm.trans (congrArg encode q0),t,events,(noNext_iff moded view last).mpr ((dead _).mpr done)⟩

/-- Exact maximal observation words, including finite deadlock. Multiple
source objects may have the same encoding. -/
theorem executions_iff [Infinite O] (moded : ∀ c ∈ p, Moded c) (step : X → X → Prop) (encode : X → Expr)
    (movesExact : ∀ s out, Moves R p moves (encode s) out ↔ ∃ t, out = encode t ∧ step s t)
    (s : X) (physical : SState O) {b : Multiset Expr} (reads : ReadsBag physical b)
    (start : AtRow R p (encode s) b) (word : Execution Expr) :
    Physical R p moves physical (encode s) word ↔ ∃ q : Execution X, Source step s q ∧ image encode q = word := by
  cases word with
  | finite n w =>
    rw [finite_iff moded step encode movesExact s physical reads start]
    constructor
    · rintro ⟨q,ok,labels⟩
      exact ⟨.finite n q,ok,congrArg (Execution.finite n) (funext labels)⟩
    · rintro ⟨(_ | _),ok,eq⟩
      · cases eq
        exact ⟨_,ok,fun _ => rfl⟩
      · cases eq
  | infinite w =>
    change ProductiveCommitStreams.PhysicalWord _ _ _ _ _ _ ↔ _
    rw [← ProductiveCommitStreams.committed_iff_physical,ProductiveCommitStreams.word_iff moded step encode movesExact s physical reads start]
    constructor
    · rintro ⟨q,init,legal,labels⟩
      exact ⟨.infinite q,⟨init,legal⟩,congrArg Execution.infinite (funext labels)⟩
    · rintro ⟨(_ | q),ok,eq⟩
      · cases eq
      · cases eq
        exact ⟨q,ok.1,ok.2,fun _ => rfl⟩

private theorem finite_image {A B : Type} (encode : A → B) (read : B → P → Bool) {n : Nat}
    (q : Fin n → A) (f : Formula P) (i : Fin n) :
    FiniteTemporalEnds.FiniteHolds (fun x p => read (encode x) p) q f i ↔
    FiniteTemporalEnds.FiniteHolds read (encode ∘ q) f i := by
  induction f generalizing i with
  | top | atom => rfl
  | neg p ih => exact not_congr (ih _)
  | conj p q ih jh => exact and_congr (ih _) (jh _)
  | next p ih => exact exists_congr fun _ => ih _
  | untilF p q ih jh =>
    exact exists_congr fun j => and_congr_right fun _ => and_congr (jh j)
      (forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => ih k)

theorem satisfies_image {A B : Type} (encode : A → B) (read : B → P → Bool) (q : Execution A) (f : Formula P) :
    q.satisfies (fun x p => read (encode x) p) f ↔ (image encode q).satisfies read f := by
  cases q with
  | finite n path => exact finite_image encode read path f 0
  | infinite path => exact TemporalPrefixVerdicts.holds_map encode read path f 0

private theorem maximal_graph [DecidableEq X] (graph : X → Finset X) (s : X) (q : Execution X) :
    FiniteTemporalEnds.Maximal graph {s} q ↔ Source (fun x y => y ∈ graph x) s q := by
  cases q with
  | finite n path =>
    simp only [FiniteTemporalEnds.Maximal,Source,Finset.mem_singleton]
    exact and_congr_right fun _ => and_congr_right fun _ => Finset.not_nonempty_iff_eq_empty.symm
  | infinite path => simp [FiniteTemporalEnds.Maximal,Source]

/-- A finite object graph decides the two maximal-execution observations
of a physical program. The physical states and their silent transition
sets can be infinite. -/
def Answers [Fintype X] [DecidableEq X] [DecidableEq P] (graph : X → Finset X) (s : X) (encode : X → Expr)
    (read : Expr → P → Bool) (f : Formula P) (physical : Execution Expr → Prop) : Prop :=
  (FiniteTemporalEnds.may graph {s} (fun x p => read (encode x) p) f = true ↔
    ∃ w, physical w ∧ w.satisfies read f) ∧
  (FiniteTemporalEnds.must graph {s} (fun x p => read (encode x) p) f = true ↔
    ∀ w, physical w → w.satisfies read f)

theorem answers [Fintype X] [DecidableEq X] [DecidableEq P] [Infinite O] (moded : ∀ c ∈ p, Moded c)
    (graph : X → Finset X) (encode : X → Expr)
    (movesExact : ∀ x out, Moves R p moves (encode x) out ↔ ∃ y, out = encode y ∧ y ∈ graph x)
    (s : X) (physical : SState O) {b : Multiset Expr} (reads : ReadsBag physical b)
    (start : AtRow R p (encode s) b) (read : Expr → P → Bool) (f : Formula P) :
    Answers graph s encode read f (Physical R p moves physical (encode s)) := by
  have corr := executions_iff moded (fun x y => y ∈ graph x) encode movesExact s physical reads start
  constructor
  · rw [FiniteTemporalEnds.may_iff]
    constructor
    · rintro ⟨q,legal,hit⟩
      exact ⟨_,(corr _).mpr ⟨q,(maximal_graph ..).mp legal,rfl⟩,(satisfies_image ..).mp hit⟩
    · rintro ⟨w,legal,hit⟩
      obtain ⟨q,ok,rfl⟩ := (corr _).mp legal
      exact ⟨q,(maximal_graph ..).mpr ok,(satisfies_image ..).mpr hit⟩
  · rw [FiniteTemporalEnds.must_iff]
    constructor
    · intro all w real
      obtain ⟨q,ok,rfl⟩ := (corr _).mp real
      exact (satisfies_image ..).mp (all q ((maximal_graph ..).mpr ok))
    · intro all q ok
      exact (satisfies_image ..).mpr (all _ ((corr _).mpr ⟨q,(maximal_graph ..).mp ok,rfl⟩))

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open CompiledMoveObservations.Language (row objectSystem)
open Mettapedia.GSLT.Compilation.Uniform
open TemporalPrefixVerdicts (regionRows)

local instance (env : RelationEnv) (canonical : LanguageDef.Source) (bound : List TypeExpr) (type : TypeExpr) :
    DecidableEq (objectSystem env canonical bound type).Term :=
  inferInstanceAs (DecidableEq (ObjectTerm canonical bound type))

private theorem restricted_moves {S : GSLT} [DecidableEq S.Term] (D : Finset S.Term) (rows : S.Term → Finset S.Term)
    (closed : ∀ x ∈ D, rows x ⊆ D) (covers : ∀ x ∈ D, ∀ y, y ∈ rows x ↔ S.Step x y)
    (encode : S.Term → Expr) (exactMoves : ∀ x out, Moves R p moves (encode x) out ↔ ∃ y, out = encode y ∧ S.Step x y)
    (x : D) (out : Expr) :
    Moves R p moves (encode x.val) out ↔ ∃ y : D, out = encode y.val ∧ y ∈ regionRows D rows x := by
  rw [exactMoves]
  constructor
  · rintro ⟨y,rfl,step⟩
    have inside := (covers _ x.property _).mpr step
    exact ⟨⟨y,closed _ x.property inside⟩,rfl,Finset.mem_subtype.mpr inside⟩
  · rintro ⟨y,rfl,inside⟩
    exact ⟨y.val,rfl,(covers _ x.property _).mp (Finset.mem_subtype.mp inside)⟩

/-- The finite-end and productive-infinite query checking theorem at the
public compiler entry, specialized to any closed, exactly enumerated region. -/
theorem compiled [DecidableEq P] {env : RelationEnv} {authored canonical : LanguageDef.Source} {type : TypeExpr} {supply : List String}
    (verified : CompiledGSLT.RunsAsSortedGSLT env authored canonical type supply) :
    ∃ program, EquationRules.clausesOf canonical supply = .ok program ∧
      EquationRules.compile authored supply = .ok (runRules program EquationRules.moves) ∧
      ∀ (bound : List TypeExpr), bound ∈ collectionFreeContexts FreeTypeContext.empty →
      ∀ (D : Finset (ObjectTerm canonical bound type)) (rows : ObjectTerm canonical bound type → Finset (ObjectTerm canonical bound type)),
        (∀ x ∈ D, rows x ⊆ D) → (∀ x ∈ D, ∀ y, y ∈ rows x ↔ TypedEquations.ObjectMove env canonical bound type x y) →
        ∀ (s : D) (O : Type) [DecidableEq O] [Infinite O] (physical : SState O),
        ReadsBag physical {current (row canonical bound type s.val)} →
        ∀ (read : Expr → P → Bool) (f : Formula P),
          Answers (X := ↥D) (regionRows (S := objectSystem env canonical bound type) D rows) s (fun x => row canonical bound type x.val) read f
            (Physical (DemandRules.premiseRelations env canonical) program EquationRules.moves physical (row canonical bound type s.val)) := by
  obtain ⟨p,clauses,output,sem⟩ := verified
  refine ⟨p,clauses,output,?_⟩
  intro bound legal D rows closed covers s O dec inf physical view read f
  exact answers (X := ↥D) (EquationRules.clausesOf_spec clauses).2.2.2 _ _
    (restricted_moves (S := objectSystem env canonical bound type) D rows closed covers (row canonical bound type) (sem legal).1)
    s physical view (CommittedStopping.initialized ..) read f

private theorem silent_seed {relation : Nat} (member : relation ∈ moves) {x : Expr} {b : Multiset Expr} (atRow : AtRow R p x b) :
    DemandCommitTraces.Fired R p moves (seedRule relation) b none (demand relation x ::ₘ b) := by
  apply DemandCommitTraces.Fired.seed member
  obtain ⟨rest,layout,_,_⟩ := atRow
  have present : current x ∈ b := layout ▸ Multiset.mem_cons_self _ _
  have step := readRule_fires (R := R) (θ := fun _ => x) (bag := b) (read := [currentRow (.var 0)])
    (produce := [demandRow relation (.var 0)]) (conditions := [])
    (fun q h => by obtain rfl := List.mem_singleton.mp h; simpa using present)
    (fun _ h => absurd h List.not_mem_nil)
  simpa [seedRule] using step

/-- Repeated seed firings give a single infinite execution on actual occurrences.
Every source move available at the initial row can still be realized after
each finite prefix of this execution. A visible-completeness theorem alone
therefore gives no progress guarantee for an arbitrary physical scheduler. -/
theorem silent_run_preserves_options [Infinite O] (moded : ∀ c ∈ p, Moded c)
    {relation : Nat} (member : relation ∈ moves) {x : Expr} {s : SState O} {b : Multiset Expr}
    (reads : ReadsBag s b) (row : AtRow R p x b) :
    ∃ path : Nat → SState O, path 0 = s ∧
      (∀ n, DemandCommitTraces.Occurrences.Occurs R p moves none (path n) (path (n+1))) ∧
      ∀ n y, Moves R p moves x y → ∃ t, Observed R p moves (path n) [y] t := by
  let Valid := { t : SState O // ∃ view, ReadsBag t view ∧ AtRow R p x view }
  have extend (z : Valid) : ∃ t : Valid, DemandCommitTraces.Occurrences.Occurs R p moves none z.val t.val := by
    obtain ⟨bag,read,valid⟩ := z.property
    have seed := silent_seed member valid
    obtain ⟨t,firing,view⟩ := DemandCommitTraces.Occurrences.lift_firing moded read valid seed
    exact ⟨⟨t,_,view,DemandCommitTraces.read_firing valid seed⟩,firing⟩
  let path (n : Nat) : Valid := Nat.rec ⟨s,_,reads,row⟩ (fun _ z => (extend z).choose) n
  refine ⟨fun n => (path n).val,rfl,fun n => (extend (path n)).choose_spec,?_⟩
  intro n y move
  obtain ⟨view,read,valid⟩ := (path n).property
  obtain ⟨t,_,observed,_,_⟩ := (DemandCommitTraces.Occurrences.trace_iff moded read valid [y] y).mp
    (.cons ⟨move,rfl⟩ (.nil _))
  exact ⟨t,observed⟩

/-- A silent prefix can change the physical store. The existence of a
future commit is invariant along every such prefix. -/
theorem silent_noNext_iff [Infinite O] (moded : ∀ c ∈ p, Moded c)
    {x : Expr} {s t : SState O} {b : Multiset Expr} (reads : ReadsBag s b) (row : AtRow R p x b)
    (silent : Observed R p moves s [] t) : NoNext R p moves s ↔ NoNext R p moves t := by
  obtain ⟨bag,word,read⟩ := DemandCommitTraces.Occurrences.read_observed moded reads row silent
  obtain ⟨_,steps,atEnd⟩ := DemandCommitTraces.read_word row word
  cases steps
  exact (noNext_iff moded reads row).trans (noNext_iff moded read atEnd).symm

/-- An empty sequence of commitments is a complete observation exactly at
a terminal source row, even when some physical executions never commit. -/
theorem terminal_iff [Infinite O] (moded : ∀ c ∈ p, Moded c)
    {x : Expr} {s : SState O} {b : Multiset Expr} (reads : ReadsBag s b) (row : AtRow R p x b) :
    Physical R p moves s x (.finite 0 (fun _ => x)) ↔ ¬ ∃ y, Moves R p moves x y := by
  rw [← noNext_iff moded reads row]
  constructor
  · rintro ⟨_,t,h,done_⟩
    have silent : Observed R p moves s [] t := by simpa using h
    exact (silent_noNext_iff moded reads row silent).mpr done_
  · exact fun done_ => ⟨rfl,s,⟨[],.nil _,rfl⟩,done_⟩

/-- A raw scheduler can stay silent forever even though a singleton
visible execution cannot be maximal. Any specific source successor
remains obtainable after each finite silent prefix. -/
theorem starvation_at_live_row [Infinite O] (moded : ∀ c ∈ p, Moded c)
    {x y : Expr} {s : SState O} {b : Multiset Expr} (reads : ReadsBag s b) (row : AtRow R p x b)
    (live : Moves R p moves x y) :
    (¬ Physical R p moves s x (.finite 0 (fun _ => x))) ∧
    ∃ path : Nat → SState O, path 0 = s ∧
      (∀ n, DemandCommitTraces.Occurrences.Occurs R p moves none (path n) (path (n+1))) ∧
      ∀ n, ∃ t, Observed R p moves (path n) [y] t := by
  constructor
  · exact fun finished => ((terminal_iff moded reads row).mp finished) ⟨y,live⟩
  · obtain ⟨rel,mem,_⟩ := id live
    obtain ⟨path,first,steps,available⟩ := silent_run_preserves_options moded mem reads row
    exact ⟨path,first,steps,fun n => available n y live⟩


namespace Controls

/-- With an empty clause program and one queried move relation, seeding
continues forever on actual fresh occurrences. No answer can be derived,
so the same physical start has a maximal visible word of length one. -/
theorem terminal_with_silent_work (R : Relations) (x : Expr) (s : SState Nat)
    (reads : ReadsBag s {current x}) :
    Physical R [] [0] s x (.finite 0 (fun _ => x)) ∧
    ¬ (Execution.finite 0 (fun _ => x)).satisfies (fun _ (_ : Unit) => true) (.next .top) ∧
    ∃ path : Nat → SState Nat, path 0 = s ∧
      ∀ n, DemandCommitTraces.Occurrences.Occurs R [] [0] none (path n) (path (n+1)) := by
  have moded : ∀ c ∈ ([] : List Clause), Moded c := by simp
  have row := CommittedStopping.initialized R [] x
  have done : NoNext R [] [0] s := by
    apply (noNext_iff moded reads row).mpr
    rintro ⟨_,_,_,depth,derives⟩
    cases depth <;> simp_all [DerivesAt]
  refine ⟨⟨rfl,s,⟨[],.nil _,rfl⟩,done⟩,FiniteTemporalEnds.no_next_at_end _ _ _ ,?_⟩
  obtain ⟨path,first,steps,_⟩ := silent_run_preserves_options moded (List.mem_singleton_self 0) reads row
  exact ⟨path,first,steps⟩

end Controls
end Mettapedia.GSLT.Compilation.MaximalCommitExecutions
