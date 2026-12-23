module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.EquationContexts
public import Mettapedia.GSLT.Compilation.Correctness.Observations.PositiveMovements

/-!
# Statements with equal ends

An equation, a step or a path speaks about two states. If the language proves
that the ends of one such statement are equal to the ends of another of the
same kind, both have the same answer. A single step stays a single step.

This lets two interpretations agree without being the same text. They can send
an operator to two terms that the receiving language proves equal.

A declared judgment, an inequality and a freshness condition are compared as
they are written. They are alike only if they are the same.

Whether two statements are alike is a question about two equations. The search
of the language finds them if they hold.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program

open Mettapedia.GSLT.FamilyInterpretation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments
open PathPremises (Shape)
open Motion (observe)
open FamilyReading.Receiving (ActionOf positive positive_observed)

/-- The three kinds of statements about two states. -/
inductive Moving
  | equation
  | step
  | path
  deriving DecidableEq

namespace Moving

variable {X Y : Type}

/-- The statement of a kind with the given ends. -/
def of : Moving → X → X → Shape X
  | .equation => .equation
  | .step => .step
  | .path => .path

theorem unique {c d : Moving} {x y z w : X} (same : c.of x y = d.of z w) :
    c = d ∧ x = z ∧ y = w := by
  cases c <;> cases d <;> cases same <;> exact ⟨rfl,rfl,rfl⟩

theorem map (c : Moving) (f : X → Y) (x y : X) : (c.of x y).map f = c.of (f x) (f y) := by
  cases c <;> rfl

theorem ne_ordinary (c : Moving) (x y : X) : c.of x y ≠ .ordinary := by
  cases c <;> nofun

/-- The first end stands in the context of the statement. -/
theorem stands {T : Motion.Theory} {q : Motion.Query T} {c : Moving}
    {x y : Motion.Point T.judgments} (seen : observe q = c.of x y) :
    x.depth = q.depth ∧ HEq x.context q.context := by
  rcases q with ⟨n,Γ,hs,g⟩
  cases g <;> cases c <;> cases seen <;> exact ⟨rfl,HEq.rfl⟩

end Moving

variable {P : Program}

/-- One and the same statement, or two statements of one kind whose starts are
provably equal and whose finishes are provably equal. -/
inductive Alike : P.Claim → P.Claim → Prop where
  | same (q : P.Claim) : Alike q q
  | ends {q r : P.Claim} (kind : Moving) {x y z w : P.State}
      (left : observe q.val = kind.of x.val y.val) (right : observe r.val = kind.of z.val w.val)
      (start : P.sourceGraph.Equiv x z) (finish : P.sourceGraph.Equiv y w) : Alike q r

namespace Alike

variable {q r s : P.Claim}

theorem symm (h : Alike q r) : Alike r q := by
  cases h with
  | same => exact .same _
  | ends kind left right start finish =>
    exact .ends kind right left (.symm _ _ start) (.symm _ _ finish)

theorem trans (h : Alike q r) (k : Alike r s) : Alike q s := by
  cases h with
  | same => exact k
  | ends kind left right start finish =>
    cases k with
    | same => exact .ends kind left right start finish
    | ends other from' to' start' finish' =>
      obtain ⟨rfl,first,last⟩ := Moving.unique (right.symm.trans from')
      obtain rfl := Subtype.ext first
      obtain rfl := Subtype.ext last
      exact .ends kind left to' (.trans _ _ _ start start') (.trans _ _ _ finish finish')

/-- Equal ends give the same answer, whatever a single step may be read as. -/
theorem reads (R : Reading P) (h : Alike q r) : Reads R q ↔ Reads R r := by
  cases h with
  | same => rfl
  | ends kind left right start finish =>
    have back := P.sourceGraph.equations.iseqv.symm start
    have along := P.sourceGraph.equations.iseqv.symm finish
    cases kind with
    | equation =>
      rw [Reads.equation_iff left,Reads.equation_iff right]
      exact ⟨fun same => .trans _ _ _ back (.trans _ _ _ same finish),
        fun same => .trans _ _ _ start (.trans _ _ _ same along)⟩
    | step =>
      rw [Reads.step_iff left,Reads.step_iff right]
      exact ⟨fun go => R.around back go finish,fun go => R.around start go along⟩
    | path =>
      rw [Reads.path_iff left,Reads.path_iff right]
      exact ⟨fun go => ((Reaches.of_conversion back).trans go).trans (Reaches.of_conversion finish),
        fun go => ((Reaches.of_conversion start).trans go).trans (Reaches.of_conversion along)⟩

theorem same_sign (h : Alike q r) : positive P q = positive P r := by
  cases h with
  | same => rfl
  | ends kind left right =>
    rw [positive_observed (left ▸ kind.ne_ordinary _ _),
      positive_observed (right ▸ kind.ne_ordinary _ _)]

theorem answers (h : Alike q r) : Positive.Family.answers P q ↔ Positive.Family.answers P r :=
  and_congr (by rw [h.same_sign]) (h.reads _)

/-- Alike statements stand in one context. -/
theorem same_context (h : Alike q r) :
    q.val.depth = r.val.depth ∧ HEq q.val.context r.val.context := by
  cases h with
  | same => exact ⟨rfl,HEq.rfl⟩
  | ends kind left right start finish =>
    obtain ⟨depth,context,_⟩ := P.same_sort start
    obtain ⟨here,here'⟩ := Moving.stands left
    obtain ⟨there,there'⟩ := Moving.stands right
    exact ⟨here.symm.trans (depth.trans there),here'.symm.trans (context.trans there')⟩

/-- An interpretation that keeps the true statements keeps equal ends. -/
theorem image {A B : Program} {a : ActionOf A B} {R : Reading B} (f : Positive.Preserves a R)
    {q r : A.Claim} (h : Alike q r) : Alike (a.claim q) (a.claim r) := by
  cases h with
  | same => exact .same _
  | ends kind left right start finish =>
    exact .ends kind (by rw [ActionOf.shape,left,kind.map]; rfl)
      (by rw [ActionOf.shape,right,kind.map]; rfl) (f.conversion start) (f.conversion finish)

end Alike

/-- A statement of any other kind is alike only to itself. -/
theorem alike_ordinary {q r : P.Claim} (seen : observe q.val = .ordinary) :
    Alike q r ↔ q = r := by
  refine ⟨fun h => ?_,fun h => h ▸ .same q⟩
  cases h with
  | same => rfl
  | ends kind left => exact (kind.ne_ordinary _ _ (left.symm.trans seen)).elim

/-! ### The two equations -/

variable (P)

/-- The equation between two states of one context and one sort. -/
def joining (x y : P.State) : Option P.Claim :=
  if depth : y.val.depth = x.val.depth then
    let v : Term x.val.depth := depth ▸ y.val.endpoint.value
    if same : y.val = ⟨x.val.depth,x.val.context,x.val.assumptions,⟨x.val.endpoint.type,v⟩⟩ then
      some ⟨⟨x.val.depth,x.val.context,x.val.assumptions,
        .equation x.val.endpoint.type x.val.endpoint.value v⟩,
        (equation_question (x := x) (y := y) (a := x.val.endpoint) (b := ⟨_,v⟩) rfl same rfl).1⟩
    else none
  else none

variable {P}

theorem joining_iff {x y : P.State} :
    (∃ q, P.joining x y = some q ∧ P.closed q) ↔ P.sourceGraph.Equiv x y := by
  constructor
  · rintro ⟨q,made,proof⟩
    unfold joining at made
    split at made
    · dsimp only at made
      split at made
      · rename_i same
        cases made
        exact (P.law_iff _ (equation_question (x := x) (y := y) (a := x.val.endpoint)
          rfl same rfl).2).mpr proof
      · cases made
    · cases made
  · intro same
    obtain ⟨depth,context,assumptions,type⟩ := P.same_sort same
    obtain ⟨⟨n,Γ,hs,⟨t,u⟩⟩,first⟩ := x
    obtain ⟨⟨m,Δ,ks,⟨s,v⟩⟩,second⟩ := y
    dsimp only at depth context assumptions type
    subst depth
    obtain rfl := eq_of_heq context
    obtain rfl := eq_of_heq assumptions
    obtain rfl := eq_of_heq type
    obtain ⟨typed,seen⟩ := equation_question (P := P) (x := ⟨⟨n,Γ,hs,⟨t,u⟩⟩,first⟩)
      (y := ⟨⟨n,Γ,hs,⟨t,v⟩⟩,second⟩) (a := ⟨t,u⟩) (b := ⟨t,v⟩) rfl rfl rfl
    exact ⟨⟨_,typed⟩,by simp [joining],(P.law_iff ⟨_,typed⟩ seen).mp same⟩

variable (P)

/-- The kind of a statement about two states, and its ends. -/
def ends (q : P.Claim) : Option (Moving × P.State × P.State) :=
  match seen : observe q.val with
  | .equation x y =>
    let ok := Motion.equation_points P.root seen q.property
    some (.equation,⟨x,ok.1⟩,⟨y,ok.2⟩)
  | .step x y =>
    let ok := (Motion.step_points P.root seen).mp q.property
    some (.step,⟨x,ok.1⟩,⟨y,ok.2⟩)
  | .path x y =>
    let ok := (Motion.path_points seen).mp q.property
    some (.path,⟨x,ok.1⟩,⟨y,ok.2⟩)
  | .ordinary => none

variable {P}

theorem ends_iff {q : P.Claim} {kind : Moving} {x y : P.State} :
    P.ends q = some (kind,x,y) ↔ observe q.val = kind.of x.val y.val := by
  unfold ends
  cases kind <;> split <;> simp_all [Moving.of,Subtype.ext_iff]

variable (P)

/-- The equations that make two statements alike. None is needed between a
statement and itself, and none helps if the kinds, contexts or sorts differ. -/
def wanted (q r : P.Claim) : Option (List P.Claim) :=
  if q = r then some [] else do
    let (kind,x,y) ← P.ends q
    let (other,z,w) ← P.ends r
    guard (kind = other)
    return [← P.joining x z,← P.joining y w]

variable {P}

theorem alike_iff {q r : P.Claim} :
    Alike q r ↔ ∃ es, P.wanted q r = some es ∧ ∀ e ∈ es, P.closed e := by
  constructor
  · intro h
    by_cases same : q = r
    · exact ⟨[],by simp [wanted,same],by simp⟩
    cases h with
    | same => exact (same rfl).elim
    | ends kind left right start finish =>
      obtain ⟨a,first,known⟩ := joining_iff.mpr start
      obtain ⟨b,last,known'⟩ := joining_iff.mpr finish
      refine ⟨[a,b],?_,by simp [known,known']⟩
      simp [wanted,same,ends_iff.mpr left,ends_iff.mpr right,first,last]
  · rintro ⟨es,made,known⟩
    unfold wanted at made
    split at made
    · rename_i same
      exact same ▸ .same q
    obtain ⟨⟨kind,x,y⟩,left,made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨⟨other,z,w⟩,right,made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨_,same,made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨a,first,made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨b,last,made⟩ := Option.bind_eq_some_iff.mp made
    cases Option.some.inj made
    obtain rfl : kind = other := by
      unfold guard at same
      split at same
      · assumption
      · cases same
    exact .ends kind (ends_iff.mp left) (ends_iff.mp right)
      (joining_iff.mp ⟨a,first,known a (by simp)⟩) (joining_iff.mp ⟨b,last,known b (by simp)⟩)

/-! ### Finding them -/

variable (P)

/-- Look for equations between the two sides, including under constructors. -/
def chained (k : Nat) (q : P.Claim) : Bool :=
  match q.val with
  | ⟨_,Γ,_,.equation t x y⟩ => Motion.OpenSearch.formalLaw P Γ k t x y
  | _ => false

theorem chained_closed (formed : P.root.Formed) {k : Nat} {q : P.Claim} (ok : P.chained k q) :
    P.closed q := by
  rcases q with ⟨⟨n,Γ,hs,g⟩,typed⟩
  unfold chained at ok
  dsimp only at ok
  split at ok
  · rename_i eq
    cases eq
    obtain ⟨assumed,last⟩ := List.forall_mem_append.mp typed
    simp only [Motion.Goal.requirements,List.forall_mem_cons,Check.answer,
      DependentFormation.answers_iff] at last
    have call : Motion.Caller P.root.entry P.root.judgments Γ Γ hs ids :=
      ⟨last.2.1.context,fun i => by
        rw [subst_ids]
        exact .var i,assumed⟩
    obtain ⟨_,proof⟩ := Motion.OpenSearch.formal_law formed ok call
    simpa only [Motion.requirements_at_ids] using proof
  · cases ok

/-- Prove a list of equations. Chains of declared equations are tried first.
The general search of the language finds every proof at some rank. -/
def shown (k : Nat) (es : List P.Claim) : Bool :=
  (List.range (k+1)).any fun n => es.all (P.chained n) || P.code.tryAll (P.jobs es) n

theorem shown_mono {k l : Nat} (le : k ≤ l) {es : List P.Claim} (ok : P.shown k es) :
    P.shown l es := by
  obtain ⟨n,mem,found⟩ := List.any_eq_true.mp ok
  exact List.any_eq_true.mpr ⟨n,List.mem_range.mpr
    ((List.mem_range.mp mem).trans_le (Nat.succ_le_succ le)),found⟩

theorem shown_iff (formed : P.root.Formed) {es : List P.Claim} :
    (∃ k, P.shown k es) ↔ ∀ e ∈ es, P.closed e := by
  constructor
  · rintro ⟨k,ok⟩
    obtain ⟨n,_,found⟩ := List.any_eq_true.mp ok
    rcases Bool.or_eq_true_iff.mp found with chains | proofs
    · exact fun e mem => P.chained_closed formed (List.all_eq_true.mp chains e mem)
    · exact (P.jobs_iff es).mp ⟨n,proofs⟩
  · intro known
    obtain ⟨n,found⟩ := (P.jobs_iff es).mpr known
    exact ⟨n,List.any_eq_true.mpr ⟨n,List.mem_range.mpr n.lt_succ_self,by simp [found]⟩⟩

/-- Test whether two statements are alike. -/
def like (k : Nat) (q r : P.Claim) : Bool := (P.wanted q r).any (P.shown k)

theorem like_mono {k l : Nat} (le : k ≤ l) {q r : P.Claim} (ok : P.like k q r) : P.like l q r := by
  obtain ⟨es,made,found⟩ := (Option.any_eq_true _ _).mp ok
  exact (Option.any_eq_true _ _).mpr ⟨es,made,P.shown_mono le found⟩

/-- Two statements are alike exactly if the test succeeds at some rank. -/
theorem like_iff (formed : P.root.Formed) {q r : P.Claim} :
    (∃ k, P.like k q r) ↔ Alike q r := by
  rw [alike_iff]
  constructor
  · rintro ⟨k,ok⟩
    obtain ⟨es,made,found⟩ := (Option.any_eq_true _ _).mp ok
    exact ⟨es,made,(P.shown_iff formed).mp ⟨k,found⟩⟩
  · rintro ⟨es,made,known⟩
    obtain ⟨k,found⟩ := (P.shown_iff formed).mpr known
    exact ⟨k,(Option.any_eq_true _ _).mpr ⟨es,made,found⟩⟩

#print axioms Alike.reads
#print axioms Alike.image
#print axioms alike_ordinary
#print axioms like_iff

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program
