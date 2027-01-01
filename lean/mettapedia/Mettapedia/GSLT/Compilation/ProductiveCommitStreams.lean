module

public import Mettapedia.GSLT.Compilation.CommittedStopping
public import Mettapedia.Logic.Relation.ProductiveTrace

/-! # Infinite streams of committed object moves

A process and its physical representation can follow the same infinite
sequence of destinations. Each successive destination uses a finite block
of actual Transform firings with exactly one commit. The end of each block
is the start of the next, including its occurrence identities.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.ProductiveCommitStreams

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Relations)
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open Uniform.DemandTransformation
open DemandCommitTraces.Occurrences (Observed)
variable {X O : Type} [DecidableEq O]

/-- The observation stream includes the initial state at index zero. -/
def ObjectWord (step : X → X → Prop) (encode : X → Expr) (s : X) (word : Nat → Expr) : Prop :=
  ∃ path : Nat → X, path 0 = s ∧ (∀ n, step (path n) (path (n+1))) ∧ ∀ n, encode (path n) = word n

def CommittedWord (R : Relations) (p : List Clause) (moves : List Nat) (start : SState O)
    (initial : Expr) (word : Nat → Expr) : Prop :=
  word 0 = initial ∧ ∃ cut : Nat → SState O, cut 0 = start ∧
    ∀ n, Observed R p moves (cut n) [word (n+1)] (cut (n+1))

/-- One raw physical firing at every tick. The substream of commits is
infinite, with its destinations appearing in the prescribed order. -/
def PhysicalWord (R : Relations) (p : List Clause) (moves : List Nat) (start : SState O)
    (initial : Expr) (word : Nat → Expr) : Prop :=
  word 0 = initial ∧ Mettapedia.Logic.Relation.ProductiveTrace.Raw
    (DemandCommitTraces.Occurrences.Occurs R p moves) start (fun n => word (n+1))

theorem committed_iff_physical (R : Relations) (p : List Clause) (moves : List Nat) (start : SState O)
    (initial : Expr) (word : Nat → Expr) :
    CommittedWord R p moves start initial word ↔ PhysicalWord R p moves start initial word :=
  and_congr_right fun _ => Mettapedia.Logic.Relation.ProductiveTrace.chunks_iff_raw _ _ _

/-- Choose compatible successors at every index while retaining a
time-dependent invariant. The chosen path starts at the prescribed state. -/
private theorem chain {Z : Type} (inv : Nat → Z → Prop) (next : Nat → Z → Z → Prop) {start : Z}
    (initial : inv 0 start) (extend : ∀ n z, inv n z → ∃ v, next n z v ∧ inv (n+1) v) :
    ∃ path : Nat → Z, path 0 = start ∧ (∀ n, next n (path n) (path (n+1))) ∧ ∀ n, inv n (path n) := by
  let advance (n : Nat) (z : {x // inv n x}) : {x // inv (n+1) x} :=
    ⟨(extend n z.val z.property).choose,(extend n z.val z.property).choose_spec.2⟩
  let path (n : Nat) := Nat.rec (motive := fun k => {x // inv k x}) ⟨start,initial⟩ advance n
  exact ⟨fun n => (path n).val,rfl,fun n => (extend n (path n).val (path n).property).choose_spec.1,
    fun n => (path n).property⟩

private def Represents (R : Relations) (p : List Clause) (x : Expr) (s : SState O) : Prop :=
  ∃ b, ReadsBag s b ∧ AtRow R p x b

private theorem one_read {R : Relations} {p : List Clause} {moves : List Nat} (moded : ∀ c ∈ p, Moded c)
    {s t : SState O} {x y : Expr} (before : Represents R p x s) (one : Observed R p moves s [y] t) :
    Moves R p moves x y ∧ Represents R p y t := by
  obtain ⟨b,reads,initial⟩ := before
  obtain ⟨b',word,reads'⟩ := DemandCommitTraces.Occurrences.read_observed moded reads initial one
  obtain ⟨_,path,last⟩ := DemandCommitTraces.read_word initial word
  cases path with
  | cons head tail =>
    obtain ⟨move,rfl⟩ := head
    cases tail
    exact ⟨move,b',reads',last⟩

private theorem one_emit [Infinite O] {R : Relations} {p : List Clause} {moves : List Nat}
    (moded : ∀ c ∈ p, Moded c) {s : SState O} {x y : Expr} (before : Represents R p x s)
    (move : Moves R p moves x y) : ∃ t, Observed R p moves s [y] t ∧ Represents R p y t := by
  obtain ⟨b,reads,initial⟩ := before
  obtain ⟨t,last,one,view,atEnd⟩ :=
    (DemandCommitTraces.Occurrences.trace_iff moded reads initial [y] y).mp (.cons ⟨move,rfl⟩ (.nil _))
  exact ⟨t,one,last,view,atEnd⟩

/-- Equality of the sets of infinite observations. Encoding need not be
injective. Each decoded prefix chooses a continuation compatible with its
source state and physical representation. -/
theorem word_iff [Infinite O] {R : Relations} {p : List Clause} {moves : List Nat}
    (moded : ∀ c ∈ p, Moded c) (step : X → X → Prop) (encode : X → Expr)
    (movesExact : ∀ s out, Moves R p moves (encode s) out ↔ ∃ t, out = encode t ∧ step s t)
    (s : X) (physical : SState O) {b : Multiset Expr} (reads : ReadsBag physical b)
    (initial : AtRow R p (encode s) b) (word : Nat → Expr) :
    CommittedWord R p moves physical (encode s) word ↔ ObjectWord step encode s word := by
  have begins : Represents R p (encode s) physical := ⟨b,reads,initial⟩
  constructor
  · rintro ⟨first,cuts,start,segments⟩
    let inv (n : Nat) (x : X) := encode x = word n ∧ Represents R p (encode x) (cuts n)
    have beginInv : inv 0 s := ⟨first.symm,start.symm ▸ begins⟩
    have extend (n : Nat) (x : X) (h : inv n x) : ∃ t, step x t ∧ inv (n+1) t := by
      obtain ⟨move,rep⟩ := one_read moded h.2 (segments n)
      obtain ⟨t,equ,st⟩ := (movesExact x _).mp move
      exact ⟨t,st,equ.symm,equ ▸ rep⟩
    obtain ⟨path,starts,each,ok⟩ := chain inv (fun _ => step) beginInv extend
    exact ⟨path,starts,each,fun n => (ok n).1⟩
  · rintro ⟨path,start,each,observes⟩
    let inv (n : Nat) (z : SState O) := Represents R p (encode (path n)) z
    have beginInv : inv 0 physical := by simpa [inv,start] using begins
    have extend (n : Nat) (z : SState O) (h : inv n z) :
        ∃ t, Observed R p moves z [word (n+1)] t ∧ inv (n+1) t := by
      obtain ⟨t,one,rep⟩ := one_emit moded h ((movesExact (path n) _).mpr ⟨_,rfl,each n⟩)
      exact ⟨t,observes (n+1) ▸ one,rep⟩
    obtain ⟨cuts,starts,events,_⟩ := chain inv (fun n x y => Observed R p moves x [word (n+1)] y) beginInv extend
    exact ⟨(observes 0).symm.trans (congrArg encode start),cuts,starts,events⟩

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open CompiledMoveObservations.Language (row)
open Mettapedia.GSLT.Compilation.Uniform

theorem compiled {env : RelationEnv} {authored canonical : LanguageDef.Source} {type : TypeExpr} {supply : List String}
    (verified : CompiledGSLT.RunsAsSortedGSLT env authored canonical type supply) :
    ∃ program, EquationRules.clausesOf canonical supply = .ok program ∧
      EquationRules.compile authored supply = .ok (runRules program EquationRules.moves) ∧
      ∀ (bound : List TypeExpr), bound ∈ collectionFreeContexts FreeTypeContext.empty →
      ∀ (s : ObjectTerm canonical bound type) (O : Type) [DecidableEq O] [Infinite O] (physical : SState O),
        ReadsBag physical {current (row canonical bound type s)} → ∀ word,
        PhysicalWord (DemandRules.premiseRelations env canonical) program EquationRules.moves physical
          (row canonical bound type s) word ↔
          ObjectWord (TypedEquations.ObjectMove env canonical bound type) (row canonical bound type) s word := by
  obtain ⟨p,clauses,output,semantics⟩ := verified
  refine ⟨p,clauses,output,?_⟩
  intro bound legal s O dec inf physical reads word
  refine (committed_iff_physical ..).symm.trans ?_
  exact word_iff (EquationRules.clausesOf_spec clauses).2.2.2 _ _ (semantics legal).1 s physical reads
    (CommittedStopping.initialized _ p _) word

end Mettapedia.GSLT.Compilation.ProductiveCommitStreams
