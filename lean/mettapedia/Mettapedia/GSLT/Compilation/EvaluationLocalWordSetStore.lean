module

public import Mettapedia.GSLT.Control.LocalStrategyBudget
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordFrames
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordGuestExecution
public import Mettapedia.Languages.ProcessCalculi.MORK.Space

/-! # Execution of a checked public program on a positive set store

An instance carries one assignment for the complete instruction, including
its guards and conclusion. Interpreting the parsed program and the generated
templates over the same store gives the same single firings, reachable stores
and least closure. The initial beta declaration and plan facts have no reads.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.SetExecution
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax
open Mettapedia.GSLT.OpenEnded
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open RootRewritesOnTheStep (encode)
open Uniform.DemandTransformation (demand answer)

def form (tag : String) (fields : List Atom) := Atom.expression (.symbol tag :: fields)

/-- A completely instantiated instruction of the positive fragment used by
the local evaluator. A negative guard inspects two ground values. -/
inductive Instruction : Atom → List Atom → Atom → Prop where
  | plan (xs) : Instruction (form "w-plan" xs) [] (form "w-plan" xs)
  | beta (xs) : Instruction (form "w-beta" xs) [] (form "w-beta" xs)
  | transfer (name : String) (reads : List Atom) (out : Atom) :
      Instruction (form "transform" [.symbol name,form "read" reads,form "make" [out]]) reads out
  | apart (name : String) (reads : List Atom) (out x y : Atom) (distinct : x ≠ y) :
      Instruction (form "transform" [.symbol name,form "read" reads,form "check" [form "/=" [x,y]],form "make" [out]]) reads out

structure Firing (code : List Atom) where
  command : Atom
  present : ∃ schema ∈ code, ∃ σ, Frames.substitute σ schema = command
  ground : isGroundAtom command = true
  reads : List Atom
  made : Atom
  instruction : Instruction command reads made

def consequence {code : List Atom} (f : Firing code) : SetStoreClosure.Instance Atom :=
  { read := f.reads.toFinset, made := {f.made} }

private def matched {a b : List Atom}
    (exactRows : ∀ row, (∃ schema ∈ a, ∃ σ, Frames.substitute σ schema = row) →
      ∃ schema ∈ b, ∃ σ, Frames.substitute σ schema = row) (f : Firing a) : Firing b :=
  { f with present := exactRows f.command f.present }

private theorem transfer_step {a b : List Atom}
    (uniform : ∀ row, (∃ schema ∈ a, ∃ σ, Frames.substitute σ schema = row) →
      ∃ schema ∈ b, ∃ σ, Frames.substitute σ schema = row) {before after_ : Finset Atom}
    (fired : SetStoreClosure.Step (consequence (code := a)) before after_) :
    SetStoreClosure.Step (consequence (code := b)) before after_ := by
  obtain ⟨f,enabled,produced,changed⟩ := fired
  exact ⟨matched uniform f,enabled,produced,changed⟩

private theorem transfer_closure {a b : List Atom}
    (uniform : ∀ row, (∃ schema ∈ a, ∃ σ, Frames.substitute σ schema = row) →
      ∃ schema ∈ b, ∃ σ, Frames.substitute σ schema = row) (seed : Finset Atom) :
    SetStoreClosure.closure (consequence (code := a)) seed ⊆ SetStoreClosure.closure (consequence (code := b)) seed :=
  (ChaoticIteration.isLeast_target (fun f : Firing a => SetStoreClosure.action (consequence f)) (seed : Set Atom)).2
    ⟨SetStoreClosure.seed_subset_closure _ _,fun f => SetStoreClosure.closure_closed (consequence (code := b)) seed (matched uniform f)⟩

theorem steps {p n text generated} (image : Frames.Inspected p n text)
    (compiled : Frames.completeProgram p n = some generated) (before after_ : Finset Atom) :
    SetStoreClosure.Step (consequence (code := image.rows)) before after_ ↔
      SetStoreClosure.Step (consequence (code := generated)) before after_ :=
  ⟨transfer_step (fun row => (image.instances compiled row).mp),transfer_step (fun row => (image.instances compiled row).mpr)⟩

theorem reachable {p n text generated} (image : Frames.Inspected p n text)
    (compiled : Frames.completeProgram p n = some generated) (before after_ : Finset Atom) :
    Relation.ReflTransGen (SetStoreClosure.Step (consequence (code := image.rows))) before after_ ↔
      Relation.ReflTransGen (SetStoreClosure.Step (consequence (code := generated))) before after_ :=
  ⟨fun h => Relation.ReflTransGen.mono (fun x y => (steps image compiled x y).mp) _ _ h,
   fun h => Relation.ReflTransGen.mono (fun x y => (steps image compiled x y).mpr) _ _ h⟩

theorem closure {p n text generated} (image : Frames.Inspected p n text)
    (compiled : Frames.completeProgram p n = some generated) (seed : Finset Atom) :
    SetStoreClosure.closure (consequence (code := image.rows)) seed =
      SetStoreClosure.closure (consequence (code := generated)) seed :=
  Set.Subset.antisymm (transfer_closure (fun row => (image.instances compiled row).mp) _)
    (transfer_closure (fun row => (image.instances compiled row).mpr) _)

/-- All firings read the same snapshot at a round. A fact they make first
becomes available to a dependent firing in the following round. -/
def round {G I : Type} (rules : I → SetStoreClosure.Instance G) (state : Set G) : Set G :=
  state ∪ {x | ∃ i, (↑(rules i).read : Set G) ⊆ state ∧ x ∈ (rules i).made}

def rounds {G I : Type} (rules : I → SetStoreClosure.Instance G) (seed : Finset G) : Nat → Set G
  | 0 => ↑seed
  | n+1 => round rules (rounds rules seed n)

private theorem round_least {G I : Type} (rules : I → SetStoreClosure.Instance G) (seed : Finset G) (n) :
    rounds rules seed n ⊆ SetStoreClosure.closure rules seed := by
  induction n with
  | zero => exact SetStoreClosure.seed_subset_closure rules seed
  | succ n ih =>
    rintro x (old | ⟨i,ready,made⟩)
    · exact ih old
    · exact SetStoreClosure.closure_closed rules seed i ⟨ready.trans ih,made⟩

theorem round_mono {G I : Type} (rules : I → SetStoreClosure.Instance G) (seed : Finset G) :
    Monotone (rounds rules seed) := monotone_nat_of_le_succ (fun _ _ h => Or.inl h)

/-- Every result of a positive finite-read set closure first appears after
finitely many rounds, even when the entire store never stabilizes. -/
theorem finite_round_iff {G I : Type} (rules : I → SetStoreClosure.Instance G) (seed : Finset G) (x : G) :
    (∃ k, x ∈ rounds rules seed k) ↔ x ∈ SetStoreClosure.closure rules seed := by
  constructor
  · rintro ⟨k,inside⟩; exact round_least rules seed k inside
  · let reached : Set G := {v | ∃ k, v ∈ rounds rules seed k}
    have start : (seed : Set G) ⊆ reached := fun _ h => ⟨0,h⟩
    have closed (i : I) : SetStoreClosure.action (rules i) reached ⊆ reached := by
      rintro v ⟨present,made⟩
      classical
      obtain ⟨k,common⟩ := DemandSaturation.exists_common_budget (rules i).read.toList
        (fun k a => a ∈ rounds rules seed k) (fun le atRound => round_mono rules seed le atRound)
        (fun a h => present (Finset.mem_toList.mp h))
      exact ⟨k+1,Or.inr ⟨i,fun a h => common a (Finset.mem_toList.mpr h),made⟩⟩
    exact fun h => (ChaoticIteration.isLeast_target (fun i => SetStoreClosure.action (rules i)) (seed : Set G)).2
      ⟨start,closed⟩ h

theorem round_agreement {p n text generated} (image : Frames.Inspected p n text)
    (compiled : Frames.completeProgram p n = some generated) (seed : Finset Atom) (k : Nat) :
    rounds (consequence (code := image.rows)) seed k = rounds (consequence (code := generated)) seed k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rounds,rounds,ih]
    ext x
    simp only [round,Set.mem_union,Set.mem_ofPred_eq]
    apply or_congr_right
    constructor
    · rintro ⟨i,ready,made⟩
      exact ⟨matched (fun t => (image.instances compiled t).mp) i,ready,made⟩
    · rintro ⟨i,ready,made⟩
      exact ⟨matched (fun t => (image.instances compiled t).mpr) i,ready,made⟩

/-- A public image contains a decoded beta program that answers every seeded
request exactly according to its own independently compiled root table.
The same decoded table serves all request pools, inputs and outputs. -/
theorem checked_beta {mode text} (image : Frames.CheckedReading mode text) :
    ∃ table, Guest.Readback.read (SestoftAgreement.names image.functionLast) image.installed.rows = some table ∧
      ∀ (pool : Multiset (Nat × Expr)) (t : Pattern) (y : Expr),
        (Guest.relation,encode t.eraseBinderMetadata) ∈ pool →
        (answer Guest.relation (encode t.eraseBinderMetadata) y ∈ SetStoreClosure.closure
          (Guest.Readback.consequence (table := table)) (pool.map (fun q => demand q.1 q.2)).toFinset ↔
          ∃ w v, (w,v) ∈ image.source.program.interface.roots t ∧ y = encode v.eraseBinderMetadata) := by
  obtain ⟨tab,read,_⟩ := (Guest.Readback.check_iff ..).mp image.installed.substitution
  obtain ⟨r,rule,found⟩ := image.source.laws.table
  exact ⟨tab,read,fun pool t y asked =>
    Guest.Readback.root_iff image.installed.substitution read image.source.program rule found pool t y asked⟩

theorem beta_after_finite_rounds {mode text} (image : Frames.CheckedReading mode text) :
    ∃ table, Guest.Readback.read (SestoftAgreement.names image.functionLast) image.installed.rows = some table ∧
      ∀ (pool : Multiset (Nat × Expr)) (t : Pattern) (y : Expr),
        (Guest.relation,encode t.eraseBinderMetadata) ∈ pool →
        ((∃ k, answer Guest.relation (encode t.eraseBinderMetadata) y ∈ rounds
          (Guest.Readback.consequence (table := table)) (pool.map (fun q => demand q.1 q.2)).toFinset k) ↔
          ∃ w v, (w,v) ∈ image.source.program.interface.roots t ∧ y = encode v.eraseBinderMetadata) := by
  obtain ⟨table,parsed,meaning⟩ := checked_beta image
  exact ⟨table,parsed,fun pool t y asked => (finite_round_iff ..).trans (meaning pool t y asked)⟩

/-- The budget used by the strategy counts committed beta occurrences.
A finite source answer is published precisely when its trace fits. -/
theorem budget_answer {m text} (image : Frames.CheckedReading m text) {t : Pattern}
    (term : Control.Sestoft.Term image.functionLast t) (fuel : Nat) (w v) :
    Control.LocalStrategy.Budget.Run image.source.program.interface fuel (.search (.eval (kind := m.key) t .nil)) w (.answer v) ↔
      Control.Sestoft.Derives image.functionLast (SestoftAgreement.witness image.functionLast) m t w v ∧ w.length ≤ fuel := by
  exact (Control.LocalStrategy.Budget.answer_iff ..).trans (and_congr (image.source.bigStep term v w) Iff.rfl)

theorem budget_cut {m text} (image : Frames.CheckedReading m text) {t : Pattern}
    (term : Control.Sestoft.Term image.functionLast t) (pre e rest v)
    (source : Control.Sestoft.Derives image.functionLast (SestoftAgreement.witness image.functionLast) m t (pre ++ e :: rest) v) :
    ∃ redex, Control.LocalStrategy.Budget.Run image.source.program.interface pre.length
      (.search (.eval (kind := m.key) t .nil)) pre (.pending redex e) :=
  Control.LocalStrategy.Budget.cut_prefix pre e rest ((image.source.bigStep term ..).mpr source)

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.SetExecution
