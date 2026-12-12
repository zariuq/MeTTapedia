module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalScheduleOpenings
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RootFiringAuthority

/-! # Check the writer at every concrete schedule in a proposed exchange
A logical exchange does not override a seal or a state-dependent writer.
To certify a path of *publishable* schedules, inspect each proposed
intermediate word, not just the first and last. This is read-only
validation of alternative runs, not executing those alternatives in
the guest. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalSchedulePublication
open Mettapedia.Logic.LP
open FiniteOpeningObservation (FO Event)
open NominalFiringRuns (EnabledRun finish)
open NominalScheduleExchange (word test)
open NominalScheduleOpenings (Request History actual)
open OneFrame (frames Terms)
variable {σ : LPSignature} {I O : Type} [DecidableEq O] {P : Program (Terms (Term σ))}
abbrev World (σ : LPSignature) (O : Type) := FiniteOpeningObservation.World σ O
abbrev Authority (σ : LPSignature) (O : Type) :=
  World σ O → RootFiringAuthority.Permissions (Terms (Term σ)) O
abbrev Selected (σ : LPSignature) (O : Type) (P : Program (Terms (Term σ))) :=
  NominalFiringRuns.Event (FO σ) O P
local notation "X" => frames (FO σ)

/-- Evidence for the store preflight and issue of each *specific* choice.
There is no possible confusion with an equally labelled alternative rule. -/
inductive Issued (can : Authority σ O) : World σ O → List (Selected σ O P) → World σ O → Prop where
  | nil (s) : Issued can s [] s
  | cons {s t out f fs} : RootFiringAuthority.Publishes X (can s) s t f →
      Issued can t fs out → Issued can s (f::fs) out

def permitted (can : Authority σ O) (s : World σ O) : List (Selected σ O P) → Bool
  | [] => true
  | f::fs => RootFiringAuthority.permits X (can s) f && permitted can (f.result X s) fs

theorem issued_exact (can : Authority σ O) (s out : World σ O) (fs : List (Selected σ O P)) :
    Issued can s fs out ↔ EnabledRun s fs ∧ finish s fs = out ∧ permitted can s fs = true := by
  induction fs generalizing s with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨True.intro,rfl,rfl⟩
    · rintro ⟨_,rfl,_⟩; exact .nil _
  | cons f fs ih =>
    constructor
    · rintro h
      cases h with
      | cons head tail =>
        obtain ⟨go,rfl,yes⟩ := (RootFiringAuthority.selected_exact ..).mp head
        obtain ⟨legal,end_,auth⟩ := (ih _).mp tail
        exact ⟨⟨go,legal⟩,end_,Bool.and_eq_true_iff.mpr ⟨yes,auth⟩⟩
    · rintro ⟨⟨head,tail⟩,finish_,perm⟩
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp perm
      exact .cons ((RootFiringAuthority.selected_exact ..).mpr ⟨head,rfl,a⟩) ((ih _).mpr ⟨tail,finish_,b⟩)

structure Hop (σ : LPSignature) (I : Type) where
  atIndex : Nat
  target : List (Request σ I)

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
variable [DecidableEq I] [Nontrivial (Term σ)]
variable (events : I → Event σ O P) (s : World σ O) (caller : Finset σ.vars) (old : History σ)
    (can : Authority σ O)

def intermediate (source : List I) : List (Hop σ I) → Bool
  | [] => true
  | h::hs =>
    (NominalScheduleOpenings.verify events s caller old source [h.atIndex] h.target).isSome &&
      permitted can s (actual events h.target) &&
      intermediate (h.target.map Prod.fst) hs

def check (source : List I) (hops : List (Hop σ I)) :=
  (JointRound.run (NominalScheduleExchange.fire events) s source).isSome &&
    permitted can s (word events source) && intermediate events s caller old can source hops

/-- Each witnessed hop starts from the preceding event order and admits
the target allocator. The observed name history at the cut is common to
all alternatives. This relation does not identify their ordered traces. -/
inductive Path : List I → List (Hop σ I) → Prop where
  | nil (xs) : Path xs []
  | cons {xs h hs} :
      PrefixExchange.swapAt (test events s) [] h.atIndex xs = some (h.target.map Prod.fst) →
      (∃ p : Equiv.Perm σ.vars, NameAlignment.Fixes p (ProtectedTermVariants.protectedNames s caller) ∧
        NominalScheduleOpenings.Earlier p old ∧ NominalScheduleOpenings.Fits events p h.target) →
      Issued can s (actual events h.target) (finish s (actual events h.target)) →
      Path (h.target.map Prod.fst) hs → Path xs (h::hs)

theorem intermediate_exact (source : List I) (hops : List (Hop σ I))
    (legal : EnabledRun s (word events source)) :
    intermediate events s caller old can source hops = true ↔ Path events s caller old can source hops := by
  induction hops generalizing source with
  | nil => exact ⟨fun _ => .nil _,fun _ => rfl⟩
  | cons h hs ih =>
    have ran := (NominalScheduleExchange.execution events s _ source).mpr ⟨legal,rfl⟩
    simp only [intermediate,Bool.and_eq_true_iff]
    constructor
    · rintro ⟨⟨verified,allowed⟩,later⟩
      obtain ⟨ms,good⟩ := Option.isSome_iff_exists.mp verified
      have ⟨_,real,_,_,_,_⟩ := NominalScheduleOpenings.verified events good
      rw [NominalScheduleOpenings.verify_spec] at good
      split at good
      · rename_i checks
        have path := of_decide_eq_true (Bool.and_eq_true_iff.mp checks).2
        cases swap : PrefixExchange.swapAt (test events s) [] h.atIndex source with
        | none => simp [PrefixExchange.certificate,swap] at path
        | some ys =>
          have eq : ys = h.target.map Prod.fst := by simpa [PrefixExchange.certificate,swap] using path
          subst ys
          have reaches := Relation.ReflTransGen.single (PrefixExchange.swapAt_sound _ _ _ _ _ swap)
          have next := (NominalScheduleExchange.reached events reaches legal).1
          exact .cons swap ((NominalScheduleOpenings.alignment_exact ..).mp (Option.isSome_iff_exists.mpr ⟨_,good⟩))
            ((issued_exact ..).mpr ⟨real,rfl,allowed⟩) ((ih _ next).mp later)
      · cases good
    · intro p
      cases p with
      | cons swap aligned issued tail =>
        have reaches := Relation.ReflTransGen.single (PrefixExchange.swapAt_sound _ _ _ _ _ swap)
        have next := (NominalScheduleExchange.reached events reaches legal).1
        obtain ⟨ms,ok⟩ := Option.isSome_iff_exists.mp ((NominalScheduleOpenings.alignment_exact ..).mpr aligned)
        exact ⟨⟨by simp [NominalScheduleOpenings.verify_spec,ran,PrefixExchange.certificate,swap,ok],
          ((issued_exact ..).mp issued).2.2⟩,(ih _ next).mpr tail⟩

theorem check_exact (source : List I) (hops : List (Hop σ I)) :
    check events s caller old can source hops = true ↔
      Issued can s (word events source) (finish s (word events source)) ∧ Path events s caller old can source hops := by
  unfold check
  simp only [Bool.and_eq_true_iff]
  constructor
  · rintro ⟨⟨valid,allowed⟩,more⟩
    obtain ⟨_,ran⟩ := Option.isSome_iff_exists.mp valid
    have go := ((NominalScheduleExchange.execution events ..).mp ran).1
    exact ⟨(issued_exact ..).mpr ⟨go,rfl,allowed⟩,(intermediate_exact events s caller old can source hops go).mp more⟩
  · rintro ⟨issued,path⟩
    obtain ⟨go,_,allowed⟩ := (issued_exact ..).mp issued
    have ran := (NominalScheduleExchange.execution events s _ source).mpr ⟨go,rfl⟩
    exact ⟨⟨Option.isSome_iff_exists.mpr ⟨_,ran⟩,allowed⟩,(intermediate_exact events s caller old can source hops go).mpr path⟩

/-- Every intermediate submitted to a successful path is a physical
execution whose endpoint transports to the original source endpoint.
The allocator correspondence is per compared run, not per event. -/
theorem alternatives (source : List I) (hops : List (Hop σ I))
    (ok : check events s caller old can source hops = true) (h : Hop σ I) (included : h ∈ hops) :
    Issued can s (actual events h.target) (finish s (actual events h.target)) ∧
      ∃ p : Equiv.Perm σ.vars, NameAlignment.Fixes p (ProtectedTermVariants.protectedNames s caller) ∧
        NominalScheduleOpenings.Earlier p old ∧ NominalScheduleOpenings.Fits events p h.target ∧
        NominalFiringRuns.Relative (Scope.permutation p) (finish s (word events source)) (finish s (actual events h.target)) := by
  obtain ⟨issued,path⟩ := (check_exact events s caller old can source hops).mp ok
  have sourceOK := ((issued_exact ..).mp issued).1
  suffices general : ∀ {xs hs}, Path events s caller old can xs hs → PrefixExchange.Reach (test events s) source xs →
      h ∈ hs → _ from general path .refl included
  intro xs hs lawful
  induction lawful with
  | nil => intro _ member; cases member
  | @cons xs step hs swap aligned physical tail ih =>
    intro previous member
    have more := previous.tail (PrefixExchange.swapAt_sound _ _ _ _ _ swap)
    rcases List.mem_cons.mp member with rfl | inTail
    · obtain ⟨p,fix_,history,fields⟩ := aligned
      obtain ⟨valid,ending⟩ := NominalScheduleExchange.reached events more sourceOK
      let π := Scope.permutation (sig:=σ) p
      have start : NominalFiringRuns.Relative π s s :=
        NominalFiringRuns.fixed π (ProtectedTermVariants.entry_fixed s caller _ fix_)
      have moved := ((NominalScheduleOpenings.actual_run events p s s _ start fields).2 valid)
      exact ⟨physical,p,fix_,history,fields,(NominalFiringRuns.renamed π ending).trans moved⟩
    · exact ih more inTail

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NominalSchedulePublication

