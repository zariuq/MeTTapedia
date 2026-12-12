module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineClauseExecution
public import Mettapedia.Machines.OrderedProtocol.Erasure

/-! # Observing a callable equation head at its original execution

The captured word is numbered before arity or head filtering. Only head
constraint goals are watched; their existing primitive and retry run in
the original position. A separate mark identifies the cut just before body
entry. Caller coordinates are not renamed with the clause. The observations
are finite projections, not a readback of an entire substitution or a licence
to replay effects. A structurally rejected clause never reaches these ports. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadEvidence

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.UnificationRenaming (rename)
open Mettapedia.Logic.ConstraintTypes (Trace)
open Mettapedia.Machines.OrderedProtocol
open IntrinsicTypeFacts (TypeTerm signature)
open MainlineOpenTypeGuard (Bindings)
open MainlineBodyPlanning (Clause)
open MainlineClauseExecution
variable {G Eta W F E C : Type}

inductive Site where
  | goal (ordinal : Nat) (port : Erasure.Port)
  | beforeBody
  deriving DecidableEq, Repr

structure Event (C : Type) where
  slot : Nat
  site : Site
  firstName : Nat
  cut : C
  projection : Option (List TypeTerm × List TypeTerm)

inductive Code (G : Type) where
  | ordinary (g : G)
  | prefix (slot ordinal : Nat) (localTerms : List TypeTerm) (g : G)
  | ready (slot : Nat) (localTerms : List TypeTerm)

def tagPrefix (slot : Nat) (terms : List TypeTerm) (start : Nat) : List G → List (Code G)
  | [] => [.ready slot terms]
  | g::gs => .prefix slot start terms g :: tagPrefix slot terms (start+1) gs

def decorate (slot : Nat) (c : Clause G Eta) : Clause (Code G) Eta :=
  ⟨{c.head with prefixGoals := tagPrefix slot (support c) 0 c.head.prefixGoals},c.mode,c.addedFormals,
   {c.body with goals := c.body.goals.map .ordinary},c.exit⟩

def decorateAll (xs : List (Clause G Eta)) (offset : Nat := 0) :=
  (xs.zipIdx offset).map (fun (c,i) => decorate i c)

def event (view : W → C) (args : List TypeTerm) (opening : Nat → Nat) (slot : Nat)
    (terms : List TypeTerm) (site : Site) (b : Option Bindings) (s : Session W) : Event C :=
  ⟨slot,site,opening 0,view s.world,b.map (fun env =>
    (args.map env.applyTerm,terms.map (fun t => env.applyTerm (rename opening t))))⟩

def stamp (view : W → C) (args : List TypeTerm) (opening : Nat → Nat) (i j : Nat)
    (ts : List TypeTerm) (port : Erasure.Port) (b : Option Bindings) (s : Session W)
    (tail : Values W F (Sum (Event C) E)) : Values W F (Sum (Event C) E) :=
  .effect (.inl (event view args opening i ts (.goal j port) b s)) tail

def enriched (view : W → C) (args : List TypeTerm) (src : Services G Eta W F (Sum (Event C) E)) :
    Services (Code G) Eta W F (Sum (Event C) E) where
  packPartial := src.packPartial
  eta := src.eta
  goal := fun opening code => match code with
    | .ordinary g => src.goal opening g
    | .ready i ts => Erasure.note (fun b s => event view args opening i ts .beforeBody (some b) s)
    | .prefix i j ts g => Erasure.watch (stamp view args opening i j ts) (src.goal opening g)

abbrev dropMarks : Values W F (Sum (Event C) E) → Values W F E := Erasure.erase

/-- Only primitive services are premises: a foreign callback that examines
the listener's result type has no automatic transparency guarantee. -/
structure ServicesAgree (rich : Services G Eta W F (Sum (Event C) E)) (plain : Services G Eta W F E) : Prop where
  pack : rich.packPartial = plain.packPartial
  goal : ∀ opening g, Erasure.Sim dropMarks (rich.goal opening g) (plain.goal opening g)
  eta : ∀ opening e, Erasure.Sim dropMarks (rich.eta opening e) (plain.eta opening e)

variable {rich : Services G Eta W F (Sum (Event C) E)} {plain : Services G Eta W F E}

private theorem prefix_sim (same : ServicesAgree rich plain) (view : W → C) (args terms : List TypeTerm)
    (opening : Nat → Nat) (slot j : Nat) (gs : List G) :
    Erasure.Sim dropMarks (execute ((enriched view args rich).goal opening) (tagPrefix slot terms j gs))
      (execute (plain.goal opening) gs) := by
  induction gs generalizing j with
  | nil => simp only [tagPrefix,execute,sequence_done]; exact Erasure.note_silent _
  | cons g gs ih =>
    exact Erasure.seq (Erasure.watch_sim (stamp view args opening slot j terms)
      (fun _ _ _ _ => rfl) (same.goal opening g)) (ih (j+1))

private theorem goals_sim (same : ServicesAgree rich plain) (view : W → C) (args : List TypeTerm)
    (opening : Nat → Nat) (slot : Nat) (c : Clause G Eta) :
    Erasure.Sim dropMarks (goals (enriched view args rich) opening (decorate slot c)) (goals plain opening c) := by
  rw [goals_in_source_order,goals_in_source_order]
  apply Erasure.seq (prefix_sim same view args (support c) opening slot 0 c.head.prefixGoals)
  apply Erasure.seq (Erasure.word ((enriched view args rich).goal opening) (plain.goal opening) Code.ordinary
    c.body.goals (fun g _ => same.goal opening g))
  unfold etaGoal
  change Erasure.Sim dropMarks (match c.exit with | .keep _ => done | .eta _ _ _ e => rich.eta opening e) _
  cases c.exit with
  | keep => exact Erasure.silent _
  | eta _ _ _ e => exact same.eta opening e

theorem clause_sim (same : ServicesAgree rich plain) (view : W → C) (fuel slot : Nat) (c : Clause G Eta)
    (args : List TypeTerm) (dst : Option TypeTerm) (observed : List TypeTerm := args) :
    Erasure.Sim dropMarks (runClause fuel (enriched view observed rich) (decorate slot c) args dst)
      (runClause fuel plain c args dst) := by
  intro _ ok ok' no no' saved saved' f f' p p' yes hn hs hf hp s
  unfold runClause
  have sameTest (opening : Nat → Nat) : headProblem (enriched view observed rich).packPartial opening
      (decorate slot c) args dst = headProblem plain.packPartial opening c args dst := by
    change headProblem rich.packPartial opening c args dst = _
    rw [same.pack]
  simp only [sameTest]
  split
  · exact hn _
  · exact hp _ _
  · apply goals_sim same view observed _ slot c
    · intro b r r' hr reached
      dsimp only [enriched]
      rw [same.pack]
      exact yes _ _ _ hr reached
    · exact hn
    · exact hs
    · exact hf
    · exact hp

def marked (xs : List (Nat × Clause G Eta)) := xs.map (fun (i,c) => decorate i c)

private theorem scheduled (same : ServicesAgree rich plain) (view : W → C) (fuel : Nat)
    (name : TypeTerm) (args : List TypeTerm) (dst : Option TypeTerm) (xs : List (Nat × Clause G Eta))
    (observed : List TypeTerm) :
    Erasure.Sim dropMarks
      (alternatives ((enteredClauses name args.length (marked xs)).map
        (fun c => runClause fuel (enriched view observed rich) c args dst)))
      (alternatives ((enteredClauses name args.length (xs.map Prod.snd)).map
        (fun c => runClause fuel plain c args dst))) := by
  induction xs with
  | nil => apply Erasure.choices; exact .nil
  | cons x cs ih =>
    rcases x with ⟨i,c⟩
    have head : matchingHead name args.length (decorate i c) = matchingHead name args.length c := rfl
    simp only [enteredClauses,marked,List.map_cons,List.filter_cons,head]
    split
    · exact Erasure.alt (clause_sim same view fuel i c args dst observed) ih
    · exact ih

/-- Includes a caller that takes the first offer and drops the retry. The
captured word comes from the actual entry world, not a future retry world. -/
theorem offer_erases (same : ServicesAgree rich plain) (view : W → C) (fuel : Nat)
    (visible : W → List (Nat × Clause G Eta)) (live : List TypeTerm) (name : TypeTerm)
    (args : List TypeTerm) (dst : Option TypeTerm)
    (ok ok' no no' saved saved' fault fault' pause pause')
    (yes : Erasure.OnSuccess dropMarks ok ok') (hn : Erasure.At dropMarks no no')
    (hf : ∀ f, Erasure.At dropMarks (fault f) (fault' f))
    (hp : ∀ p, Erasure.At dropMarks (pause p) (pause' p)) (s : Session W) (observed : List TypeTerm := args) :
    dropMarks (offer fuel (enriched view observed rich) (fun w => marked (visible w)) live name args dst
      ok no saved fault pause s) =
      offer fuel plain (fun w => (visible w).map Prod.snd) live name args dst ok' no' saved' fault' pause' s := by
  unfold offer
  apply scheduled same
  · intro choice r r' hr reached
    cases choice with
    | none => exact hr reached
    | some v => exact yes _ r r' hr reached
  · exact hn
  · exact hn
  · exact hf
  · exact hp

theorem pinned_run_erases (same : ServicesAgree rich plain) (view : W → C) (fuel : Nat)
    (xs : List (Nat × Clause G Eta)) (world : W) (live : List TypeTerm) (name : TypeTerm) (args : List TypeTerm)
    (dst : Option TypeTerm) :
    dropMarks (run fuel (enriched view args rich) (marked xs) world live name args dst) =
      run fuel plain (xs.map Prod.snd) world live name args dst := by
  unfold run Mettapedia.Machines.OrderedProtocol.Offers.observe
  apply offer_erases same
  · intro v r r' hr reached; exact congrArg (Trace.answer v) (hr reached)
  · intro _; rfl
  · intro _ _; rfl
  · intro _ _; rfl

/-- Dense numbering is the special case of a word containing clauses only. -/
theorem run_erases (same : ServicesAgree rich plain) (view : W → C) (fuel : Nat)
    (xs : List (Clause G Eta)) (world : W) (live : List TypeTerm) (name : TypeTerm) (args : List TypeTerm)
    (dst : Option TypeTerm) :
    dropMarks (run fuel (enriched view args rich) (decorateAll xs) world live name args dst) =
      run fuel plain xs world live name args dst := by
  simpa [marked,decorateAll,List.map_map,Function.comp_def] using
    pinned_run_erases same view fuel (xs.zipIdx.map Prod.swap) world live name args dst

end Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadEvidence

