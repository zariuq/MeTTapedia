module

public import Mettapedia.GSLT.Compilation.Correctness.GuardedSearch
public import Mettapedia.GSLT.Compilation.Correctness.SourceBindings
public import Mettapedia.GSLT.Compilation.Correctness.StructuralEquality
public import Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay

/-!
# Replaying scoped guard certificates

A citation selects a source position, checked formation and substitution
or a particular hypothesis. The reader recomputes the conclusion and
the entire body from those data, including all member requests and the
freshness tests. A proof with a different context, child order or
multiplicity cannot justify a requested sequent by a stale citation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.Replay

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricDecode (Declarations)
open ParametricSource (objects constructors relations arities frame)
open HypotheticalJudgments (Sequent JudgmentAt)
open GuardedPremises (Query Facts Test Code Requires Holds)
open SortInstantiation (atContext under)
open Hosting.Premises

variable {H : Sorts} {V : Type}

open Hosting.Premises.ReturnReplay (Reader Move replay step)
open Hosting.Premises.CallReturn (Evaluation Walk Step)
variable (d : Declarations H) (B : Frame (objects d V))
  [DecidableEq V] [DecidableEq B.Names] (C : GuardedPremises.Interpretation B)

local instance requestEq : DecidableEq (Request d B) := PremiseValues.sourceRequestEq d B

section Selection

/- A use may be restricted to the exact sort assignments or local
contexts selected by the author. The check is performed at every call. -/
variable (allow : Site d → List (Ty H V) → Prop) [∀ s Ω, Decidable (allow s Ω)]

def body : Request d B → Citation d B → Option (Command d B)
  | ⟨Γ,hs,j⟩,.hypothesis index =>
    if h : index < hs.length then
      if (⟨Γ,hs,j⟩ : Request d B) = ⟨Γ,hs,hs[index]⟩ then some (.yield ()) else none
    else none
  | ⟨Γ,hs,j⟩,.rule site Ω σ θ =>
    if ¬ allow site Ω then none
    else if h : Γ = Ω then
      let base : Context d B Ω := h ▸ hs
      let answer := GuardedPremises.supply θ (GuardedPremises.unit B) (GuardedPremises.empty B)
        (atContext σ site.body.2)
      if (⟨Γ,hs,j⟩ : Request d B) = ⟨Ω,base,answer⟩ then
        GuardedPremises.compile C σ θ site.body.1 base
      else none
    else none

theorem body_iff {q id b} :
    body d B C allow q id = some b ↔ (selected d B C allow).entry q id b := by
  constructor
  · intro h
    obtain ⟨Γ,hs,j⟩ := q
    cases id with
    | hypothesis index =>
      rw [body] at h
      split at h
      · rename_i hi
        split at h
        · rename_i same
          obtain rfl := Option.some.inj h
          rw [same]
          exact .hypothesis Γ hs ⟨index,hi⟩
        · contradiction
      · contradiction
    | rule site Ω σ θ =>
      rw [body] at h
      split at h
      · contradiction
      rename_i enabled
      split at h
      · rename_i same
        subst Ω
        dsimp only at h
        split at h
        · rename_i goal
          rw [goal]
          exact .rule site Γ (not_not.mp enabled) σ θ hs b h
        · contradiction
      · contradiction
  · intro h
    cases h with
    | hypothesis Γ hs index => simp [body,index.isLt]
    | rule site _ allowed σ θ hs _ ready => simpa [body,allowed] using ready


/-- The caller supplies terms in the scopes of the original binding
occurrences. Every actual application is reconstructed by the reader. -/
inductive Ticket where
  | hypothesis (position : Nat)
  | rule (s : Site d) (Ω : List (Ty H V)) (σ : ArgumentsAt d (V := V) s.position)
      (values : SourceBindings.Candidate s σ B Ω)

def offer : Citation d B → Ticket d B
  | .hypothesis position => .hypothesis position
  | .rule s Ω σ θ => .rule s Ω σ (SourceBindings.expand s σ B Ω θ)

def receive : Ticket d B → Option (Citation d B)
  | .hypothesis position => some (.hypothesis position)
  | .rule s Ω σ values =>
    (SourceBindings.read s σ B Ω values).map (.rule s Ω σ)

omit [DecidableEq V] [DecidableEq B.Names] in
theorem receive_offer (id : Citation d B) : receive d B (offer d B id) = some id := by
  cases id with
  | hypothesis => rfl
  | rule s Ω σ θ => simp [receive,offer,SourceBindings.recovers]

omit [DecidableEq V] [DecidableEq B.Names] in
theorem receive_iff (ticket : Ticket d B) (id : Citation d B) :
    receive d B ticket = some id ↔ offer d B id = ticket := by
  constructor
  · intro h
    cases ticket with
    | hypothesis position => cases h; rfl
    | rule s Ω σ values =>
      rw [receive,Option.map_eq_some_iff] at h
      obtain ⟨θ,valid,rfl⟩ := h
      rw [offer,(SourceBindings.read_iff s σ B Ω values θ).mp valid]
  · rintro rfl
    exact receive_offer _ _ _

def reader : Reader (selected d B C allow) (Ticket d B) where
  clause q ticket := (receive d B ticket).bind fun id => (body d B C allow q id).map (id,·)
  entered := by
    intro q ticket r b h
    obtain ⟨id,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b',ok,e⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (body_iff d B C allow).mp ok
  test := GuardedPremises.Test.decide
  checked := fun h => (GuardedPremises.Test.decide_iff _).mp h
  sameRequest q r := decide (q = r)
  transport := by
    intro q available v h e
    have : q = available := of_decide_eq_true h
    exact this.symm ▸ e


abbrev State := CallReturn.State (Request d B) Unit (Test B)
abbrev Event := CallReturn.Event (Request d B) Unit (Test B) (Citation d B)
abbrev Instruction := Move (Request d B) Unit (Ticket d B)

/-- A guard result is never supplied by the certificate. Replay checks
the actual operands in the reconstituted body. -/
def record : Event d B → Option (Instruction d B)
  | .enter id => some (.enter (offer d B id))
  | .checked _ => some .test
  | .push q => some (.push q)
  | .pop v => some (.pop v)
  | .yield v => some (.yield v)
  | .fresh .. => none

theorem record_step {before after event}
    (h : Step (selected d B C allow) before event after) :
    ∃ move, record d B event = some move ∧
      step (reader d B C allow) #[] before move = some after := by
  cases h with
  | enter h =>
    have ok := (body_iff d B C allow).mpr h
    refine ⟨_,rfl,?_⟩
    simp [step,reader,receive_offer,ok]
  | check h =>
    refine ⟨_,rfl,?_⟩
    simp [step,reader,(Test.decide_iff _).mpr h]
  | push => exact ⟨_,rfl,by simp [step,reader]⟩
  | yield => exact ⟨_,rfl,by simp [step]⟩
  | pop => exact ⟨_,rfl,by simp [step]⟩
  | fresh no => cases no

def follow (steps : List (Instruction d B)) (s : State d B) :=
  replay (reader d B C allow) #[] (fun _ _ => 1) steps s

theorem record_walk {before after log}
    (h : Walk (selected d B C allow) before log after) :
    ∃ moves, log.mapM (record d B) = some moves ∧
      follow d B C allow moves before = some (after,moves.length) := by
  induction h with
  | refl => exact ⟨[],rfl,rfl⟩
  | step edge _ ih =>
    obtain ⟨move,m,ok⟩ := record_step d B C allow edge
    obtain ⟨rest,r,finish⟩ := ih
    refine ⟨move :: rest,by simp [List.mapM_cons,m,r],?_⟩
    unfold follow at *
    simp [replay,ok,finish,Nat.add_comm]

def verify (q : Request d B) (moves : List (Instruction d B)) : Bool :=
  match follow d B C allow moves ⟨.call q,[]⟩ with
  | some (⟨.returned (),[]⟩,_) => true
  | _ => false

theorem verified (q : Request d B) (moves : List (Instruction d B))
    (ok : verify d B C allow q moves) :
    ∃ log, Evaluation (selected d B C allow) (.call q) () log := by
  unfold verify at ok
  split at ok
  · rename_i _ result
    have empty : ReturnReplay.Results.Valid (selected d B C allow) #[] := by
      intro i q v h
      simp at h
    obtain ⟨tr,h⟩ := ReturnReplay.replay_sound (reader d B C allow) empty (fun _ _ => 1) result
    exact ⟨tr,(CallReturn.walk_iff _).mp h⟩
  · contradiction

theorem verify_iff (q : Request d B) :
    (∃ moves, verify d B C allow q moves) ↔
      ∃ log, Evaluation (selected d B C allow) (.call q) () log := by
  constructor
  · rintro ⟨moves,h⟩
    exact verified d B C allow q moves h
  · rintro ⟨log,e⟩
    obtain ⟨moves,_,h⟩ := record_walk d B C allow ((CallReturn.walk_iff _).mpr e)
    exact ⟨moves,by simp [verify,h]⟩

end Selection

def check := verify d B C (fun _ _ => True)

/-- Replay is total on finite certificates. Existence of an accepted
certificate is equivalent to derivability. No step of this proof needs
a procedure deciding the absence of a derivation. -/
theorem check_iff (q : Request d B) :
    (∃ moves, check d B C q moves) ↔ Derives d B C q := by
  rw [← execution_iff]
  exact verify_iff d B C (fun _ _ => True) q

theorem checked (q : Request d B) (moves : List (Instruction d B))
    (ok : check d B C q moves) : Derives d B C q :=
  (check_iff d B C q).mp ⟨moves,ok⟩

end Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.Replay

#print axioms Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.Replay.verify_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.Replay.check_iff
