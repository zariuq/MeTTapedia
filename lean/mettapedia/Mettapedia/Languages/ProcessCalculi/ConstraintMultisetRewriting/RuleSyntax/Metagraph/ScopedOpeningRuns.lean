module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpeningSupply
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRoundCheck

/-! # Runs with an actual, separately chosen scope for each application
Every successful event retains its concrete activation and principal
assignment. The public projection selects the body for *that* opening;
it does not forget which variables in the body belong to the caller. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Activation
open Mettapedia.OSLF.Binding
open ScopedEncoding (Scope)
variable {S : Signature} {L C O I V : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
local notation "D" => decl locals captures
variable [DecidableEq S.Srt] [DecidableEq L] [DecidableEq C] [DecidableEq O]
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "R" => ScopedOccurrences.Roots (S:=Ext S (decl locals captures)) outer

abbrev Raw (d : V → MetaArity S) (O I : Type) := I × Nat × ScopedTransfers.Live.Entry S d O

structure Machine (d : V → MetaArity S) (outer : O → Scope (Ext S d)) (I : Type) where
  roots : ScopedOccurrences.Roots (S:=Ext S d) outer
  reserved : Finset Nat
  log : List (Raw d O I)

variable (P : Program locals captures O I)
abbrev PublicEvent := (i : I) × Receipt D O (locals (P.localOf i))
abbrev View (outer : O → Scope (Ext S (decl locals captures))) := ScopedOccurrences.Roots (S:=Ext S D) outer × List (PublicEvent P)

def display (event : Raw D O I) : PublicEvent P :=
  ⟨event.1,readback (key event.2.1 (P.localOf event.1)) event.2.2⟩

def project (s : Machine D outer I) : View P outer :=
  (s.roots,s.log.map (display P))

def readStep (s : View P outer) (i : I) : Option (View P outer) :=
  (direct s.1 (P.schema i)).map (fun en => (en.2,⟨i,en.1⟩::s.2))

variable (captureScopes : C → Finset Nat)
variable (offer : Machine (decl locals captures) outer I → I → Nat)
def picked (s : Machine D outer I) (i : I) :=
  choose (used captureScopes s.reserved s.roots (P.schema i)) (offer s i)

def next (s : Machine D outer I) (i : I) : Option (Machine D outer I) :=
  (issue s.roots (P.localOf i) (P.schema i) (fun _ => picked P captureScopes offer s i)).map
    (fun z => ⟨z.2.2,insert z.1 s.reserved,(i,z.1,z.2.1)::s.log⟩)

theorem issued_fresh {s t : Machine D outer I} {i : I} (ok : next P captureScopes offer s i = some t) :
    ∃ n e, n ∉ s.reserved ∧ t.reserved = insert n s.reserved ∧ t.log = (i,n,e)::s.log ∧
      ScopedTransfers.Live.attempt s.roots (openRule (key n (P.localOf i)) (P.schema i)) = some (e,t.roots) := by
  obtain ⟨z,actual,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [original] at actual
  obtain ⟨⟨e,after⟩,ran,rfl⟩ := Option.map_eq_some_iff.mp actual
  refine ⟨_,e,?_,rfl,rfl,ran⟩
  intro hit
  apply choose_free _ _ (Finset.mem_union_left _ hit)

theorem step_exact (s : Machine D outer I) (i : I) :
    (next P captureScopes offer s i).map (project P) = readStep P (project P s) i := by
  let pick := fun (_ : Unit) => picked P captureScopes offer s i
  have fresh := not_mentioned captureScopes s.reserved s.roots (P.localOf i) (P.schema i) (pick ())
    (choose_free _ _)
  have matched := issued_exact s.roots (P.localOf i) (P.schema i) pick fresh
  unfold readStep; rw [show (project P s).1=s.roots from rfl,← matched]
  unfold next; rw [Option.map_map,Option.map_map]
  rfl

theorem word_exact (s : Machine D outer I) (word : List I) :
    (JointRound.run (next P captureScopes offer) s word).map (project P) =
      JointRound.run (readStep P) (project P s) word := by
  induction word generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [JointRound.run,← step_exact P captureScopes offer]
    cases h : next P captureScopes offer s i with
    | none => rfl
    | some t => exact ih t

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Activation
