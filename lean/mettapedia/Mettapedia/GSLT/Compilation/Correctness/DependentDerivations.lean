module

public import Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
public import Mettapedia.GSLT.Compilation.Hosting.Premises.LeastModel

/-!
# Derivation of dependent judgments by scoped calls

A source inference has one position and a telescope of arguments.
An activation chooses a substitution at a particular ambient context.
The machine checks its typing evidence and then requests every child
in source order. The order in which the caller supplied the arguments
is separate from the order retained in this evidence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentFormation (Answers)
open DependentFormation.Standard (decoder choices Evidence)
open FormationSensitiveRuleSignature (judgment)
open ModuleSource.JudgmentTelescopes (Header Rule)
open DependentSignatures (Profile)

variable {n m : Nat}

open Hosting.Premises
open Hosting.Premises.CallReturn (Body Evaluation withoutFresh)

abbrev Inputs (ds : Signature) := Request ds → Unit → Prop

structure Packet where
  questions : List Check
  evidence : Receipts questions

def Packet.verify (e : Entry) (p : Packet) := replay e p.questions p.evidence

variable {ds : Signature}

def children : List (Request ds) → Body (Request ds) Unit Packet
  | [] => .yield ()
  | q :: qs => .invoke q fun _ => children qs

def instructions (f : Family ds) (h : Receipts f.checks) : Body (Request ds) Unit Packet :=
  .check ⟨f.checks,h⟩ (children f.children)

theorem read_children (qs : List (Request ds)) (e : Entry) (D : Inputs ds) :
    (withoutFresh (children qs)).holdsIn (fun g => g.verify e) D () ↔ ∀ q ∈ qs, D q () := by
  induction qs with
  | nil => simp [children,withoutFresh,Body.holdsIn]
  | cons q qs ih =>
    simp [children,withoutFresh,Body.holdsIn,ih]
    intro _
    exact ⟨fun ⟨⟨⟩,h⟩ => h,fun h => ⟨(),h⟩⟩

theorem instructions_iff (e : Entry) (D : Inputs ds) (f : Family ds) :
    (∃ h, (withoutFresh (instructions f h)).holdsIn (fun g => g.verify e) D ()) ↔
      Valid e f.checks ∧ ∀ q ∈ f.children, D q () := by
  simp only [instructions,withoutFresh,Body.holdsIn,read_children]
  simp only [Packet.verify,exists_and_right,replay_iff]

variable (L : Language)
abbrev Index := Fin L.instructions.length
abbrev atIndex (i : Index L) := L.instructions.get i

inductive Citation where
  | hypothesis {depth : Nat} (Γ : Context depth) (hs : List (Call L.judgments depth))
      (position : Fin hs.length)
  | rule (i : Index L) {depth : Nat} (Γ : Context depth) (hs : List (Call L.judgments depth))
      (σ : Assignment (atIndex L i).size depth)

def activate : Citation L → Instance L.judgments
  | .hypothesis Γ hs i =>
    let q : Request L.judgments := ⟨_,Γ,hs,hs.get i⟩
    ⟨q,⟨q.guards,[]⟩⟩
  | .rule i Γ hs σ => instantiate (atIndex L i) Γ hs σ

def machine : CallReturn.Program (Request L.judgments) Unit Packet (Citation L) where
  entry q id b := q = (activate L id).result ∧
    ∃ h, b = instructions (activate L id).obligations h
  holds p := p.verify L.entry

/-- Local hypotheses belong to a sequent. A premise leaf stands for
an entire sequent supplied by the surrounding derivation. Both check
all the types, including hypotheses not cited in the proof. -/
inductive OpenProof (leaves : Request L.judgments → Prop) : Request L.judgments → Prop where
  | premise (q : Request L.judgments) (available : leaves q)
      (checked : Valid L.entry q.guards) : OpenProof leaves q
  | hypothesis {n : Nat} (Γ : Context n) (hs : List (Call L.judgments n))
      (j : Call L.judgments n) (member : j ∈ hs)
      (checked : Valid L.entry (Request.guards ⟨n,Γ,hs,j⟩)) :
      OpenProof leaves ⟨n,Γ,hs,j⟩
  | rule (i : Index L) {n : Nat} (Γ : Context n) (hs : List (Call L.judgments n))
      (σ : Assignment (atIndex L i).size n)
      (checked : Valid L.entry (instantiate (atIndex L i) Γ hs σ).obligations.checks)
      (premises : ∀ q ∈ (instantiate (atIndex L i) Γ hs σ).obligations.children, OpenProof leaves q) :
      OpenProof leaves (instantiate (atIndex L i) Γ hs σ).result

/-- A derivation discharges every premise leaf. -/
abbrev Derives := OpenProof L (fun _ => False)

theorem answer_iff (q : Request L.judgments) :
    (machine L).leastModel q () ↔ Derives L q := by
  constructor
  · intro h
    refine (machine L).leastModel_le (answers := fun goal _ => Derives L goal) ?_ q () h
    rintro goal ⟨⟩ ⟨id,b,⟨rfl,cert,rfl⟩,ok⟩
    obtain ⟨valid,children⟩ := (instructions_iff L.entry
      (fun goal _ => Derives L goal) (activate L id).obligations).mp ⟨cert,ok⟩
    cases id with
    | hypothesis Γ hs i => exact .hypothesis Γ hs _ (List.get_mem hs i) valid
    | rule i Γ hs σ => exact .rule i Γ hs σ valid children
  · have one (id : Citation L) (valid : Valid L.entry (activate L id).obligations.checks)
        (children : ∀ q ∈ (activate L id).obligations.children, (machine L).leastModel q ()) :
        (machine L).leastModel (activate L id).result () := by
      obtain ⟨h,ok⟩ := (instructions_iff L.entry (machine L).leastModel
        (activate L id).obligations).mpr ⟨valid,children⟩
      rw [← CallReturn.Program.consequence_leastModel]
      exact ⟨id,_,⟨rfl,h,rfl⟩,ok⟩
    intro h
    induction h with
    | premise _ no _ => exact False.elim no
    | hypothesis Γ hs j mem valid =>
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
      exact one (.hypothesis Γ hs i) valid (fun _ m => by cases m)
    | rule i Γ hs σ valid _ ih => exact one (.rule i Γ hs σ) valid ih

/-- The selected theory has a certificate for every declaration,
and the given sequent has a complete execution. -/
theorem execution_iff (q : Request L.judgments) :
    (∃ proof, replay L.entry L.declarations proof ∧
      ∃ tr, Evaluation (machine L) (.call q) () tr) ↔ Formed L ∧ Derives L q := by
  rw [exists_and_right,verified,← answer_iff]
  exact and_congr_right (fun _ => ((machine L).leastModel_iff_derivable q ()).symm)

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.execution_iff
