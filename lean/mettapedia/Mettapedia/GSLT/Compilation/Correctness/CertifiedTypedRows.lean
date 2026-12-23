module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRanks
public import Mettapedia.GSLT.Compilation.Correctness.OrderedHeaderSorts
public import Mettapedia.GSLT.Compilation.Correctness.DependentProofActions
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedRowTables

/-!
# Relating authored provider rows to dependent judgment proofs

The provider supplies an actual tuple and a complete inference record.
A dependent language reads that tuple in declaration order. The
additional submitted log proves that exact call, at the caller's
context, with no imported hypotheses. The two forms of evidence
remain available independently on the resulting row.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.TypedRows

open Paths (Mode)
open DependentJudgments (Language Context Call Term Receipts Formed Derives Valid readCall
  replay review accept forward)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL Syntax

abbrev Key (n : Nat) := String × List (Term n)

structure Fact (m : Mode) (L : Language) (n : Nat) where
  origin : Primitive.Row m
  goal : Call L.judgments n
  proof : DependentJudgments.Record L

variable {m : Mode} {L : Language} {n : Nat}

def key (x : Fact m L n) : Key n := DependentJudgments.Headers.key x.goal

def tuple (x : Fact m L n) : List (Term n) := forward x.goal.values

def request (Γ : Context n) (c : Call L.judgments n) : DependentJudgments.Request L.judgments :=
  ⟨n,Γ,[],c⟩

def parse (L : Language) (n : Nat) (x : Primitive.Row m) : Option (Call L.judgments n) := do
  let a := x.1.1
  guard (a.tuple.all (·.isGroundAt n))
  readCall L.entry L.judgments (fun _ => none) ⟨a.head,a.tuple⟩

theorem parse_iff (x : Primitive.Row m) (q : Call L.judgments n) :
    parse L n x = some q ↔
      (∀ a ∈ x.1.1.tuple, a.isGroundAt n) ∧
      readCall L.entry L.judgments (fun _ => none) ⟨x.1.1.head,x.1.1.tuple⟩ = some q := by
  by_cases ok : x.1.1.tuple.all (·.isGroundAt n)
  · simp only [parse,ok,guard,↓reduceIte,Option.pure_def,Option.bind_eq_bind,Option.bind_some]
    exact (and_iff_right (List.all_eq_true.mp ok)).symm
  · have no := mt List.all_eq_true.mpr ok
    simp [parse,ok,no]

theorem declared {x : Primitive.Row m} {q : Call L.judgments n}
    (seen : parse L n x = some q) :
    (DependentJudgments.Headers.key q).1 = x.1.1.head ∧
    DependentJudgments.readTelescope L.entry (fun _ => none)
      (L.judgments.get q.index).telescope Fin.elim0 x.1.1.tuple = some (forward q.values) := by
  have read := ((parse_iff x q).mp seen).2
  dsimp only [readCall] at read
  split at read
  · rename_i bound
    obtain ⟨xs,readValues,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨values,vector,eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj eq
    have name := List.findIdx_getElem (w := bound)
    rw [(DependentJudgments.vector_iff _ _).mp vector] at readValues
    exact ⟨beq_iff_eq.mp name,readValues⟩
  · contradiction

def Verified (Γ : Context n) (x : Fact m L n) :=
  DependentJudgments.review L #[] (request (L := L) Γ x.goal) x.proof = true

def Reads (Γ : Context n) (x : Fact m L n) : Prop :=
  parse L n x.origin = some x.goal ∧ Verified Γ x

theorem Verified.derived {Γ : Context n} {x : Fact m L n} (seen : Verified Γ x) :
    Derives L (request (L := L) Γ x.goal) := by
  have valid : Hosting.Premises.ReturnReplay.Results.Valid (DependentJudgments.machine L) #[] := by
    intro i r v h
    simp at h
  exact (DependentJudgments.review_iff L valid _).mp ⟨x.proof,seen⟩

theorem Verified.fields {Γ : Context n} {x : Fact m L n} (seen : Verified Γ x) :
    Valid L.entry (x.goal.requirements Γ) := by
  have root := seen.derived.root
  exact root

theorem Verified.typed {Γ : Context n} {x : Fact m L n} (seen : Verified Γ x) :
    (∃ h, replay L.entry (x.goal.requirements Γ) h) ∧
    ∀ i : Fin (L.judgments.get x.goal.index).count,
      FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ
        (x.goal.values i.rev) ((key x).2.get ⟨i.val,by simp [key,DependentJudgments.Headers.key,
          DependentJudgments.Headers.sorts]⟩) := by
  refine ⟨(DependentJudgments.replay_iff ..).mpr seen.fields,?_⟩
  intro i
  simp only [key,DependentJudgments.Headers.key,DependentJudgments.Headers.sorts,
    List.get_eq_getElem,List.getElem_ofFn]
  exact ((DependentJudgments.slots_iff ..).mp seen.fields).2 i.rev

def readOne (L : Language) (Γ : Context n) (x : Primitive.Row m)
    (log : DependentJudgments.Record L) : Option (Fact m L n) := do
  let q ← parse L n x
  guard (review L #[] (request (L := L) Γ q) log)
  return ⟨x,q,log⟩

theorem readOne_iff (Γ : Context n) (x : Primitive.Row m) (log : DependentJudgments.Record L)
    (y : Fact m L n) :
    readOne L Γ x log = some y ↔ y.origin = x ∧ y.proof = log ∧ Reads Γ y := by
  obtain ⟨r,q,p⟩ := y
  unfold readOne
  cases h : parse L n x with
  | none =>
    constructor
    · intro bad
      contradiction
    · rintro ⟨rfl,_,read,_⟩
      rw [h] at read
      contradiction
  | some z =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    by_cases ok : review L #[] (request (L := L) Γ z) log
    · simp only [guard,ok,↓reduceIte,Option.pure_def,Option.bind_some,
        Option.some.injEq,Fact.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl,rfl⟩
        exact ⟨rfl,rfl,h,ok⟩
      · rintro ⟨rfl,rfl,read,_⟩
        exact ⟨rfl,Option.some.inj (h.symm.trans read),rfl⟩
    · constructor
      · simp [ok,guard]
      · rintro ⟨rfl,rfl,read,valid⟩
        obtain rfl := Option.some.inj (h.symm.trans read)
        exact (ok valid).elim

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.TypedRows
