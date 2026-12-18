module

public import Mettapedia.GSLT.Compilation.Correctness.StageReadings
public import Mettapedia.GSLT.Compilation.Correctness.FormationTransport

/-!
# Transport of typed observations between declared languages

An interpretation specifies the destination of each rule position.
Each individual visit can select any matching destination formation.
A successful test transports the entire typed derivation, including
the ambient object context and the proof tree at every scoped call.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.SymbolMap

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef (mapTypeExpr)
open ModuleReplay (Offer accept record accept_all)
open TypedFirings (visits)
open ContextualReduction (Judgment)
open FormationImages (types pairs aligned)

abbrev reader (A : Stage) := A.entry.installation.receiver
abbrev Choice (A : Stage) := (reader A).Selection
abbrev Ticket (A : Stage) := Offer (reader A)

variable {A B C : Stage} (f : SymbolMap A B)

def question (q : Judgment) : Judgment :=
  let s := f.presentation.symbols
  Judgment.mk (LanguageDef.WellSorted.FreeTypeContext.map s q.free)
    (types s q.ambient) (mapTypeExpr s q.input) (mapTypeExpr s q.output)

def send (p : A.Visit) (ys : List (Ticket B)) : B.Visit :=
  ⟨f.question p.question,f.term p.before,f.proof p.proof,f.term p.after,ys⟩

def matching (i : Choice A) (j : Choice B) :=
  aligned f.presentation (reader A).sites (reader B).sites i j

def sends (xs : List (Ticket A)) (ys : List (Ticket B)) : Bool :=
  match xs.mapM (accept (reader A)),ys.mapM (accept (reader B)) with
  | some a,some b =>
      B.entry.source.retains (reader B) b &&
      pairs f.presentation (reader A).sites (reader B).sites a b
  | _,_ => false

theorem sends_iff (xs ys) :
    f.sends xs ys ↔
    ∃ a : List (Choice A), ∃ b : List (Choice B),
      a.map (record (reader A)) = xs ∧ b.map (record (reader B)) = ys ∧
      B.entry.source.Respects (reader B) b ∧ List.Forall₂ f.matching a b := by
  simp only [← accept_all]
  unfold sends
  cases xs.mapM (accept (reader A)) <;> cases ys.mapM (accept (reader B)) <;>
    simp [B.entry.source.retains_iff]
  intro _
  exact FormationImages.pairs_iff f.presentation (reader A).sites (reader B).sites _ _

theorem submitted (p : A.Visit) (ys : List (Ticket B)) (h : p.observed)
    (ok : f.sends p.sites ys) :
    (f.send p ys).observed := by
  obtain ⟨tr,_,exactSites⟩ := h
  obtain ⟨a,b,ha,hb,kept,forms⟩ := (f.sends_iff _ _).mp ok
  have original := (accept_all (reader A) p.sites (visits tr)).mpr exactSites
  have eq := (accept_all (reader A) p.sites a).mpr ha
  obtain rfl := Option.some.inj (original.symm.trans eq)
  obtain ⟨u,order⟩ := FormationImages.trace f.presentation (T := (reader B).sites) tr forms
  refine ⟨u,?_,?_⟩
  · erw [order]
    exact kept
  · erw [order]
    exact hb

theorem transfer (p : A.Visit) (ys : List (Ticket B)) {n : Nat}
    (checked : p.verify n) (ok : f.sends p.sites ys) :
    ∃ k, ∀ m ≥ k, B.Offered m B.result ∧ (f.send p ys).verify m := by
  have seen := f.submitted p ys (ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ checked) ok
  obtain ⟨k,ready⟩ := (B.joint (fun _ : Unit => f.send p ys)).mp (fun _ => seen)
  exact ⟨k,fun m le => ⟨(ready m le).1,(ready m le).2 ()⟩⟩

#print axioms sends_iff
#print axioms submitted
#print axioms transfer

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.SymbolMap
