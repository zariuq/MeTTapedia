module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveClaims

/-!
# An inference gate with checked step, path and equation offers

The lists are independent. In particular a path is a single submitted
chain of calls, including the two states at every join. Its checker
does not reconstruct a chain from the available one-step answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths

open Mettapedia.OSLF.MeTTaIL Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments (Claim)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (Model)
open FormationLaws.Patterns (model)
open Mettapedia.Computability
open EngineCoded.Schematic (Decoder witness pattern)
open EngineCoded.Schematic.Uniform

def state : Decoder State := Decoder.pair Decode.typeExpr pattern

def chain {E : Type} [Coded E] (d : Decoder E) : Decoder (Chain E) :=
  Decoder.list (Decoder.pair state (Decoder.pair d state))

namespace Mode

instance codes : (m : Mode) → Coded m.Proof
  | .presentation => inferInstanceAs (Coded ReferenceStep.Witness)
  | .declared => inferInstanceAs (Coded (ReferenceStep.Witness × Lines))
  | .modulo => inferInstanceAs (Coded Lines)

def certificate : (m : Mode) → Decoder m.Proof
  | .presentation => witness
  | .declared => Decoder.pair witness Conversion.Decode.lines
  | .modulo => Conversion.Decode.lines

/-- All primitive certificates, retaining equal alternatives. -/
abbrev Offers (m : Mode) := List m.Proof × List Lines × List (Chain m.Proof)

variable (m : Mode) (env : RelationEnv) (l : LanguageDef.Source)

def generate (n : Nat) : m.Offers :=
  (m.certificate.upTo n,Conversion.Decode.lines.upTo n,(chain m.certificate).upTo n)

theorem generate_computable : CodeComputable m.generate :=
  m.certificate.upTo_computable.pair
    (Conversion.Decode.lines.upTo_computable.pair (chain m.certificate).upTo_computable)

def pathReplies (supply : m.Offers) (x y : State) : List (Chain m.Proof) :=
  supply.2.2.filter fun path => replay (m.step env l) x path y

theorem pathReplies_iff {supply : m.Offers} {x y : State} {path : Chain m.Proof} :
    path ∈ m.pathReplies env l supply x y ↔
      path ∈ supply.2.2 ∧ replay (m.step env l) x path y :=
  List.mem_filter

def test (supply : m.Offers) (c : Claim) (x y : State) (depth : Nat) : Bool :=
  match c with
  | .holds .step => supply.1.any fun p => m.step env l x p y
  | .holds .equation => supply.2.1.any fun p => equation env l x p y
  | .path => supply.2.2.any fun p => replay (m.step env l) x p y
  | .apart => apart depth x y

theorem observed_path (supply : m.Offers) (x y : State) (d : Nat) :
    m.test env l supply .path x y d ↔ m.pathReplies env l supply x y ≠ [] := by
  simp [test,pathReplies,List.any_eq_true]

theorem checked (supply : m.Offers) (c : Claim) (x y : State) (d : Nat)
    (h : m.test env l supply c x y d) :
    (model (m.guards env l)).claim c x.1 y.1 x.2 y.2 d := by
  cases c with
  | holds r =>
    cases r with
    | step =>
      obtain ⟨p,_,yes⟩ := List.any_eq_true.mp h
      exact (m.exact_steps env l x y).mp ⟨p,yes⟩
    | equation =>
      obtain ⟨p,_,yes⟩ := List.any_eq_true.mp h
      exact (equation_iff m env l x y).mp ⟨p,yes⟩
  | path =>
    obtain ⟨p,_,yes⟩ := List.any_eq_true.mp h
    exact sound (m.exact_steps env l) yes
  | apart => exact (apart_iff _ _ _ _).mp h

def gate (supply : m.Offers) : Gate where
  guards := m.guards env l
  check c A B x y d := m.test env l supply c (A,x) (B,y) d
  sound c A B x y d := m.checked env l _ c (A,x) (B,y) d

private theorem cofinal {E : Type} [Coded E] (r : Decoder E) (p : E → Bool) (x : E)
    (yes : p x) : ∃ k, ∀ n ≥ k, (r.upTo n).any p :=
  ⟨code x + 1,fun _ le => List.any_eq_true.mpr ⟨x,r.mem_upTo _ le,yes⟩⟩

private theorem monotone {E : Type} [Coded E] (r : Decoder E) (p : E → Bool) {n k : Nat}
    (le : k ≤ n) (yes : (r.upTo k).any p) : (r.upTo n).any p := by
  obtain ⟨x,seen,good⟩ := List.any_eq_true.mp yes
  obtain ⟨i,inside,rfl⟩ := List.mem_map.mp seen
  exact List.any_eq_true.mpr ⟨_,List.mem_map.mpr
    ⟨i,List.mem_range.mpr ((List.mem_range.mp inside).trans_le le),rfl⟩,good⟩

theorem test_mono {n k : Nat} (le : k ≤ n) {c : Claim} {x y : State} {d : Nat}
    (h : m.test env l (m.generate k) c x y d) : m.test env l (m.generate n) c x y d := by
  cases c with
  | holds r =>
    cases r with
    | step => exact monotone m.certificate _ le h
    | equation => exact monotone Conversion.Decode.lines _ le h
  | path => exact monotone (chain m.certificate) _ le h
  | apart => exact h

theorem covers {c : Claim} {x y : State} {d : Nat}
    (h : (model (m.guards env l)).claim c x.1 y.1 x.2 y.2 d) :
    ∃ k, ∀ n ≥ k, m.test env l (m.generate n) c x y d := by
  cases c with
  | holds r =>
    cases r with
    | step =>
      obtain ⟨p,yes⟩ := (m.exact_steps env l x y).mpr h
      exact cofinal m.certificate (fun p => m.step env l x p y) p yes
    | equation =>
      obtain ⟨p,yes⟩ := (equation_iff m env l x y).mpr h
      exact cofinal Conversion.Decode.lines (fun p => equation env l x p y) p yes
  | path =>
    obtain ⟨p,yes⟩ := complete (m.exact_steps env l) h
    exact cofinal (chain m.certificate) (fun p => replay (m.step env l) x p y) p yes
  | apart => exact ⟨0,fun _ _ => (apart_iff _ _ _ _).mpr h⟩

theorem test_iff (c : Claim) (x y : State) (d : Nat) :
    (∃ n, m.test env l (m.generate n) c x y d) ↔
      (model (m.guards env l)).claim c x.1 y.1 x.2 y.2 d := by
  constructor
  · rintro ⟨n,h⟩
    exact m.checked env l _ c x y d h
  · intro h
    obtain ⟨k,yes⟩ := m.covers env l (x := x) (y := y) h
    exact ⟨k,yes k le_rfl⟩

end Mode
end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths
