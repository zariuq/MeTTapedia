module

public import Mettapedia.GSLT.Compilation.DemandTarget
public import Mettapedia.GSLT.LanguageDef.Extension

/-! # Authored halt rows for a demand query

Attaching halt declarations equips a program with a first-hit observer.
Multiple rows request a disjunction. To ask for a conjunction, a rule can
produce one distinguished success row once all its inputs are present.
-/


@[expose] public section

namespace Mettapedia.GSLT.Compilation.HaltDeclarations

open LanguageDef.Extension DemandTarget DemandExecution DemandCompletion DemandSaturation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions (Relations)

inductive Declaration where
  | halt (target : Expr)

def codec : ExactDeclarationCodec Declaration Expr where
  encode := Declaration.halt
  decode := fun | .halt target => target
  decode_encode _ := rfl
  encode_decode source := by cases source; rfl

def layer (Base : Type) := ExactDeclarationCodec.layer Base codec

def hits (targets rows : List Expr) : Bool :=
  targets.any fun target => decide (target ∈ rows)

@[simp] theorem hits_iff (targets rows : List Expr) :
    hits targets rows = true ↔ ∃ target ∈ targets, target ∈ rows := by simp [hits]

def seek {R : Relations} (source : AnswerSource R)
    (query : (layer Rules).toExtensionLayer.Total) (seed : List Expr) (fuel : Nat) : Option Nat :=
  firstObserved source query.1 (hits query.2) fuel 0 seed.eraseDups

/-- An emitted hit has a derivation in the original program. Each declared
derivable target guarantees eventual success for the disjunctive query. -/
theorem seek_iff {R : Relations} (source : AnswerSource R)
    (query : (layer Rules).toExtensionLayer.Total) (ready : ExecutableReads query.1) (seed : List Expr) :
    (∃ fuel hit, seek source query seed fuel = some hit) ↔
      ∃ target : Expr, List.Mem target query.2 ∧ target ∈ closure R query.1 seed := by
  constructor
  · rintro ⟨fuel, hit, answer⟩
    have seen := ((firstObserved_spec source query.1 seed (hits query.2) fuel 0 hit).mp answer).2.2.1
    obtain ⟨target, declared, found⟩ := (hits_iff _ _).mp seen
    exact ⟨target, declared, tableAt_sound source ready seed hit target found⟩
  · rintro ⟨target, declared, reachable⟩
    obtain ⟨n, found⟩ := tableAt_complete source ready seed reachable
    have seen : ∃ n, hits query.2 (tableAt source query.1 seed n) = true :=
      ⟨n, (hits_iff _ _).mpr ⟨target, declared, found⟩⟩
    let hit := Nat.find seen
    exact ⟨hit, hit, (firstObserved_spec source query.1 seed (hits query.2) hit 0 hit).mpr
      ⟨by omega, by omega, Nat.find_spec seen, fun k _ lt => Nat.find_min seen lt⟩⟩

example (rows : List Expr) : hits [] rows = false := rfl
example : hits [.sym 1, .sym 2] [.sym 2] = true := by decide
example : hits [.sym 1, .sym 2] [.sym 3] = false := by decide

end Mettapedia.GSLT.Compilation.HaltDeclarations
