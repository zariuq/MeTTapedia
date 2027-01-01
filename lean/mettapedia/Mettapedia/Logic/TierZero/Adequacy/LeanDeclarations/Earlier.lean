module

public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Source
public import Mettapedia.Logic.TierZero.Adequacy.LeanPresDeclOwner

/-!
# The earlier admission judgment

A block carries finite lists of claims. The formation premise accounts
for each use of a typing judgment, and asks that the block is laid out
as the kernel lays it out (`Block.LaidOut`). Every claim must
independently be accepted, in the signature appropriate to that phase.
The earlier owner computes the new recursors and equations from the block.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Earlier

open Mettapedia.Languages.Lean.Spec
open LeanExt.Owner
open Mettapedia.Logic.TierZero.LogicalFramework (Frame)

variable (ext : Bool) (pg : ProjGuardPolicy) (p : AxiomPolicy) (fr : Frame)
  (E : Env) (eqs : Equation → Prop)

def premise (k : String) (d : LeanDecl) : Prop :=
  let check := Accepted ext pg E eqs fr
  let before := ∀ c ∈ d.claims, check c
  let after := ∀ c ∈ d.typeClaims, Accepted ext pg (d.typesEnv E) eqs fr c
  match d with
  | .axiomD n U A risk u => match k with
    | "axiomPolicy" => axiomAllowed p n risk
    | "namesFree" => E.lookup n = none
    | "unreserved" => isQuotFamily n = false
    | "canonical" => p.allowedAxioms.isSome = true → StdAxiomCanonical E n U A
    | "typeLevels" => A.LevelWF U
    | "typeFormed" => check ⟨U,safetyOf risk,[],A,A,.sort u⟩
    | _ => False
  | .defD n U A v s u => match k with
    | "definitionPolicy" => s ≠ .unsafe ∧ (s = .partial → p.allowPartial = true)
    | "namesFree" => E.lookup n = none
    | "unreserved" => isQuotFamily n = false
    | "typeLevels" => A.LevelWF U
    | "valueLevels" => v.LevelWF U
    | "typeFormed" => check ⟨U,.safe,[],A,A,.sort u⟩
    | "valueTyped" => check ⟨U,.safe,[],v,v,A⟩
    | _ => False
  | .thmD n U A v u => match k with
    | "proofLevels" => v.LevelWF U
    | "namesFree" => E.lookup n = none
    | "unreserved" => isQuotFamily n = false
    | "typeLevels" => A.LevelWF U
    | "proposition" => u ≈ Lean4Lean.VLevel.zero ∧ check ⟨U,.safe,[],A,A,.sort u⟩
    | "valueTyped" => check ⟨U,.safe,[],v,v,A⟩
    | _ => False
  | .opaqueD n U A v risk u => match k with
    | "opaquePolicy" => risk = true → p.allowUnsafe = true
    | "namesFree" => E.lookup n = none
    | "unreserved" => isQuotFamily n = false
    | "opaqueScope" => A.LevelWF U
    | "typeFormed" => check ⟨U,.safe,[],A,A,.sort u⟩
    | "valueTyped" => check ⟨U,.safe,[],v,v,A⟩
    | _ => False
  | .mutualD U s ds => match k with
    | "recursionPolicy" => s ≠ .safe ∧ (s = .unsafe → p.allowUnsafe = true) ∧
        (s = .partial → p.allowPartial = true)
    | "nonempty" => ds ≠ []
    | "namesFree" => ∀ ci ∈ mutualInfos U s ds, E.lookup ci.name = none
    | "unreserved" => ∀ ci ∈ mutualInfos U s ds, isQuotFamily ci.name = false
    | "distinct" => ((mutualInfos U s ds).map ConstInfo.name).Nodup
    | "memberScope" => (∀ a ∈ ds, a.type.LevelWF U) ∧ (∀ a ∈ ds, a.value.LevelWF U) ∧
        ∀ a ∈ ds, a.value.ClosedN 0
    | "domains" => before
    | "bodiesUnderHeaders" =>
        BodyClaims ext pg ((mutualInfos U s ds).foldl Env.extend E) eqs fr U s ds ∧ after
    | _ => False
  | .quotD => match k with
    | "builtInQuotient" => d = .quotD
    | "uninitialized" => E.quotInit = false
    | "equalityInstalled" => EqInstalled E
    | "namesFree" => ∀ ci ∈ quotInfos, E.lookup ci.name = none
    | _ => False
  | .inductD risk block initial headers => match k with
    | "generatedFamily" => risk = true → p.allowUnsafe = true
    | "namesFree" => ∀ ci ∈ Block.blockInfos block risk, E.lookup ci.name = none
    | "unreserved" => ∀ ci ∈ Block.blockInfos block risk, isQuotFamily ci.name = false
    | "distinct" => ((Block.blockInfos block risk).map ConstInfo.name).Nodup
    | "formation" => Block.WF (Block.Judgment.ofList initial) (Block.InEnvOf E eqs (safetyOf risk))
        (Block.Judgment.ofList headers) block risk ∧
        Block.LaidOut (Block.InEnvOf E eqs (safetyOf risk)) block ∧ before ∧ after
    | _ => False

theorem agrees (d : LeanDecl) :
    Answers (premise ext pg p fr E eqs) d ↔ Admits ext pg p fr d (E,eqs) := by
  cases d <;> simp [answers_iff,alternatives,premise,Admits,LeanDecl.Checks,
    LeanDecl.claims,LeanDecl.typeClaims,axiomAllowed] <;> tauto

theorem step_iff (closed : EnvClosed E eqs) (next : Env × (Equation → Prop)) :
    TypedDeclStep ext pg p (E,eqs) next ↔
      ∃ d : LeanDecl, Answers (premise ext pg p fr E eqs) d ∧ next = d.install E eqs := by
  rw [← OwnerStep.iff_typedDeclStep (fr := fr) closed,ownerStep_iff_admits]
  exact exists_congr fun d => and_congr_left fun _ => (agrees ext pg p fr E eqs d).symm

end Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Earlier
