module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Provability

/-!
# A family of inferences as a page

The library reads a definition as a family of inferences. A premise of such a family is a judgment, asked below fresh
variables and under hypotheses, or a further condition: `x # t`, a literal, or a condition on each member of a
collection. The theorem about proofs is stated for a `Page`, whose premises are divided into judgments that are proved
and judgments that are tested.

`split F` is the page with the inferences of the family `F`, whose premises are divided in this way. If all premises of
`F` are judgments (`OfClaims F`), then `split F` has the same premises in another order (`split_perm`) and derives,
together with any further inferences, exactly what `F` derives (`derivesWith_split`). A page cannot express the other
conditions. `split F` leaves them out, and so it can derive more (`ConditionOnVariables` has an example).

The judgments of a definition are its declared judgments and the four claims about computation: a step, an equation, a
path of steps, and that two values are apart.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise)
open SortInstantiation (arities)
open GuardedPremises (Query)
open ParametricSource (Condition relationTable)
open FamilyFormation (ElaboratedFamily ClosedOf Instances DerivesWith)

variable {H : Sorts}

/-! ## The two kinds of judgments of a definition -/

/-- The judgments that a definition declares. -/
abbrev declared (js : List (Scheme H ParametricDecode.Judgment)) : Schemes H Relation where
  Site := Fin js.length
  entry i := ⟨(js.get i).names, (js.get i).distinct, (js.get i).body.form⟩

/-- The claims about computation that every definition can use: `l ~> r`, `l == r`, `l ~>* r` and `l /= r`. -/
abbrev claims (H : Sorts) : Schemes H Relation where
  Site := Judgments.Claim
  entry _ := ParametricSource.observation H

/-! ## The page of a family -/

section Split
variable {cs : Schemes H Constructor} {decl tests : Schemes H Relation}

section Premises
variable {U : Type} {A : Frame (Constructor.signature cs U)}

/-- The judgment to be proved that a premise asks for. -/
def askOf : Condition cs (table decl tests) A [] → Option (Claim cs (table decl tests) decl A)
  | .claim ⟨bs, hs, ⟨⟨.inl i, τ⟩, xs⟩⟩ => some ⟨bs, hs, ⟨⟨i, τ⟩, xs⟩⟩
  | _ => none

/-- The test that a premise asks for. -/
def checkOf : Condition cs (table decl tests) A [] → Option (Claim cs (table decl tests) tests A)
  | .claim ⟨bs, hs, ⟨⟨.inr e, τ⟩, xs⟩⟩ => some ⟨bs, hs, ⟨⟨e, τ⟩, xs⟩⟩
  | _ => none

/-- A judgment to be proved, as a premise. -/
def Claim.ask (a : Claim cs (table decl tests) decl A) : Condition cs (table decl tests) A [] :=
  .claim ⟨a.binders, a.hypotheses, plain a.judgment⟩

/-- A test, as a premise. -/
def Claim.check (c : Claim cs (table decl tests) tests A) : Condition cs (table decl tests) A [] :=
  .claim ⟨c.binders, c.hypotheses, tested c.judgment⟩

/-- **The divided premises are the given ones in another order**, if all of them are judgments. -/
theorem premises_perm : ∀ ps : List (Condition cs (table decl tests) A []), (∀ p ∈ ps, ∃ q, p = .claim q) →
    ((ps.filterMap askOf).map Claim.ask ++ (ps.filterMap checkOf).map Claim.check).Perm ps
  | [], _ => .nil
  | p :: ps, all => by
    have rest := premises_perm ps fun q mem => all q (List.mem_cons_of_mem _ mem)
    obtain ⟨⟨bs, hs, ⟨⟨i, τ⟩, xs⟩⟩, rfl⟩ := all p List.mem_cons_self
    cases i with
    | inl i => exact rest.cons _
    | inr e => exact List.perm_middle.trans (rest.cons _)

/-- A divided premise is one of the given ones. -/
theorem premises_sub {ps : List (Condition cs (table decl tests) A [])} {p : Condition cs (table decl tests) A []}
    (mem : p ∈ (ps.filterMap askOf).map Claim.ask ++ (ps.filterMap checkOf).map Claim.check) : p ∈ ps := by
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨a, asked, rfl⟩ := List.mem_map.mp mem
    obtain ⟨q, here, found⟩ := List.mem_filterMap.mp asked
    unfold askOf at found
    split at found
    · obtain rfl := Option.some.inj found
      exact here
    · contradiction
  · obtain ⟨c, checked, rfl⟩ := List.mem_map.mp mem
    obtain ⟨q, here, found⟩ := List.mem_filterMap.mp checked
    unfold checkOf at found
    split at found
    · obtain rfl := Option.some.inj found
      exact here
    · contradiction
end Premises

/-- All premises of the family are judgments: it has no premise `x # t`, no literal and no iteration. -/
def OfClaims (F : ElaboratedFamily cs (table decl tests)) : Prop :=
  ∀ s, ∀ p ∈ F.premises s, ∃ q, p = .claim q

/-- **The page of a family**: the same inferences, with the premises divided into judgments that are proved and
judgments that are tested. -/
def split (F : ElaboratedFamily cs (table decl tests)) : Page cs decl tests where
  Site := F.Site
  Parameters := F.Parameters
  frame := F.frame
  asks s := (F.premises s).filterMap askOf
  checks s := (F.premises s).filterMap checkOf
  conclusion := F.conclusion

/-- **Only the order of the premises changes.** -/
theorem split_perm {F : ElaboratedFamily cs (table decl tests)} (of : OfClaims F) (s : F.Site) :
    ((split F).logic.premises s).Perm (F.premises s) :=
  premises_perm _ (of s)

section Derivability
variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  (F : ElaboratedFamily cs (table decl tests)) (C : GuardedPremises.Interpretation B)
  (I : Instances (table decl tests) B)

theorem closedOf_split (of : OfClaims F) (D : Query (table decl tests) B → Prop) :
    ClosedOf (split F).logic B C (fun _ _ => True) D ↔ ClosedOf F B C (fun _ _ => True) D :=
  ⟨fun h => ⟨h.hypothesis, fun s Ω all σ θ hs premises =>
      h.rule s Ω all σ θ hs fun p mem => premises p ((split_perm of s).mem_iff.mp mem)⟩,
    fun h => ⟨h.hypothesis, fun s Ω all σ θ hs premises =>
      h.rule s Ω all σ θ hs fun p mem => premises p ((split_perm of s).mem_iff.mpr mem)⟩⟩

/-- **A family whose premises are judgments derives exactly what its page derives**, together with any further
inferences. -/
theorem derivesWith_split (of : OfClaims F) (q : Query (table decl tests) B) :
    DerivesWith (split F).logic B C I q ↔ DerivesWith F B C I q :=
  forall_congr' fun D => imp_congr (closedOf_split F C of D) Iff.rfl
end Derivability

end Split

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
