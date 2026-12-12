module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredPaper
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.FirstOrderSignatureTransport
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedTableKeys

/-!
# Transport of written Transform terms

Permuting generated names commutes with the paper checker's higher-order
substitution, including application of a local solution under binders.
Equality and ground disequality use this action. Ordered member carriers
retain the written order. A set carrier canonicalizes after moving members.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredNameTransport

open TCalcSpec
open TCalcSpec.HigherOrder
open TCalcSpec.Sets (Carrier members spineMembers setC setMembers)
open ScopedTableKeys (mapNames mapFields replyEquiv setC_rename_factor)
open RuleFileReader (namesOf namesOfList plainHOState updLoc freshAtom hoMaskWilds)
open TCalcSpec.Theory (FOTerm unifyFOAux refutedFOAux separatedFO foVars)
open FirstOrderSignatureTransport (mapSymbols mapEquation mapSolution unifyFO_rename refutedFO_rename
  separatedFO_rename vars_rename)

theorem mapFields_eq_map (ρ : Nat → Nat) : ∀ fields,
    mapFields ρ fields = fields.map (mapNames ρ)
  | [] => rfl
  | t :: ts => by simp only [mapFields, List.map_cons, mapFields_eq_map ρ ts]

mutual

private theorem renameIndex (ρ index : Nat → Nat) : ∀ term,
    mapNames ρ (hoRen index term) = hoRen index (mapNames ρ term)
  | .lam b => congrArg Term.lam (renameIndex ρ (hoUp index) b)
  | .app h fields => congrArg (Term.app h) (renameIndices ρ index fields)
  | .name _ | .code _ | .str _ | .bvar _ | .loc _ | .var _ | .fresh _ => rfl

private theorem renameIndices (ρ index : Nat → Nat) : ∀ fields,
    mapFields ρ (hoRenList index fields) = hoRenList index (mapFields ρ fields)
  | [] => rfl
  | t :: ts => by simp only [hoRenList, mapFields, renameIndex ρ index t, renameIndices ρ index ts]

end

private theorem renameLift (ρ : Nat → Nat) (depth : Nat) (term : Term) :
    mapNames ρ (hoLift depth term) = hoLift depth (mapNames ρ term) := by
  simp only [hoLift_eq_ren, renameIndex]

private theorem renameUp (ρ : Nat → Nat) (sub : Nat → Term) :
    (fun i => mapNames ρ (hoUpS sub i)) = hoUpS (fun i => mapNames ρ (sub i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact renameIndex ρ Nat.succ _

mutual

/-- Renaming generated names commutes with substitution for de Bruijn indices. -/
theorem renameSubst (ρ : Nat → Nat) (sub : Nat → Term) : ∀ term,
    mapNames ρ (hoSubst sub term) = hoSubst (fun i => mapNames ρ (sub i)) (mapNames ρ term)
  | .lam b => by
      simp only [hoSubst, mapNames]
      rw [renameSubst ρ (hoUpS sub) b, renameUp]
  | .app h fields => congrArg (Term.app h) (renameSubstList ρ sub fields)
  | .name _ | .code _ | .str _ | .bvar _ | .loc _ | .var _ | .fresh _ => rfl

private theorem renameSubstList (ρ : Nat → Nat) (sub : Nat → Term) : ∀ fields,
    mapFields ρ (hoSubstList sub fields) = hoSubstList (fun i => mapNames ρ (sub i)) (mapFields ρ fields)
  | [] => rfl
  | t :: ts => by simp only [hoSubstList, mapFields, renameSubst ρ sub t, renameSubstList ρ sub ts]

end

def renameSolution (ρ : Nat → Nat) (τ : HOSolution) : HOSolution :=
  fun key => (τ key).map (mapNames ρ)

@[simp] theorem renameFresh (ρ : Nat → Nat) (n : Nat) :
    mapNames ρ (freshAtom n) = freshAtom (ρ n) := rfl

@[simp] theorem renameLocal (ρ : Nat → Nat) (τ : HOSolution) (slot : Nat) (value : Term) :
    renameSolution ρ (updLoc τ slot value) = updLoc (renameSolution ρ τ) slot (mapNames ρ value) := by
  funext key
  simp only [renameSolution, updLoc]
  split <;> rfl

theorem renameKey (ρ : Nat → Nat) (term : Term) : hoKeyOf (mapNames ρ term) = hoKeyOf term := by
  cases term <;> rfl

private theorem renameKeyTerm (ρ : Nat → Nat) (key : VarKey) : mapNames ρ (hoTermOfKey key) = hoTermOfKey key := by
  cases key <;> rfl

private theorem renameSWKey (ρ : Nat → Nat) (τ : HOSolution) (depth : Nat) (key : VarKey) :
    mapNames ρ (hoSWKey τ depth key) = hoSWKey (renameSolution ρ τ) depth key := by
  cases value : τ key <;> simp [hoSWKey, renameSolution, value, renameKeyTerm, renameLift]

theorem renamePeel (ρ : Nat → Nat) : ∀ depth term,
    hoPeel depth (mapNames ρ term) = (hoPeel depth term).map (mapNames ρ)
  | 0, _ => rfl
  | depth + 1, .lam b => renamePeel ρ depth b
  | _ + 1, .name _ | _ + 1, .code _ | _ + 1, .str _ | _ + 1, .bvar _
  | _ + 1, .loc _ | _ + 1, .var _ | _ + 1, .fresh _ | _ + 1, .app _ _ => rfl

private theorem renameBeta (ρ : Nat → Nat) (depth : Nat) (args : List Term) (i : Nat) :
    mapNames ρ (hoBetaMap depth args i) = hoBetaMap depth (args.map (mapNames ρ)) i := by
  simp only [hoBetaMap, List.length_map]
  split
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases args[args.length - 1 - i]? <;> rfl
  · rfl

private theorem renameSWApply (ρ : Nat → Nat) (τ : HOSolution) (depth : Nat) (key : VarKey)
    (args : List Term) :
    mapNames ρ (hoSWApply τ depth key args) =
      hoSWApply (renameSolution ρ τ) depth key (mapFields ρ args) := by
  cases value : τ key with
  | none => simp [hoSWApply, renameSolution, value, mapNames, mapFields, renameKeyTerm]
  | some v =>
      cases peel : hoPeel args.length v with
      | none =>
          simp [hoSWApply, renameSolution, value, mapFields_eq_map, renamePeel, peel,
            mapNames, mapFields, renameLift]
      | some b =>
          simp only [hoSWApply, renameSolution, value, peel, Option.map_some, mapFields_eq_map,
            List.length_map, renamePeel, renameSubst, renameBeta]

private theorem renameSWAppFrom (ρ : Nat → Nat) (τ : HOSolution) (depth : Nat)
    (head : String) (args written : List Term) :
    mapNames ρ (hoSWAppFrom τ depth head args written) =
      hoSWAppFrom (renameSolution ρ τ) depth head (mapFields ρ args) (mapFields ρ written) := by
  by_cases applyHead : head = "@apply"
  · subst head
    cases args with
    | nil => simp [hoSWAppFrom, mapNames, mapFields]
    | cons h ts =>
        cases ts with
        | nil => simp [hoSWAppFrom, mapNames, mapFields]
        | cons a rest =>
            cases written with
            | nil => simp [hoSWAppFrom, mapNames, mapFields]
            | cons w tail =>
                cases key : hoKeyOf h <;>
                  simp [hoSWAppFrom, mapNames, mapFields, renameKey, key, renameSWApply]
  · simp [hoSWAppFrom, applyHead, mapNames]

mutual

/-- A written higher-order instance moves with both its template and solution. -/
theorem renameWritten (ρ : Nat → Nat) (τ : HOSolution) (depth : Nat) : ∀ term,
    mapNames ρ (hoSW τ depth term) = hoSW (renameSolution ρ τ) depth (mapNames ρ term)
  | .lam b => congrArg Term.lam (renameWritten ρ τ (depth + 1) b)
  | .app h fields => by
      change mapNames ρ (hoSWAppFrom τ depth h fields (hoSWList τ depth fields)) =
        hoSWAppFrom (renameSolution ρ τ) depth h (mapFields ρ fields)
          (hoSWList (renameSolution ρ τ) depth (mapFields ρ fields))
      rw [renameSWAppFrom, renameWrittenList]
  | .var i => renameSWKey ρ τ depth (.vFrame i)
  | .loc i => renameSWKey ρ τ depth (.vLocal i)
  | .name _ | .code _ | .str _ | .bvar _ | .fresh _ => rfl

theorem renameWrittenList (ρ : Nat → Nat) (τ : HOSolution) (depth : Nat) : ∀ fields,
    mapFields ρ (hoSWList τ depth fields) = hoSWList (renameSolution ρ τ) depth (mapFields ρ fields)
  | [] => rfl
  | t :: ts => by simp only [hoSWList, mapFields, renameWritten ρ τ depth t, renameWrittenList ρ τ depth ts]

end

theorem renameTermEq (ρ : Nat ≃ Nat) (a b : Term) :
    (mapNames ρ a).beq (mapNames ρ b) = a.beq b := by
  apply Bool.eq_iff_iff.mpr
  exact (termBeq_iff _ _).trans ((replyEquiv ρ).injective.eq_iff.trans (termBeq_iff _ _).symm)

open RuleFileReader (noWild noWildList noMeta noMetaList locallyClosed locallyClosedList) in
mutual

private theorem renameGuardTerm (ρ : Nat → Nat) (wild : Nat → Bool) : ∀ t,
    noWild wild (mapNames ρ t) = noWild wild t ∧ noMeta (mapNames ρ t) = noMeta t ∧
      ∀ depth, locallyClosed depth (mapNames ρ t) = locallyClosed depth t
  | .lam body => by
      obtain ⟨shape, ground, closed⟩ := renameGuardTerm ρ wild body
      exact ⟨shape, ground, fun depth => closed (depth + 1)⟩
  | .app _ fields => renameGuardFields ρ wild fields
  | .var _ | .loc _ | .bvar _ | .fresh _ | .name _ | .str _ | .code _ => ⟨rfl, rfl, fun _ => rfl⟩

private theorem renameGuardFields (ρ : Nat → Nat) (wild : Nat → Bool) : ∀ fields,
    noWildList wild (mapFields ρ fields) = noWildList wild fields ∧
      noMetaList (mapFields ρ fields) = noMetaList fields ∧
      ∀ depth, locallyClosedList depth (mapFields ρ fields) = locallyClosedList depth fields
  | [] => ⟨rfl, rfl, fun _ => rfl⟩
  | first :: later => by
      obtain ⟨headShape, headGround, headClosed⟩ := renameGuardTerm ρ wild first
      obtain ⟨tailShape, tailGround, tailClosed⟩ := renameGuardFields ρ wild later
      exact ⟨by simp only [mapFields, noWildList, headShape, tailShape],
        by simp only [mapFields, noMetaList, headGround, tailGround],
        fun depth => by simp only [mapFields, locallyClosedList, headClosed depth, tailClosed depth]⟩

end

theorem renameWrittenEqual (ρ : Nat ≃ Nat) (wild : Nat → Bool) (τ : HOSolution) (a b : Term) :
    RuleFileReader.writtenEqual wild (renameSolution ρ τ) (mapNames ρ a) (mapNames ρ b) =
      RuleFileReader.writtenEqual wild τ a b := by
  obtain ⟨_, ground, closed⟩ := renameGuardTerm ρ wild (hoSW τ 0 a)
  simp only [RuleFileReader.writtenEqual, ← renameWritten, (renameGuardTerm ρ wild a).1,
    (renameGuardTerm ρ wild b).1, ground, closed 0, renameTermEq]

open RuleFileReader (PremInst) in
theorem renameEqualPremise (ρ : Nat ≃ Nat) {store : Term → Prop} {family : String → String}
    {wild : Nat → Bool} {τ : HOSolution} {bound next : Nat} {left right : Term} {ps}
    (source : PremInst store family wild bound τ (.equal left right) ps) :
    PremInst store family wild next (renameSolution ρ τ) (.equal (mapNames ρ left) (mapNames ρ right)) ps := by
  cases source with
  | equal passed => exact .equal ((renameWrittenEqual ρ wild τ left right).trans passed)

mutual

theorem renameHasUnknown (ρ : Nat → Nat) : ∀ term,
    hoHasUnknown (mapNames ρ term) = hoHasUnknown term
  | .lam b => renameHasUnknown ρ b
  | .app _ fields => renameHasUnknownList ρ fields
  | .name _ | .code _ | .str _ | .bvar _ | .loc _ | .var _ | .fresh _ => rfl

private theorem renameHasUnknownList (ρ : Nat → Nat) : ∀ fields,
    hoHasUnknownList (mapFields ρ fields) = hoHasUnknownList fields
  | [] => rfl
  | t :: ts => by simp only [hoHasUnknownList, mapFields, renameHasUnknown ρ t, renameHasUnknownList ρ ts]

end

/-- The paper theory compares written terms in the plain profile. -/
theorem renamePlainEqual (ρ : Nat ≃ Nat) (a b : Term) :
    hoEqv 0 plainHOState (mapNames ρ a) (mapNames ρ b) = hoEqv 0 plainHOState a b := by
  exact renameTermEq ρ a b

/-- A ground disequation takes the direct decision path. -/
theorem renameGroundDifferent (ρ : Nat ≃ Nat) {a b : Term}
    (ha : hoHasUnknown a = false) (hb : hoHasUnknown b = false) :
    hoDiffers 0 plainHOState [] (mapNames ρ a) (mapNames ρ b) = hoDiffers 0 plainHOState [] a b := by
  simp [hoDiffers, renamePlainEqual, renameHasUnknown, ha, hb]

theorem renameMaskWilds (ρ : Nat → Nat) (wild : Nat → Bool) (τ : HOSolution) :
    renameSolution ρ (hoMaskWilds wild τ) = hoMaskWilds wild (renameSolution ρ τ) := by
  funext key
  cases key with
  | vFrame _ => rfl
  | vLocal i =>
      cases setting : wild i <;> simp [hoMaskWilds, renameSolution, setting]

/-- Transport the condition of an actual paper disequation with ground written sides. -/
theorem writtenGroundDifferent_rename (ρ : Nat ≃ Nat) (wild : Nat → Bool) (τ : HOSolution) (a b : Term)
    (ha : hoHasUnknown (hoSW (hoMaskWilds wild τ) 0 a) = false)
    (hb : hoHasUnknown (hoSW (hoMaskWilds wild τ) 0 b) = false) :
    hoDiffers 0 plainHOState []
      (hoSW (hoMaskWilds wild (renameSolution ρ τ)) 0 (mapNames ρ a))
      (hoSW (hoMaskWilds wild (renameSolution ρ τ)) 0 (mapNames ρ b)) =
    hoDiffers 0 plainHOState [] (hoSW (hoMaskWilds wild τ) 0 a) (hoSW (hoMaskWilds wild τ) 0 b) := by
  simpa only [renameWritten, renameMaskWilds] using renameGroundDifferent ρ ha hb

private def renameSymbol (ρ : Nat → Nat) : HOSym → HOSym
  | .name n => .name (ρ n)
  | other => other

private theorem renameSymbol_injective (ρ : Nat ≃ Nat) : Function.Injective (renameSymbol ρ) := by
  intro a b equal
  have undo (s : HOSym) : renameSymbol ρ.symm (renameSymbol ρ s) = s := by cases s <;> simp [renameSymbol]
  simpa only [undo] using congrArg (renameSymbol ρ.symm) equal

private theorem renameRigid (ρ : Nat → Nat) (t : Term) : hoRigidHead (mapNames ρ t) = hoRigidHead t := by
  cases t <;> rfl

private theorem renameUnread (ρ : Nat → Nat) (head : String) : ∀ args,
    hoUnread head (mapFields ρ args) = hoUnread head args
  | [] | [_] => rfl
  | a :: b :: more => by simp only [mapFields, hoUnread, renameRigid]

mutual

private theorem renameAbs (ρ : Nat → Nat) (depth : Nat) : ∀ term n,
    hoAbs depth (mapNames ρ term) n =
      (mapSymbols (renameSymbol ρ) (hoAbs depth term n).1, (hoAbs depth term n).2)
  | .app h fields, n => by
      simp only [mapNames, hoAbs, renameUnread]
      split
      · rfl
      · rw [renameAbsList ρ depth fields n]
        rfl
  | .lam b, n => by
      simp only [mapNames, hoAbs, renameAbs ρ (depth + 1) b n]
      rfl
  | .bvar i, n => by
      simp only [mapNames, hoAbs, mapSymbols, FirstOrderSignatureTransport.mapFields, Prod.mk.injEq, and_true]
      congr 1
      unfold hoIndexSym
      split <;> rfl
  | .name _, _ | .code _, _ | .str _, _ | .loc _, _ | .var _, _ | .fresh _, _ => rfl

private theorem renameAbsList (ρ : Nat → Nat) (depth : Nat) : ∀ fields n,
    hoAbsList depth (mapFields ρ fields) n =
      (FirstOrderSignatureTransport.mapFields (renameSymbol ρ) (hoAbsList depth fields n).1,
        (hoAbsList depth fields n).2)
  | [], _ => rfl
  | t :: ts, n => by
      simp only [mapFields, hoAbsList, renameAbs, renameAbsList, FirstOrderSignatureTransport.mapFields]

end

private theorem renameAbsPairs (ρ : Nat → Nat) : ∀ pairs n,
    hoAbsPairs (pairs.map (fun p => (mapNames ρ p.1, mapNames ρ p.2))) n =
      ((hoAbsPairs pairs n).1.map (mapEquation (renameSymbol ρ)), (hoAbsPairs pairs n).2)
  | [], _ => rfl
  | (a, b) :: pairs, n => by
      simp only [List.map_cons, hoAbsPairs, renameAbs, renameAbsPairs, mapEquation]

mutual

private theorem renameFOClosed (ρ : Nat → Nat) (depth : Nat) : ∀ t,
    foClosedAt depth (mapSymbols (renameSymbol ρ) t) = foClosedAt depth t
  | .var _ => rfl
  | .app symbol fields => by
      cases symbol <;> simp only [mapSymbols, renameSymbol, foClosedAt, renameFOClosedList]

private theorem renameFOClosedList (ρ : Nat → Nat) (depth : Nat) : ∀ fields,
    foClosedAtList depth (FirstOrderSignatureTransport.mapFields (renameSymbol ρ) fields) =
      foClosedAtList depth fields
  | [] => rfl
  | t :: ts => by
      simp only [FirstOrderSignatureTransport.mapFields, foClosedAtList, renameFOClosed, renameFOClosedList]

end

/-- The first-order refutation route follows a name permutation with the
same fuel, including variable scope checks and recorded disequations. -/
theorem renameNoSolution (ρ : Nat ≃ Nat) (fuel : Nat) (a b : Term) (apart : List (Term × Term)) :
    hoNoSolution fuel (mapNames ρ a) (mapNames ρ b) (apart.map (fun p => (mapNames ρ p.1, mapNames ρ p.2))) =
      hoNoSolution fuel a b apart := by
  let left := hoAbs 0 a 0
  let right := hoAbs 0 b left.2
  let equations := [(left.1, right.1)]
  have pair : [(mapSymbols (renameSymbol ρ) left.1, mapSymbols (renameSymbol ρ) right.1)] =
      equations.map (mapEquation (renameSymbol ρ)) := rfl
  have inj := renameSymbol_injective ρ
  simp only [hoNoSolution, renameAbs, renameAbsPairs]
  rw [pair, refutedFO_rename _ inj, unifyFO_rename _ inj]
  cases solved : unifyFOAux fuel equations with
  | none => rfl
  | some σ =>
      simp only [Option.map_some, separatedFO_rename _ inj, vars_rename,
        mapSolution, renameFOClosed]
      rfl

/-- A guard that obtained a first-order refutation transports even when
its written terms still contain wildcard slots. -/
theorem renameFirstOrderDifferent (ρ : Nat ≃ Nat) {a b : Term}
    (distinct : a.beq b = false) (refuted : hoNoSolution hoNoSolutionFuel a b [] = true) :
    hoDiffers 0 plainHOState [] (mapNames ρ a) (mapNames ρ b) = true := by
  have moved : hoNoSolution hoNoSolutionFuel (mapNames ρ a) (mapNames ρ b) [] = true := by
    exact (renameNoSolution ρ hoNoSolutionFuel a b []).trans refuted
  have comparison : hoEqv 0 plainHOState (mapNames ρ a) (mapNames ρ b) = false :=
    (renamePlainEqual ρ a b).trans distinct
  simp [hoDiffers, comparison, hoNoCommonInstance, moved]

mutual

theorem renameFixed (ρ : Nat → Nat) : ∀ term,
    (∀ n ∈ namesOf term, ρ n = n) → mapNames ρ term = term
  | .lam b, fixed => congrArg Term.lam (renameFixed ρ b fixed)
  | .app head fields, fixed => congrArg (Term.app head) (renameFixedFields ρ fields fixed)
  | .name n, fixed => congrArg Term.name (fixed n List.mem_cons_self)
  | .code _, _ | .str _, _ | .bvar _, _ | .loc _, _ | .var _, _ | .fresh _, _ => rfl

private theorem renameFixedFields (ρ : Nat → Nat) : ∀ fields,
    (∀ n ∈ namesOfList fields, ρ n = n) → mapFields ρ fields = fields
  | [], _ => rfl
  | t :: ts, fixed => by
      simp only [mapFields, renameFixed ρ t (fun n mem => fixed n (List.mem_append_left _ mem)),
        renameFixedFields ρ ts (fun n mem => fixed n (List.mem_append_right _ mem))]

end

theorem capturedFact_fixed {paper : AuthoredPaper.Paper} (capture : AuthoredPaper.Capture paper)
    (ρ : Nat → Nat) {fact : Term} (present : fact ∈ capture.facts) : mapNames ρ fact = fact := by
  obtain ⟨_, _, _, closed⟩ := capture.host_origin present
  have nameless := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp closed).1).1).2
  exact renameFixed ρ fact (by simp [List.isEmpty_iff.mp nameless])

theorem capturedGroundAbsent_iff {paper : AuthoredPaper.Paper} (capture : AuthoredPaper.Capture paper)
    (ρ : Nat ≃ Nat) {subject : Term} (ground : hoHasUnknown subject = false) :
    (∀ fact ∈ capture.facts, hoDiffers 0 plainHOState [] (mapNames ρ subject) fact = true) ↔
      ∀ fact ∈ capture.facts, hoDiffers 0 plainHOState [] subject fact = true := by
  apply forall_congr'
  intro fact
  apply imp_congr_right
  intro present
  obtain ⟨_, _, _, closed⟩ := capture.host_origin present
  have unbound := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp closed).1).1).1).2
  rw [← capturedFact_fixed capture ρ present, renameGroundDifferent ρ ground
    (RuleFileReader.hoHasUnknown_false_of_noMeta _ unbound), capturedFact_fixed capture ρ present]

def renameMembers (ρ : Nat → Nat) (carrier : Carrier) (items : List Term) : List Term :=
  match carrier with
  | .set => setC (items.map (mapNames ρ))
  | .args _ | .spine _ _ => items.map (mapNames ρ)

private theorem renameSpineMembers (ρ : Nat → Nat) (cons nil : String) : ∀ term,
    spineMembers cons nil (mapNames ρ term) =
      (spineMembers cons nil term).map (List.map (mapNames ρ))
  | .app h [] => by simp [mapNames, mapFields, spineMembers]
  | .app h [item, tail] => by
      simp only [mapNames, mapFields, spineMembers]
      split
      · simp [renameSpineMembers ρ cons nil tail, Option.map_map, Function.comp_def]
      · rfl
  | .app _ [_] | .app _ (_ :: _ :: _ :: _) | .name _ | .code _ | .str _ | .bvar _
  | .loc _ | .var _ | .fresh _ | .lam _ => rfl

private theorem renameSetMembers (ρ : Nat → Nat) (term : Term) :
    setMembers (mapNames ρ term) = (setMembers term).map (List.map (mapNames ρ)) := by
  cases term with
  | app h fields =>
      by_cases named : h = "set"
      · subst h
        simp [setMembers, mapNames, mapFields_eq_map]
      · simp [setMembers, mapNames, named]
  | name _ | code _ | str _ | bvar _ | loc _ | var _ | fresh _ | lam _ => rfl

/-- Carrier readback commutes with renaming. Only the set branch rebuilds
the canonical member order. Failed reads stay failed. -/
theorem members_rename (ρ : Nat → Nat) (carrier : Carrier) (term : Term) :
    members carrier (mapNames ρ term) = (members carrier term).map (renameMembers ρ carrier) := by
  cases carrier with
  | set =>
      change (setMembers (mapNames ρ term)).map setC =
        ((setMembers term).map setC).map (renameMembers ρ .set)
      rw [renameSetMembers]
      cases setMembers term with
      | none => rfl
      | some items => exact congrArg some (setC_rename_factor ρ items)
  | args h =>
      cases term with
      | app head fields =>
          simp only [members, mapNames, mapFields_eq_map]
          split <;> rfl
      | name _ | code _ | str _ | bvar _ | loc _ | var _ | fresh _ | lam _ => rfl
  | spine cons nil => exact renameSpineMembers ρ cons nil term

theorem writtenMembers_rename (ρ : Nat → Nat) (τ : HOSolution) (carrier : Carrier) (term : Term) :
    members carrier (hoSW (renameSolution ρ τ) 0 (mapNames ρ term)) =
      (members carrier (hoSW τ 0 term)).map (renameMembers ρ carrier) := by
  rw [← renameWritten, members_rename]

private theorem canonNodup {items : List Term} (canon : TCalcSpec.Sets.Canon items) : items.Nodup := by
  apply canon.imp
  intro a b ordered equal
  subst b
  exact TCalcSpec.Sets.termCmp_lt_irrefl _ ordered

/-- An `each` over a set retains exactly the transported obligations.
Its enumeration order may change, in contrast to a spine or argument list. -/
theorem setMembers_rename_perm (ρ : Nat ≃ Nat) {term : Term} {items : List Term}
    (read : members .set term = some items) :
    ∃ renamed, members .set (mapNames ρ term) = some renamed ∧ renamed.Perm (items.map (mapNames ρ)) := by
  have original := TCalcSpec.Sets.members_set_canon read
  refine ⟨renameMembers ρ .set items, by rw [members_rename, read]; rfl, ?_⟩
  apply (List.perm_ext_iff_of_nodup (canonNodup (TCalcSpec.Sets.canon_setC _))
    (List.Nodup.map (replyEquiv ρ).injective (canonNodup original))).mpr
  intro item
  exact TCalcSpec.Sets.mem_setC

#print axioms renameWritten
#print axioms renameGroundDifferent
#print axioms writtenGroundDifferent_rename
#print axioms renameNoSolution
#print axioms renameFirstOrderDifferent
#print axioms capturedGroundAbsent_iff
#print axioms members_rename
#print axioms setMembers_rename_perm

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredNameTransport
