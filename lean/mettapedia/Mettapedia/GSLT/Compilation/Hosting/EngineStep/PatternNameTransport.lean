module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredNameTransport

/-!
# Transport of higher-order pattern checks

The unknowns and de Bruijn indices stay in place. A permutation changes
the spelling of a generated name and carries its level with it. Finding
a pattern position, abstracting a solution, and checking scope all
commute with this action.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.PatternNameTransport

open TCalcSpec (Term VarKey)
open TCalcSpec.HigherOrder
open ScopedTableKeys (mapNames mapFields)
open AuthoredNameTransport (mapFields_eq_map renameKey renamePeel renameTermEq renameSolution renameWritten)

def renameScope (ρ : Nat ≃ Nat) (lv : HOScope) : HOScope :=
  ⟨lv.var, fun n => lv.name (ρ.symm n)⟩

private theorem renameEqual (ρ : Nat ≃ Nat) (a b : Term) :
    (mapNames ρ a == mapNames ρ b) = (a == b) := renameTermEq ρ a b

private theorem renameFind (ρ : Nat ≃ Nat) (t : Term) : ∀ fields,
    hoFindIdx (mapNames ρ t) (mapFields ρ fields) = hoFindIdx t fields
  | [] => rfl
  | u :: us => by simp only [mapFields, hoFindIdx, renameEqual, renameFind ρ t us]

private theorem renameSpineInv (ρ : Nat ≃ Nat) (depth : Nat) (fields : List Term) :
    hoSpineInv depth (mapFields ρ fields) = hoSpineInv depth fields := by
  funext i
  have size : (mapFields ρ fields).length = fields.length := by simp [mapFields_eq_map]
  have find := renameFind ρ (.bvar i) fields
  change hoFindIdx (.bvar i) (mapFields ρ fields) = hoFindIdx (.bvar i) fields at find
  simp only [hoSpineInv, size, find]

private theorem renameNameInv (ρ : Nat ≃ Nat) (fields : List Term) (n : Nat) :
    hoNameInv (mapFields ρ fields) (ρ n) = hoNameInv fields n := by
  have size : (mapFields ρ fields).length = fields.length := by simp [mapFields_eq_map]
  have find := renameFind ρ (.name n) fields
  change hoFindIdx (.name (ρ n)) (mapFields ρ fields) = hoFindIdx (.name n) fields at find
  simp only [hoNameInv, size, find]

mutual

private theorem renameUnren (ρ : Nat ≃ Nat) (indices : Nat → Option Nat) {old new : Nat → Option Nat}
    (namePlaces : ∀ n, new (ρ n) = old n) (key : VarKey) : ∀ t,
    hoUnren indices new key (mapNames ρ t) = (hoUnren indices old key t).map (mapNames ρ)
  | .name n => by
      simp only [mapNames, hoUnren, namePlaces]
      cases old n <;> rfl
  | .bvar i => by
      simp only [mapNames, hoUnren]
      cases indices i <;> rfl
  | .lam b => by
      simp only [mapNames, hoUnren]
      rw [renameUnren ρ (hoUpP indices) (fun n => congrArg (Option.map (· + 1)) (namePlaces n)) key b]
      simp only [Option.map_map]
      rfl
  | .app h fields => by
      simp only [mapNames, hoUnren, renameUnrenList ρ indices namePlaces key fields, Option.map_map]
      rfl
  | .var i => by by_cases h : VarKey.vFrame i = key <;> simp [mapNames, hoUnren, h]
  | .loc i => by by_cases h : VarKey.vLocal i = key <;> simp [mapNames, hoUnren, h]
  | .code _ | .str _ | .fresh _ => rfl

private theorem renameUnrenList (ρ : Nat ≃ Nat) (indices : Nat → Option Nat) {old new : Nat → Option Nat}
    (namePlaces : ∀ n, new (ρ n) = old n) (key : VarKey) : ∀ fields,
    hoUnrenList indices new key (mapFields ρ fields) =
      (hoUnrenList indices old key fields).map (mapFields ρ)
  | [] => rfl
  | t :: ts => by
      simp only [mapFields, hoUnrenList, renameUnren ρ indices namePlaces key t,
        renameUnrenList ρ indices namePlaces key ts]
      cases hoUnren indices old key t <;> cases hoUnrenList indices old key ts <;> rfl

end

mutual

private theorem renameBelow (ρ : Nat ≃ Nat) (lv : HOScope) (level : Nat) : ∀ t,
    hoBelow (renameScope ρ lv) level (mapNames ρ t) = hoBelow lv level t
  | .name n => by simp [mapNames, hoBelow, renameScope]
  | .lam b => renameBelow ρ lv level b
  | .app _ fields => renameBelowList ρ lv level fields
  | .var _ | .loc _ | .bvar _ | .code _ | .str _ | .fresh _ => rfl

private theorem renameBelowList (ρ : Nat ≃ Nat) (lv : HOScope) (level : Nat) : ∀ fields,
    hoBelowList (renameScope ρ lv) level (mapFields ρ fields) = hoBelowList lv level fields
  | [] => rfl
  | t :: ts => by simp only [mapFields, hoBelowList, renameBelow ρ lv level t, renameBelowList ρ lv level ts]

end

private theorem renameLams (ρ : Nat → Nat) : ∀ n body,
    mapNames ρ (hoLams n body) = hoLams n (mapNames ρ body)
  | 0, _ => rfl
  | n + 1, body => congrArg Term.lam (renameLams ρ n body)

private theorem renameMember (ρ : Nat ≃ Nat) (t : Term) : ∀ fields,
    hoMemB (mapNames ρ t) (mapFields ρ fields) = hoMemB t fields
  | [] => rfl
  | u :: us => by simp only [mapFields, hoMemB, renameTermEq, renameMember ρ t us]

private theorem renamePatArg (ρ : Nat ≃ Nat) (lv : HOScope) (depth : Nat) (key : VarKey) (t : Term) :
    hoPatArgOK (renameScope ρ lv) depth key (mapNames ρ t) = hoPatArgOK lv depth key t := by
  cases t <;> simp [mapNames, hoPatArgOK, renameScope]

private theorem renamePatArgs (ρ : Nat ≃ Nat) (lv : HOScope) (depth : Nat) (key : VarKey) : ∀ fields,
    hoPatArgsB (renameScope ρ lv) depth key (mapFields ρ fields) = hoPatArgsB lv depth key fields
  | [] => rfl
  | t :: ts => by
      simp only [mapFields, hoPatArgsB, renamePatArg, renameMember, renamePatArgs ρ lv depth key ts]

private def renameSpine (ρ : Nat → Nat) (p : VarKey × List Term) : VarKey × List Term :=
  (p.1, mapFields ρ p.2)

def renameBinding (ρ : Nat → Nat) (p : VarKey × Term) : VarKey × Term :=
  (p.1, mapNames ρ p.2)

private theorem renamePatSide (ρ : Nat ≃ Nat) (lv : HOScope) (depth : Nat) : ∀ t,
    hoPatSide (renameScope ρ lv) depth (mapNames ρ t) = (hoPatSide lv depth t).map (renameSpine ρ)
  | .app head (h :: a :: rest) => by
      by_cases named : head = "@apply"
      · simp only [mapNames, mapFields, hoPatSide, named, ite_true, renameKey]
        cases hoKeyOf h with
        | none => rfl
        | some key =>
            have args := renamePatArgs ρ lv depth key (a :: rest)
            simp only [mapFields] at args
            simp only [args]
            split <;> rfl
      · simp [mapNames, hoPatSide, named]
  | .app _ [] | .app _ [_] | .var _ | .loc _ | .name _ | .bvar _ | .code _ | .str _ | .fresh _ | .lam _ => by
      simp [mapNames, mapFields, hoPatSide, renameSpine]

private theorem renamePatTry (ρ : Nat ≃ Nat) (lv : HOScope) (depth : Nat) (key : VarKey)
    (fields : List Term) (other : Term) :
    hoPatTry (renameScope ρ lv) depth key (mapFields ρ fields) (mapNames ρ other) =
      (hoPatTry lv depth key fields other).map (renameBinding ρ) := by
  have size : (mapFields ρ fields).length = fields.length := by simp [mapFields_eq_map]
  simp only [hoPatTry, renameSpineInv, size]
  rw [renameUnren ρ (hoSpineInv depth fields) (renameNameInv ρ fields) key other]
  cases hoUnren (hoSpineInv depth fields) (hoNameInv fields) key other with
  | none => rfl
  | some body =>
      have below : hoBelow (renameScope ρ lv) ((renameScope ρ lv).var key) (mapNames ρ body) =
          hoBelow lv (lv.var key) body := renameBelow ρ lv (lv.var key) body
      simp only [Option.map_some, below]
      split
      · simp [renameBinding, renameLams]
      · rfl

theorem renamePatChoice (ρ : Nat ≃ Nat) (lv : HOScope) (depth : Nat) (left right : Term) :
    hoPatChoice (renameScope ρ lv) depth (mapNames ρ left) (mapNames ρ right) =
      (hoPatChoice lv depth left right).map (renameBinding ρ) := by
  simp only [hoPatChoice, renamePatSide]
  rcases l : hoPatSide lv depth left with _ | ⟨x, xs⟩ <;>
    rcases r : hoPatSide lv depth right with _ | ⟨y, ys⟩
  · rfl
  · exact renamePatTry ρ lv depth y ys left
  · exact renamePatTry ρ lv depth x xs right
  · simp only [Option.map_some, renameSpine, renamePatTry]
    cases hl : hoPatTry lv depth x xs right <;> cases hr : hoPatTry lv depth y ys left <;>
      cases first : TCalcSpec.bindFirst x y <;> rfl

private theorem renameLamShape (ρ : Nat → Nat) (t : Term) :
    (∃ b, mapNames ρ t = .lam b) ↔ ∃ b, t = .lam b := by
  cases t <;> simp [mapNames]

private theorem renameApplyShape (ρ : Nat → Nat) (t : Term) :
    (∃ h x xs, mapNames ρ t = .app "@apply" (h :: x :: xs)) ↔
      ∃ h x xs, t = .app "@apply" (h :: x :: xs) := by
  cases t with
  | app head fields =>
      rcases fields with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [mapNames, mapFields]
  | _ => simp [mapNames]

private theorem renameAtom (ρ : Nat → Nat) (t : Term) : hoIsAtom (mapNames ρ t) = hoIsAtom t := by
  cases t <;> rfl

private theorem renameUnknown (ρ : Nat → Nat) (t : Term) :
    hoIsUnknown (mapNames ρ t) = hoIsUnknown t := by
  cases t <;> rfl

private theorem renameTextArgs (ρ : Nat → Nat) : ∀ fields,
    hoTextArgsNormal (fields.map (mapNames ρ)) = hoTextArgsNormal fields
  | [t] => renameUnknown ρ t
  | [] | _ :: _ :: _ => rfl

mutual

private theorem renameNormal (ρ : Nat → Nat) : ∀ t, hoIsNormal (mapNames ρ t) = hoIsNormal t
  | .lam b => renameNormal ρ b
  | .app h fields => by
      simp only [mapNames, hoIsNormal]
      rw [renameNormalList ρ fields, mapFields_eq_map,
        hoApplyArgsNormal_map (mapNames ρ) (renameLamShape ρ) (renameApplyShape ρ), renameTextArgs]
  | .var _ | .loc _ | .name _ | .bvar _ | .code _ | .str _ | .fresh _ => rfl

private theorem renameNormalList (ρ : Nat → Nat) : ∀ fields,
    hoIsNormalList (mapFields ρ fields) = hoIsNormalList fields
  | [] => rfl
  | t :: ts => by simp only [mapFields, hoIsNormalList, renameNormal ρ t, renameNormalList ρ ts]

end

private theorem renameHeadOf (ρ : Nat → Nat) (head : String) : ∀ fields,
    hoHeadOf head (mapFields ρ fields) = (hoHeadOf head fields).map (renameSpine ρ)
  | h :: a :: rest => by
      by_cases named : head = "@apply"
      · simp only [mapFields, hoHeadOf, named, ite_true, renameKey]
        cases hoKeyOf h <;> rfl
      · simp [hoHeadOf, named]
  | [] | [_] => by simp [hoHeadOf, mapFields]

mutual

private theorem renameHeads (ρ : Nat → Nat) : ∀ t,
    hoHeads (mapNames ρ t) = (hoHeads t).map (renameSpine ρ)
  | .lam b => renameHeads ρ b
  | .app h fields => by
      simp only [mapNames, hoHeads, renameHeadOf, renameHeadsList, List.map_append]
  | .var _ | .loc _ | .name _ | .bvar _ | .code _ | .str _ | .fresh _ => rfl

private theorem renameHeadsList (ρ : Nat → Nat) : ∀ fields,
    hoHeadsList (mapFields ρ fields) = (hoHeadsList fields).map (renameSpine ρ)
  | [] => rfl
  | t :: ts => by
      simp only [mapFields, hoHeadsList, renameHeads ρ t, renameHeadsList ρ ts, List.map_append]

end

private theorem renameSafeFor (ρ : Nat → Nat) (key : VarKey) (v t : Term) :
    hoSafeFor key (mapNames ρ v) (mapNames ρ t) = hoSafeFor key v t := by
  simp only [hoSafeFor, renameHeads, List.all_map, Function.comp_def, renameSpine, mapFields_eq_map,
    List.length_map, renameAtom, renamePeel, Option.isSome_map, renameUnknown]

private theorem renameSingle (ρ : Nat → Nat) (x : VarKey) (v : Term) :
    renameSolution ρ (hoSingle x v) = hoSingle x (mapNames ρ v) := by
  funext k
  simp only [renameSolution, hoSingle]
  split <;> rfl

private theorem renameSubstSide (ρ : Nat → Nat) (key : VarKey) (v : Term) (depth : Nat) (t : Term) :
    hoSubstSide key (mapNames ρ v) depth (mapNames ρ t) = (hoSubstSide key v depth t).map (mapNames ρ) := by
  simp only [hoSubstSide, renameSafeFor, renameNormal]
  split
  · simp only [Option.map_some, renameWritten, renameSingle]
  · rfl

def renameEquation (ρ : Nat → Nat) (e : Nat × Term × Term) : Nat × Term × Term :=
  (e.1, mapNames ρ e.2.1, mapNames ρ e.2.2)

private theorem renameSubstEqs (ρ : Nat → Nat) (key : VarKey) (v : Term) : ∀ eqs,
    hoSubstEqs key (mapNames ρ v) (eqs.map (renameEquation ρ)) =
      (hoSubstEqs key v eqs).map (List.map (renameEquation ρ))
  | [] => rfl
  | (depth, a, b) :: rest => by
      simp only [List.map_cons, renameEquation, hoSubstEqs, renameSubstSide, renameSubstEqs ρ key v rest]
      cases hoSubstSide key v depth a <;> cases hoSubstSide key v depth b <;>
        cases hoSubstEqs key v rest <;> rfl

private theorem renameSubstBinds (ρ : Nat → Nat) (key : VarKey) (v : Term) : ∀ bindings,
    hoSubstBinds key (mapNames ρ v) (bindings.map (renameBinding ρ)) =
      (hoSubstBinds key v bindings).map (List.map (renameBinding ρ))
  | [] => rfl
  | (y, t) :: rest => by
      simp only [List.map_cons, renameBinding, hoSubstBinds, renameSubstSide, renameSubstBinds ρ key v rest]
      cases hoSubstSide key v 0 t <;> cases hoSubstBinds key v rest <;> rfl

private theorem renameFlexSide (ρ : Nat → Nat) : ∀ t,
    hoFlexSide (mapNames ρ t) = hoFlexSide t
  | .app head (h :: a :: rest) => by simp [mapNames, mapFields, hoFlexSide, renameKey]
  | .app _ [] | .app _ [_] => by simp [hoFlexSide, mapNames, mapFields]
  | .var _ | .loc _ | .name _ | .bvar _ | .code _ | .str _ | .fresh _ | .lam _ => rfl

private theorem renameRigidParts (ρ : Nat → Nat) (depth : Nat) (a b : Term) :
    hoRigidParts depth (mapNames ρ a) (mapNames ρ b) =
      (hoRigidParts depth a b).map (List.map (renameEquation ρ)) := by
  cases a <;> cases b <;> try rfl
  case app.app a as b bs =>
    simp only [mapNames, hoRigidParts, mapFields_eq_map, List.length_map, List.zip_map]
    split
    · simp only [Option.map_some, List.map_map]
      rfl
    · rfl

def renameAnswer (ρ : Nat → Nat) : HOPatAnswer → HOPatAnswer
  | .solved bindings => .solved (bindings.map (renameBinding ρ))
  | .clash => .clash
  | .unknown => .unknown

/-- Pattern solving commutes with transport, including the selected
bindings, a rigid clash and an inconclusive outcome at each fuel cut. -/
theorem renamePatUnify (ρ : Nat ≃ Nat) (lv : HOScope) : ∀ fuel eqs acc,
    hoPatUnify (renameScope ρ lv) fuel (eqs.map (renameEquation ρ)) (acc.map (renameBinding ρ)) =
      renameAnswer ρ (hoPatUnify lv fuel eqs acc)
  | 0, _, _ | _ + 1, [], _ => rfl
  | k + 1, (depth, a, b) :: rest, acc => by
      simp only [List.map_cons, renameEquation, hoPatUnify, renameEqual]
      split
      · exact renamePatUnify ρ lv k rest acc
      · simp only [renamePatChoice]
        rcases choice : hoPatChoice lv depth a b with _ | ⟨key, value⟩
        · simp only [Option.map_none, renameFlexSide]
          split
          · rfl
          · simp only [renameRigidParts]
            cases parts : hoRigidParts depth a b with
            | none => rfl
            | some eqs =>
                change hoPatUnify (renameScope ρ lv) k
                  (eqs.map (renameEquation ρ) ++ rest.map (renameEquation ρ)) (acc.map (renameBinding ρ)) = _
                rw [← List.map_append, renamePatUnify ρ lv]
        · simp only [Option.map_some, renameBinding, renameSubstEqs, renameSubstBinds]
          cases hoSubstEqs key value rest with
          | none => rfl
          | some eqs =>
              cases hoSubstBinds key value acc with
              | none => rfl
              | some bindings =>
                  simpa only [Option.map_some, List.map_append, List.map_cons, List.map_nil, renameBinding] using
                    renamePatUnify ρ lv k eqs (bindings ++ [(key, value)])

private theorem renameLookup (ρ : Nat → Nat) (key : VarKey) : ∀ bindings,
    TCalcSpec.lookupVar key (bindings.map (renameBinding ρ)) =
      (TCalcSpec.lookupVar key bindings).map (mapNames ρ)
  | [] => rfl
  | (x, v) :: rest => by
      simp only [List.map_cons, renameBinding, TCalcSpec.lookupVar]
      split
      · rfl
      · exact renameLookup ρ key rest

private theorem renameBindsSol (ρ : Nat → Nat) (bindings : List (VarKey × Term)) :
    hoBindsSol (bindings.map (renameBinding ρ)) = renameSolution ρ (hoBindsSol bindings) :=
  funext (fun key => renameLookup ρ key bindings)

private theorem renameSafe (ρ : Nat → Nat) (τ : HOSolution) (t : Term) :
    hoSafeB (renameSolution ρ τ) (mapNames ρ t) = hoSafeB τ t := by
  simp only [hoSafeB, renameHeads, List.all_map]
  congr 1
  funext p
  cases value : τ p.1 <;>
    simp [Function.comp_def, renameSpine, renameSolution, value, mapFields_eq_map, renameUnknown, renameAtom, renamePeel]

mutual

private theorem renameHasText (ρ : Nat → Nat) : ∀ t, hoHasText (mapNames ρ t) = hoHasText t
  | .lam b => renameHasText ρ b
  | .app _ fields => by simp only [mapNames, hoHasText, renameTextList ρ fields]
  | .var _ | .loc _ | .name _ | .bvar _ | .code _ | .str _ | .fresh _ => rfl

private theorem renameTextList (ρ : Nat → Nat) : ∀ fields,
    hoHasTextList (mapFields ρ fields) = hoHasTextList fields
  | [] => rfl
  | t :: ts => by simp only [mapFields, hoHasTextList, renameHasText ρ t, renameTextList ρ ts]

end

mutual

private theorem renameSize (ρ : Nat → Nat) : ∀ t, hoSize (mapNames ρ t) = hoSize t
  | .lam b => by simp only [mapNames, hoSize, renameSize ρ b]
  | .app _ fields => by simp only [mapNames, hoSize, renameSizeList ρ fields]
  | .var _ | .loc _ | .name _ | .bvar _ | .code _ | .str _ | .fresh _ => rfl

private theorem renameSizeList (ρ : Nat → Nat) : ∀ fields,
    hoSizeList (mapFields ρ fields) = hoSizeList fields
  | [] => rfl
  | t :: ts => by simp only [mapFields, hoSizeList, renameSize ρ t, renameSizeList ρ ts]

end

private theorem renamePatShape (ρ : Nat → Nat) (t : Term) : hoPatShape (mapNames ρ t) = hoPatShape t := by
  simp only [hoPatShape, renameNormal, renameHasText, renameSize]

private def renamePair (ρ : Nat → Nat) (p : Term × Term) : Term × Term :=
  (mapNames ρ p.1, mapNames ρ p.2)

private theorem renamePatRefutes (ρ : Nat ≃ Nat) (fuel : Nat) (a b : Term) (apart : List (Term × Term)) :
    hoPatRefutes fuel (mapNames ρ a) (mapNames ρ b) (apart.map (renamePair ρ)) = hoPatRefutes fuel a b apart := by
  have solving : hoPatUnify HOScope.flat fuel [(0, mapNames ρ a, mapNames ρ b)] [] =
      renameAnswer ρ (hoPatUnify HOScope.flat fuel [(0, a, b)] []) :=
    renamePatUnify ρ HOScope.flat fuel [(0, a, b)] []
  simp only [hoPatRefutes, solving]
  cases hoPatUnify HOScope.flat fuel [(0, a, b)] [] with
  | solved bindings =>
      simp only [renameAnswer, List.any_map, Function.comp_def, renamePair, renameNormal, renameBindsSol,
        renameSafe, ← renameWritten, renameEqual]
  | clash | unknown => rfl

theorem renamePatternRefutation (ρ : Nat ≃ Nat) (a b : Term) (apart : List (Term × Term)) :
    hoPatRefutesQ (mapNames ρ a) (mapNames ρ b) (apart.map (fun p => (mapNames ρ p.1, mapNames ρ p.2))) =
      hoPatRefutesQ a b apart := by
  change hoPatRefutesQ (mapNames ρ a) (mapNames ρ b) (apart.map (renamePair ρ)) = _
  simp only [hoPatRefutesQ, renamePatShape, List.all_map, Function.comp_def, renamePair, renamePatRefutes]

theorem renameCommonRefutation (ρ : Nat ≃ Nat) (a b : Term) (apart : List (Term × Term)) :
    hoNoCommonInstance (mapNames ρ a) (mapNames ρ b) (apart.map (fun p => (mapNames ρ p.1, mapNames ρ p.2))) =
      hoNoCommonInstance a b apart := by
  simp only [hoNoCommonInstance, AuthoredNameTransport.renameNoSolution, renamePatternRefutation]

/-- Both refutation paths transport the actual Boolean of a written paper
guard. Wildcard slots may remain in the written terms. -/
theorem renamePlainDifferent (ρ : Nat ≃ Nat) (a b : Term) (apart : List (Term × Term)) :
    hoDiffers 0 RuleFileReader.plainHOState (apart.map (fun p => (mapNames ρ p.1, mapNames ρ p.2)))
      (mapNames ρ a) (mapNames ρ b) = hoDiffers 0 RuleFileReader.plainHOState apart a b := by
  simp only [hoDiffers, AuthoredNameTransport.renamePlainEqual, AuthoredNameTransport.renameHasUnknown,
    renameCommonRefutation]

theorem renameWrittenDifferent (ρ : Nat ≃ Nat) (wild : Nat → Bool) (τ : HOSolution) (a b : Term) :
    hoDiffers 0 RuleFileReader.plainHOState []
      (hoSW (RuleFileReader.hoMaskWilds wild (renameSolution ρ τ)) 0 (mapNames ρ a))
      (hoSW (RuleFileReader.hoMaskWilds wild (renameSolution ρ τ)) 0 (mapNames ρ b)) =
    hoDiffers 0 RuleFileReader.plainHOState []
      (hoSW (RuleFileReader.hoMaskWilds wild τ) 0 a) (hoSW (RuleFileReader.hoMaskWilds wild τ) 0 b) := by
  simpa only [List.map_nil, renameWritten, AuthoredNameTransport.renameMaskWilds] using
    renamePlainDifferent ρ (hoSW (RuleFileReader.hoMaskWilds wild τ) 0 a)
      (hoSW (RuleFileReader.hoMaskWilds wild τ) 0 b) []

theorem capturedAbsent_iff {paper : AuthoredPaper.Paper} (capture : AuthoredPaper.Capture paper)
    (ρ : Nat ≃ Nat) (subject : Term) :
    (∀ fact ∈ capture.facts, hoDiffers 0 RuleFileReader.plainHOState [] (mapNames ρ subject) fact = true) ↔
      ∀ fact ∈ capture.facts, hoDiffers 0 RuleFileReader.plainHOState [] subject fact = true := by
  apply forall_congr'
  intro fact
  apply imp_congr_right
  intro present
  have moved : hoDiffers 0 RuleFileReader.plainHOState [] (mapNames ρ subject) fact =
      hoDiffers 0 RuleFileReader.plainHOState [] subject fact := by
    simpa only [List.map_nil, AuthoredNameTransport.capturedFact_fixed capture ρ present] using
      renamePlainDifferent ρ subject fact []
  rw [moved]

open RuleFileReader (PremInst) in
theorem renameNeqPremise (ρ : Nat ≃ Nat) {store : Term → Prop} {family : String → String}
    {wild : Nat → Bool} {τ : HOSolution} {bound next : Nat} {left right : Term} {ps}
    (source : PremInst store family wild bound τ (.neq left right) ps) :
    PremInst store family wild next (renameSolution ρ τ) (.neq (mapNames ρ left) (mapNames ρ right)) ps := by
  cases source with
  | neq passed => exact .neq ((renameWrittenDifferent ρ wild τ left right).trans passed)

open RuleFileReader (PremInst hoMaskWilds) in
theorem renameAbsentPremise {paper : AuthoredPaper.Paper} (capture : AuthoredPaper.Capture paper)
    (ρ : Nat ≃ Nat) {family : String → String} {wild : Nat → Bool} {τ : HOSolution} {bound next : Nat}
    {goal : Term} {ps} (source : PremInst (· ∈ capture.facts) family wild bound τ (.absent goal) ps) :
    PremInst (· ∈ capture.facts) family wild next (renameSolution ρ τ) (.absent (mapNames ρ goal)) ps := by
  cases source with
  | absent gone =>
      apply PremInst.absent
      simpa only [renameWritten, AuthoredNameTransport.renameMaskWilds] using
        (capturedAbsent_iff capture ρ (hoSW (hoMaskWilds wild τ) 0 goal)).mpr gone

#print axioms renameSubstEqs
#print axioms renamePatChoice
#print axioms renamePatUnify
#print axioms renamePatternRefutation
#print axioms renameWrittenDifferent
#print axioms capturedAbsent_iff
#print axioms renameAbsentPremise

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.PatternNameTransport
