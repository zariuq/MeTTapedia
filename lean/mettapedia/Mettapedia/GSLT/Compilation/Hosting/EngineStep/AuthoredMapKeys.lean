module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredPaper
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.KeyedCommandCuts

/-! Map and set keys come from the paper declaration and the destination.
The compiled set carrier stores the member tuple as a map key. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredMapKeys

open TCalcSpec (Term)
open AuthoredPaper (Paper StoreKind)

def keyFields (kind : StoreKind) (fields : List Term) : Option (List Term) :=
  match kind, fields with
  | .map _, [key, _] => some [key]
  | .set (arity + 1), fields => if fields.length = arity + 1 then some fields else none
  | _, _ => none

def tuple (fields : List Term) : Term := .app s!"tuple-{fields.length}" fields

def lowerFields (kind : StoreKind) (fields : List Term) : Option (List Term) :=
  match kind, fields with
  | .map _, [key, value] => some [key, value]
  | .set 1, [key] => some [key, .app "ok" []]
  | .set (arity + 2), fields =>
    if fields.length = arity + 2 then some [tuple fields, .app "ok" []] else none
  | _, _ => none

def readLoweredFields (kind : StoreKind) (fields : List Term) : Option (List Term) :=
  match kind, fields with
  | .map _, [key, _] => some [key]
  | .set 1, [key, .app "ok" []] => some [key]
  | .set (arity + 2), [.app name fields, .app "ok" []] =>
    if name = s!"tuple-{arity + 2}" ∧ fields.length = arity + 2 then some fields else none
  | _, _ => none

def storeKey (paper : Paper) : Term → Option (String × List Term)
  | .app head fields => do
    let kind ← paper.stores.lookup head
    return (head, ← keyFields kind fields)
  | _ => none

def lowerStoreAtom (paper : Paper) : Term → Option Term
  | .app head fields => do
    let kind ← paper.stores.lookup head
    return .app head (← lowerFields kind fields)
  | _ => none

def readLoweredKey (paper : Paper) : Term → Option (String × List Term)
  | .app head fields => do
    let kind ← paper.stores.lookup head
    return (head, ← readLoweredFields kind fields)
  | _ => none

private theorem lowerFields_key (kind : StoreKind) (fields : List Term) :
    (lowerFields kind fields).bind (readLoweredFields kind) = keyFields kind fields := by
  cases kind with
  | map epoch =>
    cases fields with
    | nil => rfl
    | cons first later => cases later with
      | nil => rfl
      | cons second rest => cases rest <;> rfl
  | set arity =>
    cases arity with
    | zero => rfl
    | succ earlier => cases earlier with
      | zero =>
        cases fields with
        | nil => rfl
        | cons first rest => cases rest <;> rfl
      | succ arity =>
        by_cases width : fields.length = arity + 2 <;>
          simp [lowerFields, readLoweredFields, keyFields, tuple, width, Nat.add_assoc]

theorem lowerStoreAtom_key (paper : Paper) (atom : Term) :
    (lowerStoreAtom paper atom).bind (readLoweredKey paper) = storeKey paper atom := by
  cases atom with
  | app head fields =>
    cases found : paper.stores.lookup head with
    | none => simp [lowerStoreAtom, storeKey, found]
    | some kind =>
      simp only [lowerStoreAtom, storeKey, found]
      cases lowered : lowerFields kind fields with
      | none =>
        have exactKey := lowerFields_key kind fields
        simp only [lowered, Option.bind_none] at exactKey
        simp [lowered, ← exactKey]
      | some args =>
        have exactKey := lowerFields_key kind fields
        simp only [lowered, Option.bind_some] at exactKey
        simp [lowered, readLoweredKey, found, exactKey]
  | _ => rfl

def occurrenceKey {Space : Type} (paper : Paper) (space : Space) (atom : Term) :
    Option (Space × String × List Term) :=
  (readLoweredKey paper atom).map fun (head, key) => (space, head, key)

theorem mapped_destination {Space : Type} (paper : Paper) (space : Space) {source lowered : Term}
    (translated : lowerStoreAtom paper source = some lowered) :
    occurrenceKey paper space lowered = (storeKey paper source).map (fun (head, key) => (space, head, key)) := by
  have exactKey := lowerStoreAtom_key paper source
  simp only [translated, Option.bind_some] at exactKey
  simp only [occurrenceKey, exactKey]

#print axioms mapped_destination

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredMapKeys
