module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyEmbedding

/-!
# Replaying native observations against recovered declarations

The presentation reader depends on the rewrite table and the actual
relation environment. Other language fields enter typed replay and
equational conversion separately. These equalities permit small
checks against a table extracted from a large certified module.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

variable (v : View) (E : RelationEnv) (L K : LanguageDef.Source)

mutual
theorem same_one : ∀ (w : Witness) (s : Frame) (bs : Bindings) (p : Premise),
    one v E L s bs p w = one v E K s bs p w
  | .base ..,_,_,p => by cases p <;> rfl
  | .premiseStep ..,_,_,_ | .rule ..,_,_,_ => rfl
  | .forAll ws,_,_,p => by
    have eq {s bs x q i ts} :
        members v E L s bs x q i ts ws = members v E K s bs x q i ts ws :=
      same_members ws s bs x q i ts
    cases p <;> simp only [one]
    simp only [eq]

theorem same_members : ∀ (ws : List Witness) (s : Frame) (bs : Bindings) (x : String)
    (p : Premise) (i : Nat) (ts : List Pattern),
    members v E L s bs x p i ts ws = members v E K s bs x p i ts ws
  | [],_,_,_,_,_,ts => by cases ts <;> rfl
  | _ :: _,_,_,_,_,_,[] => rfl
  | w :: ws,_,_,_,_,_,_ :: _ => by
    rw [members,members,same_one w,same_members ws]
end

theorem same_sequence (s : Frame) (bs : Bindings) (ps : List Premise) (ws : List Witness) :
    sequence v E L s bs ps ws = sequence v E K s bs ps ws := by
  induction ps generalizing s bs ws with
  | nil => cases ws <;> rfl
  | cons p ps ih =>
    cases ws with
    | nil => rfl
    | cons w ws => simp only [sequence,same_one v E L K,ih]

variable {L K}

theorem same_panels (h : L.rewrites = K.rewrites) (c : Call) :
    panels v E L c = panels v E K c := by
  simp only [panels,read,h,same_sequence v E L K]

namespace Interpretation

variable {F : RelationEnv} {M N : LanguageDef.Source}

theorem same_visit (source : L.rewrites = K.rewrites) (target : M.rewrites = N.rewrites)
    (n : Nat) (r : Interpretation) (c : Call) :
    visit v E L F M n r c = visit v E K F N n r c := by
  induction n generalizing r c with
  | zero => rfl
  | succ n ih =>
    simp only [visit,same_panels v E source,same_panels v F target]
    cases panels v E K c with
    | none => rfl
    | some seen =>
      obtain ⟨i,xs⟩ := seen
      simp only [show visit v E L F M n = visit v E K F N n from funext fun r => funext (ih r)]

theorem same_accepts (source : L.rewrites = K.rewrites) (target : M.rewrites = N.rewrites)
    (r : Interpretation) (c : Call) :
    accepts v r E L F M c = accepts v r E K F N c :=
  same_visit v E source target _ r c

#print axioms same_accepts

end Interpretation
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying
