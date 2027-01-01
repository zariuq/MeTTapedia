module

public import Mettapedia.GSLT.Compilation.Correctness.CarrierRecovery
public import Mettapedia.GSLT.Core.PolicyFamilySufficiency

/-!
# Recovering an operation from an expected sort

A use with no expected sort can always denote the structural collection.
A known result sort can determine one operation or admit several. Keep
the declaration in the latter case. The decoder takes the declarations
in force at the time of elaboration. A change of signature first recovers
the old operation, then interprets it in the new signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CarrierChoices

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Core (PolicyFamily)
open CollectionViews (Choice candidates kind)

abbrev Position := CollType × Option TypeExpr

variable (l : LanguageDef.Source)

/-- In an open position no constructor can be inferred from kind alone.
The structural collection is always an available reading there. -/
def possible : Position → Choice l → Prop
  | (k, none), c => c ∈ candidates l k
  | (k, some t), c => atSort l (k,t) c

instance possibleDecidable (p : Position) (c : Choice l) : Decidable (possible l p c) := by
  obtain ⟨k,_|t⟩ := p
  · unfold possible
    infer_instance
  · cases t <;> cases c <;> simp only [possible,atSort] <;> infer_instance

def alternatives (p : Position) : List (Choice l) :=
  (candidates l p.1).filter (fun i => decide (possible l p i))

theorem alternatives_iff (p : Position) (i : Choice l) :
    i ∈ alternatives l p ↔ possible l p i := by
  simp only [alternatives,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
  obtain ⟨k,_|t⟩ := p
  · exact id
  · cases i with
    | none => exact fun _ => List.mem_cons_self
    | some i =>
      rw [CollectionViews.candidates_iff]
      cases t <;> simp only [possible,atSort] <;> tauto

theorem nodup (p : Position) : (alternatives l p).Nodup := by
  apply List.Nodup.filter
  apply List.nodup_cons.mpr
  exact ⟨by simp, (List.nodup_finRange _ |>.filter _).map (Option.some_injective _)⟩

/-- Only a singleton can be represented implicitly. -/
def tagAt (p : Position) (c : Choice l) : Choice l :=
  match alternatives l p with
  | [_] => none
  | _ => c

/-- Recovering an implicit operation may fail. A structural collection
has the successful result `some none`. -/
def recoverAt (p : Position) (tag : Choice l) : Option (Choice l) :=
  match alternatives l p, tag with
  | [i], none => some i
  | cs, c => if c ∈ cs then some c else none

theorem recover_tagAt {p : Position} {c : Choice l} (ok : possible l p c) :
    recoverAt l p (tagAt l p c) = some c := by
  have mem := (alternatives_iff l p c).mpr ok
  unfold tagAt recoverAt
  cases h : alternatives l p with
  | nil => simp [h] at mem
  | cons i tail =>
    cases tail with
    | nil =>
      have : c = i := by simpa [h] using mem
      subst c
      rfl
    | cons j cs =>
      rw [h] at mem
      simp [mem]

theorem explicit_at_open {k : CollType} {i : Fin l.terms.length}
    (member : kind (l.terms.get i) = some k) :
    tagAt l (k,none) (some i) = some i := by
  have bare := (alternatives_iff l (k,none) none).mpr List.mem_cons_self
  have op := (alternatives_iff l (k,none) (some i)).mpr ((CollectionViews.candidates_iff k i).mpr member)
  unfold tagAt
  split
  · rename_i h
    simp [h] at bare op
    cases op.trans bare.symm
  · rfl

theorem unique_iff {p : Position} {i : Fin l.terms.length}
    (ok : possible l p (some i)) :
    tagAt l p (some i) = none ↔ ∀ c, possible l p c → c = some i := by
  have mem := (alternatives_iff l p (some i)).mpr ok
  have distinct := nodup l p
  simp only [← alternatives_iff]
  unfold tagAt
  cases h : alternatives l p with
  | nil => simp [h] at mem
  | cons j tail =>
    rw [h] at distinct mem
    cases tail with
    | nil => simp_all
    | cons c cs =>
      simp only [List.nodup_cons] at distinct
      simp only [List.mem_cons, forall_eq_or_imp, reduceCtorEq, false_iff]
      grind

/-- Store the sequence in the same order used by formation and replay. -/
def store (sites : List Position) (cs : List (Choice l)) : List (Choice l) :=
  List.zipWith (tagAt l) sites cs

def restore (sites : List Position) (cs : List (Choice l)) : Option (List (Choice l)) :=
  if sites.length = cs.length then (sites.zip cs).mapM fun (p,c) => recoverAt l p c
  else none

theorem restore_store {sites : List Position} {cs : List (Choice l)}
    (ok : List.Forall₂ (possible l) sites cs) :
    restore l sites (store l sites cs) = some cs := by
  unfold restore store
  simp only [List.length_zipWith,ok.length_eq,min_self,ite_true]
  induction ok with
  | nil => rfl
  | cons here _ ih =>
    simp only [List.zipWith_cons_cons,List.zip_cons_cons,List.mapM_cons,recover_tagAt l here,ih]
    rfl

/-- The selected higher-order rule, including all its premises and
remainder arguments, is recovered before any use of its declarations. -/
theorem restored_rule {sites : List Position} {cs : List (Choice l)}
    (ok : List.Forall₂ (possible l) sites cs) (r : Prepared) :
    (restore l sites (store l sites cs)).bind
      (fun xs => (CollectionViews.apply (l := l) r xs).toOption) =
        (CollectionViews.apply (l := l) r cs).toOption := by
  rw [restore_store l ok]
  rfl

/-- Every later use, including a proof-relevant one, can first recover
the exact declaration sequence. An invalid external tag carries no such
witness. -/
theorem sufficient (sites : List Position)
    (uses : PolicyFamily {cs : List (Choice l) // List.Forall₂ (possible l) sites cs}) :
    uses.CompatibleReadout (fun cs => store l sites cs.val) := by
  intro cs ds same use
  have eq := congrArg (restore l sites) same
  rw [restore_store l cs.property,restore_store l ds.property] at eq
  exact congrArg (uses.decide use) (Subtype.ext (Option.some.inj eq))

/-- Decode at the old signature before transporting a choice. The
target may admit more operations, or identify old ones. -/
theorem transport {m : LanguageDef.Source} {p q : Position} {c : Choice l}
    (f : Choice l → Choice m) (old : possible l p c) (new : possible m q (f c)) :
    (recoverAt l p (tagAt l p c)).bind (fun i => recoverAt m q (tagAt m q (f i))) =
      some (f c) := by
  rw [recover_tagAt l old]
  exact recover_tagAt m new

#print axioms explicit_at_open
#print axioms unique_iff
#print axioms restored_rule
#print axioms sufficient
#print axioms transport

end Mettapedia.GSLT.Compilation.Correctness.CarrierChoices
