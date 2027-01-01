module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedReceiptComposite

/-!
# A checked derivation at each conversion occurrence

Replay starts from the requested claim. Each submitted inference
label determines its own ordered subgoals using the installed
equational calculus. All children are checked at their actual
positions. Extra children and missing children are both refused.
The same calculus supports conditional steps inside equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open TypedConversion (Query Passage Columns Conversion)
open TypedConversion renaming Tree → Receipt
open TypedOccurrences (Sites)
open Receipts (index)
open ConversionReads (Ports)

open OpenTypingSearch (Test)
open OpenTypingSearch.Test (exactTest known)

open EngineCoded.Schematic.Uniform
open Conversion (Label Claim rules dataOf)
open Mettapedia.Computability (Derivable)

inductive Proof where
  | infer (label : Label) (premises : List Proof)

namespace Proof

variable (env : RelationEnv) (lang : LanguageDef.Source)

mutual
def verify (q : Claim) : Proof → Bool
  | .infer l ps =>
    match rules env (dataOf lang) q l with
    | none => false
    | some qs => verifyList qs ps

def verifyList (qs : List Claim) : List Proof → Bool
  | [] => qs.isEmpty
  | p :: ps =>
    match qs with
    | [] => false
    | x :: xs => verify x p && verifyList xs ps
end

mutual
theorem sound : ∀ (p : Proof) {q : Claim},
    verify env lang q p → Derivable (rules env (dataOf lang)) q
  | .infer l ps,_,ok => by
    rw [verify] at ok
    split at ok
    · contradiction
    · rename_i qs h
      exact .rule h (soundList ps ok)

theorem soundList : ∀ (ps : List Proof) {qs : List Claim},
    verifyList env lang qs ps → ∀ q ∈ qs, Derivable (rules env (dataOf lang)) q
  | [],qs,ok => by
    cases qs with
    | nil => exact fun _ m => nomatch m
    | cons => contradiction
  | p :: ps,qs,ok => by
    cases qs with
    | nil => exact fun _ m => nomatch m
    | cons q qs =>
      rw [verifyList,Bool.and_eq_true] at ok
      exact List.forall_mem_cons.mpr ⟨sound p ok.1,soundList ps ok.2⟩
end

theorem together (qs : List Claim) (each : ∀ q ∈ qs, ∃ p, verify env lang q p) :
    ∃ ps, verifyList env lang qs ps := by
  induction qs with
  | nil => exact ⟨[],rfl⟩
  | cons q qs ih =>
    obtain ⟨p,hp⟩ := each q List.mem_cons_self
    obtain ⟨ps,tail⟩ := ih (fun _ m => each _ (List.mem_cons_of_mem _ m))
    exact ⟨p::ps,by rw [verifyList,hp,tail];rfl⟩

theorem complete {q : Claim} (valid : Derivable (rules env (dataOf lang)) q) :
    ∃ p, verify env lang q p := by
  induction valid with
  | @rule q l qs read _ each =>
    obtain ⟨ps,ok⟩ := together env lang qs each
    exact ⟨.infer l ps,by rw [verify,read];exact ok⟩

theorem verified_iff (q : Claim) : (∃ p, verify env lang q p) ↔ q.Holds env lang :=
  Iff.trans ⟨fun ⟨p,h⟩ => sound env lang p h,complete env lang⟩
    (Conversion.derivable_iff _ _ _)

def refl := Proof.infer .refl []
def trans (middle : Pattern) (p q : Proof) := Proof.infer (.trans middle) [p,q]
def reverse (p : Proof) := Proof.infer .symm [p]

def raw (i : Nat) (x y : Pattern) :=
  Proof.infer (.edge [] x y (.raw i .forward [] [] [])) [.infer .nil []]

theorem trans_iff (x y z : Pattern) (p q : Proof) :
    (trans y p q).verify env lang (.conv x z) ↔
      p.verify env lang (.conv x y) ∧ q.verify env lang (.conv y z) := by
  simp [trans,verify,verifyList,rules]

theorem reverse_iff (x y : Pattern) (p : Proof) :
    p.reverse.verify env lang (.conv x y) ↔ p.verify env lang (.conv y x) := by
  simp [reverse,verify,verifyList,rules]

end Proof

abbrev Ledger := List (Nat × Proof)

/-- Positional instructions for the supplied comparisons. A reflexive
pair can be left implicit. A listed proof must justify this position.
Out-of-order instructions, duplicate positions and trailing data fail. -/
def check (env : RelationEnv) (lang : LanguageDef.Source) : Nat → Pairs → Ledger → Bool
  | _,[],log => log.isEmpty
  | j,(x,y) :: rest,[] => decide (x = y) && check env lang (j+1) rest []
  | j,(x,y) :: rest,(n,p) :: log =>
    if j = n then p.verify env lang (.conv x y) && check env lang (j+1) rest log
    else decide (x = y) && check env lang (j+1) rest ((n,p)::log)

theorem check_sound {env : RelationEnv} {lang : LanguageDef.Source} {j : Nat} {ps : Pairs} {log : Ledger}
    (valid : check env lang j ps log) : Satisfies (equivalentSetoid env lang) ps := by
  induction ps generalizing j log with
  | nil => exact fun _ m => nomatch m
  | cons xy ps ih =>
    obtain ⟨x,y⟩ := xy
    cases log with
    | nil =>
      rw [check,Bool.and_eq_true,decide_eq_true_eq] at valid
      obtain ⟨rfl,tail⟩ := valid
      exact List.forall_mem_cons.mpr ⟨(equivalentSetoid env lang).iseqv.refl _,ih tail⟩
    | cons np log =>
      obtain ⟨n,p⟩ := np
      rw [check] at valid
      split at valid
      · rw [Bool.and_eq_true] at valid
        exact List.forall_mem_cons.mpr
          ⟨(Proof.verified_iff _ _ (.conv x y)).mp ⟨_,valid.1⟩,ih valid.2⟩
      · rw [Bool.and_eq_true,decide_eq_true_eq] at valid
        obtain ⟨rfl,tail⟩ := valid
        exact List.forall_mem_cons.mpr ⟨(equivalentSetoid env lang).iseqv.refl _,ih tail⟩

theorem check_iff (env : RelationEnv) (lang : LanguageDef.Source) (j : Nat) (ps : Pairs) :
    (∃ log, check env lang j ps log) ↔ Satisfies (equivalentSetoid env lang) ps := by
  refine ⟨fun ⟨_,h⟩ => check_sound h,?_⟩
  intro valid
  induction ps generalizing j with
  | nil => exact ⟨[],rfl⟩
  | cons xy ps ih =>
    obtain ⟨x,y⟩ := xy
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    obtain ⟨p,hp⟩ := (Proof.verified_iff env lang (.conv x y)).mpr head
    obtain ⟨log,ok⟩ := ih (j+1) tail
    exact ⟨(j,p)::log,by simp [check,hp,ok]⟩

#print axioms Proof.verified_iff
#print axioms check_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting
