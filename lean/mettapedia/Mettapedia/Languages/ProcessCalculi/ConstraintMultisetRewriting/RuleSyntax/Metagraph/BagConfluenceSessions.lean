module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceAppend

/-! # Repeated edits of an accepted confluence certificate
A successful check returns the next table and its rank/confluence
certificate, rather than a boolean that would have to be checked again
before a second append. An append asks only its new pairs, under the
enlarged catalogue. Replacement validates or replaces proofs against
the replacement catalogue; it does not reuse an old verdict. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEdits
open GroundBagConfluence BagJoinWitnesses
variable {A : Type} [DecidableEq A]

structure Prepared (w : A → Nat) (rs : List (Rule A)) where
  table : List (Entry A)
  passed : checkBy w rs=true

def prepare (rs : List (Rule A)) (w : A → Nat) (cache : List (Entry A)) : Option (Prepared w rs) :=
  match h : gather rs w cache with
  | none => none
  | some es => some ⟨es, (gather_passes rs w cache).symm.trans (by simp [h])⟩

theorem prepare_exact (rs : List (Rule A)) (w : A → Nat) (cache : List (Entry A)) :
    (prepare rs w cache).isSome=checkBy w rs := by
  rw [← gather_passes rs w cache]; unfold prepare; split <;> rename_i eq <;> simp only [eq,Option.isSome_some,Option.isSome_none]

/-- Short circuit on the first failed pair. Build new entries as each
rule arrives in the agenda, without constructing its quadratic list of
pairs. The initial table can be indexed independently of this algorithm. -/
def additions (w : A → Nat) (all_ : List (Rule A)) (cache : List (Entry A))
    (seen : List (Rule A)) : List (Rule A) → Option (List (Entry A))
  | [] => some []
  | a::rest => do
    let these ← seen.mapM fun b => (peak all_ w cache a b).map fun proof =>
        (⟨issue a (minimum a b),issue b (minimum a b),proof⟩ : Entry A)
    let later ← additions w all_ cache (a::seen) rest
    return these++later


theorem additions_exact (w : A → Nat) (all_ : List (Rule A)) (ranked : decreasesBy w all_=true)
    (cache : List (Entry A)) (seen fresh : List (Rule A)) :
    (additions w all_ cache seen fresh).isSome=visit (joins w all_) seen fresh := by
  induction fresh generalizing seen with
  | nil => rfl
  | cons a rs ih =>
    let f := fun b => (peak all_ w cache a b).map fun proof =>
      (⟨issue a (minimum a b),issue b (minimum a b),proof⟩ : Entry A)
    have group : (seen.mapM f).isSome=seen.all (joins w all_ a) := by
      rw [mapM_available]; apply congrArg seen.all; funext b
      simp [f,peak,joins,refresh_exact ranked]
    change ((seen.mapM f).bind (fun first => (additions w all_ cache (a::seen) rs).bind
      fun rest => some (first++rest))).isSome=(_ && _)
    cases g : seen.mapM f <;> cases t : additions w all_ cache (a::seen) rs <;>
      simp only [← group,← ih,g,t] <;> rfl

def checkAdds (w : A → Nat) (old fresh : List (Rule A)) (cache : List (Entry A)) :=
  if decreasesBy w fresh then additions w (old++fresh) cache old fresh else none

theorem updates (w : A → Nat) (old fresh : List (Rule A)) (cache : List (Entry A))
    (oldOK : checkBy w old=true) : (checkAdds w old fresh cache).isSome=checkBy w (old++fresh) := by
  have rankOld := (Bool.and_eq_true_iff.mp oldOK).1
  cases h : decreasesBy w fresh with
  | false => simp [checkAdds,h,← extend_eq_full _ _ _ oldOK,extend]
  | true =>
    have rankAll : decreasesBy w (old++fresh)=true := by
      change (old++fresh).all _=true; rw [List.all_append]; exact Bool.and_eq_true_iff.mpr ⟨rankOld,h⟩
    simp [checkAdds,h,additions_exact _ _ rankAll,← extend_eq_full _ _ _ oldOK,extend]

def Prepared.append {w : A → Nat} {old : List (Rule A)} (prior : Prepared w old) (fresh : List (Rule A)) :
    Option (Prepared w (old++fresh)) :=
  match h : checkAdds w old fresh prior.table with
  | none => none
  | some more => some ⟨more++prior.table,(updates w old fresh prior.table prior.passed).symm.trans (congrArg Option.isSome h)⟩

theorem append_status {w : A → Nat} {old : List (Rule A)} (prior : Prepared w old) (fresh : List (Rule A)) :
    (prior.append fresh).isSome=checkBy w (old++fresh) := by
  rw [← updates w old fresh prior.table prior.passed]; unfold Prepared.append
  split <;> rename_i eq <;> simp only [eq,Option.isSome_some,Option.isSome_none]

theorem bind_append {w : A → Nat} {old : List (Rule A)} (prior : Option (Prepared w old))
    (fresh : List (Rule A)) :
    (prior.bind (fun p => p.append fresh)).isSome=(prior.isSome && checkBy w (old++fresh)) := by
  cases prior with
  | none => rfl
  | some p => exact append_status p fresh

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEdits
