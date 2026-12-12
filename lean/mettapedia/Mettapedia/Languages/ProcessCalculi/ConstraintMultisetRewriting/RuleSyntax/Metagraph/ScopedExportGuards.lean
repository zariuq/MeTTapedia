module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportSchedules

/-! # The same guard program on two allocations
Presence, comparison with a supplied value, and equality of two live parts
are independent of private scope numbers. Typed structural equality here
is an explicit observer, not every guest dialect's equality. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ScopedTransfers.Live (Q Key Reply)
open Activation (decl)
open ScopedEncoding (Scope)
variable {S : Signature} {L C O I : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
local notation "E" => Ext S (decl locals captures)
variable {k : L}

structure NaturalAt (π : Equiv.Perm Nat) (p : Recipe locals captures O k) : Prop where
  demand : query π p.demand = p.demand
  writer : ∀ b v, query π (p.writer b v) =
    p.writer (instantiate (action π) b) (instantiate (action π) v)

theorem same_recipe (π : Equiv.Perm Nat) (p : Recipe locals captures O k) (law : NaturalAt π p) :
    transport π p=p := by
  have wr : (fun b v => query π (p.writer (instantiate (action π.symm) b) (instantiate (action π.symm) v))) = p.writer := by
    funext b v
    rw [law.writer,show instantiate (action π) (instantiate (action π.symm) b)=b from inverse π.symm b,
      show instantiate (action π) (instantiate (action π.symm) v)=v from inverse π.symm v]
  simp only [transport,law.demand,wr]

def equals [DecidableEq (Reply E)] (port : Key E O) (expected : Reply E) : Q E O Bool :=
  .read port (fun actual => .pure (decide (actual=expected)))

theorem equals_action [DecidableEq (Reply E)] (π : Equiv.Perm Nat) (port : Key E O) (want : Reply E) :
    query π (equals port want) = equals port (reply π want) := by
  unfold equals query
  congr 1; funext v
  have same : reply π.symm v=want ↔ v=reply π want := by
    constructor
    · rintro rfl; exact (reply_inv π.symm v).symm
    · rintro rfl; exact reply_inv π want
  simp only [query,same]

/-- Two missing parts do not witness the presence of a shared value. -/
def both [DecidableEq (Reply E)] (a b : Key E O) : Q E O Bool :=
  .read a (fun v => if v.isSome then equals b v else .pure false)

theorem both_invariant [DecidableEq (Reply E)] (π : Equiv.Perm Nat) (a b : Key E O) :
    query π (both a b) = both a b := by
  unfold both query
  congr 1; funext v
  cases v with
  | none => rfl
  | some t =>
    change query π (equals b (reply π.symm (some t))) = equals b (some t)
    rw [equals_action]; exact congrArg (equals b) (reply_inv π.symm (some t))

variable {outer : O → Scope (Ext S (decl locals captures))}
variable [DecidableEq S.Srt] [DecidableEq O]
set_option backward.isDefEq.respectTransparency false in
theorem unchanged_step (P : Catalogue locals captures O I) (π : Equiv.Perm Nat)
    (same : ∀ i, NaturalAt π (P.recipe i)) :
    Activation.readStep (outer:=outer) (indexed (renamed P π)) = Activation.readStep (indexed P) := by
  funext v z
  unfold Activation.readStep
  simp only [indexed,renamed,same_recipe π _ (same z.1)]

/-- An unrelated opaque policy need not be invariant. Only rules actually
used by the proposed word must commute with the chosen permutation. -/
theorem unchanged_word (P : Catalogue locals captures O I) (π : Equiv.Perm Nat)
    (w : List (I × Nat)) (v : Activation.View (indexed P) outer)
    (keep : ∀ z ∈ w, NaturalAt π (P.recipe z.1)) :
    JointRound.run (Activation.readStep (indexed (renamed P π))) v w =
      JointRound.run (Activation.readStep (indexed P)) v w := by
  induction w generalizing v with
  | nil => rfl
  | cons z zs ih =>
    have step : Activation.readStep (indexed (renamed P π)) v z = Activation.readStep (indexed P) v z := by
      unfold Activation.readStep
      simp only [indexed,renamed,same_recipe π _ (keep z (by simp))]
    simp only [JointRound.run,step]
    cases Activation.readStep (indexed P) v z with
    | none => rfl
    | some mid => exact ih mid (fun item mem => keep item (List.mem_cons_of_mem _ mem))

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export
