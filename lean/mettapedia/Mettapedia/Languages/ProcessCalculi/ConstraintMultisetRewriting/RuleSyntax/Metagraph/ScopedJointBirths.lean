module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedJointInventory
public import Std.Data.HashMap.Lemmas

/-! # Check the provenance of the scope numbers in a live request
Index by original, unique allocation ticket. The same index may be used
for another ordering of those events, but the availability test must be
made in that ordering. A missing original is not an empty footprint. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations
open Mettapedia.OSLF.Binding
open ScopedOpening.Activation (decl)
variable {S : Signature} {L C O I : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
local notation "D" => decl locals captures
local notation "EventRecord" => ((I × Nat) × Firings.Witness (decl locals captures) O)

def birthTable : List EventRecord → Std.HashMap Nat (Finset Nat)
  | [] => ∅
  | (z,w)::rest => (birthTable rest).insert z.2 (reqNames w.request)

def available (table : Std.HashMap Nat (Finset Nat)) (F : Finset Nat) : List (I × Nat) → Bool
  | [] => true
  | z::rest => match table[z.2]? with
    | none => false
    | some names =>
      decide (z.2 ∉ F ∧ names ⊆ insert z.2 F) && available table (insert z.2 F) rest

def Born (F : Finset Nat) : List EventRecord → Prop
  | [] => True
  | (z,w)::rest => z.2 ∉ F ∧ reqNames w.request ⊆ insert z.2 F ∧ Born (insert z.2 F) rest

theorem lookup (w : List EventRecord) (unique : (w.map (fun x => x.1.2)).Nodup) (x : EventRecord) (hit : x ∈ w) :
    (birthTable w)[x.1.2]? = some (reqNames x.2.request) := by
  induction w with
  | nil => cases hit
  | cons a rest ih =>
    obtain ⟨unused,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hit with rfl|inRest
    · simp [birthTable]
    · have diff : a.1.2 ≠ x.1.2 := fun eq => unused (List.mem_map.mpr ⟨x,inRest,eq.symm⟩)
      simpa only [birthTable,Std.HashMap.getElem?_insert,beq_eq_false_iff_ne.mpr diff,ite_false,Bool.false_eq_true] using ih tail inRest

theorem available_exact (table : Std.HashMap Nat (Finset Nat)) (F : Finset Nat) (w : List EventRecord)
    (found : ∀ x ∈ w, table[x.1.2]?=some (reqNames x.2.request)) :
    available table F (w.map Prod.fst)=true ↔ Born F w := by
  induction w generalizing F with
  | nil => simp [Born,available]
  | cons x rest ih =>
    simp only [List.map_cons,Born,available,found x (List.mem_cons_self ..),Bool.and_eq_true_iff,decide_eq_true_eq,
      ih _ (fun z hz => found z (List.mem_cons_of_mem _ hz)),and_assoc]

/-- At every step the nominated scope is absent from both signs of the
actual entry theory, not merely absent from the root atoms. -/
def freshIn (K : Facts D) : List EventRecord → Prop
  | [] => True
  | (z,w)::rest => z.2 ∉ factNames K ∧ freshIn (Cut.full K w.request) rest

theorem born_fresh (F : Finset Nat) (K : Facts D) (ws : List EventRecord) (held : factNames K ⊆ F)
    (legal : Born F ws) : freshIn K ws := by
  induction ws generalizing F K with
  | nil => trivial
  | cons x rest ih =>
    exact ⟨fun old => legal.1 (held old),ih _ _ (full_bound _ _ (Finset.Subset.trans held (Finset.subset_insert ..))
      legal.2.1) legal.2.2⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations
