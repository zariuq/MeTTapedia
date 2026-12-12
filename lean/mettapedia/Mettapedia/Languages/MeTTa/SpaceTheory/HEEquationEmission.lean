module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEStampedEquationOrigins

/-! # Capture the source occurrence at the actual matching candidate
The reference computes a complete HE word and resolves every ordinal
against its entry list. The one-pass traversal pairs each emitted instance
with the occurrence under inspection. It does not guess an occurrence
from the number of successes so far. The statement includes incomplete
search, not only agreement of completed answer bags. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationEmission
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Steps HEStampedEquationOrigins
open HEAddressedEquationBranch (Call raw)
open CheckedEquationFrontier (scanRow)

def emit (inst : Nat → Atom → Atom) (q : Atom) (env : Bindings) (fuel : Nat) :
    Nat → Entries → Option (List Offer)
  | _,[] => some []
  | n,(slot,a)::es => do
    let block ← scanRow inst q env fuel (a,n)
    let rest ← emit inst q env fuel (n+1) es
    return block.map (fun w => ⟨slot,w⟩) ++ rest

private theorem from_source {inst q env fuel a n ws} (found : scanRow inst q env fuel (a,n) = some ws) :
    ∀ w ∈ ws, w.position=n ∧ raw w=a := by
  unfold scanRow at found
  cases parsed : CheckedEquationFrontier.asEquation a with
  | none => simp [parsed] at found; subst ws; simp
  | some lr =>
    rcases lr with ⟨l,r⟩
    simp only [parsed] at found
    have syntax_ := CheckedEquationFrontier.asEquation_sound parsed
    unfold CheckedEquationFrontier.candidate at found
    split at found
    · split at found
      · cases found; simp
      · cases found; intro w h; obtain rfl := List.mem_singleton.mp h
        exact ⟨rfl,syntax_.symm⟩
    · cases found

private theorem block_append {full : Entries} {n slot a} {ws : List EquationWork}
    (here : full[n]? = some (slot,a)) (fromHere : ∀ w ∈ ws, w.position=n ∧ raw w=a)
    (tail : List EquationWork) :
    attach full (ws++tail) = (attach full tail).map (ws.map (fun w => (⟨slot,w⟩ : Offer)) ++ ·) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨pos,raw_⟩ := fromHere w List.mem_cons_self
    have rest := ih (fun x mem => fromHere x (List.mem_cons_of_mem _ mem))
    cases h : attach full tail <;> simp [attach,pos,here,raw_,rest,h]

private theorem emit_exact (full : Entries) (inst : Nat → Atom → Atom) (q : Atom) (env : Bindings)
    (fuel n : Nat) (es : Entries)
    (within : ∀ i a, es[i]? = some a → full[n+i]? = some a) :
    emit inst q env fuel n es =
      (((es.map Prod.snd).zipIdx n).mapM (scanRow inst q env fuel)).bind (fun bs => attach full bs.flatten) := by
  induction es generalizing n with
  | nil => rfl
  | cons entry es ih =>
    rcases entry with ⟨slot,a⟩
    have here : full[n]? = some (slot,a) := by simpa using within 0 (slot,a) rfl
    have sub : ∀ i v, es[i]? = some v → full[n+1+i]? = some v := by
      intro i v h; simpa [Nat.add_assoc,Nat.add_comm 1 i] using within (i+1) v h
    simp only [emit,List.map_cons,List.zipIdx_cons,List.mapM_cons]
    rw [ih _ sub]
    cases block : scanRow inst q env fuel (a,n) with
    | none => rfl
    | some ws =>
      cases suffix_ : ((es.map Prod.snd).zipIdx (n+1)).mapM (scanRow inst q env fuel) with
      | none => rfl
      | some rest =>
        cases h : attach full rest.flatten <;> simp [block_append here (from_source block) rest.flatten,h]

def captureAtEmission (es : Entries) (c : Call) (keep : List String) (seed fuel : Nat) :=
  emit (opening es c keep seed) c.original.erase c.activation.bindings fuel 0 es

theorem capture_exact (es : Entries) (c : Call) (keep : List String) (seed fuel : Nat) :
    captureAtEmission es c keep seed fuel = capture es c keep seed fuel := by
  unfold captureAtEmission capture query CheckedEquationFrontier.scan
  rw [emit_exact es _ _ _ _ _ _ (by simp)]
  simp [space,Space.ofList,Option.bind_map]

/-- Price only list-cell visits to recover citations of emitted instances.
With a list-backed rank lookup, an in-range rank n needs n+1 cells. Keeping
the occurrence at emission eliminates this second search, not the matcher
or the need to retain any externally visible result. -/
def rankVisits (ranks : List Nat) := (ranks.map (·+1)).sum

theorem all_ranks (n : Nat) : 2 * rankVisits (List.range n) = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,rankVisits] at ih ⊢
    rw [Nat.mul_add,ih]; ring

end Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationEmission
