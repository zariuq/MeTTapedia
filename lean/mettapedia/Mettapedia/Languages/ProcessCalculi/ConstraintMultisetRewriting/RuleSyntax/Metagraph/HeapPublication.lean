module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ValueTransitions

/-! # Staging a whole firing on a shared heap
The intermediate worlds of staging are private. At conclusion only the
final root map is published. A proper edit path-copies, an insertion
allocates before installing the new root, and erasure only removes membership.
An absent root's unused label is not an observation. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Publication
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
variable {O : Type} [DecidableEq O]

def Represents (w : World O) (s : Store O) : Prop :=
  w.roots.live = s.live ∧ ∀ o ∈ s.live, w.sees o = some (s.label o)

def Physical (w : World O) : Write O → World O → Prop
  | .put (o,p) t,v => Changes w o p t v
  | .erase o,v => o ∈ w.roots.live ∧ v.heap = w.heap ∧ v.values = w.values ∧
      v.roots = w.roots.take o
  | .insert o t,v => o ∉ w.roots.live ∧ ∃ more vals i,
      v.heap = w.heap ++ more ∧ v.values = w.values ++ vals ∧
      v.values[i]? = some t ∧ v.roots = ⟨insert o w.roots.live,Function.update w.roots.target o i⟩

theorem realize_one {s u : Store O} {e : Write O} (h : One s e u) {w : World O}
    (rep : Represents w s) : ∃ v, Physical w e v ∧ Represents v u := by
  obtain ⟨live,reads⟩ := rep
  cases h with
  | @put i p t v mem edit =>
    obtain ⟨out,run,present,obs⟩ := realize_edit (reads i mem) edit
    refine ⟨out,run,present.trans live,?_⟩
    intro q hq; rw [obs]
    by_cases same : q = i <;> simp [same,reads q hq,Function.update_of_ne]
  | @erase i mem =>
    let out : World O := ⟨w.heap,w.values,w.layout,w.roots.take i,
      fun q hq => w.valid q (Finset.mem_erase.mp hq).2⟩
    refine ⟨out,⟨live ▸ mem,rfl,rfl,rfl⟩,congrArg (·.erase i) live,?_⟩
    intro q hq
    obtain ⟨ne,inSet⟩ := Finset.mem_erase.mp hq
    change (w.roots.take i).read w.values q = some (s.label q)
    rw [take_observation,ite_eq_right ne]
    exact reads q inSet
  | @insert i t fresh =>
    obtain ⟨more,vs,j,layout,atJ⟩ := allocate_value t w.layout
    let rr : Roots O Nat := ⟨insert i w.roots.live,Function.update w.roots.target i j⟩
    have well (q : O) (hq : q ∈ rr.live) : rr.target q < (w.values++vs).length := by
      by_cases eq : q = i
      · subst q; simpa [rr] using (List.getElem?_eq_some_iff.mp atJ).choose
      · have old := (Finset.mem_insert.mp hq).resolve_left eq
        simpa [rr,eq] using (lt_of_lt_of_le (w.valid q old) (Nat.le_add_right w.values.length vs.length))
    let out : World O := ⟨w.heap++more,w.values++vs,layout,rr,well⟩
    refine ⟨out,⟨live ▸ fresh,more,vs,j,rfl,rfl,atJ,rfl⟩,congrArg (insert i) live,?_⟩
    intro q hq
    by_cases eq : q = i
    · subst q; simpa [out,World.sees,Roots.read,rr] using atJ
    · have old := (Finset.mem_insert.mp hq).resolve_left eq
      have present : q ∈ w.roots.live := live ▸ old
      have read := reads q old
      simpa [out,World.sees,Roots.read,rr,eq,present,List.getElem?_append_left (w.valid q present)] using read

inductive Staged (can : Write O → Bool) : World O → List (Write O) → World O → Prop where
  | nil : Staged can w [] w
  | cons : can e = true → Physical w e v → Staged can v es out → Staged can w (e::es) out

theorem realize_batch {can : Write O → Bool} {s u : Store O} {es : List (Write O)}
    (ok : stage can s es = some u) (w : World O) (rep : Represents w s) :
    ∃ out, Staged can w es out ∧ Represents out u := by
  have batch := (batch_exact ..).mp ok
  clear ok
  induction batch generalizing w with
  | nil => exact ⟨w,.nil,rep⟩
  | cons allowed move _ ih =>
    obtain ⟨mid,one,midRep⟩ := realize_one move rep
    obtain ⟨v,rest,outRep⟩ := ih mid midRep
    exact ⟨v,.cons allowed one rest,outRep⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Publication
