module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressPublication

/-! # Independent addressed publications
The diamond concerns writes which were both enabled on the same entry state.
Read and guard admission is separate. A common address is not proof of
noncommutation; separation is a sufficient, checkable license. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Publication
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
variable {O : Type} [DecidableEq O]

abbrev Cell := Bool × Mettapedia.Algorithms.Compression.FramedTree.Tree
def cell (s : Store O) (o : O) : Cell := (decide (o ∈ s.live),s.label o)

def setCell (s : Store O) (o : O) (v : Cell) : Store O :=
  ⟨if v.1 then insert o s.live else s.live.erase o,Function.update s.label o v.2⟩

private theorem cells_ext {s t : Store O} (h : ∀ o, cell s o = cell t o) : s = t := by
  obtain ⟨ss,vs⟩ := s
  obtain ⟨ts,ws⟩ := t
  have E : ss = ts := by ext i; simpa [cell] using congrArg Prod.fst (h i)
  have L : vs = ws := funext fun i => congrArg Prod.snd (h i)
  cases E; cases L; rfl

private theorem cell_set (s : Store O) (o i : O) (v : Cell) :
    cell (setCell s o v) i = if i = o then v else cell s i := by
  rcases v with ⟨b,t⟩
  cases b <;> by_cases equal : i = o <;> simp_all [cell,setCell,Function.update_of_ne]

private theorem commute_cells (s : Store O) {i j : O} (ne : i ≠ j) (v w : Cell) :
    setCell (setCell s i v) j w = setCell (setCell s j w) i v := by
  apply cells_ext; intro k
  by_cases a : k = i <;> by_cases b : k = j <;> simp_all [cell_set]

def changeCell (e : Write O) (c : Cell) : Option Cell :=
  match e with
  | .erase _ => if c.1 then some (false,c.2) else none
  | .insert _ t => if c.1 then none else some (true,t)
  | .put (_,p) t => if c.1 then (replace? c.2 p t).map (true,·) else none

private theorem apply_cell (s : Store O) (e : Write O) :
    apply? s e = (changeCell e (cell s e.address.1)).map (setCell s e.address.1) := by
  cases e with
  | erase i =>
    by_cases mem : i ∈ s.live <;> simp [Write.address,apply?,changeCell,cell,setCell,mem]
  | insert i t =>
    by_cases mem : i ∈ s.live <;> simp [Write.address,apply?,changeCell,cell,setCell,mem]
  | put a t =>
    rcases a with ⟨i,p⟩
    by_cases mem : i ∈ s.live <;> cases rep : replace? (s.label i) p t <;>
      simp [Write.address,apply?,changeCell,cell,setCell,mem,rep,Finset.insert_eq_of_mem]

theorem one_diamond {s l r : Store O} {a b : Write O} (indep : separated a.address b.address = true)
    (left : One s a l) (right : One s b r) : ∃ t, One l b t ∧ One r a t := by
  by_cases ne : a.address.1 = b.address.1
  · have paths : Apart a.address.2 b.address.2 := apart_of_separate _ _ (by simpa [separated,ne] using indep)
    cases left with
    | erase => cases paths
    | insert => cases paths
    | @put i p x v mem e =>
      cases right with
      | erase => cases paths
      | insert => cases paths
      | @put j q y w _ f =>
        change i = j at ne; subst j
        change Apart p q at paths
        obtain ⟨z,afterL,afterR⟩ := edit_diamond paths e f
        have l' : Edit (Function.update s.label i v i) q y z := by simpa using afterL
        have r' : Edit (Function.update s.label i w i) p x z := by simpa using afterR
        exact ⟨{s with label := Function.update s.label i z},
          by simpa only [Function.update_idem] using One.put (s := {s with label := Function.update s.label i v}) mem l',
          by simpa only [Function.update_idem] using One.put (s := {s with label := Function.update s.label i w}) mem r'⟩
  · have ha := (one_exact ..).mpr left
    have hb := (one_exact ..).mpr right
    rw [apply_cell] at ha hb
    cases ea : changeCell a (cell s a.address.1) <;> simp [ea] at ha
    cases eb : changeCell b (cell s b.address.1) <;> simp [eb] at hb
    obtain rfl := ha; obtain rfl := hb
    rename_i va vb
    refine ⟨setCell (setCell s a.address.1 va) b.address.1 vb,(one_exact ..).mp ?_,(one_exact ..).mp ?_⟩
    · simp [apply_cell,cell_set,Ne.symm ne,eb]
    · simp [apply_cell,cell_set,ne,ea,commute_cells s ne]

private theorem push_one {s u v : Store O} {can : Write O → Bool} {a : Write O} {bs : List (Write O)}
    (indep : ∀ b ∈ bs, separated a.address b.address = true) (lhs : One s a u) (rhs : Batch can s bs v) :
    ∃ t, Batch can u bs t ∧ One v a t := by
  induction rhs generalizing u with
  | nil => exact ⟨_,.nil,lhs⟩
  | cons ok step _ ih =>
    obtain ⟨mid,now,later⟩ := one_diamond (indep _ (.head _)) lhs step
    obtain ⟨t,run,final⟩ := ih (fun b hb => indep b (.tail _ hb)) later
    exact ⟨t,.cons ok now run,final⟩

theorem batch_diamond {s u v : Store O} {can : Write O → Bool} {as bs : List (Write O)}
    (indep : ∀ a ∈ as, ∀ b ∈ bs, separated a.address b.address = true)
    (lhs : Batch can s as u) (rhs : Batch can s bs v) :
    ∃ t, Batch can u bs t ∧ Batch can v as t := by
  induction lhs generalizing v with
  | nil => exact ⟨_,rhs,.nil⟩
  | cons ok step _ ih =>
    obtain ⟨mid,through,after⟩ := push_one (indep _ (.head _)) step rhs
    obtain ⟨t,first,second⟩ := ih (fun a ha => indep a (.tail _ ha)) through
    exact ⟨t,first,.cons ok after second⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Publication
