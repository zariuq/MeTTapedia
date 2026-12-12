module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PathMultiplicity

/-! # Materializing a branch image without unfolding the input DAG
A free first-order variable is a leaf interpreted by a branch-local table.
An image from the entry heap is spliced as-is, not recursively substituted
again. A repeated port reads the same image address. The count below is of
records, not the cost of list indexing, interning or arbitrary cyclic terms. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ResidentDagImages
open Mettapedia.Algorithms.Compression.CompactDag
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open KolmogorovComplexity (BinString)

structure Build where
  heap : Heap
  images : List Nat
  deriving DecidableEq, Repr

def emit (s : Build) (r : Record) : Build :=
  if s.heap[s.images.length]? = some r then ⟨s.heap,s.images ++ [s.images.length]⟩
  else ⟨s.heap ++ [r],s.images ++ [s.heap.length]⟩

def one (env : BinString → Option Nat) (s : Build) : Record → Option Build
  | .leaf b => match env b with
    | none => some (emit s (.leaf b))
    | some i => if i < s.heap.length then some ⟨s.heap,s.images ++ [i]⟩ else none
  | .node tag ids => (gather s.images ids).map fun kids => emit s (.node tag kids)

def run (env : BinString → Option Nat) (source : Heap) (s : Build) :=
  source.foldlM (one env) s

abbrev image (leaf : BinString → Tree) := fold leaf (fun k vs => (.node k vs : Tree))

/-- All images refer to one branch-local interpretation. -/
def Reads (env : BinString → Option Nat) (leaf : BinString → Tree) (vs : List Tree) :=
  ∀ b, match env b with
    | some i => vs[i]? = some (leaf b)
    | none => leaf b = .leaf b

private theorem get_prefix {vs : List α} {i : Nat} {x : α} (h : vs[i]? = some x) (t : α) :
    (vs ++ [t])[i]? = some x := by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]; exact h

private theorem keep_reads {env leaf vs} (h : Reads env leaf vs) (t : Tree) : Reads env leaf (vs++[t]) := by
  intro b; have atB := h b
  cases eq : env b with
  | none => simpa [eq] using atB
  | some i => exact get_prefix (by simpa [eq] using atB) _

private theorem gather_append (vs : List α) (ids : List Nat) (i : Nat) :
    gather vs (ids ++ [i]) = (do let xs ← gather vs ids; let a ← vs[i]?; pure (xs++[a])) := by
  induction ids with
  | nil => simp only [List.nil_append,gather]; cases vs[i]? <;> rfl
  | cons j js ih =>
    simp only [List.cons_append,gather,ih]
    cases vs[j]? <;> cases gather vs js <;> cases vs[i]? <;> rfl

private theorem gather_extend {vs : List α} {ids : List Nat} {xs : List α}
    (h : gather vs ids = some xs) (t : α) : gather (vs++[t]) ids = some xs := by
  induction ids generalizing xs with
  | nil => exact h
  | cons i ids ih =>
    cases get : vs[i]? <;> cases tail_ : gather vs ids <;> simp [gather,get,tail_] at h
    subst xs
    simp [gather,get_prefix get t,ih tail_]

private theorem gather_composed {vs : List α} {refs : List Nat} {vals : List α}
    (h : gather vs refs = some vals) (ids : List Nat) :
    (gather refs ids).bind (gather vs) = gather vals ids := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    simp only [gather,gather_port h,← ih]
    cases refs[i]? with
    | none => rfl
    | some j =>
      cases gather refs ids with
      | none => simp
      | some js => simp [gather]

private theorem emit_ok {s : Build} {vs xs : List Tree} (layout : Layout s.heap vs)
    (env : BinString → Option Nat) (leaf : BinString → Tree) (readEnv : Reads env leaf vs)
    (mapped : gather vs s.images = some xs) {r : Record} {a : Tree} (row : resolve vs r = some a) :
    let out := emit s r
    ∃ ys, Layout out.heap ys ∧ Reads env leaf ys ∧ gather ys out.images = some (xs++[a]) := by
  unfold emit; split
  · rename_i same
    obtain ⟨t,at_,val⟩ := layout.record same
    obtain rfl : t = a := Option.some.inj (val.symm.trans row)
    exact ⟨vs,layout,readEnv,by simp [gather_append,mapped,at_]⟩
  · exact ⟨vs++[a],.push layout row,keep_reads readEnv _,by
      simp [gather_append,gather_extend mapped a,layout.length_eq]⟩

private theorem one_ok {s : Build} {vs xs : List Tree} (layout : Layout s.heap vs)
    (env : BinString → Option Nat) (leaf : BinString → Tree) (readEnv : Reads env leaf vs)
    (mapped : gather vs s.images = some (xs.map (image leaf)))
    {r : Record} {t : Tree} (record : resolve xs r = some t) :
    ∃ out ys, one env s r = some out ∧ Layout out.heap ys ∧ Reads env leaf ys ∧
      gather ys out.images = some ((xs++[t]).map (image leaf)) := by
  cases r with
  | leaf b =>
    obtain rfl : (.leaf b : Tree) = t := Option.some.inj record
    have rb := readEnv b
    cases eq : env b with
    | none =>
      have same : leaf b = .leaf b := by simpa [eq] using rb
      obtain ⟨ys,ok,read_,m⟩ := emit_ok layout env leaf readEnv mapped (r := .leaf b) rfl
      exact ⟨_,ys,by simp [one,eq],ok,read_,by simpa [image,fold,same] using m⟩
    | some i =>
      have at_ : vs[i]? = some (leaf b) := by simpa [eq] using rb
      have valid : i < s.heap.length := layout.length_eq ▸ (List.getElem?_eq_some_iff.mp at_).choose
      exact ⟨⟨s.heap,s.images++[i]⟩,vs,by simp [one,eq,valid],layout,readEnv,by
        simp [gather_append,mapped,at_,image,fold]⟩
  | node tag kids =>
    obtain ⟨terms,found,rfl⟩ := Option.map_eq_some_iff.mp record
    have square := gather_composed mapped kids
    rw [gather_map,found] at square
    cases moved : gather s.images kids with
    | none => simp [moved] at square
    | some js =>
      have actual : gather vs js = some (terms.map (image leaf)) := by simpa [moved] using square
      have made : resolve vs (.node tag js) = some (.node tag (terms.map (image leaf))) := by simp [resolve,actual]
      obtain ⟨ys,ok,read_,m⟩ := emit_ok layout env leaf readEnv mapped made
      exact ⟨_,ys,by simp [one,moved],ok,read_,by simpa [image,fold] using m⟩

theorem records {base source : Heap} {vs xs : List Tree} (layout : Layout base vs)
    (valid : Layout source xs) (env : BinString → Option Nat) (leaf : BinString → Tree)
    (readEnv : Reads env leaf vs) :
    ∃ out ys, run env source ⟨base,[]⟩ = some out ∧ Layout out.heap ys ∧
      Reads env leaf ys ∧ gather ys out.images = some (xs.map (image leaf)) := by
  induction valid with
  | empty => exact ⟨⟨base,[]⟩,vs,rfl,layout,readEnv,rfl⟩
  | push prev step ih =>
    obtain ⟨mid,vals,old,ok,keep,table⟩ := ih
    obtain ⟨out,ys,go,ok',keep',table'⟩ := one_ok ok env leaf keep table step
    unfold run at old ⊢
    exact ⟨out,ys,by simp [List.foldlM_append,old,go],ok',keep',table'⟩

/-- Roots are occurrence coordinates. Neither their order nor the number of
references to one image address is recovered by deduplicating the roots. -/
theorem roots {base source : Heap} {vs xs ts : List Tree} (layout : Layout base vs)
    (valid : Layout source xs) (env : BinString → Option Nat) (leaf : BinString → Tree)
    (readEnv : Reads env leaf vs) (indices : List Nat) (good : gather xs indices = some ts) :
    ∃ out ys actual, run env source ⟨base,[]⟩ = some out ∧ Layout out.heap ys ∧
      gather out.images indices = some actual ∧ gather ys actual = some (ts.map (image leaf)) := by
  obtain ⟨out,ys,done_,ok,_,tab⟩ := records layout valid env leaf readEnv
  have law := gather_composed tab indices
  rw [gather_map,good] at law
  obtain ⟨a,placed,which⟩ := Option.bind_eq_some_iff.mp law
  exact ⟨out,ys,a,done_,ok,placed,which⟩

private theorem emit_size (s : Build) (r : Record) :
    (emit s r).heap.length ≤ s.heap.length+1 ∧ (emit s r).images.length = s.images.length+1 := by
  unfold emit; split <;> simp

private theorem one_size (env : BinString → Option Nat) {s out : Build} {r : Record}
    (step : one env s r = some out) :
    out.heap.length ≤ s.heap.length+1 ∧ out.images.length = s.images.length+1 := by
  cases r with
  | leaf b =>
    cases h : env b with
    | none => have eq : emit s (.leaf b) = out := by simpa [one,h] using step
              exact eq ▸ emit_size ..
    | some i =>
      by_cases good : i < s.heap.length
      · simp [one,h,good] at step; subst out; simp
      · simp [one,h,good] at step
  | node tag js =>
    obtain ⟨as_,_,rfl⟩ := Option.map_eq_some_iff.mp step
    exact emit_size ..

/-- One image-table entry and at most one appended constructor per source
record: independent of the number of paths in the source unfolding. -/
theorem space_bound (env : BinString → Option Nat) (source : Heap) {s out : Build}
    (go : run env source s = some out) :
    out.heap.length ≤ s.heap.length + source.length ∧ out.images.length = s.images.length + source.length := by
  induction source generalizing s with
  | nil => obtain rfl : s = out := Option.some.inj go; simp
  | cons r rs ih =>
    change (one env s r).bind (fun mid => run env rs mid) = some out at go
    obtain ⟨mid,step,tail_⟩ := Option.bind_eq_some_iff.mp go
    obtain ⟨ha,ia⟩ := one_size env step
    obtain ⟨hb,ib⟩ := ih tail_
    simp only [List.length_cons]; constructor <;> omega

/-- Two links to the old variable represent two paths but use one image;
a constructor whose only child was not substituted keeps its old address. -/
theorem local_sharing :
    let h := [Record.leaf [],.leaf [true],.node [] [0,0],.node [true] [1],.node [] [2,3]]
    let env := fun (b : BinString) => if b=[] then some 1 else none
    run env h ⟨h,[]⟩ = some ⟨h ++ [.node [] [1,1],.node [] [5,3]],[1,1,5,3,6]⟩ ∧
      gather [1,1,5,3,6] [4,2,4] = some [6,5,6] := by decide +kernel

theorem bad_binding :
    run (fun _ => some 9) [.leaf []] ⟨[.leaf [true]],[]⟩ = none := by decide +kernel

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ResidentDagImages
