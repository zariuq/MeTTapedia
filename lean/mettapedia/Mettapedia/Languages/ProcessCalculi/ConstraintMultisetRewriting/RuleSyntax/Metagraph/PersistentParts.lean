module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PartPaths

/-! # Persistent editing of finite shared atoms
Physical links are earlier node addresses of a chronological DAG. The copying
algorithm walks only the selected path, appending one constructor per ancestor
and retargeting one child port. The independent specification edits unfolded
values. Neither the child path nor an incoming link is space membership.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Algorithms.Compression.CompactDag
abbrev Heap := List Record

/-- A chronological heap with its decoded values. Each constructor is
resolved when it is added, so a forward or cyclic constructor is excluded. -/
inductive Layout : Heap → List Tree → Prop where
  | empty : Layout [] []
  | push {h vs r v} : Layout h vs → resolve vs r = some v → Layout (h++[r]) (vs++[v])

theorem Layout.length_eq {h vs} (layout : Layout h vs) : h.length = vs.length := by
  induction layout <;> simp_all

private theorem keep_get {α : Type*} {xs : List α} {i : Nat} {x : α}
    (found : xs[i]? = some x) (ys : List α) : (xs++ys)[i]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose,found]

theorem gather_keep {α : Type*} (vs extra : List α) (ids : List Nat) (ts : List α)
    (ok : gather vs ids = some ts) : gather (vs++extra) ids = some ts := by
  induction ids generalizing ts with
  | nil => exact ok
  | cons i rest ih =>
    cases get : vs[i]? with
    | none => simp [gather,get] at ok
    | some t =>
      cases gs : gather vs rest with
      | none => simp [gather,get,gs] at ok
      | some zs =>
        simp [gather,get,gs] at ok
        subst ts
        simp [gather,keep_get get extra,ih zs gs]

private theorem resolve_keep {vs : List Tree} {r : Record} {v : Tree} (extra : List Tree)
    (found : resolve vs r = some v) : resolve (vs++extra) r = some v := by
  cases r with
  | leaf => exact found
  | node tag ids =>
    cases data : gather vs ids with
    | none => simp [resolve,data] at found
    | some ts => simpa [resolve,gather_keep vs extra ids ts data] using (show some (.node tag ts : Tree) = some v by simpa [resolve,data] using found)

theorem Layout.record {h vs} (layout : Layout h vs) {i : Nat} {r : Record} (rowAt : h[i]? = some r) :
    ∃ t, vs[i]? = some t ∧ resolve vs r = some t := by
  induction layout with
  | empty => simp at rowAt
  | @push h vs last v prev resolved ih =>
    by_cases earlier : i < h.length
    · rw [List.getElem?_append_left earlier] at rowAt
      obtain ⟨t,ht,hr⟩ := ih rowAt
      exact ⟨t,keep_get ht _,resolve_keep _ hr⟩
    · have lt := (List.getElem?_eq_some_iff.mp rowAt).choose
      have index : i = h.length := by simp at lt; omega
      subst i
      simp at rowAt
      subst r
      exact ⟨v,by simp [prev.length_eq],resolve_keep _ resolved⟩

private theorem unfold_append (pre suff : Heap) (vs : List Tree) :
    unfoldRecords (pre++suff) vs = (unfoldRecords pre vs).bind (unfoldRecords suff) := by
  induction pre generalizing vs with
  | nil => rfl
  | cons r rs ih => cases hr : resolve vs r <;> simp [unfoldRecords,hr,ih]

theorem Layout.unfolds {h vs} (layout : Layout h vs) : unfoldRecords h [] = some vs := by
  induction layout with
  | empty => rfl
  | push _ resolved ih => simp [unfold_append,ih,unfoldRecords,resolved]

theorem gather_port {α : Type*} {vs : List α} {ids : List Nat} {ts : List α}
    (g : gather vs ids = some ts) (k : Nat) : ts[k]? = ids[k]?.bind (fun i => vs[i]?) := by
  induction ids generalizing ts k with
  | nil => cases g; cases k <;> rfl
  | cons i rest ih =>
    cases gi : vs[i]? with
    | none => simp [gather,gi] at g
    | some v =>
      cases gr : gather vs rest with
      | none => simp [gather,gi,gr] at g
      | some ts' =>
        simp [gather,gi,gr] at g
        subst ts
        cases k with
        | zero => simp [gi]
        | succ k => simpa using ih gr k

theorem gather_set {α : Type*} {vs : List α} {ids : List Nat} {ts : List α} (g : gather vs ids = some ts)
    {j : Nat} {u : α} (fresh : vs[j]? = some u) (k : Nat) :
    gather vs (ids.set k j) = some (ts.set k u) := by
  induction ids generalizing ts k with
  | nil => cases g; simp [gather]
  | cons i rest ih =>
    cases gi : vs[i]? with
    | none => simp [gather,gi] at g
    | some v =>
      cases gr : gather vs rest with
      | none => simp [gather,gi,gr] at g
      | some ts' =>
        simp [gather,gi,gr] at g
        subst ts
        cases k <;> simp [gather,gi,gr,fresh,ih gr]

/-- At the root we redirect to an existing node. A successful child update
allocates exactly the wrapping link, never its untouched siblings. -/
def copy? (h : Heap) (root : Nat) (p : Path) (dst : Nat) : Option (Heap × Nat) :=
  match p with
  | [] => if root < h.length ∧ dst < h.length then some (h,dst) else none
  | k::ks => do
    let .node tag ids ← h[root]? | none
    let child ← ids[k]?
    let (h',new) ← copy? h child ks dst
    return (h' ++ [.node tag (ids.set k new)], h'.length)

/-- Full simulation including refusals. The old value environment is a
prefix, and a successful edit allocates exactly the depth of its path. -/
theorem copy_exact {h : Heap} {vs : List Tree} (layout : Layout h vs) {root dst : Nat} {t u : Tree}
    (read : vs[root]? = some t) (write : vs[dst]? = some u) (p : Path) :
    match replace? t p u, copy? h root p dst with
    | none, none => True
    | some t', some (h',j) => ∃ (more : List Record) (vals : List Tree),
        h' = h ++ more ∧ more.length = p.length ∧ Layout h' (vs ++ vals) ∧ (vs++vals)[j]? = some t'
    | _,_ => False := by
  induction p generalizing root t with
  | nil =>
    have hr := (List.getElem?_eq_some_iff.mp read).choose
    have hd := (List.getElem?_eq_some_iff.mp write).choose
    simp only [replace?,copy?, layout.length_eq, hr,hd,and_self,ite_true]
    exact ⟨[],[],by simp, rfl,by simpa using layout,by simpa using write⟩
  | cons k ks ih =>
    have bound : root < h.length := layout.length_eq ▸ (List.getElem?_eq_some_iff.mp read).choose
    let r := h[root]'bound
    have hr : h[root]? = some r := List.getElem?_eq_getElem bound
    obtain ⟨v,hv,rv⟩ := layout.record hr
    obtain rfl := Option.some.inj (read.symm.trans hv)
    cases shape : r with
    | leaf bytes =>
      simp [shape,resolve] at rv
      subst t
      simp [copy?,hr,shape,replace?]
    | node tag ids =>
      cases gs : gather vs ids with
      | none => simp [shape,resolve,gs] at rv
      | some children =>
        simp [shape,resolve,gs] at rv
        subst t
        have port := gather_port gs k
        cases get : ids[k]? with
        | none =>
          simp [get] at port
          simp [copy?,hr,shape,replace?,port,get]
        | some i =>
          have child := port
          rw [get] at child
          cases gi : vs[i]? with
          | none =>
            have existsChild : k < children.length := by
              rw [gather_length vs children ids gs]
              exact (List.getElem?_eq_some_iff.mp get).choose
            simp [gi] at child
            omega
          | some c =>
            simp [gi] at child
            have sim := ih gi
            cases value : replace? c ks u with
            | none =>
              cases run : copy? h i ks dst <;> simp_all [copy?,replace?]
            | some z =>
              cases run : copy? h i ks dst with
              | none => simp [value,run] at sim
              | some pair =>
                rcases pair with ⟨heap,j⟩
                simp only [value,run] at sim
                obtain ⟨more,vals,e,len,newLayout,newVal⟩ := sim
                let newRec := Record.node tag (ids.set k j)
                let newTree : Tree := .node tag (children.set k z)
                have resolves : resolve (vs++vals) newRec = some newTree := by
                  simp [newRec,newTree,resolve,gather_set (gather_keep _ _ _ _ gs) newVal k]
                simp only [replace?,child,value,copy?,hr,shape,get,run,Option.bind_some,Option.pure_def,
                  Option.bind_eq_bind]
                refine ⟨more ++ [newRec],vals ++ [newTree],by simp [e,newRec],by simp [len],
                  ?_,?_⟩
                · simpa [List.append_assoc] using newLayout.push resolves
                · simp [← List.append_assoc, newLayout.length_eq,newTree]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
