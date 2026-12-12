module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphCanonical
public import Mettapedia.Languages.OpenTheory.CanonicalTyping
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphDemands

/-! # Checking untrusted HOL type and term banks, directly on addresses

Each syntax template has a finite set of requirements (loose index, type
address). Repeated edges reuse that set. An abstraction checks the innermost
requirement and decrements the outer indices. The execution stores only IDs,
types and requirements. Tree interpretations below are proof-only.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
open Mettapedia.Languages.OpenTheory

def typeRowOK (ops : Builtins) (i : Nat) : TyKey → Bool
  | .var _ => true
  | .op sym args => args.all (· < i) && (sym != ops.fnOp || args.length == 2) &&
      (sym != ops.boolOp || args.isEmpty)

def checkTypeKeys (g : Graph) : Bool :=
  g.ops.fnOp != g.ops.boolOp && decide g.types.toList.Nodup &&
    (List.range g.types.size).all (fun i => (g.types[i]?).any (typeRowOK g.ops i))

theorem checkTypeKeys_order (ok : checkTypeKeys g = true) : TypeOrder g := by
  have allok := (Bool.and_eq_true_iff.mp ok).2
  intro i op args read j elem
  have bound := (Array.getElem?_eq_some_iff.mp read).1
  have good := List.all_eq_true.mp allok i (List.mem_range.mpr bound)
  simp only [read,Option.any_some,typeRowOK,Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq] at good
  exact good.1.1 j elem

/-- A summary licenses an actual typed HOL term in each context which supplies
its open slots at exactly the declared type addresses. -/
def Describes (g : Graph) (i : Id) (s : Summary) : Prop :=
  ∀ (operators : Id → TypeOp) (τ : Id → Ty) (κ : Id → Const),
    TypeModel g operators τ → operators g.ops.fnOp = TypeOp.function →
    ∀ ctx, Meets ctx s.demands → ∃ t,
      Located τ κ g ctx i t ∧ t.inferType (ctx.map τ) = some (τ s.ty)

structure CheckedSummary (g : Graph) (i : Id) (s : Summary) : Prop where
  live : s.ty < g.types.size
  record : ∃ n, g.terms[i]? = some n ∧ n.ty = s.ty ∧ n.need = need s.demands
  describes : Describes g i s

namespace SummaryChecker

def rowSummary (g : Graph) (a : Array Summary) (n : TermNode) : Option Summary :=
  match n.key with
  | .const _ ty | .free _ ty => if ty < g.types.size then some ⟨ty,∅⟩ else none
  | .bound v ty => if ty < g.types.size then some ⟨ty,{(v,ty)}⟩ else none
  | .app f x => do
    let l ← a[f]?
    let r ← a[x]?
    let .op symbol [dom,cod] ← g.types[l.ty]? | none
    guard (symbol = g.ops.fnOp ∧ dom = r.ty)
    return ⟨cod,l.demands ∪ r.demands⟩
  | .lam dom b => do
    let body ← a[b]?
    guard (dom < g.types.size)
    guard (∀ v ∈ body.demands, v.1 = 0 → v.2 = dom)
    guard (g.types[n.ty]? = some (.op g.ops.fnOp [dom,body.ty]))
    return ⟨n.ty,outerDemands body.demands⟩

def rowOK (g : Graph) (n : TermNode) (s : Summary) : Prop :=
  n.ty = s.ty ∧ n.need = need s.demands ∧ s.ty < g.types.size ∧ Consistent s.demands

instance (g : Graph) (n : TermNode) (s : Summary) : Decidable (rowOK g n s) := by
  unfold rowOK; infer_instance

def plainStep (g : Graph) (a : Array Summary) : Option (Array Summary) := do
  let n ← g.terms[a.size]?
  let s ← rowSummary g a n
  guard (rowOK g n s)
  return a.push s

def plainRun (g : Graph) : Nat → Array Summary → Option (Array Summary)
  | 0,a => some a
  | i+1,a => do plainRun g i (← plainStep g a)

def Good (g : Graph) (a : Array Summary) : Prop :=
  ∀ (i : Id) s, a[i]? = some s → CheckedSummary g i s

theorem guard_true {p : Prop} [Decidable p] {x : Unit} (h : (guard p : Option Unit) = some x) : p := by
  by_contra no; simp [guard,no] at h

private theorem describes {g : Graph} {a : Array Summary} (prior : Good g a)
    {node : TermNode} (seen : g.terms[a.size]? = some node)
    (formed : rowSummary g a node = some s) : Describes g a.size s := by
  intro ops τ κ model arrow ctx meets
  have observed : keyAt? g a.size = some node.key := by simp [keyAt?,seen]
  obtain ⟨key,ty,sz⟩ := node
  cases key with
  | const c t =>
    by_cases valid : t < g.types.size
    · have eq : (⟨t,∅⟩ : Summary) = s := by simpa [rowSummary,valid] using formed
      subst s; exact ⟨_,.const observed valid,by simp⟩
    · simp [rowSummary,valid] at formed
  | free n t =>
    by_cases valid : t < g.types.size
    · have eq : (⟨t,∅⟩ : Summary) = s := by simpa [rowSummary,valid] using formed
      subst s; exact ⟨_,.free observed valid,by simp⟩
    · simp [rowSummary,valid] at formed
  | bound i t =>
    by_cases valid : t < g.types.size
    · have eq : (⟨t,{(i,t)}⟩ : Summary) = s := by simpa [rowSummary,valid] using formed
      subst s
      have slot := meets (i,t) (by simp)
      exact ⟨_,.bound observed slot,by simp [List.getElem?_map,slot]⟩
    · simp [rowSummary,valid] at formed
  | app f x =>
    obtain ⟨l,lf,tail⟩ := Option.bind_eq_some_iff.mp formed
    obtain ⟨r,rx,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨shape,arr,tail⟩ := Option.bind_eq_some_iff.mp tail
    split at tail <;> try contradiction
    rename_i c d b
    obtain ⟨_,valid,ret⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj ret
    have same := (show _ ∧ _ by simpa [guard] using valid)
    obtain ⟨ft,fr,fc⟩ := (prior f l lf).describes ops τ κ model arrow ctx
      (fun v hv => meets v (Finset.mem_union.mpr (Or.inl hv)))
    obtain ⟨at',ar,ac⟩ := (prior x r rx).describes ops τ κ model arrow ctx
      (fun v hv => meets v (Finset.mem_union.mpr (Or.inr hv)))
    refine ⟨_,.app observed fr ar,DBTerm.inferType_app_eq_some_iff.mpr ⟨_,?_,ac⟩⟩
    simpa [model _ _ arr,same.1,same.2,arrow,Ty.function] using fc
  | lam d b =>
    obtain ⟨body,rb,tail⟩ := Option.bind_eq_some_iff.mp formed
    obtain ⟨_,live,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_,inner,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_,shape,ret⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj ret
    have dom : d < g.types.size := by simpa [guard] using live
    have arr : g.types[ty]? = some (.op g.ops.fnOp [d,body.ty]) := by simpa [guard] using shape
    have slots : ∀ v ∈ body.demands, v.1 = 0 → v.2 = d := guard_true inner
    obtain ⟨t,located,infer⟩ := (prior b body rb).describes ops τ κ model arrow _ (meets_outer slots meets)
    exact ⟨_,.lam observed dom located,DBTerm.inferType_abs_eq_some_iff.mpr
      ⟨τ body.ty,infer,by simp [model _ _ arr,arrow,Ty.function]⟩⟩

theorem plainStep_good {g : Graph} {a b : Array Summary} (prior : Good g a) (ok : plainStep g a = some b) :
    Good g b := by
  obtain ⟨node,seen,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s,formed,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,valid,done⟩ := Option.bind_eq_some_iff.mp tail
  cases Option.some.inj done
  have yes : rowOK g node s := guard_true valid
  intro i val read
  by_cases atEnd : i = a.size
  · subst i; have eq : s = val := by simpa using read
    subst val
    exact ⟨yes.2.2.1,⟨node,seen,yes.1,yes.2.1⟩,describes prior seen formed⟩
  · exact prior _ _ (by simpa [Array.getElem?_push,atEnd] using read)

theorem plainRun_good (g : Graph) (n : Nat) (a b : Array Summary) (prior : Good g a)
    (run : plainRun g n a = some b) : Good g b := by
  induction n generalizing a with
  | zero => cases run; exact prior
  | succ n ih =>
    obtain ⟨mid,head,tail⟩ := Option.bind_eq_some_iff.mp run
    exact ih mid (plainStep_good prior head) tail

end SummaryChecker
open SummaryChecker

/-- Validate raw addresses, metadata, sharing keys and scopes in the two
submitted syntax banks. Symbol authority is supplied by the receiving theory. -/
def checkTerms (g : Graph) : Option (Array Summary) := do
  guard (checkTypeKeys g && decide (g.terms.toList.map TermNode.key).Nodup)
  let rows ← plainRun g g.terms.size #[]
  guard (rows.size = g.terms.size)
  return rows

theorem checkTerms_spec (ok : checkTerms g = some summaries) :
    Canonical g ∧ TypeOrder g ∧ summaries.size = g.terms.size ∧
      ∀ (i : Nat) s, summaries[i]? = some s → CheckedSummary g i s := by
  obtain ⟨_,guards,rest⟩ := Option.bind_eq_some_iff.mp ok
  have both : checkTypeKeys g = true ∧ (g.terms.toList.map TermNode.key).Nodup := by simpa [guard] using guards
  obtain ⟨result,ran,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,size,done⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj done
  have distinct := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp both.1).1).2
  exact ⟨⟨of_decide_eq_true distinct,both.2⟩,checkTypeKeys_order both.1,
    by simpa [guard] using size,plainRun_good _ _ _ _ (by intro i s h; simp at h) ran⟩

theorem checkTerms_closed {g : Graph} (ok : checkTerms g = some summaries) {i : Id} {row : TermNode}
    (read : g.terms[i]? = some row) (closed : closedB g i = true)
    (operators : Id → TypeOp) (τ : Id → Ty) (κ : Id → Const)
    (model : TypeModel g operators τ) (arrow : operators g.ops.fnOp = TypeOp.function) :
    ∃ t, Located τ κ g [] i t ∧ t.inferType [] = some (τ row.ty) := by
  obtain ⟨_,_,size,checked⟩ := checkTerms_spec ok
  have bound : i < summaries.size := size ▸ (Array.getElem?_eq_some_iff.mp read).1
  let s := summaries[i]
  have entry := checked i s (Array.getElem?_eq_getElem bound)
  obtain ⟨n,atNode,hTy,hNeed⟩ := entry.record
  have eq := Option.some.inj (atNode.symm.trans read)
  subst n
  have zero : need s.demands = 0 := by simpa [closedB,read,hNeed] using closed
  obtain ⟨t,here,infer⟩ := entry.describes operators τ κ model arrow [] (by simp [Meets,(need_zero_iff _).mp zero])
  exact ⟨t,here,by simpa [hTy] using infer⟩

theorem checked_closed_iff (ok : checkTerms g = some summaries) {i : Id} {s : Summary}
    (read : summaries[i]? = some s) : closedB g i = true ↔ s.demands = ∅ := by
  obtain ⟨_,_,_,table⟩ := checkTerms_spec ok
  obtain ⟨node,seen,_,size⟩ := (table i s read).record
  simp [closedB,seen,size,need_zero_iff]

/-- Equality of closed native IDs is exactly alpha-canonical HOL syntax
equality on a checked table in a faithful receiving signature. -/
theorem checked_id_iff (ok : checkTerms g = some summaries)
    (ops : Id → TypeOp) (opFaithful : Function.Injective ops) (κ : Id → Const)
    (constFaithful : Function.Injective κ) (τ : Id → Ty) (model : TypeModel g ops τ)
    (arrow : ops g.ops.fnOp = TypeOp.function)
    (a : TermAt τ κ g i t) (b : TermAt τ κ g j u) (ci : closedB g i = true)
    (cj : closedB g j = true) : i = j ↔ t = u := by
  obtain ⟨clean,ord,_,_⟩ := checkTerms_spec ok
  obtain ⟨nr,ri,_⟩ := (Option.any_eq_true _ _).mp ci
  obtain ⟨ns,rj,_⟩ := (Option.any_eq_true _ _).mp cj
  obtain ⟨_,l,_⟩ := checkTerms_closed ok ri ci ops τ κ model arrow
  obtain ⟨_,r,_⟩ := checkTerms_closed ok rj cj ops τ κ model arrow
  rw [← l.raw.unique a,← r.raw.unique b]
  exact l.id_iff clean (model.injective_on_rows clean ord opFaithful) constFaithful r

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
