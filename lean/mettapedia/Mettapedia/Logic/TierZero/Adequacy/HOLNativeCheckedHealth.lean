module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessStore
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphCheck
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceTransformData

/-! # Constructive allocator metadata follows from the actual HOL graph checker -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open HOLNativeTermGraph HOLNativeTermGraph.SummaryChecker HOLNativeInference

theorem need_union (a b : Demands) : need (a ∪ b) = max (need a) (need b) := by
  simp [need,Finset.sup_union]

theorem need_outer (a : Demands) : need (outerDemands a) = need a - 1 := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro p hp
    obtain ⟨⟨k,t⟩,inside,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨member,nonzero⟩ := Finset.mem_filter.mp inside
    have le : k+1 ≤ need a := Finset.le_sup (f := fun q : Nat × Id => q.1+1) member
    change k-1+1 ≤ need a-1; omega
  · suffices le : need a ≤ need (outerDemands a)+1 by omega
    apply Finset.sup_le
    rintro ⟨k,t⟩ member
    change k+1 ≤ need (outerDemands a)+1
    by_cases zero : k=0
    · omega
    · have kept : (k-1,t) ∈ outerDemands a := Finset.mem_image.mpr
        ⟨(k,t),Finset.mem_filter.mpr ⟨member,zero⟩,rfl⟩
      have le : k-1+1 ≤ need (outerDemands a) := Finset.le_sup (f := fun q : Nat × Id => q.1+1) kept
      omega

private structure Facts (g : Graph) (i : Id) (s : Summary) (n : TermNode) : Prop where
  read : g.terms[i]? = some n
  type : n.ty = s.ty
  depth : n.need = need s.demands
  annotated : Annotated g n
  older : ∀ j ∈ termChildren g i, j < i

private def Coherent (g : Graph) (a : Array Summary) : Prop :=
  ∀ (i : Id) s, a[i]? = some s → ∃ n, Facts g i s n

private theorem nextFacts {g : Graph} {a : Array Summary} (prior : Coherent g a)
    {node : TermNode} (read : g.terms[a.size]? = some node)
    (made : rowSummary g a node = some s) (ok : rowOK g node s) : Facts g a.size s node := by
  obtain ⟨key,ty,sz⟩ := node
  have typ := ok.1
  have dep := ok.2.1
  have live := ok.2.2.1
  refine ⟨read,typ,dep,?_,?_⟩
  · cases key with
    | const c t | free c t | bound c t =>
      by_cases good : t < g.types.size
      · simp [rowSummary,good] at made
        subst s
        simp [need] at typ dep
        subst_vars
        constructor; assumption
      · simp [rowSummary,good] at made
    | app f x =>
      obtain ⟨l,lf,tail⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨r,rx,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨arr,shape,tail⟩ := Option.bind_eq_some_iff.mp tail
      split at tail <;> try contradiction
      obtain ⟨_,guarded,done⟩ := Option.bind_eq_some_iff.mp tail
      have same := (show _ ∧ _ by simpa [guard] using guarded)
      cases Option.some.inj done
      obtain ⟨fr,ff⟩ := prior _ _ lf
      obtain ⟨ar,aa⟩ := prior _ _ rx
      dsimp only at typ dep live
      subst ty; subst sz
      rw [need_union,← ff.depth,← aa.depth]
      apply Annotated.app f x _ _ ff.read aa.read _ rfl live
      simpa [ff.type,aa.type,← same.1,← same.2] using shape
    | lam d b =>
      obtain ⟨bs,atB,tail⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨_,shape,done⟩ := Option.bind_eq_some_iff.mp tail
      have arr : g.types[ty]? = some (.op g.ops.fnOp [d,bs.ty]) := guard_true shape
      cases Option.some.inj done; dsimp only at dep
      obtain ⟨bn,row⟩ := prior _ _ atB
      subst sz; rw [need_outer,←row.depth]
      exact .lam d b ty row.read (by simpa [row.type] using arr)
  · intro j member
    cases key <;> simp [termChildren,read] at member
    case app f x =>
      obtain ⟨_,lf,tail⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨_,rx,_⟩ := Option.bind_eq_some_iff.mp tail
      rcases member with rfl | rfl
      · exact (Array.getElem?_eq_some_iff.mp lf).1
      · exact (Array.getElem?_eq_some_iff.mp rx).1
    case lam t b =>
      obtain ⟨_,look,_⟩ := Option.bind_eq_some_iff.mp made
      subst j; exact (Array.getElem?_eq_some_iff.mp look).1

private theorem scan_healthy (g : Graph) (fuel : Nat) (a b : Array Summary)
    (prior : Coherent g a) (ok : plainRun g fuel a = some b) : Coherent g b := by
  induction fuel generalizing a with
  | zero => cases ok; exact prior
  | succ n ih =>
    obtain ⟨mid,head,tail⟩ := Option.bind_eq_some_iff.mp ok
    apply ih mid _ tail
    obtain ⟨node,seen,phase⟩ := Option.bind_eq_some_iff.mp head
    obtain ⟨s,wrote,phase⟩ := Option.bind_eq_some_iff.mp phase
    obtain ⟨_,guarded,ret⟩ := Option.bind_eq_some_iff.mp phase
    cases Option.some.inj ret
    intro i r atR
    by_cases last : i = a.size
    · subst i; have eq : s = r := by simpa using atR
      subst r; exact ⟨node,nextFacts prior seen wrote (guard_true guarded)⟩
    · exact prior _ _ (by simpa [Array.getElem?_push,last] using atR)

theorem checked_healthy {g : Graph} {s : Array Summary} (ok : checkTerms g = some s) :
    Healthy g ∧ ∀ i j, j ∈ termChildren g i → j < i := by
  obtain ⟨_,guarded,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rows,trace,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,size,ret⟩ := Option.bind_eq_some_iff.mp tail
  cases Option.some.inj ret
  have len : s.size = g.terms.size := guard_true size
  have checked := scan_healthy g g.terms.size #[] s (by intro i s h; simp at h) trace
  have atRow : ∀ (i : Id) n, g.terms[i]? = some n → ∃ s, Facts g i s n := by
    intro i n read
    have bound : i < s.size := len ▸ (Array.getElem?_eq_some_iff.mp read).1
    obtain ⟨nr,facts⟩ := checked i s[i] (Array.getElem?_eq_getElem bound)
    cases Option.some.inj (facts.read.symm.trans read)
    exact ⟨_,facts⟩
  have different := ((Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp (guard_true guarded)).1)).1)
  have sep : g.ops.fnOp ≠ g.ops.boolOp := by
    have inner := (Bool.and_eq_true_iff.mp different).1
    simpa using inner
  have prior : ∀ i j, j ∈ termChildren g i → j < i := by
    intro i j child
    cases seen : g.terms[i]? with
    | none => simp [termChildren,seen] at child
    | some n => obtain ⟨_,f⟩ := atRow i n seen; exact f.older _ child
  exact ⟨⟨sep,(checkTerms_spec ok).1,fun i n r => (atRow i n r).elim (fun _ f => f.annotated),prior⟩,prior⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
