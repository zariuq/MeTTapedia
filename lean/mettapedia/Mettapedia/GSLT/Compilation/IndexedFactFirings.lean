module

public import Mettapedia.GSLT.Compilation.IndexedQueryInstances
public import Mettapedia.GSLT.Compilation.Uniform.DemandTransformation

/-! # Indexed fact reads on the Transform step

One emitted rule joins its machine input with one indexed fact per premise.
The store can share one fact between reads and can retain equal tuples at
different source positions. A single firing makes one edge labelled with
the complete ordered list of positions. All input and output templates
share one substitution. The clause itself is independent of the snapshot.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.IndexedFactFirings
open Mettapedia.Logic.LP (Subst)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Control.QueryOccurrences (Fact)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (RuleWithCondition Relations RelationStep)
open RuleSyntax.Presentation.Schematic
open RootRewritesOnTheStep (appTerm symTerm numeral numeral_inj labelCode encodeList)
open Uniform.DemandTransformation (readRule readRule_fires readRule_fired)

def settle (origin input : Expr) := Expr.app (.sym 50) (.app origin input)
def fact (name : String) (index values : Expr) := Expr.app (.sym 51) (.app (.sym (labelCode name)) (.app index values))
def edge (ordinal : Nat) (ids origin target : Expr) :=
  Expr.app (.sym 52) (.app (.sym ordinal) (.app ids (.app origin target)))

def rowList : List Expr → Expr
  | [] => .sym 0
  | x :: xs => .app x (rowList xs)

theorem rowList_injective : Function.Injective rowList := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys <;> simp_all [rowList]
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨rfl,same⟩ := Expr.app.inj h
      rw [ih same]

def seedTerm (origin input : Tm) := appTerm (symTerm 50) (appTerm origin input)
def factTerm (name : String) (i vs : Tm) := appTerm (symTerm 51) (appTerm (symTerm (labelCode name)) (appTerm i vs))
def outTerm (ordinal : Nat) (ids origin target : Tm) :=
  appTerm (symTerm 52) (appTerm (symTerm ordinal) (appTerm ids (appTerm origin target)))
def tupleTerm : List Tm → Tm
  | [] => symTerm 0
  | v::vs => appTerm v (tupleTerm vs)

private theorem inst_tuple (θ : Nat → Expr) (xs : List Tm) :
    inst θ (tupleTerm xs) = rowList (xs.map (inst θ)) := by induction xs <;> simp [tupleTerm,rowList, *]

/-- Supply a fresh ordinal slot for each query, separate from the machine
origin and from all the variables of the templates. -/
structure Read where
  name : String
  slot : Nat
  tuple : Tm

def emit (ordinal origin : Nat) (input output : Tm) (reads : List Read) : RuleWithCondition Nat Tm :=
  readRule (seedTerm (.var origin) input :: reads.map fun q => factTerm q.name (.var q.slot) q.tuple)
    [outTerm ordinal (tupleTerm (reads.map fun q => .var q.slot)) (.var origin) output] []

def bag (origin input : Expr) (facts : List Fact) : Multiset Expr :=
  {settle origin input} + ((facts.zipIdx.map fun (f,i) => fact f.1 (numeral i) (encodeList f.2)) : List Expr)

private theorem seed_mem {origin x o y : Expr} {fs : List Fact} :
    settle o y ∈ bag origin x fs ↔ o = origin ∧ y = x := by
  simp [bag,settle,fact]

private theorem fact_mem {origin x k vs : Expr} {name : String} {fs : List Fact} :
    fact name k vs ∈ bag origin x fs ↔ ∃ i tuple, fs[i]? = some ⟨name,tuple⟩ ∧ k = numeral i ∧ vs = encodeList tuple := by
  simp only [bag,Multiset.mem_add,Multiset.mem_singleton,Multiset.mem_coe,List.mem_map]
  constructor
  · rintro (impossible | ⟨⟨⟨n,t⟩,i⟩,atI,same⟩)
    · simp [fact,settle] at impossible
    · simp only [fact,Expr.app.injEq,Expr.sym.injEq,RootRewritesOnTheStep.labelCode_injective.eq_iff,true_and] at same
      obtain ⟨rfl,rfl,rfl⟩ := same
      exact ⟨i,t,List.mem_zipIdx_iff_getElem?.mp atI,rfl,rfl⟩
  · rintro ⟨i,t,known,rfl,rfl⟩
    exact .inr ⟨(⟨name,t⟩,i),List.mem_zipIdx_iff_getElem?.mpr known,rfl⟩

private theorem edge_absent (fs : List Fact) (o x : Expr) (ordinal : Nat) (ids u v : Expr) :
    edge ordinal ids u v ∉ bag o x fs := by simp [bag,settle,edge,fact]

/-- The selected index is part of each read. A snapshot is an ordered list;
membership in this relation identifies the actual row at that index. -/
def Selected (θ : Nat → Expr) (fs : List Fact) (reads : List Read) (ids : List Nat) :=
  List.Forall₂ (fun q i => ∃ values, fs[i]? = some ⟨q.name,values⟩ ∧ θ q.slot = numeral i ∧
    inst θ q.tuple = encodeList values) reads ids

private theorem selects_iff (θ : Nat → Expr) (fs : List Fact) (reads : List Read) (ids : List Nat) :
    Selected θ fs reads ids ↔ (reads.map fun q => θ q.slot) = ids.map numeral ∧
      ∀ q ∈ reads, ∃ i values, fs[i]? = some ⟨q.name,values⟩ ∧ θ q.slot = numeral i ∧ inst θ q.tuple = encodeList values := by
  induction reads generalizing ids with
  | nil => cases ids <;> simp [Selected]
  | cons q qs ih =>
    cases ids with
    | nil => simp [Selected]
    | cons i is =>
      simp only [Selected,List.forall₂_cons,List.map_cons,List.cons.injEq,List.forall_mem_cons] at ih ⊢
      constructor
      · rintro ⟨⟨v,p,k,data⟩,rest⟩
        obtain ⟨ks,tail⟩ := (ih is).mp rest
        exact ⟨⟨k,ks⟩,⟨i,v,p,k,data⟩,tail⟩
      · rintro ⟨⟨k,ks⟩,⟨j,v,p,k',data⟩,tail⟩
        obtain rfl := numeral_inj.mp (k.symm.trans k')
        exact ⟨⟨v,p,k',data⟩,(ih is).mpr ⟨ks,tail⟩⟩

/-- Exactness of one physical bag-rule firing, with no conclusion about
multiplicity inferred from untagged endpoint membership. -/
theorem fires_iff (R : Relations) (ordinal origin : Nat) (input output : Tm) (reads : List Read)
    (fs : List Fact) (o x y : Expr) (ids : List Nat) :
    (∃ after, RelationStep R (emit ordinal origin input output reads) (bag o x fs) after ∧
      edge ordinal (rowList (ids.map numeral)) o y ∈ after) ↔
    ∃ θ, θ origin = o ∧ inst θ input = x ∧ inst θ output = y ∧ Selected θ fs reads ids := by
  constructor
  · rintro ⟨after,firing,member⟩
    obtain ⟨θ,used,_,rfl⟩ := readRule_fired firing
    have seed := used _ List.mem_cons_self
    change settle (θ origin) (inst θ input) ∈ bag o x fs at seed
    obtain ⟨org,src⟩ := seed_mem.mp seed
    rcases Multiset.mem_add.mp member with head | existing
    · have eq := List.mem_singleton.mp (Multiset.mem_coe.mp head)
      simp only [outTerm,RootRewritesOnTheStep.inst_appTerm,RootRewritesOnTheStep.inst_symTerm,
        inst_tuple,List.map_map,Function.comp_def,inst,edge,Expr.app.injEq,true_and] at eq
      obtain ⟨ks,_,dst⟩ := eq
      have keys := rowList_injective ks
      refine ⟨θ,org,src,dst.symm,(selects_iff ..).mpr ⟨keys.symm,?_⟩⟩
      intro q hq
      have row := used _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
      exact fact_mem.mp row
    · exact (edge_absent fs o x _ _ _ _ existing).elim
  · rintro ⟨θ,org,src,dst,selected⟩
    obtain ⟨keys,rows⟩ := (selects_iff ..).mp selected
    have used : ∀ t ∈ seedTerm (.var origin) input :: reads.map (fun q => factTerm q.name (.var q.slot) q.tuple),
        inst θ t ∈ bag o x fs := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | rest
      · exact seed_mem.mpr ⟨org,src⟩
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp rest
        exact fact_mem.mpr (rows q hq)
    refine ⟨_,readRule_fires (R := R) (θ := θ) used (by simp),?_⟩
    apply Multiset.mem_add.mpr ∘ Or.inl
    simp [outTerm,inst_tuple,List.map_map,Function.comp_def,edge,keys,org,dst]

private theorem readKeys (θ : Nat → Expr) (rs : List Read)
    (all : ∀ q ∈ rs, ∃ i, θ q.slot = numeral i) :
    ∃ ids : List Nat, rs.map (fun q => θ q.slot) = ids.map numeral := by
  induction rs with
  | nil => exact ⟨[],rfl⟩
  | cons q qs ih =>
    obtain ⟨i,hi⟩ := all q List.mem_cons_self
    obtain ⟨is,hs⟩ := ih (fun r mem => all r (List.mem_cons_of_mem _ mem))
    exact ⟨i::is,congrArg₂ List.cons hi hs⟩

/-- An arbitrary firing can only make an edge carrying genuine provider
ordinals, even before a caller specifies the expected target or key. -/
theorem fired_edge {R : Relations} {ordinal origin : Nat} {input output : Tm} {reads : List Read}
    {fs : List Fact} {o x : Expr} {after : Multiset Expr}
    (fired : RelationStep R (emit ordinal origin input output reads) (bag o x fs) after) :
    ∃ ids : List Nat, ∃ y : Expr, after = {edge ordinal (rowList (ids.map numeral)) o y} + bag o x fs := by
  obtain ⟨θ,used,_,end_⟩ := readRule_fired fired
  have seed := seed_mem.mp (used _ List.mem_cons_self)
  obtain ⟨ids,keys⟩ := readKeys θ reads (fun q mem => by
    obtain ⟨i,v,_,key,_⟩ := fact_mem.mp (used _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,mem,rfl⟩)))
    exact ⟨i,key⟩)
  refine ⟨ids,inst θ output,?_⟩
  have org : θ origin = o := seed.1
  have one : after = {inst θ (outTerm ordinal (tupleTerm (reads.map fun q => .var q.slot)) (.var origin) output)} + bag o x fs := end_
  simpa only [outTerm,RootRewritesOnTheStep.inst_appTerm,RootRewritesOnTheStep.inst_symTerm,
    inst_tuple,List.map_map,Function.comp_def,inst,edge,keys,org] using one

end Mettapedia.GSLT.Compilation.IndexedFactFirings
