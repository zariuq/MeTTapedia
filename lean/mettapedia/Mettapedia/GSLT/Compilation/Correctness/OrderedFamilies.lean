module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSchedulePrograms

/-!
# Uniform rule images for parameterized families of proofs

The member rule is proved once against the caller's actual assignment.
A quantified premise then carries its member calls in order, at every
finite length. Each local extension is discarded before reading the
next member. The surrounding sequence threads all other outputs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Family

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

variable {v : View} {f : Image} {E F : RelationEnv} {L K : LanguageDef.Source} {s t : Frame}
    {bs mid z : Bindings} {p q : Premise} {w : Witness} {ps qs : List Premise}
    {ws : List Witness} {cs ds : List Call}

def Pair (v : View) (f : Image) (E : RelationEnv) (L : LanguageDef.Source) (F : RelationEnv)
    (K : LanguageDef.Source) (s t : Frame) (bs z : Bindings) (p q : Premise) (w : Witness)
    (cs : List Call) :=
  ∃ ms, one v E L s bs p w = some (ms,z) ∧
    one v F K t (Expansion.values f.plan.term bs) q (f.plan.proof w) =
      some (ms.map f.mark,Expansion.values f.plan.term z) ∧ calls ms = cs

def Series (v : View) (f : Image) (E : RelationEnv) (L : LanguageDef.Source) (F : RelationEnv)
    (K : LanguageDef.Source) (s t : Frame) (bs z : Bindings) (ps qs : List Premise) (ws : List Witness)
    (cs : List Call) :=
  ∃ ms, sequence v E L s bs ps ws = some (ms,z) ∧
    sequence v F K t (Expansion.values f.plan.term bs) qs (f.plan.proofs ws) =
      some (ms.map f.mark,Expansion.values f.plan.term z) ∧ calls ms = cs

theorem Series.nil : Series v f E L F K s t bs bs [] [] [] [] := ⟨[],rfl,rfl,rfl⟩

theorem Pair.cons (head : Pair v f E L F K s t bs mid p q w cs)
    (tail : Series v f E L F K (schematic.next s) (schematic.next t) mid z ps qs ws ds) :
    Series v f E L F K s t bs z (p::ps) (q::qs) (w::ws) (cs++ds) := by
  obtain ⟨ms,first,left,rfl⟩ := head
  obtain ⟨ns,rest,right,rfl⟩ := tail
  exact ⟨ms++ns,by simp [sequence,first,rest],
    by simp [Plan.proofs,sequence,left,right],calls_append _ _⟩

theorem lookup (f : Image) (bs : Bindings) (col : String) :
    (Expansion.values f.plan.term bs).lookup col = (bs.lookup col).map f.plan.term := by
  simp [Bindings.lookup,Expansion.values_find,Function.comp_def]

theorem bind (f : Image) (bs : Bindings) (x : String) (u : Pattern) :
    Expansion.values f.plan.term (bindParameter bs x u) =
      bindParameter (Expansion.values f.plan.term bs) x (f.plan.term u) := by
  simp [bindParameter,Expansion.values,List.filter_map,Function.comp_def]

theorem elements {x : String} {xs : List Pattern} {e : Pattern → Witness} {jobs : Pattern → List Call}
    (member : ∀ u ∈ xs, ∃ out, Pair v f E L F K s t (bindParameter bs x u) out p q (e u) (jobs u))
    (i : Nat) :
    ∃ ms, members v E L s bs x p i xs (xs.map e) = some ms ∧
      members v F K t (Expansion.values f.plan.term bs) x q i (xs.map f.plan.term)
        (f.plan.proofs (xs.map e)) = some (ms.map f.mark) ∧
      calls ms = xs.flatMap jobs := by
  induction xs generalizing i with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons u us ih =>
    obtain ⟨out,ms,left,right,head⟩ := member u List.mem_cons_self
    obtain ⟨ns,rest,last,tail⟩ := ih (fun y m => member _ (List.mem_cons_of_mem _ m)) (i+1)
    rw [bind] at right
    refine ⟨.member i u :: ms ++ ns,?_,?_,?_⟩
    · simp [members,left,rest]
    · simp [members,Plan.proofs,right,last,Image.mark]
    · change calls (ms ++ ns) = _
      rw [calls_append,head,tail,List.flatMap_cons]

theorem Pair.group {col x : String} {k : CollType} {xs : List Pattern}
    {e : Pattern → Witness} {jobs : Pattern → List Call}
    (found : bs.lookup col = some (.collection k xs none))
    (depth : (schematic.localSites s col x p).depth = (schematic.localSites t col x q).depth)
    (member : ∀ u ∈ xs, ∃ out, Pair v f E L F K (schematic.localSites s col x p)
      (schematic.localSites t col x q) (bindParameter bs x u) out p q (e u) (jobs u)) :
    Pair v f E L F K s t bs bs (.forAll col x p) (.forAll col x q)
      (.forAll (xs.map e)) (xs.flatMap jobs) := by
  obtain ⟨ms,left,right,cs⟩ := elements member 0
  refine ⟨.group (schematic.localSites s col x p).depth k col x xs :: ms,
    (group_iff ..).mpr ⟨_,_,_,found,left,rfl,rfl⟩,?_,cs⟩
  rw [Plan.proof]
  exact (group_iff ..).mpr ⟨_,_,_,by rw [lookup,found,Option.map_some,f.plan.natural.collectionAt],
    right,by rw [depth];rfl,rfl⟩

def Whole (v : View) (f : Image) (E : RelationEnv) (L : LanguageDef.Source) (F : RelationEnv)
    (K : LanguageDef.Source) (a : Call) (cs : List Call) :=
  ∃ ms, read v E L a = some ms ∧ read v F K (f.plan.send a) = some (ms.map f.mark) ∧
    calls ms = cs

theorem Series.whole {i depth : Nat} {r u : RewriteRule} {x y : Pattern}
    (series : Series v f E L F K (schematic.start r) (schematic.start u) bs z
      r.premises u.premises ws cs)
    (source : L.rewrites[i]? = some r)
    (target : K.rewrites[f.plan.site i]? = some u)
    (start : bs ∈ schematic.matchLeft r x)
    (matched : Expansion.values f.plan.term bs ∈ schematic.matchLeft u (f.plan.term x))
    (stop : ruleReduct? r z .schematic = some y)
    (delivered : ruleReduct? u (Expansion.values f.plan.term z) .schematic = some (f.plan.term y)) :
    Whole v f E L F K ⟨depth,x,.rule i bs ws,y⟩ cs := by
  obtain ⟨ms,left,right,rfl⟩ := series
  exact ⟨ms,by simp [read,source,start,left,stop,guard],
    by simp [read,Plan.send,Plan.proof,target,matched,right,delivered,guard],rfl⟩

theorem Whole.linked {a : Call} (h : Whole v f E L F K a cs)
    (more : ∀ c ∈ cs, Linked v f E L F K c) : Linked v f E L F K a := by
  obtain ⟨_,seen,sent,rfl⟩ := h
  exact .rule seen sent more

theorem Whole.localCalls {a : Call} (h : Whole v f E L F K a cs) :
    Native.localCalls v E L a = some cs := by
  obtain ⟨_,seen,_,rfl⟩ := h
  rw [Native.localCalls,seen]
  rfl

#print axioms Pair.group
#print axioms Series.whole
#print axioms Whole.linked

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Family
