module

public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionJoint

/-! # The common context of an observed comparison

Every recorded equality has both ends at the same sort under the same
extension of the caller. An entire relation reply, its presentation
to the matcher and the filled fields of the caller have one telescope
and one list of sorts. The ordered projection keeps repeated replies.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.TypedConversion

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open TypedOccurrences (Sites Typing)
open EquationClosure (Theory)
open ConversionReads (Ports)
open ScopedEquationExecution (Orientation)
open ResolvedEquations (Visit)

variable {I : Type}

namespace Tree

mutual
def queries : Tree I → List Query
  | .rule _ _ ws | .each ws => replies ws
  | .fresh _ => []
  | .query q _ => [q]
  | .call _ w .. => queries w
termination_by structural w => w

def replies : List (Tree I) → List Query
  | [] => []
  | w :: ws => queries w ++ replies ws
termination_by structural ws => ws
end

end Tree

structure Sorted (judge : Typing) (Γ : List TypeExpr) (qs : List Query) (p : Ports) : Prop where
  ordered : qs.map Query.use = p.queries
  queries : ∀ q ∈ qs, ∃ Δ ts, Columns.checked .all judge (Δ ++ Γ) q ts
  equalities : ∀ ab ∈ p.equalities, ∃ Δ a, judge (Δ ++ Γ) ab.1 a ∧ judge (Δ ++ Γ) ab.2 a

namespace Sorted

variable {judge : Typing} {Γ Ω : List TypeExpr} {xs ys : List Query} {p q : Ports}

theorem nil : Sorted judge Γ [] .nil := ⟨rfl,by simp,by simp [Ports.nil]⟩

theorem join (left : Sorted judge Γ xs p) (right : Sorted judge Γ ys q) :
    Sorted judge Γ (xs ++ ys) (Tree.join p q) :=
  ⟨by rw [List.map_append,left.ordered,right.ordered]; rfl,
    List.forall_mem_append.mpr ⟨left.queries,right.queries⟩,
    List.forall_mem_append.mpr ⟨left.equalities,right.equalities⟩⟩

theorem outer (ok : Sorted judge (Ω ++ Γ) xs p) : Sorted judge Γ xs p := by
  refine ⟨ok.ordered,?_,?_⟩
  · intro field used
    obtain ⟨Δ,ts,typed⟩ := ok.queries field used
    exact ⟨Δ ++ Ω,ts,by rwa [List.append_assoc]⟩
  · intro ab used
    obtain ⟨Δ,a,typed⟩ := ok.equalities ab used
    exact ⟨Δ ++ Ω,a,by rwa [List.append_assoc]⟩

private theorem corresponding {xs ys ts} (left : List.Forall₂ (judge Γ) xs ts)
    (right : List.Forall₂ (judge Γ) ys ts) :
    ∀ ab ∈ xs.zip ys, ∃ a, judge Γ ab.1 a ∧ judge Γ ab.2 a := by
  induction left generalizing ys with
  | nil => simp
  | cons h _ ih =>
    cases right with
    | cons k rest =>
      rw [List.zip_cons_cons,List.forall_mem_cons]
      exact ⟨⟨_,h,k⟩,ih rest⟩

theorem query {field ts} (ok : Columns.checked .all judge (Ω ++ Γ) field ts) :
    Sorted judge Γ [field] ⟨[field.use],field.use.result.zip field.shown⟩ := by
  refine ⟨rfl,List.forall_mem_singleton.mpr ⟨Ω,ts,ok⟩,?_⟩
  intro ab used
  exact ⟨Ω,corresponding ok.2.1 ok.2.2 ab used⟩

theorem passage {a b} {x : Passage} {T : Theory} (ok : x.accepts judge T (Ω ++ Γ) a b)
    (child : judge (Ω ++ Γ) x.redex a ∧ judge (Ω ++ Γ) x.contractum b)
    (inside : Sorted judge (Ω ++ Γ) xs p) :
    Sorted judge Γ xs (Tree.join ⟨[],[(x.input,x.redex),(x.contractum,x.output)]⟩
      (Tree.join p ⟨[],[(x.output,x.shown)]⟩)) := by
  have front : Sorted judge Γ [] ⟨[],[(x.input,x.redex),(x.contractum,x.output)]⟩ :=
    ⟨rfl,by simp,List.forall_mem_cons.mpr ⟨⟨Ω,a,ok.1,child.1⟩,
      List.forall_mem_singleton.mpr ⟨Ω,b,child.2,ok.2.2.2.1⟩⟩⟩
  have back : Sorted judge Γ [] ⟨[],[(x.output,x.shown)]⟩ :=
    ⟨rfl,by simp,List.forall_mem_singleton.mpr ⟨Ω,b,ok.2.2.2.1,ok.2.2.2.2.2⟩⟩
  simpa only [List.append_nil,List.nil_append] using front.join (inside.outer.join back)

end Sorted

variable {P : Operations I} {T : Theory} {judge : Typing}

theorem step_types {Γ a b s t w} (ok : Step P .all judge T Γ a b s t w) :
    judge Γ s a ∧ judge Γ t b := by
  cases w with
  | rule =>
    obtain ⟨rfl,rfl,source,_,_,_,_,target⟩ := ok
    exact ⟨source,target⟩
  | _ => contradiction

mutual
theorem sortedStep {Γ a b s t} (w : Tree I) (ok : Step P .all judge T Γ a b s t w) :
    Sorted judge Γ w.queries w.ports := by
  cases w with
  | rule _ _ gs => exact sortedSequence gs ok.2.2.2.2.2.1
  | _ => contradiction
termination_by structural w

theorem sortedAction {Γ Ω before port d} (w : Tree I) (ok : Action P .all judge T Γ Ω before port d w) :
    Sorted judge Γ w.queries w.ports := by
  cases port with
  | invalid => cases d <;> cases w <;> contradiction
  | fresh => cases d <;> cases w <;> first | contradiction | exact Sorted.nil
  | relation =>
    cases d <;> cases w <;> try contradiction
    exact Sorted.query ok.2.2.2.2.2.2.2
  | call =>
    cases d <;> cases w <;> try contradiction
    obtain ⟨_,_,passed,sub,_⟩ := ok
    exact Sorted.passage passed (step_types sub) (sortedStep _ sub)
  | each =>
    cases d <;> cases w <;> try contradiction
    obtain ⟨_,_,_,_,members⟩ := ok
    exact sortedMembers _ members
termination_by structural w

theorem sortedMembers {Γ Ω Λ before x a port d elements} (ws : List (Tree I))
    (ok : Members P .all judge T Γ Ω Λ before x a port d elements ws) :
    Sorted judge Γ (Tree.replies ws) (Tree.obligations ws) := by
  cases ws with
  | nil => exact Sorted.nil
  | cons w tail =>
    cases elements with
    | nil => contradiction
    | cons => exact (sortedAction w ok.2.1).join (sortedMembers tail ok.2.2)
termination_by structural ws

theorem sortedSequence {Γ locals before ports ds} (ws : List (Tree I))
    (ok : Sequence P .all judge T Γ locals before ports ds ws) :
    Sorted judge Γ (Tree.replies ws) (Tree.obligations ws) := by
  cases ws with
  | nil => exact Sorted.nil
  | cons w tail =>
    cases ports <;> cases ds <;> try contradiction
    exact (sortedAction w ok.1).join (sortedSequence tail ok.2.2)
termination_by structural ws
end

theorem Law.sorted {notationLanguage l lang : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}
    {v : Visit notationLanguage R} {side : Orientation} {Γ s t d env} {S : Sites lang}
    {gs : List (Tree S.Site)} (ok : Law.Source v side .all judge Γ s t d env S T gs) :
    Sorted judge Γ (Tree.replies gs) (Tree.obligations gs) := by
  obtain ⟨_,_,_,used⟩ := ok
  exact sortedSequence gs used.guards.1.1

#print axioms sortedStep
#print axioms Law.sorted

end Mettapedia.GSLT.Compilation.Correctness.TypedConversion
