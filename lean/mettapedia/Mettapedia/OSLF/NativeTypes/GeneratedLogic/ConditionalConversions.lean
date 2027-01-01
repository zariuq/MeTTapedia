module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ConditionalModal
public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionExecution

/-!
# Conditional firing labels across changes of representative

The child fires at the redex selected for it and returns its contractum.
The payloads observed at the parent are the parent's request and received
reply, with the child's own fields between them. They retain their
respective types even if all three conversion boundaries are nontrivial.

For a direct rule table the same event gives an execution by the semantic
Transform firings. It retains the provider reads and equality changes in
order. Conversely a typed firing on the compiled operations recovers an
authored firing. An unannotated execution need not supply its formation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Conditional

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep
open Engine (RelationEnv)
open Mettapedia.GSLT.Compilation.Correctness
open TypedOccurrences (Formation Sites Typing Demand)
open AuthoredStages.RuleObservations (positions)

open TypedConversion (Tree Operations Columns)
open EquationClosure (Theory)

variable {I : Type} {P : Operations I} {J : Typing} {T : Theory} {policy : Columns}
    (index : I → ℕ)

theorem returned (before : Bindings) (w : TypedConversion.Tree I) :
    after before (Tree.witness index w) = Tree.returned before w := by cases w <;> rfl

theorem pending (w : TypedConversion.Tree I) (rest : List I) :
    (w.visits ++ rest).drop (positions (Tree.witness index w)).length = rest := by
  rw [← Tree.visit_order index w,List.length_map,List.drop_left]

mutual
  theorem converted_step {Γ a b s t} (w : TypedConversion.Tree I)
      (ok : TypedConversion.Step P policy J T Γ a b s t w) (rest : List I) :
      Sorted J (fields P Γ (w.visits ++ rest) (Tree.witness index w)) := by
    cases w with
    | rule i initial guards =>
      obtain ⟨_,_,_,_,assigned,valid,_,_⟩ := ok
      rw [Tree.witness,Tree.visits,List.cons_append,fields]
      exact (locals_sorted assigned .captured).append (converted_sequence guards valid rest)
    | _ => contradiction
  termination_by structural w

  theorem converted_action {Γ Ω before port d} (w : TypedConversion.Tree I)
      (ok : TypedConversion.Action P policy J T Γ Ω before port d w) (rest : List I) :
      Sorted J (action P Γ Ω before port d (w.visits ++ rest) (Tree.witness index w)) := by
    cases port with
    | invalid => cases d <;> cases w <;> contradiction
    | fresh => cases d <;> cases w <;> first | contradiction | exact nil_sorted
    | relation =>
      cases d <;> cases w <;> try contradiction
      obtain ⟨_,_,_,_,_,_,filled,typed⟩ := ok
      simp only [action,Tree.witness,filled,Option.getD_some]
      exact args_sorted (TypedConversion.Columns.filled typed) _
    | call =>
      cases d <;> cases w <;> try contradiction
      obtain ⟨_,sent,formed,child,_,_⟩ := ok
      obtain ⟨input,_,_,output,_⟩ := formed
      simp only [Tree.witness,Tree.visits,action,sent,Option.map_some,Option.toList_some]
      exact ((nil_sorted.cons (role := .sent) input).append (converted_step _ child rest)).append
        (nil_sorted.cons (role := .reply) output)
    | each =>
      cases d <;> cases w <;> try contradiction
      obtain ⟨_,_,read,_,inside⟩ := ok
      simp only [Tree.witness,Tree.visits,action,read]
      exact converted_members _ inside rest
  termination_by structural w

  theorem converted_members {Γ Ω Λ before x a port d elems} (ws : List (TypedConversion.Tree I))
      (ok : TypedConversion.Members P policy J T Γ Ω Λ before x a port d elems ws) (rest : List I) :
      Sorted J (members P Γ Ω Λ before x a port d (Tree.sites ws ++ rest) elems (Tree.witnesses index ws)) := by
    cases ws with
    | nil =>
      cases List.isEmpty_iff.mp ok
      exact nil_sorted
    | cons w tail =>
      cases elems with
      | nil => contradiction
      | cons =>
        obtain ⟨typed,head,more⟩ := ok
        rw [Tree.sites,Tree.witnesses,List.append_assoc,members,pending index w]
        exact ((converted_action w head _).append (converted_members tail more rest)).cons typed
  termination_by structural ws

  theorem converted_sequence {Γ locals before ports ds} (ws : List (TypedConversion.Tree I))
      (ok : TypedConversion.Sequence P policy J T Γ locals before ports ds ws) (rest : List I) :
      Sorted J (sequence P Γ locals before ports ds (Tree.sites ws ++ rest) (Tree.witnesses index ws)) := by
    cases ws with
    | nil => exact nil_sorted
    | cons w tail =>
      cases ports <;> cases ds <;> try contradiction
      obtain ⟨head,typed,more⟩ := ok
      simp only [Tree.sites,Tree.witnesses,List.append_assoc,sequence,pending,returned]
      exact (converted_action w head _).append
        ((locals_sorted typed .returned).append (converted_sequence tail more rest))
  termination_by structural ws
end

variable {Γ : List TypeExpr} {a b : TypeExpr} {s t : Pattern} {q : Observation}

def Marked (P : Operations I) (J : Typing) (policy : Columns) (T : Theory)
    (Γ : List TypeExpr) (a b : TypeExpr) (s t : Pattern) (w : TypedConversion.Tree I) (q : Observation) : Prop :=
  TypedConversion.Step P policy J T Γ a b s t w ∧ names q (Tree.witness index w) ∧
    fields P Γ w.visits (Tree.witness index w) = q.payloads

theorem Marked.typed {w : TypedConversion.Tree I} (ok : Marked index P J policy T Γ a b s t w q) :
    Sorted J q.payloads := by
  rw [← ok.2.2]
  simpa using converted_step index w ok.1 []

def observed (P : Operations I) (J : Typing) (policy : Columns) (T : Theory) : Action :=
  fun Γ a b s t q => ∃ w, Marked index P J policy T Γ a b s t w q

open Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence (answer)
open TypedFirings (compile)
open TypedConversion (source machine)

variable {L : LanguageDef.Source} {S : Sites L} {env : RelationEnv}

theorem conversions_exact (env : RelationEnv) (S : Sites L) (J : Typing) (policy : Columns) (T : Theory) :
    observed (TypedConversion.index (compile env S)) (machine (compile env S)) J policy T =
      observed (TypedConversion.index (compile env S)) (source env S) J policy T := by
  rw [TypedConversion.operations_exact]

theorem compiled_identity {n : ℕ} (program : TypedFirings.Program n) (J : Typing) :
    observed (TypedConversion.index program) (machine program) J .instantiated ⊥ = inProgram program J := by
  funext Γ a b s t q
  apply propext
  constructor
  · rintro ⟨w,step,label,same⟩
    exact ⟨_,_,TypedConversion.eraseStep w step,label,same⟩
  · rintro ⟨w,ids,fired,label,same⟩
    obtain ⟨tree,step,rfl,rfl⟩ := TypedConversion.expandStep fired
    exact ⟨tree,step,label,same⟩

/-- At identity equality, observing the converted source derivations
is exactly observing the ordinary typed derivations. -/
theorem source_identity (env : RelationEnv) (S : Sites L) (J : Typing) :
    observed (TypedConversion.index (compile env S)) (source env S) J .instantiated ⊥ = atSource env S J := by
  rw [← conversions_exact,compiled_identity,action_exact]

/-- Every labelled direct derivation gives actual mathematical firings
of the call program with its chosen changes of representative, followed
by a return carrying the same witness and answer. -/
theorem Marked.fires {w : TypedConversion.Tree S.Site} (plain : S.direct)
    (event : Marked (TypedConversion.index (compile env S)) (source env S) J policy T Γ a b s t w q) :
    ∃ log : List (RelationReads.EventAt T env L),
      Relation.ReflTransGen (CallFirings.Move (CallConversion.compile T (RelationReads.image env L)))
        (⟨.call (.inl s),[]⟩,[])
        (⟨.returned (answer (Tree.witness (TypedConversion.index (compile env S)) w,t)),[]⟩,log.reverse) ∧
      RelationReads.reads log = w.ports.queries ∧ ConversionReads.changes log = w.ports.equalities ∧
      Sorted J q.payloads ∧ q.requested.admits (Tree.witness (TypedConversion.index (compile env S)) w) = true := by
  obtain ⟨log,path,reads,changes⟩ := TypedConversion.firings plain w event.1
  exact ⟨log,path,reads,changes,event.typed _,event.2.1.1⟩

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Conditional
