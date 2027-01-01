module

public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionEquations
import all Mettapedia.GSLT.Compilation.Correctness.ConversionReads

/-! # The finite support of a typed guard tree

Changing the service or the equation theory preserves the entire
receipt when every recorded query and conversion remains available.
No assumption on other answers is needed. This also applies when two
members of a collection have chosen different child computations.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.TypedConversion

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open TypedOccurrences (Sites Typing)
open EquationClosure (Theory)
open ConversionReads (Ports generated)
open ScopedEquationExecution (Orientation)
open ResolvedEquations (Visit)

variable {l : LanguageDef.Source} {S : Sites l} {env dst : RelationEnv} {T U : Theory}
  {policy : Columns} {judge : Typing}

theorem available_join {p q : Ports} :
    (Tree.join p q).available env l T ↔ p.available env l T ∧ q.available env l T := by
  simp only [Ports.available,Tree.join,List.forall_mem_append]
  exact and_and_and_comm

/-- The subgoals that justify an execution are shared by all
replays of this exact tree. -/
def Supported (l : LanguageDef.Source) (env : RelationEnv) (T : Theory) (p : Ports)
    (P : RelationEnv → Theory → Prop) : Prop :=
  p.available env l T ∧ ∀ dst U, p.available dst l U → P dst U

mutual
theorem supportStep {Γ a b s t} (w : Tree S.Site)
    (ok : Step (source env S) policy judge T Γ a b s t w) :
    Supported l env T w.ports (fun dst U => Step (source dst S) policy judge U Γ a b s t w) := by
  cases w with
  | rule i initial gs =>
    obtain ⟨a,b,left,hit,start,checked,out,right⟩ := ok
    obtain ⟨seen,again⟩ := supportSequence gs checked
    exact ⟨seen,fun dst U allowed =>
      ⟨a,b,left,hit,start,again dst U allowed,out,right⟩⟩
  | _ => contradiction
termination_by structural w

theorem supportAction {Γ Ω before site port d} (w : Tree S.Site)
    (ok : Action (source env S) policy judge T Γ Ω before (premise env l site port) d w) :
    Supported l env T w.ports (fun dst U =>
      Action (source dst S) policy judge U Γ Ω before (premise dst l site port) d w) := by
  cases port with
  | freshness c =>
    cases d <;> cases w <;> try contradiction
    exact ⟨Ports.empty,fun _ _ _ => ok⟩
  | relationQuery j args =>
    cases d <;> cases w <;> try contradiction
    rename_i ts q final
    obtain ⟨rfl,sent,got,same,matched,merged,filled,typed⟩ := ok
    have read (other : RelationEnv) :
        q.use.result ∈ Guard.provided (some site) other l before q.use.relation args ↔
          RelationReads.Available l other q.use := by
      simp only [Guard.provided,Guard.offer,sent]
      rfl
    have eq := ConversionReads.tuple same
    constructor
    · exact ⟨List.forall_mem_singleton.mpr ((read _).mp got),eq.1⟩
    · intro dst U given
      exact ⟨rfl,sent,(read dst).mpr (given.1 _ List.mem_cons_self),
        eq.2 U given.2,matched,merged,filled,typed⟩
  | congruence s t | scopedStep _ =>
    cases d <;> cases w <;> try contradiction
    rename_i a child matched final
    obtain ⟨fits,sent,⟨input,left,right,output,chosen,shown⟩,sub,found,merged⟩ := ok
    obtain ⟨reads,again⟩ := supportStep child sub
    simp only [Supported,Tree.ports,available_join]
    refine ⟨⟨?_,reads,?_⟩,?_⟩
    · simp [Ports.available,ConversionReads.Accepts,left,right]
    · simp [Ports.available,ConversionReads.Accepts,chosen]
    · rintro dst U ⟨entry,allowed,back⟩
      simp only [Ports.available,List.forall_mem_cons,ConversionReads.Accepts] at entry back
      exact ⟨fits,sent,⟨input,entry.2.1,entry.2.2.1,output,back.2.1,shown⟩,
        again dst U allowed,found,merged⟩
  | forAll c x body =>
    cases d <;> cases w <;> try contradiction
    rename_i children
    obtain ⟨_,_,lookup,common,members⟩ := ok
    obtain ⟨seen,again⟩ := supportMembers children members
    exact ⟨seen,fun dst U allowed => ⟨_,_,lookup,common,again dst U allowed⟩⟩
termination_by structural w

theorem supportMembers {Γ Ω Λ before x a site body d elements} (ws : List (Tree S.Site))
    (ok : Members (source env S) policy judge T Γ Ω Λ before x a
      (premise env l site body) d elements ws) :
    Supported l env T (Tree.obligations ws) (fun dst U =>
      Members (source dst S) policy judge U Γ Ω Λ before x a (premise dst l site body) d elements ws) := by
  cases ws with
  | nil => exact ⟨Ports.empty,fun _ _ _ => ok⟩
  | cons w ws =>
    cases elements with
    | nil => contradiction
    | cons u us =>
      obtain ⟨typed,head,tail⟩ := ok
      obtain ⟨first,one⟩ := supportAction w head
      obtain ⟨last,rest⟩ := supportMembers ws tail
      simp only [Supported,Tree.obligations,available_join]
      exact ⟨⟨first,last⟩,fun dst U allowed => ⟨typed,one dst U allowed.1,rest dst U allowed.2⟩⟩
termination_by structural ws

theorem supportSequence {Γ locals before site ps ds} (ws : List (Tree S.Site))
    (ok : Sequence (source env S) policy judge T Γ locals before (premises env l site ps) ds ws) :
    Supported l env T (Tree.obligations ws) (fun dst U =>
      Sequence (source dst S) policy judge U Γ locals before (premises dst l site ps) ds ws) := by
  cases ws with
  | nil =>
    cases ps <;> cases ds <;> simp [Sequence,premises] at ok
    exact ⟨Ports.empty,fun _ _ _ => ⟨rfl,rfl,ok⟩⟩
  | cons w ws =>
    cases ps <;> cases ds <;> try contradiction
    obtain ⟨head,typed,tail⟩ := ok
    obtain ⟨first,one⟩ := supportAction w head
    obtain ⟨last,rest⟩ := supportSequence ws tail
    simp only [Supported,Tree.obligations,available_join]
    exact ⟨⟨first,last⟩,fun dst U allowed => ⟨one dst U allowed.1,typed,rest dst U allowed.2⟩⟩
termination_by structural ws
end

def provider (p : Ports) := RelationReads.extend .empty p.queries

theorem available_here (p : Ports) : p.available (provider p) l (generated p.equalities) :=
  ⟨fun _ h => (RelationReads.extend_iff _ _).mpr (.inr h),fun _ h => Relation.EqvGen.rel _ _ h⟩

namespace Law

variable {notationLanguage signature : LanguageDef.Source} {R : TypedOccurrenceReader.Reading signature}
  (v : Visit notationLanguage R) (side : Orientation) (policy : Columns) (judge : Typing)
  (Γ : List TypeExpr) (s t : Pattern) (d : ResolvedEquations.Use.Receipt)
  (env : RelationEnv) (S : Sites l) (T : Theory) (gs : List (Tree S.Site))

variable {v side policy judge Γ s t d env S T gs} in
theorem support (ok : Source v side policy judge Γ s t d env S T gs) :
    Supported l env T (Tree.obligations gs) (fun dst U =>
      Source v side policy judge Γ s t d dst S U gs) := by
  obtain ⟨f,computed,typed,used⟩ := ok
  obtain ⟨⟨checked,last⟩,replace⟩ := used.guards
  obtain ⟨seen,again⟩ := supportSequence gs checked
  exact ⟨seen,fun dst U ready => ⟨f,computed,typed,replace _ ⟨again dst U ready,last⟩⟩⟩

theorem finite_iff :
    Source v side policy judge Γ s t d env S T gs ↔
      let p := Tree.obligations gs
      Source v side policy judge Γ s t d (provider p) S (generated p.equalities) gs ∧
        p.available env l T := by
  constructor
  · intro h
    obtain ⟨seen,again⟩ := support h
    exact ⟨again _ _ (available_here _),seen⟩
  · rintro ⟨h,ready⟩
    exact (support h).2 env T ready

end Law

#print axioms supportStep
#print axioms Law.finite_iff

end Mettapedia.GSLT.Compilation.Correctness.TypedConversion
