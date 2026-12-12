module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveRuleDispatch

/-! # Reflection of fixed programs, with the original data space unchanged

An ordinary code space holding one atom per clause suffices for every
finite addressed program. This construction does not add code atoms to
the original data or hide any of its occurrences. A possibly infinite
mathematical program has finite support along each finite run; there is
no claim that every infinite set has a finite presentation. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FixedRuleReflection
open RuleDomains RuleData LiveRuleDispatch RulePositions Publication
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
variable {Obj O : Type} [DecidableEq O] {H : Obj → Obj → Type} {E : Extensions H}

def bank (frames : Codec Obj) (cs : List (Clause Obj)) : Store Nat :=
  ⟨Finset.range cs.length,fun i => (cs[i]?.map (clause frames).write).getD (.leaf [])⟩
def root (i : Nat) : Address Nat := (i,[])
def roots (cs : List (Clause Obj)) := (List.range cs.length).map root
def program (cs : List (Clause Obj)) (sym : Option SymbolCodec) : Rules Obj :=
  ⟨{c | c ∈ cs},sym⟩

theorem selected (frames : Codec Obj) (cs : List (Clause Obj)) (i : Nat) :
    read? frames (bank frames cs) (fun _ => true) (root i) = cs[i]? := by
  by_cases in_ : i < cs.length
  · rw [List.getElem?_eq_getElem in_]
    simp [read?,bank,root,Store.read,in_,part?,(clause frames).read_write]
  · simp [read?,bank,root,Store.read,in_]

theorem directory_exact {C : Type} [DecidableEq C] (frames : Codec Obj) (cs : List (Clause Obj))
    (sym : Option SymbolCodec) (store : Store C) (access : Address C → Bool) (slot : Nat → Address C)
    (get_ : ∀ i, read? frames store access (slot i) = cs[i]?) :
    displayed frames sym store access ((List.range cs.length).map slot) = program cs sym := by
  have sets : (displayed frames sym store access ((List.range cs.length).map slot)).clauses = (program cs sym).clauses := by
    ext c
    constructor
    · rintro ⟨a,at_,grant,match_⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp at_
      have re := (read_exact frames store access (slot i) c).mpr ⟨grant,match_⟩; rw [get_] at re
      exact List.mem_of_getElem? re
    · intro inside
      obtain ⟨i,in_,get⟩ := List.mem_iff_getElem.mp (show c ∈ cs from inside)
      have found : read? frames store access (slot i) = some c := by rw [get_,List.getElem?_eq_getElem in_,get]
      exact ⟨slot i,List.mem_map_of_mem (List.mem_range.mpr in_),(read_exact ..).mp found⟩
  exact congrArg (fun cl : Set (Clause Obj) => (⟨cl,sym⟩ : Rules Obj)) sets

theorem exactly_displayed (frames : Codec Obj) (cs : List (Clause Obj)) (sym : Option SymbolCodec) :
    displayed frames sym (bank frames cs) (fun _ => true) (roots cs) = program cs sym :=
  directory_exact frames cs sym (bank frames cs) (fun _ => true) root (selected frames cs)

variable (X : Interface.Frames (@Values Obj) H)
def Fixed (frames : Codec Obj) (cs : List (Clause Obj)) (m : Policy) (sym : Option SymbolCodec)
    (can : Write O → Bool) (s t : State (@Values Obj) O) :=
  ∃ a ∈ roots cs, At (E := E) X frames (bank frames cs) (fun _ => true) a m sym can s t

theorem fixed_step (frames : Codec Obj) (cs : List (Clause Obj)) (m : Policy) (sym : Option SymbolCodec)
    (can : Write O → Bool) (s t : State (@Values Obj) O) :
    Fixed (E := E) X frames cs m sym can s t ↔ Fires (E := E) (.parts m (program cs sym)) X s t can := by
  unfold Fixed; rw [live_step,exactly_displayed]

theorem fixed_runs (frames : Codec Obj) (cs : List (Clause Obj)) (m : Policy) (sym : Option SymbolCodec)
    (can : Write O → Bool) (s t : State (@Values Obj) O) :
    Relation.ReflTransGen (Fixed (E := E) X frames cs m sym can) s t ↔
      Relation.ReflTransGen (fun u v => Fires (E := E) (.parts m (program cs sym)) X u v can) s t := by
  constructor <;> intro run
  · exact Relation.ReflTransGen.mono (fun _ _ => (fixed_step ..).mp) _ _ run
  · exact Relation.ReflTransGen.mono (fun _ _ => (fixed_step ..).mpr) _ _ run

theorem finite_support {ds : Rules Obj} {m : Policy} {can : Write O → Bool} {s t : State (@Values Obj) O}
    (path : Relation.ReflTransGen (fun u v => Fires (E := E) (.parts m ds) X u v can) s t) :
    ∃ cs : List (Clause Obj), (∀ c ∈ cs, c ∈ ds.clauses) ∧
      Relation.ReflTransGen (fun u v => Fires (E := E) (.parts m (program cs ds.symbols)) X u v can) s t := by
  induction path with
  | refl => exact ⟨[],by simp,.refl⟩
  | tail _ edge ih =>
    obtain ⟨cs,valid,pre⟩ := ih
    obtain ⟨c,member,p,ok,pub⟩ := (RuleDispatch.clause_step_iff ..).mp edge
    refine ⟨c::cs,fun item inside => ?_,?_⟩
    · rcases List.mem_cons.mp inside with rfl|h; exact member; exact valid _ h
    · apply (Relation.ReflTransGen.mono (p := fun u v => Fires (E := E) (.parts m (program (c::cs) ds.symbols)) X u v can) ?_ _ _ pre).tail
      · exact (RuleDispatch.clause_step_iff ..).mpr ⟨c,.head _,p,ok,pub⟩
      · intro x y h
        obtain ⟨d,hd,q,yes,done_⟩ := (RuleDispatch.clause_step_iff ..).mp h
        exact (RuleDispatch.clause_step_iff ..).mpr ⟨d,.tail _ hd,q,yes,done_⟩

theorem simulate_finite_run (frames : Codec Obj) {ds : Rules Obj} {m : Policy} {can : Write O → Bool}
    {s t : State (@Values Obj) O} (run : Relation.ReflTransGen (fun x y => Fires (E := E) (.parts m ds) X x y can) s t) :
    ∃ cs : List (Clause Obj), (∀ c ∈ cs, c ∈ ds.clauses) ∧
      Relation.ReflTransGen (Fixed (E := E) X frames cs m ds.symbols can) s t := by
  obtain ⟨cs,inside,go⟩ := finite_support X run
  exact ⟨cs,inside,(fixed_runs ..).mpr go⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FixedRuleReflection
