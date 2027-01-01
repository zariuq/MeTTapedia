module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableCalls

/-!
# Static coverage of calls through variables

The dynamic test records the actual operator of every application. A
static certificate can instead close over names in the arguments, names
in code and names in quoted data of every reachable clause. We connect
the original reach relation to actual reads of the costed computation.
The static set may be larger when some alternatives have no answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.Reachable.Calls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Machines.ReadOnlyQuery (run run_bind run_map run_flatTraverse_reads)
open ModuleNoninterference (Code Program CallIn)

variable (ask : Ask) (σ : Subst) (p : List Atom) (pair : Request × Reply)

mutual
theorem body_reads : ∀ e, pair ∈ (run (Reachable.read p) (body ask σ e)).reads →
    ∃ c ∈ e.calls (resolved ask p) σ, pair ∈ (run (Reachable.read p) (ask c)).reads
  | .var _ | .grounded _ | .quote _ => by simp [body,run]
  | .name shut s => by
    cases shut
    · exact fun h => ⟨.symbol s,List.mem_singleton_self _,h⟩
    · simp [body,run]
  | .call b s es => by
    simp only [body,run_bind,Code.calls,List.mem_append,args_exact]
    rintro (inArgs | fromOp)
    · obtain ⟨c,m,h⟩ := args_reads es inArgs
      exact ⟨c,.inl m,h⟩
    · cases b with
      | true => cases fromOp
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte,run_flatTraverse_reads] at fromOp
        obtain ⟨c,m,h⟩ := List.mem_flatMap.mp fromOp
        exact ⟨c,.inr m,h⟩
  | .apply op es => by
    simp only [body,run_bind,body_exact,run_flatTraverse_reads,args_exact,Code.calls,
      List.mem_append]
    rintro (fromHead | others)
    · obtain ⟨c,m,h⟩ := body_reads op fromHead
      exact ⟨c,.inl m,h⟩
    · obtain ⟨f,member,read⟩ := List.mem_flatMap.mp others
      rcases List.mem_append.mp read with inArgs | fromOp
      · obtain ⟨c,m,h⟩ := args_reads es inArgs
        exact ⟨c,.inr (.inl m),h⟩
      · obtain ⟨vs,chosen,h⟩ := List.mem_flatMap.mp fromOp
        exact ⟨.expression (f::vs),.inr (.inr (List.mem_flatMap.mpr
          ⟨f,member,List.mem_map_of_mem chosen⟩)),h⟩

theorem args_reads : ∀ es, pair ∈ (run (Reachable.read p) (args ask σ es)).reads →
    ∃ c ∈ Code.callsAll (resolved ask p) σ es, pair ∈ (run (Reachable.read p) (ask c)).reads
  | [] => by simp [args,run]
  | e::es => by
    simp only [args,run_bind,run_flatTraverse_reads,run_map,Code.callsAll,List.mem_append]
    rintro (first|later)
    · obtain ⟨c,m,h⟩ := body_reads e first
      exact ⟨c,.inl m,h⟩
    · obtain ⟨_,_,tail⟩ := List.mem_flatMap.mp later
      obtain ⟨c,m,h⟩ := args_reads es tail
      exact ⟨c,.inr m,h⟩
end

variable (closed : String → Bool) (op : Primitive)

/-- Every trace entry comes from a primitive invoked along the way,
or from the posting lookup of a call that the primitive declined. -/
theorem origin (n : Nat) (c : Atom)
    (m : pair ∈ (run (Reachable.read p) (call closed op n c)).reads) :
    ∃ made ∈ (Program.read closed p).callsMade (operations p op) n c,
      pair ∈ (run (Reachable.read p) (op made)).reads ∨
      (operations p op made = none ∧ pair.1 = posting made) := by
  induction n generalizing c with
  | zero => cases m
  | succ n ih =>
    rw [Program.callsMade]
    rw [call,run_bind] at m
    rcases List.mem_append.mp m with localRead|after
    · exact ⟨c,List.mem_cons_self,.inl localRead⟩
    · cases chosen : operations p op c with
      | some v =>
        unfold operations at chosen
        simp [chosen,run] at after
      | none =>
        have decline := chosen
        unfold operations at decline
        simp only [decline, run, posting, Reachable.read, decode, Program.uses_forCall] at after
        rcases List.mem_cons.mp after with here|later
        · exact ⟨c,List.mem_cons_self,.inr ⟨chosen,congrArg Prod.fst here⟩⟩
        · cases uses : (Program.read closed p).uses c with
          | nil => simp [uses,run] at later
          | cons u us =>
            simp only [uses,run_flatTraverse_reads] at later
            obtain ⟨row,present,inside⟩ := List.mem_flatMap.mp later
            obtain ⟨asked,has,read⟩ := body_reads _ row.1 p pair row.2 inside
            rw [call_exact] at has
            obtain ⟨made,fromCall,why⟩ := ih asked read
            exact ⟨made,List.mem_cons_of_mem _ (List.mem_flatMap.mpr
              ⟨row,present,List.mem_flatMap.mpr ⟨asked,has,fromCall⟩⟩),why⟩

variable {p closed op} {a : List Atom} {c : Atom}

/-- A local invariant can over-approximate the possible heads.
The test for new clauses includes headless rules at every lookup. -/
theorem of_calls
    (protect : ∀ n made, made ∈ (Program.read closed p).callsMade (operations p op) n c →
      Unreached p a (op made) ∧ (operations p op made = none → Outside p a (posting made))) :
    Avoids p closed op a c := by
  rintro key ⟨n,value,seen⟩
  obtain ⟨made,m,originating⟩ := origin p (key,value) closed op n c seen
  rcases originating with primitive | ⟨declined,same⟩
  · exact (protect n made m).1 _ primitive
  · change key = _ at same
    rw [same]
    exact (protect n made m).2 declined

/-- An inductive invariant may include names supplied by a space,
a type query or an environment as well as the names in the program.
Only equations for names in the invariant have to stay inside it. -/
theorem of_closed {scope : Set String}
    (named : (Program.read closed p).Named)
    (closedNames : (Program.read closed p).StayIn scope true)
    (starts : CallIn scope true c)
    (operationsStay : (operations p op).StayIn scope true)
    (primitives : ∀ made, CallIn scope true made → Unreached p a (op made))
    (headless : Outside p a (.rows (.definitions none)))
    (rigid : ∀ s ∈ scope, Outside p a (.rows (.definitions (some s)))) :
    Avoids p closed op a c := by
  apply of_calls
  intro n made reached
  have within : CallIn scope true made :=
    Program.forall_callsMade (fun k _ inSet _ fits =>
      (Program.names_of_use named closedNames
        (Program.names_of_answers named closedNames operationsStay k) inSet fits).2)
      n starts made reached
  refine ⟨primitives made within,?_⟩
  intro _
  unfold posting
  cases h : Atoms.literalHead made with
  | none => exact headless
  | some name => exact rigid name (within.1 name h)

/-- All names in argument data and every reached body are protected.
The base operations cannot mint a name outside the specified closure.
No assumption on the new code's bodies is needed. -/
theorem of_names
    (named : (Program.read closed p).Named)
    (operationsStay : (operations p op).StayIn
      {s | (Program.read closed p).Reaches true c s} true)
    (primitives : ∀ made, CallIn {s | (Program.read closed p).Reaches true c s} true made →
      Unreached p a (op made))
    (headless : Outside p a (.rows (.definitions none)))
    (rigid : ∀ s, (Program.read closed p).Reaches true c s →
      Outside p a (.rows (.definitions (some s)))) :
    Avoids p closed op a c := by
  let theory := Program.read closed p
  let names := {s | theory.Reaches true c s}
  have closedNames : theory.StayIn names true :=
    fun e member s reached defines =>
      ⟨fun _ h => Program.Reaches.written reached member defines (.inl h),
       fun _ h => Program.Reaches.written reached member defines (.inr h),.inl rfl⟩
  have starts : CallIn names true c := ⟨fun _ => .head,fun _ => .argument⟩
  exact of_closed named closedNames starts operationsStay primitives headless rigid

end Mettapedia.Languages.MeTTa.SpaceTheory.Reachable.Calls
