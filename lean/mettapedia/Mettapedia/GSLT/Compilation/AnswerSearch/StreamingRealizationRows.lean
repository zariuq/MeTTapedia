module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealizationPorts

/-!
# Distinct activated equations yielding equal answers

A caller supplies a lexical variable and a ground discriminator. Of three
equations of the same arity two can match, with a clashing pattern between
them. The two matching rows return the same value with different local
bindings. Their activation numbers count all candidates, while the result
list counts only matching occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Machines
open Unifying (Answer)
open SpaceSemantics (Program)
open Streaming Streaming.CallerExtension
open PeTTaFirst (report packets producer)
open Mettapedia.Machines.StoreAndDemand.FirstAnswer (Progress)

namespace RowControls

open Ports (red blue tag)

inductive Query where
  | hit | miss

def caller : Subst := [("arg", red)]

def localName (use : Nat) (name : String) : String := Unifying.freshName use name

def bindings (use : Nat) (name : String) : Subst :=
  (localName use name, red) :: caller

def row (use : Nat) (name : String) : Unifying.Control :=
  .evaluate (bindings use name) (.var (localName use name))

def answer (use : Nat) (name : String) : Answer := ⟨red, bindings use name⟩

def good : Allowed := fun a => ∃ use, a = answer use "left" ∨ a = answer use "right"

def layout : Layout Query where
  head := fun _ => "At"
  inputs
    | .hit => [.var "arg", tag]
    | .miss => [.var "arg", blue]
  env := fun _ => caller
  result := fun _ => good

def source : Definition Query Atom
  | .hit => .alt (.give red) (.give red)
  | .miss => .fail

def world : World where
  state := Effects.empty
  privateCode := [
    ⟨"At", [.var "left", tag], .var "left"⟩,
    ⟨"At", [.var "skipped", .symbol "unused"], blue⟩,
    ⟨"At", [.var "right", tag], .var "right"⟩]

def registry : Program := {equations := [], declarations := []}

def actual (q : Query) (use : Nat) :=
  Unifying.application (Unifying.codeRegistry registry world.privateCode)
    (Unifying.codeEquations world.state world.privateCode) (layout.head q)
    (supplied layout registry q) (layout.env q) use

theorem hit_rows (use : Nat) :
    actual .hit use = some (.sequence [row use "left", row (use+2) "right"] [], 3) := rfl

theorem miss_rows (use : Nat) : actual .miss use = some (.sequence [] [], 3) := rfl

theorem lookup (use : Nat) (name : String) :
    Unifying.resolve (bindings use name) (.var (localName use name)) = red := by
  simp [bindings, Unifying.resolve, Mettapedia.Languages.ProcessCalculi.MORK.applySubst, Subst.lookup]

theorem implemented : Implements layout registry world (compile source) where
  standard q := by cases q <;> constructor <;> decide +kernel
  dispatch q use := by
    cases q with
    | miss => exact ⟨_, 3, miss_rows use, .empty⟩
    | hit =>
      have first : Branches layout good (.quote red) [row use "left"] :=
        .one (.bound (lookup _ _) ⟨use, .inl rfl⟩)
      have last : Branches layout good (.quote red) [row (use+2) "right"] :=
        .one (.bound (lookup _ _) ⟨use+2, .inr rfl⟩)
      exact ⟨_, 3, hit_rows use, .rows (.append first last)⟩

/-- A registered head with no matching equation really terminates
without a packet. It is not a partial application or an unknown head. -/
theorem no_match (use key : Nat) :
    ∃ n z, Streaming.run registry n (request layout {world with uses := use} key .miss) =
      .complete z ∧ z.answers = [] := by
  have empty : Reported (source.step .written) .miss (.done []) := by
    rw [Definition.unfold_at source .written .miss]
    exact .inr rfl
  obtain ⟨n, z, done, none⟩ :=
    (compiled_done implemented .miss ((Preserved.refl world).renew use) key _).mpr empty
  exact ⟨n, z, done, by simpa [values] using none⟩

private theorem deliver (w : World) (key use : Nat) (name : String) :
    advance registry 2 (queued w key [row use name] []) =
      ⟨w, [], [answer use name], key⟩ := by
  change advance registry (1+1)
    (evaluate w key (bindings use name) (.var (localName use name)) []) = _
  rw [advanced_one (variable_step (lookup use name))]
  rfl

private theorem both (w : World) (key use : Nat) :
    ∃ n, advance registry n (queued w key [row use "left", row (use+2) "right"] []) =
      ⟨w, [], [answer use "left", answer (use+2) "right"], key⟩ := by
  let left := [row use "left"]
  let right := [row (use+2) "right"]
  have done : (advance registry 2 (queued w key left [])).agenda = [] := by
    rw [show left = [row use "left"] from rfl, deliver]
  obtain ⟨n, endState⟩ := append_after (queue_good Caller.nil w key left) (jobs right []) done
    (queue_good Caller.nil _ _ right) 2
  refine ⟨n, ?_⟩
  rw [← queue_append] at endState
  unfold left at endState
  rw [deliver] at endState
  have start : resume (jobs right []) ⟨w, [], [answer use "left"], key⟩ =
      queued w key [row (use+2) "right"] [] := rfl
  rw [start, deliver] at endState
  exact endState

private theorem prepared {p : Program} {s t : State} {w : World} (h : Internal p w s t) :
    ∃ n, advance p n s = t := by
  induction h with
  | here => exact ⟨0, rfl⟩
  | next step _ ih =>
    obtain ⟨n, reached⟩ := ih
    exact ⟨n+1, (advanced_one step n).trans reached⟩

/-- All incoming lexical bindings survive. The failed candidate between
the answers consumes an activation number without becoming a packet. -/
theorem ordered_bindings (use key : Nat) :
    ∃ n, advance registry n (request layout {world with uses := use} key .hit) =
      ⟨{world with uses := use+3}, [], [answer use "left", answer (use+2) "right"], key⟩ := by
  have preserved := (Preserved.refl world).renew use
  obtain ⟨n, ready⟩ := prepared (prepare_call layout registry .hit {world with uses := use} key [])
  obtain ⟨k, finish⟩ := both {world with uses := use+3} key use
  refine ⟨n+(k+2)+1, ?_⟩
  rw [request, advanced_one (start_call (implemented.standard .hit) preserved), advance_add,
      ready, advanced_one (select_rows (implemented.standard .hit) preserved (hit_rows use)),
      advanced_one (queue_step ..)]
  exact finish

/-- Equal visible values cannot be swapped under first-answer demand.
The first packet carries the first activation's own lexical substitution. -/
theorem first_binding (use key : Nat) :
    ∃ n z, Streaming.run registry n
      (PeTTaFirst.entry {world with uses := use} caller (callTerm layout .hit) key) =
        .complete z ∧ z.answers = [answer use "left"] := by
  obtain ⟨n, done⟩ := ordered_bindings use (key+1)
  apply (PeTTaFirst.first_iff ..).mpr
  refine ⟨n, ?_⟩
  change (advance registry n (request layout {world with uses := use} (key+1) .hit)).answers.head? = _
  rw [done]
  rfl

theorem first_excludes_later (use key n : Nat) (z : State)
    (done : Streaming.run registry n
      (PeTTaFirst.entry {world with uses := use} caller (callTerm layout .hit) key) = .complete z) :
    z.answers ≠ [answer (use+2) "right"] := by
  obtain ⟨i, t, earlier, got⟩ := first_binding use key
  obtain ⟨endZ, reachedZ⟩ := (PeTTaFirst.observe_complete ..).mp done
  obtain ⟨endT, reachedT⟩ := (PeTTaFirst.observe_complete ..).mp earlier
  have same : z = t := reachedZ.symm.trans ((advance_stable endZ (i+n) (by omega)).symm.trans
    ((advance_stable endT (i+n) (by omega)).trans reachedT))
  rw [same, got]
  intro equal
  have packets : answer use "left" = answer (use+2) "right" := (List.cons.inj equal).1
  have names : localName use "left" = localName (use+2) "right" :=
    congrArg Prod.fst (List.cons.inj (congrArg Answer.bindings packets)).1
  have impossible := ((ScopedSource.freshName_equal_iff ..).mp names).1
  omega

/-- A written final failure and an omitted row have the same completed
bag after a singleton success. Only the former permits this prefix. -/
theorem empty_branch_is_visible (ρ : Replies Query Atom) (x : Atom) :
    (Code.superpose (.quote x) .empty).eval .written ρ (.more [x]) ∧
      ¬ (Code.quote x).eval .written ρ (.more [x]) := by
  constructor
  · exact Or.inl (Or.inr ⟨[x], [], .inr rfl, .inl rfl, rfl⟩)
  · rintro (bad | bad) <;> cases bad

end RowControls

end Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization
