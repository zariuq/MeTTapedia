module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealizationDelimiters

/-!
# Local syntax for a PeTTa streaming realization

The answer value is a real PeTTa atom. Each local postcondition can also
inspect the whole packet, including its lexical substitution. A binder
processes each such packet with the actual PeTTa unifier. A mismatch
must implement failure, and interrupted unification cannot be used as a
mismatch. A collection body is checked for every list of allowed packets
and every possible copy supply.

A call uses an ordinary head with quoted operands and any finite number of
selected equation occurrences. Each can have more branches or recursive
calls. We check the syntax resulting from actual selection and renaming at
every activation. No lookup or body check refers to a completed run.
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

universe u

abbrev Allowed := Answer → Prop

structure Layout (Q : Type u) where
  head : Q → String
  env : Q → Subst
  result : Q → Allowed
  inputs : Q → List Atom := fun _ => []

variable {Q : Type u} {L : Layout Q} {p : Program} {base w : World} {P : Equations Q Atom}
  {q : Q} {K : List Frame} {key : Nat} {env : Subst}

def quoted (x : Atom) : Atom := .expression [.symbol "quote", x]

def callTerm (L : Layout Q) (q : Q) : Atom :=
  .expression (.symbol (L.head q) :: (L.inputs q).map quoted)

/-- Ordinary demand executes the quotation. A raw formal receives its
syntax. Both routes apply the caller's lexical substitution. -/
def held (p : Program) (head : String) (env : Subst) : Nat → List Atom → List Atom
  | _, [] => []
  | i, a :: rest =>
    Unifying.resolve env (if Eval.argumentIsRaw p head i then quoted a else a) ::
      held p head env (i+1) rest

/-- The machine resolves the collected values once more immediately
before selecting equations. -/
def supplied (L : Layout Q) (p : Program) (q : Q) : List Atom :=
  (held p (L.head q) (L.env q) 0 (L.inputs q)).map (Unifying.resolve (L.env q))

def pairTerm (x y : Atom) : Atom := .expression [.symbol "superpose", .expression [x,y]]
def letTerm (pattern value body : Atom) : Atom := .expression [.symbol "let", pattern, value, body]
def binder (pattern body : Atom) : Frame := .source (.bind pattern body)

def matchPacket (pat : Atom) (a : Answer) := Unifying.unifyBinding a.bindings pat a.value
def values (xs : List Answer) : List Atom := xs.map Answer.value
def copied (env : Subst) (use : Nat) (xs : List Answer) : Answer :=
  ⟨.expression (Unifying.copies use xs), env⟩

inductive Body (L : Layout Q) : Code Q Atom → Subst → Atom → Allowed → Prop where
  | empty {env : Subst} {post : Allowed} :
      Body L .empty env (.expression [.symbol "empty"]) post
  | quote {env : Subst} {post : Allowed} {x a : Atom}
      (value : Unifying.resolve env a = x) (ok : post ⟨x, env⟩) :
      Body L (.quote x) env (.expression [.symbol "quote", a]) post
  | bound {env : Subst} {post : Allowed} {x : Atom} {v : String}
      (value : Unifying.resolve env (.var v) = x) (ok : post ⟨x, env⟩) :
      Body L (.quote x) env (.var v) post
  | literal {env : Subst} {post : Allowed} {x : String} (ok : post ⟨.symbol x, env⟩) :
      Body L (.quote (.symbol x)) env (.symbol x) post
  | call {q : Q} {post : Allowed}
      (keep : ∀ a, L.result q a → post a) :
      Body L (.call q) (L.env q) (callTerm L q) post
  | both {env : Subst} {post : Allowed} {a b : Code Q Atom} {e f : Atom}
      (left : Body L a env e post) (right : Body L b env f post) :
      Body L (.superpose a b) env (pairTerm e f) post
  | bind {env : Subst} {post offered : Allowed} {a : Code Q Atom} {k : Atom → Code Q Atom}
      {pat e f : Atom}
      (first : Body L a env e offered)
      (decided : ∀ t, offered t → matchPacket pat t ≠ .exhausted)
      (miss : ∀ t, offered t → matchPacket pat t = .clash → k t.value = .empty)
      (next : ∀ t, offered t → ∀ bound, matchPacket pat t = .ok bound →
        Body L (k t.value) bound f post) :
      Body L (.letE a k) env (letTerm pat e f) post
  | once {env : Subst} {post : Allowed} {a : Code Q Atom} {e : Atom}
      (first : Body L a env e post) :
      Body L (.once a) env (firstTerm e) post
  | collect {env : Subst} {post offered : Allowed} {a : Code Q Atom}
      {k : Multiset Atom → Code Q Atom} {pat e f : Atom}
      (first : Body L a env e offered)
      (decided : ∀ xs : List Answer, (∀ t ∈ xs, offered t) → ∀ use,
        matchPacket pat (copied env use xs) ≠ .exhausted)
      (miss : ∀ xs : List Answer, (∀ t ∈ xs, offered t) → ∀ use,
        matchPacket pat (copied env use xs) = .clash → k (values xs) = .empty)
      (next : ∀ xs : List Answer, (∀ t ∈ xs, offered t) → ∀ use bound,
        matchPacket pat (copied env use xs) = .ok bound → Body L (k (values xs)) bound f post) :
      Body L (.collapse a k) env (letTerm pat (collectTerm e) f) post

/-- Shape recognition for the reserved forms. A different arity still
goes through ordinary dispatch if the head is not a primitive. -/
def ordinaryForm : Atom → Bool
  | .expression [.symbol "let", _, _, _]
  | .expression [.symbol "let*", .expression _, _]
  | .expression [.symbol "case", _, .expression _]
  | .expression [.symbol "if", _, _, _]
  | .expression [.symbol "collapse", _]
  | .expression [.symbol "once", _]
  | .expression [.symbol "superpose", .expression _]
  | .expression [.symbol "empty"]
  | .expression [.symbol "quote", _]
  | .expression [.symbol "match", _, _, _] => false
  | _ => true

structure Ordinary (p : Program) (base : World) (head : String) (args : List Atom := []) : Prop where
  pure : Eval.ioHead head = false
  library : StdLib.known head = false
  notRemove : head ≠ "remove-atom"
  notMatch : head ≠ "match"
  present : (Unifying.codeRegistry p base.privateCode).equations.any (·.head == head) = true
  form : ordinaryForm (.expression (.symbol head :: args)) = true

/-- Consecutive nonempty groups of selected rows. Both equal outcomes and
identical equations retain their separate positions. Each singleton checks
the body with its own activated matcher bindings. -/
inductive Branches (L : Layout Q) (post : Allowed) :
    Code Q Atom → List Unifying.Control → Prop where
  | one {c : Code Q Atom} {env : Subst} {e : Atom} (body : Body L c env e post) :
      Branches L post c [.evaluate env e]
  | append {a b : Code Q Atom} {left right : List Unifying.Control}
      (l : Branches L post a left) (r : Branches L post b right) :
      Branches L post (.superpose a b) (left ++ right)

/-- A saturated call can have no matching clauses. In contrast, a written
branch that evaluates to empty still gets an agenda position. Erasing it
can otherwise remove a prefix visible after an earlier packet. -/
inductive Selection (L : Layout Q) (post : Allowed) :
    Code Q Atom → List Unifying.Control → Prop where
  | empty : Selection L post .empty []
  | rows {c : Code Q Atom} {cs : List Unifying.Control} (selected : Branches L post c cs) :
      Selection L post c cs

theorem Selection.single {post : Allowed} {c : Code Q Atom} {e : Atom}
    (body : Body L c env e post) :
    Selection L post c [.evaluate env e] := .rows (.one body)

theorem Branches.nonempty {post : Allowed} {c : Code Q Atom} {cs : List Unifying.Control}
    (rows : Branches L post c cs) : cs ≠ [] := by
  induction rows with
  | one => nofun
  | append _ _ left _ => simp [left]

theorem Selection.no_rows {post : Allowed} {c : Code Q Atom}
    (selected : Selection L post c []) : c = .empty := by
  cases selected with
  | empty => rfl
  | rows branches => exact (branches.nonempty rfl).elim

structure Implements (L : Layout Q) (p : Program) (base : World) (P : Equations Q Atom) : Prop where
  standard : ∀ q, Ordinary p base (L.head q) ((L.inputs q).map quoted)
  dispatch : ∀ q use, ∃ cs used,
    Unifying.application (Unifying.codeRegistry p base.privateCode)
      (Unifying.codeEquations base.state base.privateCode) (L.head q) (supplied L p q) (L.env q) use =
      some (.sequence cs [], used) ∧
    Selection L (L.result q) (P q) cs

/-- The pure fragment can advance the supply while preserving the store,
input, output and private code. The delimiter supply is carried separately. -/
def Preserved (base w : World) : Prop := w = {base with uses := w.uses}

theorem Preserved.refl (w : World) : Preserved w w := rfl

theorem Preserved.code (good : Preserved base w) : w.privateCode = base.privateCode := by
  have h := congrArg World.privateCode (show w = {base with uses := w.uses} from good)
  exact h

theorem Preserved.store (good : Preserved base w) : w.state = base.state := by
  have h := congrArg World.state (show w = {base with uses := w.uses} from good)
  exact h

theorem Preserved.renew (good : Preserved base w) (i : Nat) :
    Preserved base {w with uses := i} := by
  unfold Preserved at good ⊢
  rw [good]

theorem Preserved.update (good : Preserved base w) (extra : Nat) :
    Preserved base {w with uses := w.uses+extra} := good.renew _

def callArgs (L : Layout Q) (q : Q) : Unifying.Control :=
  .arguments (L.env q) (.function (L.head q)) ((L.inputs q).map quoted) [] 0

def readyArgs (L : Layout Q) (p : Program) (q : Q) : Unifying.Control :=
  .arguments (L.env q) (.function (L.head q)) [] (held p (L.head q) (L.env q) 0 (L.inputs q))
    (L.inputs q).length

def selected (env : Subst) (e : Atom) : Unifying.Control :=
  .sequence [.evaluate env e] []

private theorem start_user {head : String} {args : List Atom}
    (ordinary : Ordinary p base head args) (good : Preserved base w) :
    step p (evaluate w key env (.expression (.symbol head :: args)) K) =
      some (beginWith w key (.arguments env (.function head) args [] 0) K) := by
  have present : (Unifying.codeRegistry p w.privateCode).equations.any (·.head == head) = true := by
    rw [good.code]
    exact ordinary.present
  have form := ordinary.form
  simp only [evaluate, beginWith, step, World.configuration, bind]
  split <;> simp_all [ordinaryForm]
  simp only [Unifying.step]
  split <;> simp_all [enqueuePhase, World.fromConfiguration]
  rename_i notHead eq
  exact (notHead head args eq.symm).elim

theorem start_call (ordinary : Ordinary p base (L.head q) ((L.inputs q).map quoted))
    (good : Preserved base w) :
    step p (evaluate w key (L.env q) (callTerm L q) K) = some (beginWith w key (callArgs L q) K) :=
  start_user ordinary good

theorem select_rows (ordinary : Ordinary p base (L.head q) ((L.inputs q).map quoted))
    (good : Preserved base w)
    {cs : List Unifying.Control} {used : Nat}
    (selection : Unifying.application (Unifying.codeRegistry p base.privateCode)
      (Unifying.codeEquations base.state base.privateCode) (L.head q) (supplied L p q) (L.env q) w.uses =
      some (.sequence cs [], used)) :
    step p (beginWith w key (readyArgs L p q) K) =
      some (beginWith {w with uses := w.uses + used} key (.sequence cs []) K) := by
  unfold supplied at selection
  simp [beginWith, readyArgs, step, World.configuration, bind, Unifying.step, ordinary.pure,
    ordinary.library, ordinary.notRemove, ordinary.notMatch, good.code, good.store, selection,
    enqueuePhase, World.fromConfiguration]

theorem select_call (ordinary : Ordinary p base (L.head q) ((L.inputs q).map quoted))
    (good : Preserved base w) {e : Atom} {used : Nat}
    (selection : Unifying.application (Unifying.codeRegistry p base.privateCode)
      (Unifying.codeEquations base.state base.privateCode) (L.head q) (supplied L p q) (L.env q) w.uses =
      some (.sequence [.evaluate env e] [], used)) :
    step p (beginWith w key (readyArgs L p q) K) =
      some (beginWith {w with uses := w.uses + used} key (selected env e) K) :=
  select_rows ordinary good selection

def jobs (cs : List Unifying.Control) (K : List Frame) : List Job :=
  (cs.map fun c => Job.execute ⟨c, K⟩) ++ []

def queued (w : World) (key : Nat) (cs : List Unifying.Control) (K : List Frame) : State :=
  ⟨w, jobs cs K, [], key⟩

theorem queue_step (p : Program) (w : World) (key : Nat) (cs : List Unifying.Control)
    (K : List Frame) :
    step p (beginWith w key (.sequence cs []) K) = some (queued w key cs K) := rfl

theorem queue_good (ok : Caller K) (w : World) (key : Nat) (cs : List Unifying.Control) :
    Regions.WellFormed (queued w key cs K) :=
  Regions.valid_alternatives cs (older := []) (limit := key) ⟨by trivial, by trivial⟩ ok.fits

theorem queue_append (w : World) (key : Nat) (left right : List Unifying.Control) (K : List Frame) :
    queued w key (left ++ right) K = appendJobs (jobs right K) [] (queued w key left K) := by
  simp [queued, jobs, appendJobs]

theorem selected_step (p : Program) (w : World) (key : Nat) (env : Subst) (e : Atom) (K : List Frame) :
    step p (beginWith w key (selected env e) K) = some (evaluate w key env e K) := rfl

theorem match_ok {a : Answer} {pat body : Atom} (hit : matchPacket pat a = .ok env) :
    step p (giveBack w key a (binder pat body :: K)) = some (beginWith w key (selected env body) K) := by
  simp [matchPacket] at hit
  simp [giveBack, binder, beginWith, step, returnAnswer, laterAnswers, bind, World.configuration,
    Unifying.step, Unifying.bindAnswers, hit, enqueuePhase, World.fromConfiguration, selected]

theorem match_miss {a : Answer} {pat body : Atom} (miss : matchPacket pat a = .clash) :
    step p (giveBack w key a (binder pat body :: K)) = some (beginWith w key (.sequence [] []) K) := by
  simp [matchPacket] at miss
  simp [giveBack, binder, beginWith, step, returnAnswer, laterAnswers, bind, World.configuration,
    Unifying.step, Unifying.bindAnswers, miss, enqueuePhase, World.fromConfiguration]


theorem let_step (p : Program) (w : World) (key : Nat) (K : List Frame)
    (env : Subst) (pat e body : Atom) :
    step p (evaluate w key env (letTerm pat e body) K) =
      some (evaluate w key env e (binder pat body :: K)) := rfl

theorem pair_step (p : Program) (w : World) (key : Nat) (K : List Frame)
    (env : Subst) (e f : Atom) :
    step p (evaluate w key env (pairTerm e f) K) =
      some (beginWith w key (.sequence [.evaluate env e, .evaluate env f] []) K) := rfl

theorem pair_enqueue (p : Program) (w : World) (key : Nat) (K : List Frame)
    (env : Subst) (e f : Atom) :
    step p (beginWith w key (.sequence [.evaluate env e, .evaluate env f] []) K) =
      some (appendJobs [.execute ⟨.evaluate env f, K⟩] [] (evaluate w key env e K)) := rfl

theorem quote_step {e x : Atom} (eq : Unifying.resolve env e = x) :
    step p (evaluate w key env (.expression [.symbol "quote", e]) K) =
      some (giveBack w key ⟨x, env⟩ K) := by
  subst x
  rfl

theorem variable_step {v : String} {x : Atom} (eq : Unifying.resolve env (.var v) = x) :
    step p (evaluate w key env (.var v) K) = some (giveBack w key ⟨x, env⟩ K) := by
  subst x
  rfl

theorem literal_step (x : String) :
    step p (evaluate w key env (.symbol x) K) = some (giveBack w key ⟨.symbol x, env⟩ K) := rfl

theorem empty_step (p : Program) (w : World) (key : Nat) (K : List Frame) (env : Subst) :
    step p (evaluate w key env (.expression [.symbol "empty"]) K) =
      some (beginWith w key (.returned []) K) := rfl

theorem empty_finish (p : Program) (w : World) (key : Nat) (K : List Frame) (n : Nat) :
    advance p (n+1) (beginWith w key (.returned []) K) = ⟨w, [], [], key⟩ := by
  exact (advanced_one (t := ⟨w, [], [], key⟩) rfl n).trans (advance_finished ..)

theorem miss_finish (p : Program) (w : World) (key : Nat) (K : List Frame) (n : Nat) :
    advance p (n+1) (beginWith w key (.sequence [] []) K) = ⟨w, [], [], key⟩ := by
  exact (advanced_one (t := ⟨w, [], [], key⟩) rfl n).trans (advance_finished ..)

theorem root_finish (p : Program) (w : World) (key : Nat) (a : Answer) (n : Nat) :
    advance p (n+1) (giveBack w key a []) = ⟨w, [], [a], key⟩ := by
  exact (advanced_one (t := ⟨w, [], [a], key⟩) rfl n).trans (advance_finished ..)

end Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization
