module

public import Mettapedia.GSLT.Parsing.ScopedGrammarReservations
public import Mettapedia.GSLT.Parsing.ScopedGrammarDirection
public import Mettapedia.GSLT.Parsing.PrattTransition

/-!
# Latest declaration, then the operand guard

A failed guard on the newest declaration does not resume a search in
older bindings. A blocked key is distinct from an absent key at the
identifier fallback boundary. Every alternative of an admitted bucket
is passed to the existing dispatch and parser-attempt operations in
the original order, with multiplicity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.ScopedGrammar.Latest

open Mettapedia.Machines
open KeyedParserDispatch (Key Request Store)
open ParserAttemptSelection (Trial)

variable {N P T D E K V : Type}

inductive Result (P : Type)
  | missing
  | blocked (b : Bucket P)
  | ready (b : Bucket P)
  deriving DecidableEq, Repr

def eligible (bound : Threshold) : Form → Bool
  | .binder => bound.allows .atom
  | .operator _ p => bound.allows (.operator (.num p))

def latest (bound : Threshold) : List (Bucket P) → Result P
  | [] => .missing
  | head :: _ => if eligible bound head.form then .ready head else .blocked head

/-- The source consults the current definition directly, testing
the strict source precedence in the operator cases. -/
def source (q : Nat) : Option (Bucket P) → Result P
  | none => .missing
  | some b =>
    match b.form with
    | .binder => .ready b
    | .operator _ p => if p < q then .ready b else .blocked b

theorem latest_exact (q : Nat) (xs : List (Bucket P)) :
    latest (request q) xs = source q xs.head? := by
  cases xs with
  | nil => rfl
  | cons b rest =>
    cases h : b.form <;> simp [latest,source,h,eligible,atom,precision]

theorem blocks_older {q p : Nat} {kind : Fixity} (outside : q ≤ p)
    (xs : List P) (tail : List (Bucket P)) :
    latest (request q) (⟨.operator kind p,xs⟩ :: tail) =
      .blocked ⟨.operator kind p,xs⟩ := by
  rw [latest_exact]
  simp [source,Nat.not_lt.mpr outside]

def Result.parsers : Result P → Option (List P)
  | .missing => none
  | .blocked _ => some []
  | .ready b => some b.alternatives

def bucketStore (t : Stacks N P) (q : Nat) : Store N P :=
  fun k => (latest (request q) (t.buckets k)).parsers

def directStore (s : Source N P) (q : Nat) : Store N P :=
  fun k => (source q (s.entries k)).parsers

theorem stores (t : Stacks N P) (q : Nat) :
    bucketStore t q = directStore (expand t.observe) q := by
  funext k
  exact congrArg Result.parsers (latest_exact q (t.buckets k))

variable [DecidableEq N]

def found (s : Machine N P) (q : Nat) (req : Request N) : List P :=
  (ReadOnlyQuery.run (bucketStore s.current q) (KeyedParserDispatch.query req)).answer

def requested (s : Snapshot N P) (q : Nat) (req : Request N) :=
  KeyedParserDispatch.dispatch (directStore s.current q) req

theorem dispatch_exact (s : Machine N P) (q : Nat) (req : Request N) :
    found s q req = requested s.view q req := by
  rw [found,KeyedParserDispatch.query_exact,stores]
  rfl

theorem after_update {g : Limits} {s z : Machine N P} {events : List (Event N P)}
    (success : run g s events = .ok z) (q : Nat) (req : Request N) :
    (reference g s.view events).map (fun current => requested current q req) =
      .ok (found z q req) := by
  rw [← exact_result,success,dispatch_exact]
  rfl

/-- A failed or unavailable attempt is preserved as well as a
successful one. Equality includes the actual sequence of reads. -/
theorem attempts [DecidableEq D] (s : Machine N P) (q : Nat) (req : Request N)
    (store : K → V) (trial : P → ReadOnlyQuery.Program K V (Trial E (Pratt.Reply T D)))
    (merge : D → D → D) :
    ReadOnlyQuery.run store ((Pratt.reduction merge).query trial (found s q req)) =
      ReadOnlyQuery.run store (ReadOnlyQuery.map (Pratt.reduction merge).interpret
        (ParserAttemptSelection.reference trial (requested s.view q req))) := by
  rw [dispatch_exact]
  exact ParserAttemptSelection.Reduction.query_exact ..

/-- The next token and its required precedence can depend on the
current cursor. The same continuation sees the same candidate list,
also at a later iteration of the trailing loop. -/
theorem rounds (s : Machine N P) (q : Pratt.Cursor T → Nat)
    (req : Pratt.Cursor T → Request N)
    (tryAll : Pratt.Cursor T → List P → ReadOnlyQuery.Program K V (Pratt.Round T D E))
    (store : K → V) (limit fuel : Nat) (first : Pratt.Cursor T) :
    ReadOnlyQuery.run store (Pratt.loop
      (fun left => tryAll left (found s (q left) (req left))) limit fuel first) =
    ReadOnlyQuery.run store (Pratt.loop
      (fun left => tryAll left (requested s.view (q left) (req left))) limit fuel first) := by
  apply Pratt.loop_congr
  intro left
  rw [dispatch_exact]

end Mettapedia.GSLT.Parsing.ScopedGrammar.Latest
