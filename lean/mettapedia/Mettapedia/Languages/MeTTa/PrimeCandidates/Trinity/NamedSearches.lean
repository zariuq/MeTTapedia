module

public import Mettapedia.Languages.MeTTa.Relay.NamedSearch
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.QueensSourceRequests
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.AllocationSource

/-!
# The written search clauses

Write the patterns and right hand sides with their own names. Keep the
two copies of the countdown producer independent of their users. These
are abstract syntax trees of sorted source clauses, before slot assignment
or choice of traversal order. Tokenization and runtime linking are separate.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.NamedSearches

open Mettapedia.Languages.MeTTa.Relay ScopedSearch
open Kind
open Mettapedia.Algorithms.NQueensSummary

abbrev Text := Phrase String
abbrev Row := Phrase.Row String
abbrev File := Phrase.Definitions String

def int (i : Int) : Text num := .zero (.lit i)

/-- Repeating an action repeats a source clause. -/
def producer (name x : String) (op : Offer) : Row [num] num :=
  Phrase.row (.var x .done) <| match op with
    | .current => .ref x
    | .increment => .two .add (.ref x) (int 1)
    | .earlier => .branch (.two .gt (.ref x) (int 1))
        (.one (.user (.unary name)) (.two .sub (.ref x) (int 1))) .empty

theorem read_producer (name x : String) (op : Offer) :
    (producer name x op).read = some (oneArg (Offer.body name op)) := by
  cases op <;> simp [producer, Phrase.Row.read, Phrase.row, Phrase.Head.locals,
    Phrase.Locals.append, Phrase.Locals.keys, Phrase.Locals.scope, Phrase.read, int,
    Phrase.push, equation, oneArg, Offer.body, number, Phrase.Head.pattern]

theorem read_menu (name x : String) (ops : List Offer) :
    Phrase.compile (ops.map (producer name x)) = some (Offer.code name ops) := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [List.map_cons, Phrase.compile, read_producer, ih]
    rfl

/-- Loading is partial. An unresolved row cannot silently supply an empty
list of choices. -/
def Readable (file : File) : Prop :=
  ∀ {xs s} (name : ScopedSearch.Name xs s), (Phrase.compile (file name)).isSome

def load (file : File) (ok : Readable file) : ScopedSearch.Source :=
  fun name => (Phrase.compile (file name)).get (ok name)

theorem load_eq {file : File} (ok : Readable file) (target : ScopedSearch.Source)
    (accepted : ∀ {xs s} (name : ScopedSearch.Name xs s),
      Phrase.compile (file name) = some (target name)) :
    @load file ok = @target := by
  funext xs s name
  exact Option.some.inj ((Option.some_get (ok name)).trans (accepted name))

namespace Board
open Queens

def safe : List (Row [num,num,stack] flag) :=
  [Phrase.row (.var "q" (.var "d" (.nil .done))) (.zero (.bool true)),
   Phrase.row (.var "q" (.var "d" (.cell "r" "rest" .done)))
    (.branch (.two .or
      (.two .or (.two .eq (.ref "q") (.ref "r"))
        (.two .eq (.ref "q") (.two .add (.ref "r") (.ref "d"))))
      (.two .eq (.ref "q") (.two .sub (.ref "r") (.ref "d"))))
      (.zero (.bool false))
      (.three (.user (.scan "safe")) (.ref "q")
        (.two .add (.ref "d") (int 1)) (.ref "rest")))]

def place (spelling : Spelling) (x : String) : Row [num,num,stack] stack :=
  Phrase.row (.var "k" (.var "n" (.var "qs" .done)))
    (.branch (.two .eq (.ref "k") (int 0)) (.ref "qs")
      (.localValue spelling x (.one (.user (.unary "pick")) (.ref "n"))
        (.branch (.three (.user (.scan "safe")) (.ref x) (int 1) (.ref "qs"))
          (.three (.user (.loop "place" stack))
            (.two .sub (.ref "k") (int 1)) (.ref "n") (.two .cell (.ref x) (.ref "qs")))
          .empty)))

def text (ops : List Offer) (spelling : Spelling) (x : String) : File
  | _, _, .unary "pick" => ops.map (producer "pick" "n")
  | _, _, .scan "safe" => safe
  | _, _, .loop "place" .stack => [place spelling x]
  | _, _, _ => []

theorem read_safe : Phrase.compile safe = some Queens.Source.guardCode := by rfl

theorem read_place (form : Spelling) (x : String)
    (hk : "k" ≠ x) (hn : "n" ≠ x) (hq : "qs" ≠ x) :
    (place form x).read = some (loopArg Queens.Source.placement) := by
  simp [place, Phrase.row, Phrase.Row.read, Phrase.Head.locals, Phrase.Locals.append,
    Phrase.Locals.keys, Phrase.Locals.scope, Phrase.read, Phrase.push, int, hk, hn, hq]
  rfl

/-- Reusing the name of the board as the column changes a typed
occurrence in the guard. The reader does not capture an outer board. -/
theorem wrong_shadow : (place .letForm "qs").read = none := by rfl

theorem read_all (ops : List Offer) (form : Spelling) (x : String)
    (hk : "k" ≠ x) (hn : "n" ≠ x) (hq : "qs" ≠ x)
    {xs s} (name : ScopedSearch.Name xs s) :
    Phrase.compile (text ops form x name) = some (Queens.Source.install (fun _ => []) ops name) := by
  cases name with
  | unary w =>
    by_cases h : w = "pick"
    · subst w
      exact read_menu "pick" "n" ops
    · simp [text, Queens.Source.install, h, Phrase.compile]
  | scan w =>
    by_cases h : w = "safe"
    · subst w
      exact read_safe
    · simp [text, Queens.Source.install, h, Phrase.compile]
  | loop w =>
    by_cases h : w = "place"
    · subst w
      cases s with
      | num | flag => rfl
      | stack =>
        change Phrase.compile [place form x] = _
        rw [Phrase.compile, read_place form x hk hn hq]
        rfl
    · cases s <;> simp [text, Queens.Source.install, h, Phrase.compile]

/-- Evaluate the actual name occurrences at each recursive call,
before any mapping to a numbered slot. -/
def answers (ops : List Offer) (form : Spelling) (name : String)
    (order : Order) (cut : Methods List) (n k : Nat) (xs : Queens.Board) :=
  invoke₃ (Phrase.atDepth (text ops form name) order cut (Queens.Source.depth n k xs))
    Queens.Source.solver k n xs

def work (ops : List Offer) (form : Spelling) (name : String)
    (ok : Readable (text ops form name)) (order : Order) (cut : Methods List)
    (n k : Nat) (xs : Queens.Board) :=
  invoke₃ (stage (load (text ops form name) ok) order cut Queens.Source.query
      (Queens.Source.depth n k xs)) Queens.Source.solver k n xs

variable (ops : List Offer) (form : Spelling) (name : String)
  (hk : "k" ≠ name) (hn : "n" ≠ name) (hq : "qs" ≠ name)

include hk hn hq in
theorem readable : Readable (text ops form name) := by
  intro xs s f
  rw [read_all ops form name hk hn hq]
  rfl

include hk hn hq in
theorem execute (order : Order) (cut : Methods List) (n k : Nat) (xs : Queens.Board) :
    answers ops form name order cut n k xs =
      Queens.Source.answersAt (fun _ => []) ops order cut n k xs := by
  have link := Phrase.linked (text ops form name) _ (read_all ops form name hk hn hq)
    order cut (Queens.Source.depth n k xs)
  unfold answers
  rw [link]
  rfl

include hk hn hq in
theorem tree (ok : Readable (text ops form name)) (order : Order) (cut : Methods List)
    (n k : Nat) (xs : Queens.Board) :
    work ops form name ok order cut n k xs =
      Queens.place (Queens.Source.offers ops order n) k xs := by
  unfold work
  rw [load_eq ok _ (read_all ops form name hk hn hq)]
  exact Queens.Source.suspended_eq _ ops order cut n k xs

include hk hn hq in
theorem answers_with_evidence (order : Order) (cut : Methods List) (n k : Nat)
    (xs : Queens.Board) :
    (Queens.typed (Queens.Source.offers ops order n) k xs).map Sigma.fst =
      answers ops form name order cut n k xs := by
  rw [execute ops form name hk hn hq]
  exact Queens.Source.ordered_evidence _ _ _ _ _ _ _

/-- All sizes, both clause orders. Neither the conclusion nor the proof
assumes a bound on the number of placements in the search tree. -/
theorem square (order : Order) (cut : Methods List) (n : Nat) :
    let boards := answers Queens.Source.written .letForm "q" order cut n n []
    boards.Nodup ∧ ∀ b, b ∈ boards ↔ b ∈ solutions n := by
  dsimp only
  rw [execute _ _ _ (by decide) (by decide) (by decide)]
  exact Queens.Source.square _ _ _ _

theorem at_each_position (order : Order) (cut : Methods List) (n k : Nat)
    (xs : Queens.Board) :
    let result := answers ops .letForm "q" order cut n k xs
    ∃ f : Fin result.length → Sigma (Queens.Route (Queens.Source.offers ops order n) k xs),
      Function.Bijective f ∧ ∀ i, (f i).1 = result.get i := by
  dsimp only
  rw [execute _ _ _ (by decide) (by decide) (by decide)]
  exact Queens.Source.occurrence _ _ _ _ _ _ _

end Board

namespace Budget

def allocate : Row [num,num,num] num :=
  Phrase.row (.var "k" (.var "cap" (.var "used" .done)))
    (.branch (.two .eq (.ref "k") (int 0)) (.ref "used")
      (.localValue .chainForm "amount" (.one (.user (.unary "bid")) (.ref "cap"))
        (.branch (.two .le (.two .add (.ref "used") (.ref "amount")) (.ref "cap"))
          (.three (.user (.loop "allocate" num)) (.two .sub (.ref "k") (int 1))
            (.ref "cap") (.two .add (.ref "used") (.ref "amount"))) .empty)))

def settle : Row [num,num,num] num :=
  Phrase.row (.var "k" (.var "cap" (.var "used" .done)))
    (.branch (.two .eq (.ref "k") (int 0))
      (.branch (.two .le (.ref "used") (.ref "cap")) (.ref "used") .empty)
      (.localValue .letForm "amount" (.one (.user (.unary "bid")) (.ref "cap"))
        (.three (.user (.loop "settle" num)) (.two .sub (.ref "k") (int 1))
          (.ref "cap") (.two .add (.ref "used") (.ref "amount")))))

def text (ops : List Offer) : File
  | _, _, .unary "bid" => ops.map (producer "bid" "cap")
  | _, _, .loop "allocate" .num => [allocate]
  | _, _, .loop "settle" .num => [settle]
  | _, _, _ => []

theorem read_all (ops : List Offer) {xs s} (name : ScopedSearch.Name xs s) :
    Phrase.compile (text ops name) = some (Allocation.install (fun _ => []) ops name) := by
  cases name with
  | unary w =>
    by_cases h : w = "bid"
    · subst w
      exact read_menu "bid" "cap" ops
    · simp [text, Allocation.install, h, Phrase.compile]
  | scan w => rfl
  | loop w =>
    by_cases ha : w = "allocate"
    · subst w; cases s <;> rfl
    by_cases hb : w = "settle"
    · subst w; cases s <;> rfl
    cases s <;> simp [text, Allocation.install, ha, hb, Phrase.compile]

def balances (ops : List Offer) (order : Order) (cut : Methods List)
    (check : Allocation.Check) (n k : Nat) (used : Int) : List Int :=
  invoke₃ (Phrase.atDepth (text ops) order cut (n+k+1))
    (.loop (Allocation.function check) num) k n used

theorem computed (ops : List Offer) (order : Order) (cut : Methods List)
    (check : Allocation.Check) (n k : Nat) (used : Int) :
    balances ops order cut check n k used =
      Allocation.direct (fun _ => []) ops order cut check (n+k+1) n k used := by
  unfold balances
  rw [Phrase.linked (text ops) _ (read_all ops)]
  rfl

/-- Each plan of positions contributes its total, in that exact order.
If two plans end at the same amount, both positions remain. -/
theorem plans (ops : List Offer) (order : Order) (cut : Methods List)
    (check : Allocation.Check) (n k : Nat) (used : Int) (initial : used ≤ n) :
    balances ops order cut check n k used =
      Allocation.Plan.totals (Offer.menu (order.arrange ops) n) n k used := by
  rw [computed]
  cases check with
  | every => exact Allocation.every_balance _ _ _ _ _ _ _ _ (by omega) initial
  | last => exact Allocation.final_balance _ _ _ _ _ _ _ _ (by omega)

theorem same_order (ops : List Offer) (order : Order) (cut : Methods List)
    (n k : Nat) (used : Int) (initial : used ≤ n) :
    balances ops order cut .every n k used = balances ops order cut .last n k used := by
  rw [plans ops order cut .every n k used initial, plans ops order cut .last n k used initial]

end Budget

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.NamedSearches

