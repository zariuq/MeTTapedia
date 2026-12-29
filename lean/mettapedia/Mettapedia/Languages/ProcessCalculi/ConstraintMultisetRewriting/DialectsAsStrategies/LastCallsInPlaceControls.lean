module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.CallsAsFunctionsControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.LastCallsInPlace

/-!
# Controls for last calls that fill places

Named programs for `LastCallsInPlace`, over the terms of `CallsAsFunctionsControls`. The turns are proved
for all inputs; the kernel runs the search, and what a machine writes, on some.

## Inside

* **`positives_in_place`**: `positives([X|Xs], S) :- ( 0 < X -> S = [X|Ys] ; S = Ys ), positives(Xs, Ys).`
  For every list of numbers the loop writes the list of the positive ones, each cell once, and this is
  what the evaluation with calls that return finds. Where a number is not positive, nothing is written,
  and the place is handed on.
* `partition_turn`, `partition_once`: `partition/4` has two results. In each turn one of them gets a cell,
  and the place of the other is handed on. The turn passes a cut, or takes the last clause.
* **`grow_in_place`**: `grow(N, [N|T]) :- M is N - 1, grow(M, T).` The list is made from its first element
  to its last, for every `N`.
* `append_turn`: the elements of the lists may be anything, unbound variables, too.
* `wraps`: `p(X, S) :- q(X, Y), S = [X|Y].` The equation may be made before the call.

## Just outside

Each time a machine that jumps all the same is wrong, and one condition of the theory excludes it. The
answers of the search were compared with those of SWI-Prolog.

* `looks_at_the_result`: the clause looks at the result after the call. It makes no turn.
* `results_are_compared`: two results of the call have to be the same. The clause makes no turn. If the
  two get the same place, it is written twice.
* `result_at_two_places`: `[S|S]`. One of the two places stays open (`Once`).
* `place_for_two_calls`: the result of one call is given to another one. The last call may not be made as
  if nothing were known of it (`Asks`).
* `jumps_too_early`: a later clause could still answer if the last call fails.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl.PlaceControls

open FunctionControls
open Mettapedia.GSLT.Examples.DefunctionalizedEquationBodies (Tm Tp Op)
open Mettapedia.GSLT.LanguageDef.CompiledTwoSidedHeadProgram
open Mettapedia.Machines.StructuresWithPlaces (Making Structure Once Run Reads Site Cell)
open Mettapedia.Logic.LP hiding Atom
open Search.Commitment (Demand)

local infixr:45 " ,, " => Goal.conj

/-! ## Terms and structures -/

abbrev atomT (s : String) : Term terms := .const (.inl s)

abbrev numT (z : ℤ) : Term terms := .const (.inr z)

def pairT (a b : Term terms) : Term terms := .app () ![a, b]

/-- A list of terms. -/
def listT (l : List (Term terms)) : Term terms := l.foldr pairT (atomT "[]")

theorem pairT_inj {a b a' b' : Term terms} (same : pairT a b = pairT a' b') : a = a' ∧ b = b' := by
  have parts := eq_of_heq (Term.app.inj same).2
  exact ⟨congrFun parts (0 : Fin 2), congrFun parts (1 : Fin 2)⟩

/-- What holds of the two parts of a pair holds of the parts. -/
theorem both_parts {Q : Fin 2 → Prop} (first : Q 0) (second : Q 1) : ∀ i, Q i
  | 0 => first
  | 1 => second

theorem inst_pair {k : ℕ} (f : Fin k → Term terms) (a b : Tp k) : instantiate f (ofTree (.pair a b)) =
    pairT (instantiate f (ofTree a)) (instantiate f (ofTree b)) :=
  congrArg (Term.app (σ := terms) ()) (funext (both_parts rfl rfl))

/-- Structures of these terms. -/
abbrev Made (P : Type) := Structure (termMaking terms) P

def pairS {P : Type} (a b : Made P) : Made P := .made () ![a, b]

theorem pairS_into {P Q : Type} (a b : Made P) (g : P → Made Q) :
    (pairS a b).into g = pairS (a.into g) (b.into g) :=
  congrArg (Structure.made (M := termMaking terms) ()) (funext (both_parts rfl rfl))

theorem pairS_fill {P : Type} (a b : Made P) (y : P → Term terms) :
    (pairS a b).fill y = pairT (a.fill y) (b.fill y) :=
  congrArg (Term.app (σ := terms) ()) (funext (both_parts rfl rfl))

/-- The structure that a tree with slots is. -/
def structureOf {k : ℕ} {P : Type} (sees : Fin k → Made P) : Tp k → Made P
  | .slot i => sees i
  | .atom s => .value (atomT s)
  | .num z => .value (numT z)
  | .pair a b => pairS (structureOf sees a) (structureOf sees b)

/-- The templates of these programs are structures. -/
def lay : Layout inTerms (termMaking terms) where
  of t sees := patternStructure sees t
  fill_of t sees y := patternStructure_fill sees y t

theorem lay_of {k : ℕ} {P : Type} (sees : Fin k → Made P) (t : Tp k) :
    lay.of (ofTree t) sees = structureOf sees t := by
  induction t with
  | slot i => rfl
  | atom s => rfl
  | num z => rfl
  | pair a b left right =>
      exact congrArg (Structure.made (M := termMaking terms) ()) (funext (both_parts left right))

/-- A pair in the head is a pair around the places of the last call, if its parts are. -/
theorem lay_pair {k p : ℕ} {sees : Fin k → Made (Fin k)} {places : Fin p → Fin k} {a b : Tp k}
    {a' b' : Made (Fin p)} (left : lay.of (ofTree a) sees = a'.into fun j => .place (places j))
    (right : lay.of (ofTree b) sees = b'.into fun j => .place (places j)) :
    lay.of (ofTree (.pair a b)) sees = (pairS a' b').into fun j => .place (places j) := by
  rw [lay_of] at left right
  rw [lay_of, pairS_into, ← left, ← right]
  rfl

/-! ## Programs -/

abbrev errors (P : Clauses) : Errors (Term terms) (Subst terms × ℕ) Name Op Err :=
  termErrors arithmetic (unknown P [])

/-- All clauses of a procedure are tried. -/
abbrev allTried (P : Clauses) (Ω : Type) : ClausesTried Name Ω inTerms where
  now rel _ rules := rules = rulesOf P rel

section Numbers

variable {P : Clauses} {Ω : Type} {D : Set Ω} {k : ℕ} {env : Knowledge Ω (Term terms) k} {a b : Tp k}
  {x y : ℤ}

/-- Two arguments that are known to be two numbers. -/
theorem two_numbers (left : ∀ ω ∈ D, ∀ f, Fits env ω f → instantiate f (ofTree a) = numT x)
    (right : ∀ ω ∈ D, ∀ f, Fits env ω f → instantiate f (ofTree b) = numT y) :
    Possible inTerms D env.leeway [ofTree a, ofTree b] ⊆
      allValues (k := 0) inTerms [.const (.inr x), .const (.inr y)] := by
  rintro _ ⟨ω, inside, f, ⟨fits, -⟩, rfl⟩
  refine ⟨Fin.elim0, ?_⟩
  have value : ∀ f', Fits env ω f' → valuesAt inTerms [ofTree a, ofTree b] f' = [numT x, numT y] :=
    fun f' fits' => by
      change [instantiate f' (ofTree a), instantiate f' (ofTree b)] = _
      rw [left ω inside f' fits', right ω inside f' fits']
  ext l
  constructor
  · rintro rfl
    exact ⟨f, ⟨fits, fits⟩, value f fits⟩
  · rintro ⟨f', ⟨-, fits'⟩, rfl⟩
    exact value f' fits'

/-- **A comparison of two known numbers is decided.** -/
theorem less_decided (left : ∀ ω ∈ D, ∀ f, Fits env ω f → instantiate f (ofTree a) = numT x)
    (right : ∀ ω ∈ D, ∀ f, Fits env ω f → instantiate f (ofTree b) = numT y) :
    Decides inTerms (errors P) .lt (Possible inTerms D env.leeway [ofTree a, ofTree b])
      (decide (x < y)) := by
  have all : Decides inTerms (errors P) .lt
      (allValues (k := 0) inTerms [.const (.inr x), .const (.inr y)]) (decide (x < y)) :=
    decides_terms fun _ => ⟨rfl, Option.some_inj⟩
  exact fun args σ among => all args σ (among.larger (two_numbers left right))

/-- **A difference of two known numbers has a value.** -/
theorem minus_computed (left : ∀ ω ∈ D, ∀ f, Fits env ω f → instantiate f (ofTree a) = numT x)
    (right : ∀ ω ∈ D, ∀ f, Fits env ω f → instantiate f (ofTree b) = numT y) :
    ∃ g, Computes inTerms (errors P) .sub (Possible inTerms D env.leeway [ofTree a, ofTree b]) g ∧
      g [numT x, numT y] = numT (x - y) := by
  let numbers : List (HeadPattern terms (Fin 0)) := [.const (.inr x), .const (.inr y)]
  let result : HeadPattern terms (Fin 0) := .const (.inr (x - y))
  obtain ⟨g, computes, value⟩ : ∃ g, Computes inTerms (errors P) .sub (allValues inTerms numbers) g ∧
      ∀ ω : Fin 0 → Term terms, g (numbers.map (instantiate ω)) = instantiate ω result :=
    computes_terms arithmetic_blind fun _ => ⟨rfl, rfl⟩
  exact ⟨g, fun args σ among => computes args σ (among.larger (two_numbers left right)),
    value Fin.elim0⟩

end Numbers

/-! ## The positive ones of a list -/

/-- `positives([], []).`
`positives([X|Xs], S) :- ( 0 < X -> S = [X|Ys] ; S = Ys ), positives(Xs, Ys).` -/
def positives : Clauses :=
  [clause .p 0 [nil, nil],
    clause .p 4 [cons (.slot 0) (.slot 1), .slot 2]
      (.ifThenElse (less (.num 0) (.slot 0)) (same (.slot 2) (cons (.slot 0) (.slot 3)))
        (same (.slot 2) (.slot 3)) ,, call .p [.slot 1, .slot 3])]

section Positives

variable {Ω : Type} {D : Set Ω} {d : Demand}

/-- What is known of `X`, `Xs`, `S` and `Ys` when the clause is entered. -/
def entered (x : Term terms) (t : Ω → Term terms) (ω : Ω) : Fin 4 → Made (Fin 4) :=
  ![.value x, .value (t ω), .place 2, .place 3]

/-- What `S` is made of. -/
def right (z : ℤ) : Tp 4 := if 0 < z then cons (.slot 0) (.slot 3) else .slot 3

/-- What is known at the last call. -/
def atLast (z : ℤ) (t : Ω → Term terms) (ω : Ω) (i : Fin 4) : Made (Fin 4) :=
  (entered (numT z) t ω i).into
    (putAt (2 : Fin 4) (lay.of (ofTree (right z)) (entered (numT z) t ω)))

/-- **What the jump writes**: `[X|Ys]`, with a place for `Ys`, or nothing. -/
def keep (z : ℤ) : Made (Fin 1) := if 0 < z then pairS (.value (numT z)) (.place 0) else .place 0

theorem positives_enters (z : ℤ) (t : Ω → Term terms) :
    Enters inTerms D [some fun ω => pairT (numT z) (t ω), none]
      [ofTree (k := 4) (cons (.slot 0) (.slot 1)), ofTree (.slot 2)]
        (.seen (atomT "[]") (entered (numT z) t)) := by
  refine enters_seen (fun ω _ y => ?_) fun ω _ f meets i => ?_
  · refine .cons (fun x same => ?_) (.cons nofun .nil)
    obtain rfl := Option.some.inj same
    exact inst_pair ..
  · obtain ⟨one, two⟩ := pairT_inj ((inst_pair f (.slot 0) (.slot 1)).symm.trans
      ((List.forall₂_cons.mp meets).1 _ rfl))
    match i with
    | 0 => exact one
    | 1 => exact two
    | 2 => rfl
    | 3 => rfl

/-- **The goals of the clause come to its last call**, whatever `X` is, and whatever else the program
has. -/
theorem positives_leads {P : Clauses} {tries : ClausesTried Name Ω inTerms} (z : ℤ)
    (t : Ω → Term terms) :
    ∃ m n, Leads inTerms D (errors P) tries d
      (.atom (.call .p [ofTree (.slot 1), ofTree (.slot 3)]) .nil) (.seen (atomT "[]") (atLast z t))
        m n false (.ifThenElse
          (.atom (.op (.test .lt [ofTree (.num 0), ofTree (.slot 0)])) .nil)
          (.atom (.op (.unify (ofTree (.slot 2)) (ofTree (cons (.slot 0) (.slot 3))))) .nil)
          (.atom (.op (.unify (ofTree (.slot 2)) (ofTree (.slot 3)))) .nil)
          (.atom (.call .p [ofTree (.slot 1), ofTree (.slot 3)]) .nil))
        (.seen (atomT "[]") (entered (numT z) t)) false := by
  have tested := less_decided (P := P) (D := D) (a := .num 0) (b := .slot 0) (x := 0) (y := z)
    (env := .seen (atomT "[]") (entered (numT z) t)) (fun _ _ _ _ => rfl) (by
      rintro ω - _ ⟨y, rfl⟩
      rfl)
  have step : Performs inTerms D (errors P) (.seen (atomT "[]") (entered (numT z) t))
      (.unify (ofTree (.slot 2)) (ofTree (right z))) (some (.seen (atomT "[]") (atLast z t))) := by
    refine lay.equation (q := 2) (fun _ _ => rfl) fun ω _ e member => ?_
    rw [lay_of] at member
    by_cases positive : 0 < z
    · simp only [right, positive, ite_true] at member
      obtain rfl := List.mem_singleton.mp (show e ∈ [([1], (3 : Fin 4))] from member)
      decide
    · simp only [right, positive, ite_false] at member
      obtain rfl := List.mem_singleton.mp (show e ∈ [([], (3 : Fin 4))] from member)
      decide
  by_cases positive : 0 < z
  · rw [decide_eq_true positive] at tested
    simp only [right, positive, ite_true] at step
    exact ⟨_, _, .thenBranch (.goal (.holds tested) .done) (.goal step .here)⟩
  · rw [decide_eq_false positive] at tested
    simp only [right, positive, ite_false] at step
    exact ⟨_, _, .elseBranch (d' := .first) (.goalFails (.fails tested)) (.goal step .here)⟩

/-- **One turn**: the call for `[X|Xs]` comes to the call for `Xs`, and nothing is left waiting. This is
so in every program that has these clauses. -/
theorem positives_turn {P : Clauses} {tries : ClausesTried Name Ω inTerms} (z : ℤ)
    (t : Ω → Term terms) :
    ∃ m n, Turns inTerms D (errors P) tries d .p [some t, none] m n false
      (rulesOf positives .p) [some fun ω => pairT (numT z) (t ω), none]
        (valuesFrom (atomT "[]") [some t, none] fun ω =>
          [pairS (.value (numT z)) (.value (t ω)), keep z]) := by
  have outputs : ∀ ω ∈ D, outputsOf [some t, none]
      ([ofTree (k := 4) (.slot 1), ofTree (.slot 3)].map fun s => lay.of s (atLast z t ω)) =
        List.ofFn fun j : Fin 1 => (.place (![(3 : Fin 4)] j) : Made (Fin 4)) := fun _ _ => rfl
  obtain ⟨m, n, leads⟩ := positives_leads (D := D) (d := d) (P := P) (tries := tries) z t
  suffices turn : ∃ m n b, Turns inTerms D (errors P) tries d .p [some t, none] m n b
      (rulesOf positives .p) [some fun ω => pairT (numT z) (t ω), none]
        (valuesFrom (atomT "[]") [some t, none] fun ω =>
          [pairS (.value (numT z)) (.value (t ω)), keep z]) ∧ b = false by
    obtain ⟨m, n, _, turn, rfl⟩ := turn
    exact ⟨m, n, turn⟩
  refine ⟨_, _, _, .misses (fun ω _ f meets => ?_) (.jumpOnly (positives_enters z t) leads .noClause
    (lay.asks (places := ![(3 : Fin 4)]) (fun i j _ => Subsingleton.elim i j) (fun ω _ y => ?_) outputs)
      (lay.madeOf (places := ![(3 : Fin 4)]) outputs fun ω _ => ?_)), rfl⟩
  · cases (List.forall₂_cons.mp meets).1 _ rfl
  · refine .cons (fun x same => ?_) (.cons nofun .nil)
    obtain rfl := Option.some.inj same
    rfl
  · have head : lay.of (ofTree (cons (.slot 0) (.slot 1))) (atLast z t ω) =
        (pairS (.value (numT z)) (.value (t ω)) : Made (Fin 1)).into
          fun j => .place (![(3 : Fin 4)] j) := by
      rw [lay_of, pairS_into]
      rfl
    have result : lay.of (ofTree (.slot 2)) (atLast z t ω) =
        (keep z).into fun j => .place (![(3 : Fin 4)] j) := by
      by_cases positive : 0 < z
      · simp only [keep, positive, ite_true, pairS_into]
        rw [lay_of]
        change lay.of (ofTree (right z)) (entered (numT z) t ω) = _
        rw [lay_of]
        simp only [right, positive, ite_true]
        rfl
      · simp only [keep, positive, ite_false]
        rw [lay_of]
        change lay.of (ofTree (right z)) (entered (numT z) t ω) = _
        rw [lay_of]
        simp only [right, positive, ite_false]
        rfl
    exact List.cons_eq_cons.mpr ⟨head, List.cons_eq_cons.mpr ⟨result, rfl⟩⟩

/-- The positive numbers of a list, and then `last`. -/
def chosen (zs : List ℤ) (last : Term terms) : Term terms :=
  ((zs.filter (0 < ·)).map numT).foldr pairT last

theorem keep_fill (z : ℤ) (zs : List ℤ) (last : Term terms) :
    (keep z).fill (fun _ => chosen zs last) = chosen (z :: zs) last := by
  by_cases positive : 0 < z
  · simp only [keep, positive, ite_true, pairS_fill, chosen, List.filter_cons, decide_true,
      List.map_cons, List.foldr_cons]
    rfl
  · simp only [keep, positive, ite_false, chosen, List.filter_cons, decide_false, Bool.false_eq_true]
    rfl

theorem keep_once (z : ℤ) : Once fun _ : Fin 1 => keep z := by
  by_cases positive : 0 < z
  · simp only [keep, positive, ite_true]
    exact List.nodup_singleton (0 : Fin 1)
  · simp only [keep, positive, ite_false]
    exact List.nodup_singleton (0 : Fin 1)

/-- **The loop runs through the list**, whatever it has made before. -/
theorem positives_loops {rules₀ : List Piece} {as₀ : Pattern Ω (Term terms)} {ω : Ω} {p₀ : ℕ}
    (zs : List ℤ) {m n : ℕ} {b : Bool} {K : Ω → List (Term terms) → List (Term terms)}
    {run : Run (termMaking terms) p₀ 1}
    (loops : LoopsInPlace inTerms D (errors positives) (allTried positives Ω) (termMaking terms) d rules₀
      as₀ ω m n b (rulesOf positives .p) [some fun _ => listT (zs.map numT), none] K run) :
    ∃ m' n' b' K', ∃ run' : Run (termMaking terms) p₀ 1,
      LoopsInPlace inTerms D (errors positives) (allTried positives Ω) (termMaking terms) d rules₀ as₀ ω
        m' n' b' (rulesOf positives .p) [some fun _ => listT [], none] K' run' ∧
          ∀ y, run'.value y = run.value fun _ => chosen zs (y 0) := by
  induction zs generalizing m n b K run with
  | nil =>
      exact ⟨m, n, b, K, run, loops, fun y => congrArg run.value (funext fun j => by
        rw [Subsingleton.elim j 0]
        rfl)⟩
  | cons z zs ih =>
      obtain ⟨m', n', turn⟩ := positives_turn (D := D) (d := d) (P := positives)
        (tries := allTried positives Ω) z fun _ : Ω => listT (zs.map numT)
      obtain ⟨m₂, n₂, b₂, K₂, run₂, loops₂, value⟩ := ih (.turn (made := fun _ : Fin 1 => keep z) loops
        turn rfl rfl (builds_heads rfl) (keep_once z))
      refine ⟨m₂, n₂, b₂, K₂, run₂, loops₂, fun y => (value y).trans ?_⟩
      exact congrArg run.value (funext fun _ => keep_fill z zs (y 0))

/-- The call for the empty list returns at once. -/
theorem positives_end : Evaluates inTerms D (errors positives) (allTried positives Ω) true 4 0 true
    (.clauses .only (rulesOf positives .p) [some fun _ => listT [], none]
      (some [fun _ => listT [], fun _ => listT []])) := by
  have enters : Enters inTerms D [some fun _ => listT [], none] [ofTree (k := 0) nil, ofTree nil]
      (.of Fin.elim0) := fun ω _ f => by
    refine ⟨fun _ => .cons (fun x same => ?_) (.cons nofun .nil), fun _ => fits_of.mpr fun i => i.elim0⟩
    obtain rfl := Option.some.inj same
    rfl
  have yields : Yields inTerms D (.of Fin.elim0) [ofTree (k := 0) nil, ofTree nil]
      [fun _ => listT [], fun _ => listT []] := fun _ _ _ _ => rfl
  have later : Evaluates inTerms D (errors positives) (allTried positives Ω) false 2 0 false
      (.clauses .only (rulesOf positives .p).tail [some fun _ => listT [], none] none) :=
    .misses (fun ω _ f meets => by cases (List.forall₂_cons.mp meets).1 _ rfl) .noClause
  exact Evaluates.returnsOnly (rule := ⟨0, [ofTree nil, ofTree nil], .nil⟩) enters .done yields later

/-- **For every list of numbers the loop writes the positive ones.** What stands at the place of the
result is the list that the evaluation with calls that return finds, nothing else can be read there, and
no place was written twice. -/
theorem positives_in_place (zs : List ℤ) (ω : Ω) : ∃ run : Run (termMaking terms) 1 1,
    (∀ x, Reads (run.site.finish fun _ => listT []).written [0] x ↔ x = chosen zs (listT [])) ∧
      ((run.site.finish fun _ => listT []).written.map Prod.fst).Nodup ∧
        ∃ m n b out, Evaluates inTerms Set.univ (errors positives) (allTried positives Ω) true m n b
            (.clauses .only (rulesOf positives .p) [some fun _ => listT (zs.map numT), none]
              (some out)) ∧
          outputsOf [some fun _ : Ω => listT (zs.map numT), none] (out.map fun x => x ω) =
            [chosen zs (listT [])] := by
  obtain ⟨m, n, b, K, run, loops, value⟩ := positives_loops (D := Set.univ) (d := .only) (ω := ω)
    (p₀ := 1) zs .start
  obtain ⟨out, ⟨m₂, b₂, -, -, eval⟩, results, reads, once⟩ := loops.returns
    (fun _ _ => atomT "[]") (Set.mem_univ ω) positives_end (y := fun _ => listT []) rfl
  have whole : run.value (fun _ => listT []) 0 = chosen zs (listT []) := congrFun (value _) 0
  exact ⟨run, fun x => (reads 0 x).trans (iff_of_eq (congrArg (x = ·) whole)), once, _, _, _, out, eval,
    results.trans (congrArg (fun y => [y]) whole)⟩

/-- For `[3, -1, 2]` five cells are written: `[3|[2|[]]]`. For `-1` nothing is. -/
theorem positives_written : (((((Run.start : Run (termMaking terms) 1 1).jump fun _ => keep 3).jump
    fun _ => keep (-1)).jump fun _ => keep 2).site.finish fun _ => listT []).written =
      [([0], .shape ()), ([0, 0], .value (numT 3)), ([0, 1], .shape ()), ([0, 1, 0], .value (numT 2)),
        ([0, 1, 1], .value (atomT "[]"))] := rfl

/-- Prolog's search answers the same. -/
theorem positives_in_the_search : shows (termStore (σ := terms) id arithmetic) (fixed positives)
    (ask 1 (call .p [cons (.num 3) (cons (.num (-1)) (cons (.num 2) nil)), .slot 0])) 40 =
      ([[.pair (.num 3) (.pair (.num 2) (.atom "[]"))]], true, none) := by
  rw [← kernelStore_is]
  decide +kernel

end Positives

/-! ## Two results -/

section Partition

variable {Ω : Type} {D : Set Ω} {d : Demand}

/-- What is known of the five variables of a clause of `partition/4` when it is entered. -/
def parting (x p : Term terms) (t : Ω → Term terms) (ω : Ω) : Fin 5 → Made (Fin 5) :=
  ![.value x, .value (t ω), .value p, .place 3, .place 4]

/-- **What the jump writes for the smaller ones and for the others**: one of the two gets a cell, and the
other one's place is handed on. -/
def low (x p : ℤ) : Made (Fin 2) := if x < p then pairS (.value (numT x)) (.place 0) else .place 0

def high (x p : ℤ) : Made (Fin 2) := if x < p then .place 1 else pairS (.value (numT x)) (.place 1)

/-- **One turn of `partition/4`**, whichever clause it takes. If `X < P`, a cut makes sure that no other
clause can answer; if not, the clause is the last. -/
theorem partition_turn (x p : ℤ) (t : Ω → Term terms) :
    ∃ m n b, Turns inTerms D (errors partitions) (allTried partitions Ω) d .partition
      [some t, some fun _ => numT p, none, none] m n b (rulesOf partitions .partition)
        [some fun ω => pairT (numT x) (t ω), some fun _ => numT p, none, none]
          (valuesFrom (atomT "[]") [some t, some fun _ => numT p, none, none] fun ω =>
            [pairS (.value (numT x)) (.value (t ω)), .value (numT p), low x p, high x p]) := by
  have entersLow : Enters inTerms D [some fun ω => pairT (numT x) (t ω), some fun _ => numT p, none, none]
      [ofTree (k := 5) (cons (.slot 0) (.slot 1)), ofTree (.slot 2), ofTree (cons (.slot 0) (.slot 3)),
        ofTree (.slot 4)] (.seen (atomT "[]") (parting (numT x) (numT p) t)) := by
    refine enters_seen (fun ω _ y => ?_) fun ω _ f meets i => ?_
    · refine .cons (fun u same => ?_) (.cons (fun u same => ?_) (.cons nofun (.cons nofun .nil)))
      · obtain rfl := Option.some.inj same
        exact inst_pair ..
      · obtain rfl := Option.some.inj same
        rfl
    · obtain ⟨first, rest⟩ := List.forall₂_cons.mp meets
      obtain ⟨one, two⟩ := pairT_inj ((inst_pair f (.slot 0) (.slot 1)).symm.trans (first _ rfl))
      have three := (List.forall₂_cons.mp rest).1 _ rfl
      match i with
      | 0 => exact one
      | 1 => exact two
      | 2 => exact three
      | 3 => rfl
      | 4 => rfl
  have entersHigh : Enters inTerms D [some fun ω => pairT (numT x) (t ω), some fun _ => numT p, none, none]
      [ofTree (k := 5) (cons (.slot 0) (.slot 1)), ofTree (.slot 2), ofTree (.slot 3),
        ofTree (cons (.slot 0) (.slot 4))] (.seen (atomT "[]") (parting (numT x) (numT p) t)) := by
    refine enters_seen (fun ω _ y => ?_) fun ω _ f meets i => ?_
    · refine .cons (fun u same => ?_) (.cons (fun u same => ?_) (.cons nofun (.cons nofun .nil)))
      · obtain rfl := Option.some.inj same
        exact inst_pair ..
      · obtain rfl := Option.some.inj same
        rfl
    · obtain ⟨first, rest⟩ := List.forall₂_cons.mp meets
      obtain ⟨one, two⟩ := pairT_inj ((inst_pair f (.slot 0) (.slot 1)).symm.trans (first _ rfl))
      have three := (List.forall₂_cons.mp rest).1 _ rfl
      match i with
      | 0 => exact one
      | 1 => exact two
      | 2 => exact three
      | 3 => rfl
      | 4 => rfl
  have tested := less_decided (P := partitions) (D := D) (a := .slot 0) (b := .slot 2) (x := x) (y := p)
    (env := .seen (atomT "[]") (parting (numT x) (numT p) t))
    (by
      rintro ω - _ ⟨y, rfl⟩
      rfl)
    (by
      rintro ω - _ ⟨y, rfl⟩
      rfl)
  have injective : Function.Injective ![(3 : Fin 5), 4] := by decide
  have outputs : ∀ ω ∈ D, outputsOf [some t, some fun _ => numT p, none, none]
      ([ofTree (k := 5) (.slot 1), ofTree (.slot 2), ofTree (.slot 3), ofTree (.slot 4)].map fun s =>
        lay.of s (parting (numT x) (numT p) t ω)) =
          List.ofFn fun j : Fin 2 => (.place (![(3 : Fin 5), 4] j) : Made (Fin 5)) := fun _ _ => rfl
  have inputs : ∀ ω ∈ D, ∀ y : Fin 5 → Term terms, Meets [some t, some fun _ => numT p, none, none] ω
      (valuesAt inTerms [ofTree (k := 5) (.slot 1), ofTree (.slot 2), ofTree (.slot 3), ofTree (.slot 4)]
        fun i => (parting (numT x) (numT p) t ω i).fill y) := by
    intro ω _ y
    refine .cons (fun u same => ?_) (.cons (fun u same => ?_) (.cons nofun (.cons nofun .nil)))
    · obtain rfl := Option.some.inj same
      rfl
    · obtain rfl := Option.some.inj same
      rfl
  have first : ∀ {K : Ω → List (Term terms) → List (Term terms)} {rest : List Piece} {m n : ℕ} {b : Bool},
      Turns inTerms D (errors partitions) (allTried partitions Ω) d .partition
        [some t, some fun _ => numT p, none, none] m n b rest
          [some fun ω => pairT (numT x) (t ω), some fun _ => numT p, none, none] K →
        Turns inTerms D (errors partitions) (allTried partitions Ω) d .partition
          [some t, some fun _ => numT p, none, none] (m + 1) n b
            (⟨1, [ofTree nil, ofTree (.slot 0), ofTree nil, ofTree nil], .nil⟩ :: rest)
              [some fun ω => pairT (numT x) (t ω), some fun _ => numT p, none, none] K :=
    fun turn => .misses (fun ω _ f meets => by cases (List.forall₂_cons.mp meets).1 _ rfl) turn
  by_cases smaller : x < p
  · rw [decide_eq_true smaller] at tested
    refine ⟨_, _, _, first (.jump (d := d) entersLow (.goal (.holds tested) (.cut .here))
      (lay.asks (places := ![3, 4]) injective inputs outputs)
        (lay.madeOf (places := ![3, 4]) outputs fun ω _ => ?_))⟩
    simp only [low, high, smaller, ite_true]
    exact List.cons_eq_cons.mpr ⟨lay_pair rfl rfl, List.cons_eq_cons.mpr ⟨rfl,
      List.cons_eq_cons.mpr ⟨lay_pair rfl rfl, rfl⟩⟩⟩
  · rw [decide_eq_false smaller] at tested
    refine ⟨_, _, _, first (.nextClause (d := d) entersLow (.goalFails (.fails tested))
      (.jumpOnly (d := d) entersHigh .here .noClause
        (lay.asks (places := ![3, 4]) injective inputs outputs)
          (lay.madeOf (places := ![3, 4]) outputs fun ω _ => ?_)))⟩
    simp only [low, high, smaller, ite_false]
    exact List.cons_eq_cons.mpr ⟨lay_pair rfl rfl, List.cons_eq_cons.mpr ⟨rfl,
      List.cons_eq_cons.mpr ⟨rfl, List.cons_eq_cons.mpr ⟨lay_pair rfl rfl, rfl⟩⟩⟩⟩

/-- **Each of the two results stands at one place.** -/
theorem partition_once (x p : ℤ) : Once ![low x p, high x p] := by
  by_cases smaller : x < p
  · simp only [low, high, smaller, ite_true]
    exact (by decide : List.Nodup [(0 : Fin 2), 1])
  · simp only [low, high, smaller, ite_false]
    exact (by decide : List.Nodup [(0 : Fin 2), 1])

/-- The three turns for `partition([3, 1, 4], 3, S, B)`. -/
def parted : Run (termMaking terms) 2 2 :=
  .jump (.jump (.jump .start ![low 3 3, high 3 3]) ![low 1 3, high 1 3]) ![low 4 3, high 4 3]

/-- `partition([3, 1, 4], 3, S, B)`: `S = [1]`, `B = [3, 4]`. The cells of the two results are written in
the order in which the elements come, and each result keeps its own place. -/
theorem partition_written : (parted.site.finish fun _ => listT []).written =
      [([1], .shape ()), ([1, 0], .value (numT 3)), ([0], .shape ()), ([0, 0], .value (numT 1)),
        ([1, 1], .shape ()), ([1, 1, 0], .value (numT 4)), ([0, 1], .value (atomT "[]")),
          ([1, 1, 1], .value (atomT "[]"))] ∧
    parted.value (fun _ => listT []) = ![listT [numT 1], listT [numT 3, numT 4]] := by
  refine ⟨rfl, funext fun j => ?_⟩
  match j with
  | 0 => simp [parted, Run.value, low, high, pairS_fill, Structure.fill, listT]
  | 1 => simp [parted, Run.value, low, high, pairS_fill, Structure.fill, listT]

/-- Prolog's search answers the same. -/
theorem partition_in_the_search : shows (termStore (σ := terms) id arithmetic) (fixed partitions)
    (ask 2 (call .partition [cons (.num 3) (cons (.num 1) (cons (.num 4) nil)), .num 3, .slot 0,
      .slot 1])) 60 =
        ([[.pair (.num 1) (.atom "[]"), .pair (.num 3) (.pair (.num 4) (.atom "[]"))]], true, none) := by
  rw [← kernelStore_is]
  decide +kernel

end Partition

/-! ## A list that grows -/

/-- `grow(0, []) :- !.  grow(N, [N|T]) :- M is N - 1, grow(M, T).` -/
def grows : Clauses :=
  [clause .q 0 [.num 0, nil] .cut,
    clause .q 3 [.slot 0, cons (.slot 0) (.slot 1)]
      (minus (.slot 0) (.num 1) (.slot 2) ,, call .q [.slot 2, .slot 1])]

section Grow

variable {Ω : Type} {D : Set Ω} {d : Demand}

/-- What is known of `N`, `T` and `M` when the clause is entered. -/
def growing (n : ℤ) (_ : Ω) : Fin 3 → Made (Fin 3) := ![.value (numT n), .place 1, .place 2]

/-- And when `M` is computed. -/
def grown (n : ℤ) (ω : Ω) (i : Fin 3) : Made (Fin 3) :=
  (growing n ω i).into (putAt (2 : Fin 3) (.value (numT (n - 1))))

/-- **What the jump writes**: `[N|T]`, with a place for `T`. -/
def link (n : ℤ) : Made (Fin 1) := pairS (.value (numT n)) (.place 0)

/-- **One turn of `grow/2`**, for every number but `0`. -/
theorem grow_turn {n : ℤ} (some_ : n ≠ 0) :
    ∃ m s b, Turns inTerms D (errors grows) (allTried grows Ω) d .q
      [some fun _ => numT (n - 1), none] m s b (rulesOf grows .q) [some fun _ => numT n, none]
        (valuesFrom (atomT "[]") [some fun _ => numT (n - 1), none] fun _ =>
          [.value (numT n), link n]) := by
  have enters : Enters inTerms D [some fun _ => numT n, none]
      [ofTree (k := 3) (.slot 0), ofTree (cons (.slot 0) (.slot 1))]
        (.seen (atomT "[]") (growing n)) := by
    refine enters_seen (fun ω _ y => .cons (fun u same => ?_) (.cons nofun .nil)) fun ω _ f meets i => ?_
    · obtain rfl := Option.some.inj same
      rfl
    · have first := (List.forall₂_cons.mp meets).1 _ rfl
      match i with
      | 0 => exact first
      | 1 => rfl
      | 2 => rfl
  obtain ⟨g, computes, value⟩ := minus_computed (P := grows) (D := D) (a := .slot 0) (b := .num 1)
    (x := n) (y := 1) (env := .seen (atomT "[]") (growing n))
    (by
      rintro ω - _ ⟨y, rfl⟩
      rfl)
    (fun _ _ _ _ => rfl)
  have step : Performs inTerms D (errors grows) (.seen (atomT "[]") (growing n))
      (.prim .sub [ofTree (.slot 0), ofTree (.num 1)] (ofTree (.slot 2)))
        (some (.seen (atomT "[]") (grown n))) :=
    lay.computed (q := 2) (x := fun _ => numT (n - 1)) computes (fun _ _ => rfl) fun _ _ _ => value
  have outputs : ∀ ω ∈ D, outputsOf [some fun _ : Ω => numT (n - 1), none]
      ([ofTree (k := 3) (.slot 2), ofTree (.slot 1)].map fun s => lay.of s (grown n ω)) =
        List.ofFn fun j : Fin 1 => (.place (![(1 : Fin 3)] j) : Made (Fin 3)) := fun _ _ => rfl
  refine ⟨_, _, _, .misses (fun ω _ f meets => ?_) (.jumpOnly (d := d) enters (.goal step .here) .noClause
    (lay.asks (places := ![(1 : Fin 3)]) (fun i j _ => Subsingleton.elim i j) (fun ω _ y => ?_) outputs)
      (lay.madeOf (places := ![(1 : Fin 3)]) outputs fun ω _ => ?_))⟩
  · have first : numT 0 = numT n := (List.forall₂_cons.mp meets).1 _ rfl
    exact some_ (Sum.inr.inj (Term.const.inj first)).symm
  · refine .cons (fun u same => ?_) (.cons nofun .nil)
    obtain rfl := Option.some.inj same
    rfl
  · exact List.cons_eq_cons.mpr ⟨rfl, List.cons_eq_cons.mpr ⟨lay_pair rfl rfl, rfl⟩⟩

/-- `[n, …, 1|last]`. -/
def down : ℕ → Term terms → Term terms
  | 0, last => last
  | n + 1, last => pairT (numT (n + 1 : ℕ)) (down n last)

/-- **The loop counts down to `0`**, whatever it has made before. -/
theorem grow_loops {rules₀ : List Piece} {as₀ : Pattern Ω (Term terms)} {ω : Ω} {p₀ : ℕ} (n : ℕ)
    {m s : ℕ} {b : Bool} {K : Ω → List (Term terms) → List (Term terms)}
    {run : Run (termMaking terms) p₀ 1}
    (loops : LoopsInPlace inTerms D (errors grows) (allTried grows Ω) (termMaking terms) d rules₀ as₀ ω
      m s b (rulesOf grows .q) [some fun _ => numT n, none] K run) :
    ∃ m' s' b' K', ∃ run' : Run (termMaking terms) p₀ 1,
      LoopsInPlace inTerms D (errors grows) (allTried grows Ω) (termMaking terms) d rules₀ as₀ ω
        m' s' b' (rulesOf grows .q) [some fun _ => numT 0, none] K' run' ∧
          ∀ y, run'.value y = run.value fun _ => down n (y 0) := by
  induction n generalizing m s b K run with
  | zero =>
      exact ⟨m, s, b, K, run, loops, fun y => congrArg run.value (funext fun j => by
        rw [Subsingleton.elim j 0]
        rfl)⟩
  | succ n ih =>
      have one : ((n + 1 : ℕ) : ℤ) - 1 = n := by omega
      obtain ⟨m', s', b', turn⟩ := grow_turn (Ω := Ω) (D := D) (d := d) (n := (n + 1 : ℕ)) (by omega)
      rw [one] at turn
      have once : Once fun _ : Fin 1 => link (n + 1 : ℕ) := List.nodup_singleton (0 : Fin 1)
      obtain ⟨m₂, s₂, b₂, K₂, run₂, loops₂, value⟩ :=
        ih (.turn loops turn rfl rfl (builds_heads rfl) once)
      refine ⟨m₂, s₂, b₂, K₂, run₂, loops₂, fun y => (value y).trans ?_⟩
      exact congrArg run.value (funext fun _ => pairS_fill _ _ _)

/-- The call for `0` returns at once. -/
theorem grow_end : Evaluates inTerms D (errors grows) (allTried grows Ω) true 3 1 false
    (.clauses .only (rulesOf grows .q) [some fun _ => numT 0, none]
      (some [fun _ => numT 0, fun _ => listT []])) := by
  have enters : Enters inTerms D [some fun _ => numT 0, none] [ofTree (k := 0) (.num 0), ofTree nil]
      (.of Fin.elim0) := fun ω _ f => by
    refine ⟨fun _ => .cons (fun x same => ?_) (.cons nofun .nil), fun _ => fits_of.mpr fun i => i.elim0⟩
    obtain rfl := Option.some.inj same
    rfl
  have yields : Yields inTerms D (.of Fin.elim0) [ofTree (k := 0) (.num 0), ofTree nil]
      [fun _ => numT 0, fun _ => listT []] := fun _ _ _ _ => rfl
  exact Evaluates.returns (rule := (⟨0, [ofTree (.num 0), ofTree nil], .cut .nil⟩ : Piece)) enters
    (.cut .done) (.inl rfl) yields

/-- **`grow(N, S)` for every `N`**: the loop writes `[N, …, 1]`, and nobody has to come back. -/
theorem grow_in_place (n : ℕ) (ω : Ω) : ∃ run : Run (termMaking terms) 1 1,
    (∀ x, Reads (run.site.finish fun _ => listT []).written [0] x ↔ x = down n (listT [])) ∧
      ((run.site.finish fun _ => listT []).written.map Prod.fst).Nodup ∧
        ∃ m s b out, Evaluates inTerms Set.univ (errors grows) (allTried grows Ω) true m s b
            (.clauses .only (rulesOf grows .q) [some fun _ => numT n, none] (some out)) ∧
          outputsOf [some fun _ : Ω => numT n, none] (out.map fun x => x ω) = [down n (listT [])] := by
  obtain ⟨m, s, b, K, run, loops, value⟩ := grow_loops (D := Set.univ) (d := .only) (ω := ω)
    (p₀ := 1) n .start
  obtain ⟨out, ⟨m₂, b₂, -, -, eval⟩, results, reads, once⟩ := loops.returns
    (fun _ _ => atomT "[]") (Set.mem_univ ω) grow_end (y := fun _ => listT []) rfl
  have whole : run.value (fun _ => listT []) 0 = down n (listT []) := congrFun (value _) 0
  exact ⟨run, fun x => (reads 0 x).trans (iff_of_eq (congrArg (x = ·) whole)), once, _, _, _, out, eval,
    results.trans (congrArg (fun y => [y]) whole)⟩

/-- Prolog's search answers the same for `grow(3, S)`: `S = [3, 2, 1]`. -/
theorem grow_in_the_search : shows (termStore (σ := terms) id arithmetic) (fixed grows)
    (ask 1 (call .q [.num 3, .slot 0])) 40 =
      ([[.pair (.num 3) (.pair (.num 2) (.pair (.num 1) (.atom "[]")))]], true, none) := by
  rw [← kernelStore_is]
  decide +kernel

end Grow

/-! ## Elements that nobody looks at -/

/-- **One turn of `append/3`**, whatever the first element, the rest and the second list are. They may
depend on anything, and may have parts that are not known: they are only handed on. -/
theorem append_turn {Ω : Type} {D : Set Ω} {d : Demand} (x t l : Ω → Term terms) :
    ∃ m n b, Turns inTerms D (errors appends) (allTried appends Ω) d .append [some t, some l, none] m n b
      (rulesOf appends .append) [some fun ω => pairT (x ω) (t ω), some l, none]
        (valuesFrom (atomT "[]") [some t, some l, none] fun ω =>
          [pairS (.value (x ω)) (.value (t ω)), .value (l ω),
            (pairS (.value (x ω)) (.place 0) : Made (Fin 1))]) := by
  let sees : Ω → Fin 4 → Made (Fin 4) := fun ω =>
    ![.value (x ω), .value (t ω), .value (l ω), .place 3]
  have enters : Enters inTerms D [some fun ω => pairT (x ω) (t ω), some l, none]
      [ofTree (k := 4) (cons (.slot 0) (.slot 1)), ofTree (.slot 2), ofTree (cons (.slot 0) (.slot 3))]
        (.seen (atomT "[]") sees) := by
    refine enters_seen (fun ω _ y => ?_) fun ω _ f meets i => ?_
    · refine .cons (fun u same => ?_) (.cons (fun u same => ?_) (.cons nofun .nil))
      · obtain rfl := Option.some.inj same
        exact inst_pair ..
      · obtain rfl := Option.some.inj same
        rfl
    · obtain ⟨first, rest⟩ := List.forall₂_cons.mp meets
      obtain ⟨one, two⟩ := pairT_inj ((inst_pair f (.slot 0) (.slot 1)).symm.trans (first _ rfl))
      have three := (List.forall₂_cons.mp rest).1 _ rfl
      match i with
      | 0 => exact one
      | 1 => exact two
      | 2 => exact three
      | 3 => rfl
  have outputs : ∀ ω ∈ D, outputsOf [some t, some l, none]
      ([ofTree (k := 4) (.slot 1), ofTree (.slot 2), ofTree (.slot 3)].map fun s => lay.of s (sees ω)) =
        List.ofFn fun j : Fin 1 => (.place (![(3 : Fin 4)] j) : Made (Fin 4)) := fun _ _ => rfl
  refine ⟨_, _, _, .misses (fun ω _ f meets => ?_) (.jumpOnly (d := d) enters .here .noClause
    (lay.asks (places := ![(3 : Fin 4)]) (fun i j _ => Subsingleton.elim i j) (fun ω _ y => ?_) outputs)
      (lay.madeOf (places := ![(3 : Fin 4)]) outputs fun ω _ => ?_))⟩
  · cases (List.forall₂_cons.mp meets).1 _ rfl
  · refine .cons (fun u same => ?_) (.cons (fun u same => ?_) (.cons nofun .nil))
    · obtain rfl := Option.some.inj same
      rfl
    · obtain rfl := Option.some.inj same
      rfl
  · exact List.cons_eq_cons.mpr ⟨lay_pair rfl rfl, List.cons_eq_cons.mpr ⟨rfl,
      List.cons_eq_cons.mpr ⟨lay_pair rfl rfl, rfl⟩⟩⟩

/-! ## An equation after the call -/

/-- **`p(X, S) :- q(X, Y), S = [X|Y].`** Whatever is found out about these goals with the equation made
first, is found out about them as they are written, with the same work and the same steps. So the clause
may be compiled as one that ends with the call. -/
theorem wraps {Ω : Type} {D : Set Ω} {R : Errors (Term terms) (Subst terms × ℕ) Name Op Err}
    {tries : ClausesTried Name Ω inTerms} {x : Ω → Term terms} {m n : ℕ} {b : Bool}
    {env' : Knowledge Ω (Term terms) 3}
    (eval : Evaluates inTerms D R tries true m n b (.body .only
      (.atom (.op (.unify (ofTree (.slot 1)) (ofTree (cons (.slot 0) (.slot 2)))))
        (.atom (.call .q [ofTree (.slot 0), ofTree (.slot 2)]) .nil))
      (.of ![some x, none, none]) false (some env'))) :
    Evaluates inTerms D R tries true m n b (.body .only
      (.atom (.call .q [ofTree (.slot 0), ofTree (.slot 2)])
        (.atom (.op (.unify (ofTree (.slot 1)) (ofTree (cons (.slot 0) (.slot 2))))) .nil))
      (.of ![some x, none, none]) false (some env')) := by
  refine eval.equation_last (i := (1 : Fin 3)) (unbound_of rfl) (fun _ => rfl) (fun f y => ?_)
    (fun t member f y => ?_) rfl
  · exact (inst_pair (Function.update f 1 y) (.slot 0) (.slot 2)).trans
      (inst_pair f (.slot 0) (.slot 2)).symm
  · rcases List.mem_cons.mp member with rfl | member
    · rfl
    · obtain rfl := List.mem_singleton.mp member
      rfl

/-! ## Calls that are no such last calls

Each time the first part is what Prolog's search answers, the second what a machine writes that jumps all
the same, and the third which condition excludes it. -/

section Outside

section General

variable {Term Store Rel Op ε Ω : Type}
  {L : Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies.TemplateLanguage Term}
  {S : Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies.StoreAlgebra Term Store Op}
  {X : Mettapedia.GSLT.LanguageDef.DestinationPassing.ExactStore S}
  {V : Mettapedia.GSLT.LanguageDef.DestinationPassing.TermValues L X} {D : Set Ω}
  {R : Errors Term Store Rel Op ε} {tries : ClausesTried Rel Ω V} {d : Demand} {rel rel' : Rel}

/-- Where no goal is left, no call is. -/
theorem no_goal_left {k m n : ℕ} {b passed : Bool} {args : List (L.Tmpl k)}
    {env env' : Knowledge Ω V.Value k} :
    ¬ Leads V D R tries d (.atom (.call rel args) .nil) env' m n b .nil env passed := by
  intro leads
  cases leads

/-- **A call with a goal behind it is no last call**, if this goal enters no clause. -/
theorem no_last_call {k m n : ℕ} {b passed : Bool} {args args' : List (L.Tmpl k)}
    {goal : Local (L.Tmpl k) Op} {env env' : Knowledge Ω V.Value k} :
    ¬ Leads V D R tries d (.atom (.call rel' args') .nil) env' m n b
      (.atom (.call rel args) (.atom (.op goal) .nil)) env passed := by
  intro leads
  cases leads with
  | call _ _ _ _ _ after =>
      cases after with
      | goal _ after => cases after

/-- So a procedure with one such clause makes no turn. -/
theorem no_turn {k m n : ℕ} {b : Bool} {params args : List (L.Tmpl k)} {goal : Local (L.Tmpl k) Op}
    {as as' : Pattern Ω V.Value} {K : Ω → List V.Value → List V.Value} :
    ¬ Turns V D R tries d rel' as' m n b
      [⟨k, params, .atom (.call rel args) (.atom (.op goal) .nil)⟩] as K := by
  intro turn
  cases turn with
  | misses _ turn => cases turn
  | nextClause _ _ turn => cases turn
  | jump _ leads _ _ => exact no_last_call leads
  | jumpOnly _ leads _ _ _ => exact no_last_call leads

end General

variable {Ω : Type} {D : Set Ω} {R : Errors (Term terms) (Subst terms × ℕ) Name Op Err}
  {tries : ClausesTried Name Ω inTerms} {d : Demand}

/-- `p(N, S) :- q(N, S), 0 < S.  q(N, N).` -/
def looks : Clauses :=
  [clause .p 2 [.slot 0, .slot 1] (call .q [.slot 0, .slot 1] ,, less (.num 0) (.slot 1)),
    clause .q 1 [.slot 0, .slot 0]]

/-- `p(N, S) :- 0 < S, q(N, S).  q(N, N).` -/
def looksFirst : Clauses :=
  [clause .p 2 [.slot 0, .slot 1] (less (.num 0) (.slot 1) ,, call .q [.slot 0, .slot 1]),
    clause .q 1 [.slot 0, .slot 0]]

/-- **The clause looks at the result after the call.** `p(-1, S)` fails. A machine that hands its place on
and jumps returns `-1`: nobody comes back to look. And to look before the call is an error, since nothing
is there yet. The clause makes no turn. -/
theorem looks_at_the_result :
    shows (termStore (σ := terms) id arithmetic) (fixed looks) (ask 1 (call .p [.num (-1), .slot 0])) 10 =
        ([], true, none) ∧
      shows (termStore (σ := terms) id arithmetic) (fixed looksFirst)
          (ask 1 (call .p [.num (-1), .slot 0])) 10 = ([], true, some .unbound) ∧
        (∀ x, Reads ((Run.jump .start ![.place 0] : Run (termMaking terms) 1 1).site.finish
          ![numT (-1)]).written [0] x ↔ x = numT (-1)) ∧
          ∀ {rel as' m n b as K},
            ¬ Turns inTerms D R tries d rel as' m n b (rulesOf looks .p) as K := by
  refine ⟨?_, ?_, fun x => ?_, no_turn⟩
  · rw [← kernelStore_is]
    decide +kernel
  · rw [← kernelStore_is]
    decide +kernel
  · have once : Once (![.place 0] : Fin 1 → Made (Fin 1)) := by decide
    exact Run.returns (.jump .start once) ![numT (-1)] (j := 0)

/-- `p(N, A) :- q(N, A, B), A = B.  q(N, N, 0).` -/
def compares : Clauses :=
  [clause .p 3 [.slot 0, .slot 1] (call .q [.slot 0, .slot 1, .slot 2] ,, same (.slot 1) (.slot 2)),
    clause .q 1 [.slot 0, .slot 0, .num 0]]

/-- **Two results are compared.** `p(1, A)` fails, since `1` is not `0`. A machine that gives the two the
same place writes both there, and both can be read. The clause makes no turn. -/
theorem results_are_compared :
    shows (termStore (σ := terms) id arithmetic) (fixed compares) (ask 1 (call .p [.num 1, .slot 0])) 10 =
        ([], true, none) ∧
      (Reads ((⟨fun _ => some [0], []⟩ : Site (termMaking terms) 2).finish ![numT 1, numT 0]).written
          [0] (numT 1) ∧
        Reads ((⟨fun _ => some [0], []⟩ : Site (termMaking terms) 2).finish ![numT 1, numT 0]).written
          [0] (numT 0)) ∧
        ∀ {rel as' m n b as K},
          ¬ Turns inTerms D R tries d rel as' m n b (rulesOf compares .p) as K := by
  refine ⟨?_, ⟨.value (List.mem_cons_self ..), .value (List.mem_cons_of_mem _
    (List.mem_cons_self ..))⟩, no_turn⟩
  rw [← kernelStore_is]
  decide +kernel

/-- `p(N, [S|S]) :- q(N, S).  q(N, N).` -/
def doubles : Clauses :=
  [clause .p 2 [.slot 0, cons (.slot 1) (.slot 1)] (call .q [.slot 0, .slot 1]),
    clause .q 1 [.slot 0, .slot 0]]

/-- **The result stands at two places.** `p(1, S)` answers `[1|1]`. A machine that makes the structure
first has two open places and one result: the second stays open, and nothing can be read. `Once` excludes
it. -/
theorem result_at_two_places :
    shows (termStore (σ := terms) id arithmetic) (fixed doubles) (ask 1 (call .p [.num 1, .slot 0])) 10 =
        ([[.pair (.num 1) (.num 1)]], true, none) ∧
      (((Site.start : Site (termMaking terms) 1).jump
          (![pairS (.place 0) (.place 0)] : Fin 1 → Made (Fin 1))).finish ![numT 1]).written =
            [([0], .shape ()), ([0, 0], .value (numT 1))] ∧
        ¬ Once (![pairS (.place 0) (.place 0)] : Fin 1 → Made (Fin 1)) := by
  refine ⟨?_, rfl, by decide⟩
  rw [← kernelStore_is]
  decide +kernel

/-- `p(N, S) :- q(N, S), r(N, S).  q(N, N).  r(N, 0).` -/
def gives : Clauses :=
  [clause .p 2 [.slot 0, .slot 1] (call .q [.slot 0, .slot 1] ,, call .r [.slot 0, .slot 1]),
    clause .q 1 [.slot 0, .slot 0], clause .r 1 [.slot 0, .num 0]]

/-- **A place that is given to two calls.** `p(1, S)` fails, since `q` finds `1` and `r` finds `0`. A
machine that gives its place to both has it written twice. The last call may not be made as if nothing
were known of `S`: when `S` is known to be `1`, it is not made as `[1, _]` (`Asks`). -/
theorem place_for_two_calls (some_ : D.Nonempty) {env : Knowledge Ω (Term terms) 2}
    (known : ∀ ω ∈ D, ∀ f, Fits env ω f → f 1 = numT 1) :
    shows (termStore (σ := terms) id arithmetic) (fixed gives) (ask 1 (call .p [.num 1, .slot 0])) 10 =
        ([], true, none) ∧
      ¬ (((Site.start : Site (termMaking terms) 1).finish ![numT 1]).written.map Prod.fst ++
        ((Site.start : Site (termMaking terms) 1).finish ![numT 0]).written.map Prod.fst).Nodup ∧
        ¬ Asks inTerms D env [ofTree (.slot 0), ofTree (.slot 1)] [some fun _ => numT 1, none] := by
  refine ⟨?_, by decide, fun asks => ?_⟩
  · rw [← kernelStore_is]
    decide +kernel
  · obtain ⟨ω, inside⟩ := some_
    obtain ⟨f, fits, same⟩ := (asks ω inside [numT 1, numT 0]).mpr (.cons (fun x here => by
      obtain rfl := Option.some.inj here
      rfl) (.cons nofun .nil))
    have second : f 1 = numT 0 := (List.cons.inj (List.cons.inj same).2).1
    cases (known ω inside f fits).symm.trans second

/-- `p(N, [N|T]) :- q(N, T).  p(N, []).  q(0, []).` -/
def early : Clauses :=
  [clause .p 2 [.slot 0, cons (.slot 0) (.slot 1)] (call .q [.slot 0, .slot 1]), clause .p 1 [.slot 0, nil],
    clause .q 0 [.num 0, nil]]

/-- **A later clause could still answer.** `p(1, S)` answers `[]` by the second clause, since `q(1, T)`
fails. A machine that jumps from the first clause to `q` has nobody who comes back, and finds no answer.
The clause makes no turn, since the later one is not refuted. -/
theorem jumps_too_early (some_ : D.Nonempty) :
    shows (termStore (σ := terms) id arithmetic) (fixed early) (ask 1 (call .p [.num 1, .slot 0])) 10 =
        ([[.atom "[]"]], true, none) ∧
      shows (termStore (σ := terms) id arithmetic) (fixed early) (ask 1 (call .q [.num 1, .slot 0])) 10 =
          ([], true, none) ∧
        ∀ {rel as' m n b K}, ¬ Turns inTerms D R tries d rel as' m n b (rulesOf early .p)
          [some fun _ => numT 1, none] K := by
  refine ⟨?_, ?_, fun {rel as' m n b K} turn => ?_⟩
  · rw [← kernelStore_is]
    decide +kernel
  · rw [← kernelStore_is]
    decide +kernel
  · obtain ⟨ω, inside⟩ := some_
    have matches_ : ∀ {k : ℕ} {ps : List (Tp k)} (f : Fin k → Term terms), ps.length = 2 →
        (ps.map fun p => instantiate f (ofTree p)).head? = some (numT 1) →
          Meets [some fun _ => numT 1, none] ω (valuesAt inTerms (ps.map ofTree) f) := by
      intro k ps f length first
      match ps, length with
      | [a, b], _ =>
          refine .cons (fun x same => ?_) (.cons nofun .nil)
          obtain rfl := Option.some.inj same
          exact Option.some.inj first
    have first := matches_ (ps := [.slot 0, cons (.slot 0) (.slot 1)])
      (![numT 1, numT 1] : Fin 2 → Term terms) rfl rfl
    have second := matches_ (ps := [.slot 0, nil]) (![numT 1] : Fin 1 → Term terms) rfl rfl
    cases turn with
    | misses none_ _ => exact none_ ω inside _ first
    | nextClause _ _ turn =>
        cases turn with
        | misses _ turn => cases turn
        | nextClause _ _ turn => cases turn
        | jump _ leads _ _ => exact no_goal_left leads
        | jumpOnly _ leads _ _ _ => exact no_goal_left leads
    | jump _ leads _ _ =>
        cases leads with
        | call _ _ _ _ _ after => exact no_goal_left after
    | jumpOnly _ _ refuted _ _ =>
        cases refuted with
        | misses none_ _ => exact none_ ω inside _ second
        | nextClause _ body _ => cases body
        | clauseCuts _ body => cases body

end Outside

end ISOProlog.ClausesWithControl.PlaceControls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.PlaceControls.positives_in_place
#print axioms ISOProlog.ClausesWithControl.PlaceControls.positives_written
#print axioms ISOProlog.ClausesWithControl.PlaceControls.positives_in_the_search
#print axioms ISOProlog.ClausesWithControl.PlaceControls.partition_turn
#print axioms ISOProlog.ClausesWithControl.PlaceControls.partition_once
#print axioms ISOProlog.ClausesWithControl.PlaceControls.partition_written
#print axioms ISOProlog.ClausesWithControl.PlaceControls.partition_in_the_search
#print axioms ISOProlog.ClausesWithControl.PlaceControls.grow_in_place
#print axioms ISOProlog.ClausesWithControl.PlaceControls.grow_in_the_search
#print axioms ISOProlog.ClausesWithControl.PlaceControls.append_turn
#print axioms ISOProlog.ClausesWithControl.PlaceControls.wraps
#print axioms ISOProlog.ClausesWithControl.PlaceControls.looks_at_the_result
#print axioms ISOProlog.ClausesWithControl.PlaceControls.results_are_compared
#print axioms ISOProlog.ClausesWithControl.PlaceControls.result_at_two_places
#print axioms ISOProlog.ClausesWithControl.PlaceControls.place_for_two_calls
#print axioms ISOProlog.ClausesWithControl.PlaceControls.jumps_too_early

end Axioms
