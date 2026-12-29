module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.AlternativesOfCallsControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.LastCallsInPlaceControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.WhatPiecesHold

/-!
# Controls for evaluations in pieces

Programs that hand over what they have in the middle of a loop (`EvaluationsInPieces`), over the terms of
`CallsAsFunctionsControls`, and among the goals of `AlternativesOfCallsControls`: goals that write, and
goals with a cleanup that asks whether anything waits.

## Inside

* **`positives_piece`**, `positives_store`: the loop of `positives/2` may stop after any number of elements
  of any list. What it hands over is `S = [3, 5|Y]`, with a new variable `Y`, and the call for the rest of
  the list with `Y` as its result. Such a store can always be made.
* **`pieces_never_tell`**: at every state of a search among these goals, for any two programs, a piece may
  take the place of the call.
* **`positives_in_pieces`**, `cleaning_up_in_pieces`: a policy that hands over pieces of any sizes, in any
  program that has these two clauses, whatever else it has, for every query. So all that is assumed of
  pieces can be had together. `piece_of_two` shows what such a policy hands over.
* `any_cut`: `call_cleanup(p([3, 0, 2], S), write(c)), write(r)`. Wherever the loop hands over, the same is
  written in the same order as by the search alone.
* `error_in_a_later_piece`: the first piece is handed over, and the rest raises an error: the same one.
* **`positives_unread`**, `positives_read`, `positives_held`: what is needed after a piece (`WhatPiecesHold`).
  If nobody reads `S`, it is the rest of the list and one cell, however many numbers the piece went through.
  If somebody reads it, two cells more for each number that was kept.

## Just outside

* **`without_the_mark`**: the search has left an alternative in the first turn. If the piece does not say so,
  the cleanup writes too early.
* `handed_over_too_early`: a piece is handed over although a later clause could still answer. The answer
  of this clause is lost.
* `waiting_goal_sees_the_piece`: a goal waits for the result, and looks whether its rest is known. It sees
  how far the piece has gone.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl.PlaceControls

open FunctionControls
open Mettapedia.GSLT.Examples.DefunctionalizedEquationBodies (Tm Tp Op)
open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies (StoreAlgebra unifyAll)
open Mettapedia.GSLT.LanguageDef.CompiledTwoSidedHeadProgram
open Mettapedia.GSLT.LanguageDef.PartlyKnownTerms
open Mettapedia.GSLT.LanguageDef.DestinationPassing (substitution_free_iff)
open Mettapedia.Machines.CreditSimulation (Machine GoesOnFor Attempt WithAccount)
open Mettapedia.Machines.CreditSimulation.Examples (careful)
open Mettapedia.Logic.LP hiding Atom
open Search.Commitment

local infixr:45 " ,, " => Goal.conj

/-! ## Any number of turns -/

section Any

variable {Ω : Type} {D : Set Ω} {d : Demand} {P : Clauses} {tries : ClausesTried Name Ω inTerms}

/-- The numbers `zs`, and then `t`. -/
def prefixed (zs : List ℤ) (t : Term terms) : Term terms := (zs.map numT).foldr pairT t

theorem prefixed_snoc (zs : List ℤ) (z : ℤ) (t : Term terms) :
    prefixed (zs ++ [z]) t = prefixed zs (pairT (numT z) t) := by
  simp only [prefixed, List.map_append, List.foldr_append, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil]

theorem chosen_snoc (zs : List ℤ) (z : ℤ) (last : Term terms) :
    chosen (zs ++ [z]) last = chosen zs (chosen [z] last) := by
  simp only [chosen, List.filter_append, List.map_append, List.foldr_append]

theorem values_snoc (zs : List ℤ) (z : ℤ) (s y : Term terms) :
    [prefixed zs (pairT (numT z) s), chosen zs (chosen [z] y)] =
      [prefixed (zs ++ [z]) s, chosen (zs ++ [z]) y] := by
  rw [prefixed_snoc, chosen_snoc]

/-- What one turn makes of the outputs of the next call. -/
theorem keeps_values (z : ℤ) (t : Ω → Term terms) (ω : Ω) (y : Term terms) :
    valuesFrom (V := inTerms) (atomT "[]") [some t, none]
        (fun ω => [pairS (.value (numT z)) (.value (t ω)), keep z]) ω [t ω, y] =
      [pairT (numT z) (t ω), chosen [z] y] := by
  have output : (outputAt (V := inTerms) (atomT "[]") [some t, none] [t ω, y] : Fin 1 → Term terms) =
      fun _ => chosen [] y := funext fun j => by
    rw [Subsingleton.elim j 0]
    rfl
  have first : (pairS (.value (numT z)) (.value (t ω)) : Made (Fin 1)).fill
      (outputAt (V := inTerms) (atomT "[]") [some t, none] [t ω, y]) = pairT (numT z) (t ω) :=
    pairS_fill _ _ _
  have second : (keep z).fill (outputAt (V := inTerms) (atomT "[]") [some t, none] [t ω, y]) =
      chosen [z] y := (congrArg (keep z).fill output).trans (keep_fill z [] y)
  exact List.cons_eq_cons.mpr ⟨first, List.cons_eq_cons.mpr ⟨second, rfl⟩⟩

/-- **The loop after the numbers `zs`**, whatever comes after them in the list, in any program that has the
clauses of `positives/2`. It has left nothing waiting. -/
theorem positives_after (known : unknown P [] .p = none)
    (tried : ∀ as, tries.now .p as (rulesOf positives .p)) (zs : List ℤ) (t : Ω → Term terms) :
    ∃ m n K, zs.length ≤ m ∧ zs.length ≤ n ∧
      Loops inTerms D (errors P) tries d (rulesOf positives .p) [some fun ω => prefixed zs (t ω), none] m n
        false (rulesOf positives .p) [some t, none] K ∧
      ∀ ω y, K ω [t ω, y] = [prefixed zs (t ω), chosen zs y] := by
  induction zs using List.reverseRecOn generalizing t with
  | nil => exact ⟨0, 0, _, le_rfl, le_rfl, .start, fun _ _ => rfl⟩
  | append_singleton zs z ih =>
      obtain ⟨m, n, K, time, steps, loops, values⟩ := ih fun ω => pairT (numT z) (t ω)
      obtain ⟨m', n', turn⟩ := positives_turn (D := D) (d := d) (P := P) (tries := tries) z t
      have same : (fun ω => prefixed (zs ++ [z]) (t ω)) =
          fun ω => prefixed zs (pairT (numT z) (t ω)) := funext fun ω => prefixed_snoc zs z (t ω)
      have length : (zs ++ [z]).length = zs.length + 1 := List.length_append
      exact ⟨m + m' + 2, n + n' + 1, _, by omega, by omega, same ▸ loops.turn turn known (tried _),
        fun ω y => ((congrArg (K ω) (keeps_values z t ω y)).trans (values ω (chosen [z] y))).trans
          (values_snoc zs z (t ω) y)⟩

/-- **The loop may hand over after any number of elements.** After the numbers `zs` and one more, `z`, it
has come to the call for the rest `t` of the list. If this call returns `y`, the first call returns the
positive ones of these numbers, and then `y`. -/
theorem positives_piece (known : unknown P [] .p = none)
    (tried : ∀ as, tries.now .p as (rulesOf positives .p)) (zs : List ℤ) (z : ℤ) (t : Ω → Term terms) :
    ∃ m m' n n' as K K', (zs ++ [z]).length ≤ m + m' ∧ (zs ++ [z]).length ≤ n + n' + 1 ∧
      Loops inTerms D (errors P) tries d (rulesOf positives .p)
        [some fun ω => prefixed (zs ++ [z]) (t ω), none] m n false (rulesOf positives .p) as K ∧
      Turns inTerms D (errors P) tries d .p [some t, none] m' n' false (rulesOf positives .p) as K' ∧
          ∀ ω y, K ω (K' ω [t ω, y]) = [prefixed (zs ++ [z]) (t ω), chosen (zs ++ [z]) y] := by
  obtain ⟨m, n, K, time, steps, loops, values⟩ :=
    positives_after (D := D) (d := d) known tried zs fun ω => pairT (numT z) (t ω)
  obtain ⟨m', n', turn⟩ := positives_turn (D := D) (d := d) (P := P) (tries := tries) z t
  have same : (fun ω => prefixed (zs ++ [z]) (t ω)) = fun ω => prefixed zs (pairT (numT z) (t ω)) :=
    funext fun ω => prefixed_snoc zs z (t ω)
  have length : (zs ++ [z]).length = zs.length + 1 := List.length_append
  have one := turn.work_pos
  exact ⟨m, m', n, n', _, K, _, by omega, by omega, same ▸ loops, turn, fun ω y =>
    ((congrArg (K ω) (keeps_values z t ω y)).trans (values ω (chosen [z] y))).trans
      (values_snoc zs z (t ω) y)⟩

/-- The value of `[3, 5|Y]` is `[3, 5|y]`, if that of `Y` is `y`. -/
theorem value_numbers (v : Subst terms) (l : List ℤ) (last : Term terms) :
    v.applyTerm ((l.map numT).foldr pairT last) = (l.map numT).foldr pairT (v.applyTerm last) := by
  have pair : ∀ a b : Term terms, v.applyTerm (pairT a b) = pairT (v.applyTerm a) (v.applyTerm b) :=
    fun a b => congrArg (Term.app (σ := terms) ()) (funext (both_parts rfl rfl))
  induction l with
  | nil => rfl
  | cons z l ih =>
      rw [List.map_cons, List.foldr_cons, List.foldr_cons, pair, ih]
      rfl

theorem knows_pair {σ : Subst terms × ℕ} {a b : Term terms} (left : inTerms.Knows σ a)
    (right : inTerms.Knows σ b) : inTerms.Knows σ (pairT a b) :=
  Eq.mp (congrArg (inTerms.Knows σ) (inst_pair ![a, b] (.slot 0) (.slot 1)))
    (inTerms.knows_inst (k := 2) (ofTree (.pair (.slot 0) (.slot 1))) (frame := ![a, b])
      (both_parts left right))

theorem knows_numbers {σ : Subst terms × ℕ} {last : Term terms} (known : inTerms.Knows σ last)
    (l : List ℤ) : inTerms.Knows σ ((l.map numT).foldr pairT last) := by
  induction l with
  | nil => exact known
  | cons z l ih =>
      exact knows_pair (inTerms.knows_inst (k := 0) (ofTree (.num z)) (frame := Fin.elim0) nofun) ih

/-- **What it hands over can be made in the store at the call**, whatever is there. `rest` is what comes
after the numbers `zs` in the list. The result `out` of the first call is unified with the positive ones
of these numbers, and then a new variable. This never fails; and the call that is left has this variable
as its result. -/
theorem positives_store {world : Subst terms → Ω} {σ : Subst terms × ℕ} {list out rest : Term terms}
    {zs : List ℤ} {t : Ω → Term terms} {K : Ω → List (Term terms) → List (Term terms)}
    (called : Called inTerms D world σ [list, out] [some fun ω => prefixed zs (t ω), none])
    (left : Bounded inTerms D world σ [rest] [some t])
    (values : ∀ ω y, K ω [t ω, y] = [prefixed zs (t ω), chosen zs y])
    (fits : ∀ ω ∈ D, ∀ l, Meets [some t, none] ω l →
      Meets [some fun ω => prefixed zs (t ω), none] ω (K ω l)) :
    let new := (termStore (σ := terms) id arithmetic).fresh σ 1
    ∃ σ', unifyAll (termStore (σ := terms) id arithmetic) [out] [chosen zs (new.1 0)] new.2 = some σ' ∧
      HandedOn inTerms world σ [list, out] [some t, none] K [rest, new.1 0] σ' := by
  intro new
  obtain ⟨-, fresh, keeps⟩ := inTerms.fresh_good 1 called.good
  refine hands_over (p := 1) called (fun s member => ?_) (fun s member => ?_) (fun v member => ?_) rfl
    (fun v member => ?_) fits
  · obtain rfl := List.mem_singleton.mp member
    exact knows_numbers (fresh 0) _
  · rcases List.mem_cons.mp member with rfl | member
    · exact keeps _ (left.known _ (List.mem_singleton_self _))
    · obtain rfl := List.mem_singleton.mp member
      exact fresh 0
  · exact .cons (List.forall₂_cons.mp (left.inside v member).2).1 (.cons nofun .nil)
  · have rest_is := (List.forall₂_cons.mp (left.inside v member).2).1 t rfl
    have made := (congrArg (fun x => K (world v) [x, inTerms.value v (new.1 0)]) rest_is).trans
      (values (world v) (inTerms.value v (new.1 0)))
    exact (congrArg (fun x => [x]) (value_numbers v _ (new.1 0))).trans
      (congrArg (outputsOf [some fun ω => prefixed zs (t ω), none]) made).symm

end Any

/-! ## Among other goals -/

section Among

variable {P Q : Clauses} {query : List (Term terms)} {k : ℕ} {d : Demand} {m m' n n' : ℕ} {b b' : Bool}
  {rel rel₀ : Name} {args args' : List (Term terms)} {σ σ' : Subst terms × ℕ} {found : List Shown}
  {rules₀ rules : List Piece}

/-- **A piece may take the place of a call among these goals**, for any two programs, one of which is put
in the place of the other in the middle of the run, and at every state that is in order. Every run from a
good query is in such states (`extras_in_order`). Whatever is written, what a cleanup finds, and every
answer is the same. -/
theorem pieces_never_tell {parts : Fin k → Term terms} {as as₀ as' : Pattern (Fin k → Term terms) (Term terms)}
    {K K' : (Fin k → Term terms) → List (Term terms) → List (Term terms)}
    (tried : ((allOf ((changing P Q).program found)).tries (V := values)).now rel₀ as₀ rules₀)
    (loops : Loops values Set.univ ((changing P Q).errors found)
      ((allOf ((changing P Q).program found)).tries values) d rules₀ as₀ m n b rules as K)
    (turn : Turns values Set.univ ((changing P Q).errors found)
      ((allOf ((changing P Q).program found)).tries values) d rel as' m' n' b' rules as K')
    (known : ((changing P Q).errors found).unknown rel₀ = none)
    (called : Called values Set.univ (fun v i => values.value v (parts i)) σ args as₀)
    (handed : HandedOn values (fun v i => values.value v (parts i)) σ args as'
      (fun ω l => K ω (K' ω l)) args' σ')
    {j : ℕ} {goals : List (Mixed Height)}
    {rest : List (ℕ × (Shown ⊕ Agenda Mixed (Subst terms × ℕ) Height))} {raised : Option Err}
    (inOrder : StackInOrder values query Extra.terms Extra.uses
      ⟨found, (j, .inr ⟨.inl (.atom (.call rel₀ args)) :: goals, σ⟩) :: rest, raised⟩) :
    ((running (termStore id arithmetic) P Q).watch (shownAs (visible query))).Saves (n + n' + 1)
        ⟨found, (j, .inr ⟨.inl (.atom (.call rel₀ args)) :: goals, σ⟩) :: rest, raised⟩
        ⟨found, answerOn j (b || b') ⟨.inl (.atom (.call rel args')) :: goals, σ'⟩
          ⟨.inl .fail :: goals, σ⟩ ++ rest, raised⟩ ∧
      StackInOrder values query Extra.terms Extra.uses
        ⟨found, answerOn j (b || b') ⟨.inl (.atom (.call rel args')) :: goals, σ'⟩
          ⟨.inl .fail :: goals, σ⟩ ++ rest, raised⟩ :=
  loops.on_a_stack (fun _ _ => atomT "[]") (extras_see_values P Q query) (fun _ _ same => same)
    (fun _ => rfl) extras_written extras_nest (fun _ _ => ⟨rfl, rfl⟩) (allOf_looked P Q found _) tried turn
      known called handed inOrder

end Among

/-! ## A policy that hands over pieces -/

section Policy

/-- The numbers in front of a list, at most `size` of them, and what comes after them. -/
def front {k : ℕ} : ℕ → HeadPattern terms (Fin k) → List ℤ × HeadPattern terms (Fin k)
  | size + 1, .app f ts =>
      match ts (0 : Fin 2) with
      | .const (.inr z) => (z :: (front size (ts (1 : Fin 2))).1, (front size (ts (1 : Fin 2))).2)
      | _ => ([], .app f ts)
  | _, t => ([], t)

theorem front_is {k : ℕ} (size : ℕ) (t : HeadPattern terms (Fin k)) (ω : Fin k → Term terms) :
    instantiate ω t = prefixed (front size t).1 (instantiate ω (front size t).2) := by
  induction size generalizing t with
  | zero => rfl
  | succ size ih =>
      cases t with
      | var i => rfl
      | const c => rfl
      | app f ts =>
          simp only [front]
          split
          · next z number =>
              have parts : instantiate ω (.app f ts) =
                  pairT (instantiate ω (ts (0 : Fin 2))) (instantiate ω (ts (1 : Fin 2))) :=
                congrArg (Term.app (σ := terms) ()) (funext (both_parts rfl rfl))
              rw [parts, number, ih (ts (1 : Fin 2))]
              rfl
          · rfl

/-- **A piece of at most `size` elements.** If the next goal is a call `p(L, S)`, where `S` is free, the
loop of `positives/2` goes through the numbers in front of `L`, and hands over the call for the rest of
`L`, with a new variable in the result. It takes one unit of time for each element, and says that it has
saved one step for each. -/
def pieceOf (S : StoreAlgebra (Term terms) (Subst terms × ℕ) Op) (size : ℕ) (x : MixedState) :
    Option (Attempt MixedState) :=
  match x.pending with
  | (j, .inr ⟨.inl (.atom (.call .p args)) :: goals, σ⟩) :: rest =>
      match placesOf (args.map σ.1.applyTerm) with
      | [some l, none] =>
          if (front size l).1 = [] then none else
            (unifyAll S (outputsOf [some l, none] args) [chosen (front size l).1 ((S.fresh σ 1).1 0)]
              (S.fresh σ 1).2).map fun σ' =>
                ⟨(front size l).1.length, fun _ => 0, some (⟨x.found, (j, .inr ⟨.inl (.atom (.call .p
                  [instantiate (fun i => .var ((partsOf (args.map σ.1.applyTerm)).get i)) (front size l).2,
                    (S.fresh σ 1).1 0])) :: goals, σ'⟩) :: rest, x.raised⟩, (front size l).1.length)⟩
      | _ => none
  | _ => none

/-- Only calls of `p/2` are tried, with the clauses of `positives/2`. -/
def triesPositives (Ω : Type) : ClausesTried Name Ω inTerms where
  now rel _ rules := rel = .p ∧ rules = rulesOf positives .p

/-- What these clauses cost by their text. -/
def costOfPositives : ℕ := rulesCost (rulesOf positives .p)

variable {P Q : Clauses} {query : List (Term terms)}

theorem triesPositives_looked {found : List Shown}
    (has : rulesOf ((changing P Q).program found) .p = rulesOf positives .p) {k : ℕ}
    (world : Subst terms → (Fin k → values.Value)) :
    (changing P Q).Looked values Set.univ world (triesPositives (Fin k → Term terms)) found where
  now := by
    rintro rel _ rules args σ ⟨rfl, rfl⟩ _
    exact (List.filter_eq_self.mpr fun _ _ => rfl).trans has
  lasting := by
    rintro _ _ _ _ _ _ ⟨⟩

/-- **What it hands over is right**, at every state that is in order, in programs that have the two clauses
of `positives/2` before and after the change. -/
theorem pieceOf_right (before : rulesOf P .p = rulesOf positives .p)
    (after : rulesOf Q .p = rulesOf positives .p) {size : ℕ} {x : MixedState} {t : Attempt MixedState}
    (inOrder : StackInOrder values query Extra.terms Extra.uses x)
    (planned : pieceOf (termStore id arithmetic) size x = some t) :
    PieceAmong (S := termStore id arithmetic) values (changing P Q) 1 costOfPositives x t := by
  obtain ⟨found, pending, raised⟩ := x
  unfold pieceOf at planned
  split at planned
  · next j args goals σ rest shape =>
      obtain rfl : pending = _ := shape
      split at planned
      · next l places =>
          split at planned
          · cases planned
          · next some_ =>
              obtain ⟨σ', unified, rfl⟩ := Option.map_eq_some_iff.mp planned
              have first := inOrder.inOrder j _ (List.mem_cons_self ..)
              have read : ReadAs values σ args
                  (fun i => .var ((partsOf (args.map σ.1.applyTerm)).get i))
                    (placesOf (args.map σ.1.applyTerm)) :=
                placesOf_readAs first.good fun a member =>
                  first.knows (.inl (.atom (.call .p args))) (List.mem_cons_self ..) a member
              rw [places] at read
              obtain ⟨list, out, rfl⟩ := List.length_eq_two.mp read.inputs.length_eq.symm
              have has : rulesOf ((changing P Q).program found) .p = rulesOf positives .p := by
                simp only [changing]
                split <;> assumption
              have known : unknown ((changing P Q).program found) [] .p = none :=
                (known_iff _ _).mpr (by rw [has]; exact List.cons_ne_nil _ _)
              obtain ⟨zs, z, whole⟩ := (List.eq_nil_or_concat _).resolve_left some_
              rw [List.concat_eq_append] at whole
              have same : patternOf values [some l, none] =
                  [some fun ω => prefixed (zs ++ [z]) (instantiate ω (front size l).2), none] :=
                congrArg (fun f => [some f, none]) (funext fun ω => by
                  rw [← whole]
                  exact front_is size l ω)
              obtain ⟨m, m', n, n', as', K, K', time, saved, loops, turn, valuesOf⟩ :=
                positives_piece (D := Set.univ) (d := .only) (tries := triesPositives _) known
                  (fun _ => ⟨rfl, rfl⟩) zs z fun ω => instantiate ω (front size l).2
              have here : EvaluableAmong values (changing P Q) costOfPositives (triesPositives _) found .p
                  [list, out] σ _ [some l, none] (rulesOf positives .p) :=
                { read := read
                  known := known
                  steady := fun _ _ => ⟨rfl, rfl⟩
                  looked := triesPositives_looked has _
                  tried := ⟨rfl, rfl⟩
                  bounded := ⟨costOfPositives, ⟨fun _ _ _ both => both.2 ▸ le_rfl, nofun⟩,
                    (Nat.mul_one _).le⟩ }
              have left : Bounded inTerms Set.univ
                  (fun v i => inTerms.value v (.var ((partsOf ([list, out].map σ.1.applyTerm)).get i))) σ
                    [instantiate (fun i => .var ((partsOf ([list, out].map σ.1.applyTerm)).get i))
                      (front size l).2] [some fun ω => instantiate ω (front size l).2] :=
                { good := read.good
                  known := fun a member => by
                    obtain rfl := List.mem_singleton.mp member
                    exact inTerms.knows_inst (front size l).2 read.knownParts
                  inside := fun v _ => ⟨Set.mem_univ _, .cons (fun x is => by
                    obtain rfl := Option.some.inj is
                    exact inTerms.value_inst v (front size l).2 _) .nil⟩ }
              obtain ⟨σ₁, unified₁, handed⟩ := positives_store (K := fun ω l => K ω (K' ω l))
                (same ▸ read.called) left valuesOf
                  fun ω inside l meets => loops.meets (fun _ _ => atomT "[]") ω inside _
                    (turn.meets (fun _ _ => atomT "[]") ω inside l meets)
              rw [whole] at unified
              obtain rfl := Option.some.inj (unified.symm.trans unified₁)
              rw [whole]
              refine PieceAmong.part here (same ▸ loops) turn handed saved fun i more => ?_
              have := ENat.natCast_le_natCast.mp more
              omega
      · cases planned
  · cases planned

/-- **Nothing is left to be assumed.** Take any two programs that have the two clauses of `positives/2`,
and any query `b₀` that calls goals with a cleanup, writes notes, and changes the program from `P` to `Q`.
It may be run with the calls of `p/2` in pieces, of sizes that depend on everything that has happened
before, or without: the same notes and the same answers are shown in the same order and number, the end is
the same, and it does not take longer than by the factor of the tariff and by what the account holds in the
beginning. -/
theorem positives_in_pieces (before : rulesOf P .p = rulesOf positives .p)
    (after : rulesOf Q .p = rulesOf positives .p) {b₀ : Agenda Mixed (Subst terms × ℕ) Unit}
    (start : BranchInOrder values query Extra.terms b₀) {N : Type} (sizes : N → MixedState → ℕ)
    (learn : N → WithAccount MixedState → WithAccount MixedState → N) (n₀ : N) (b : ℕ) :
    GoesOnFor
      (stackEvaluating (termStore id arithmetic) (changing P Q) extras .inr (visible query)
        (tariff 1 costOfPositives) (fun _ => careful)
          (fun n x => pieceOf (termStore id arithmetic) (sizes n x) x) learn)
      ((running (termStore id arithmetic) P Q).watch (shownAs (visible query)))
        (tariff 1 costOfPositives).factor b (⟨fromBottom b₀, 0, 0, b⟩, n₀) (fromBottom b₀) :=
  query_in_pieces (fun _ _ => atomT "[]") (extras_see_values P Q query) (fun _ _ same => same)
    (fun _ => rfl) extras_written extras_nest Nat.one_pos of_decide_eq_true (Nat.lt_succ_self _)
      (pieceOf_right before after) start n₀ b

/-- `call_cleanup(p(L, S), write(c)), write(r)` -/
def cleaningUp (l : List ℤ) : Agenda Mixed (Subst terms × ℕ) Unit :=
  ⟨[.inr (.cleanup (.atom (.call .p [listT (l.map numT), .var 0]) .nil) "c"), .inr (.write "r")],
    (Subst.id terms, 1)⟩

theorem cleaningUp_in_order (l : List ℤ) :
    BranchInOrder values (asked 1) Extra.terms (cleaningUp l) where
  good := empty_good arithmetic 1
  asked t member := by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp member
    exact knows_earlier (name := id) arithmetic i.isLt _
  knows := by
    intro a inside t member
    rcases List.mem_cons.mp inside with rfl | inside
    · rcases List.mem_cons.mp (show t ∈ [listT (l.map numT), .var 0] from member) with rfl | member
      · exact knows_numbers (inTerms.knows_inst (k := 0) (ofTree (.atom "[]")) (frame := Fin.elim0) nofun) l
      · obtain rfl := List.mem_singleton.mp member
        exact knows_earlier (name := id) arithmetic Nat.one_pos _
    · obtain rfl := List.mem_singleton.mp inside
      cases member

/-- **This query, for any list of numbers, in pieces of any sizes.** -/
theorem cleaning_up_in_pieces (l : List ℤ) (size b : ℕ) :
    GoesOnFor
      (stackEvaluating (termStore id arithmetic) (changing positives positives) extras .inr
        (visible (asked 1)) (tariff 1 costOfPositives) (fun _ => careful)
          (fun _ x => pieceOf (termStore id arithmetic) size x) fun _ _ _ => ())
      ((running (termStore id arithmetic) positives positives).watch (shownAs (visible (asked 1))))
        (tariff 1 costOfPositives).factor b (⟨fromBottom (cleaningUp l), 0, 0, b⟩, ())
          (fromBottom (cleaningUp l)) :=
  positives_in_pieces rfl rfl (cleaningUp_in_order l) (fun _ _ => size) (fun _ _ _ => ()) () b

end Policy

/-! ## How much is held -/

section Held

variable {Ω : Type} {D : Set Ω} {world : Subst terms → Ω} {σ σ' : Subst terms × ℕ}
  {list out rest : Term terms} {zs : List ℤ} {t : Ω → Term terms}
  {K : Ω → List (Term terms) → List (Term terms)} {ts : List (Term terms)}

theorem cells_numbers (l : List ℤ) (last : Term terms) :
    ((l.map numT).foldr pairT last).size = 2 * l.length + last.size := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons z l ih =>
      have two : (pairT (numT z) ((l.map numT).foldr pairT last)).size =
          1 + (1 + ((l.map numT).foldr pairT last).size) := by
        change 1 + ∑ i : Fin 2, _ = _
        rw [Fin.sum_univ_two]
        rfl
      rw [List.map_cons, List.foldr_cons, two, ih, List.length_cons]
      omega

/-- A turn of `positives/2` writes two cells, or none. -/
theorem keep_short (z : ℤ) :
    (Mettapedia.Machines.StructuresWithPlaces.allCells fun _ : Fin 1 => keep z).length ≤ 2 := by
  by_cases positive : 0 < z
  · simp only [keep, positive, ite_true]
    exact le_of_eq rfl
  · simp only [keep, positive, ite_false]
    exact Nat.zero_le _

/-- The new variable of the store at the first call is one cell. -/
theorem new_is_one_cell (good : inTerms.Good σ) :
    (σ.1.applyTerm (((termStore (σ := terms) id arithmetic).fresh σ 1).1 0)).size = 1 := by
  have unbound : σ.1 (σ.2 + 0) = .var (σ.2 + 0) := (good.2 (σ.2 + 0)).1 ⟨σ.2 + 0, Nat.le_add_right .., rfl⟩
  exact congrArg Term.size unbound

/-- A store in which the call that is left can be made, and that says nothing of what was made. -/
theorem positives_onlyCalls
    (called : Called inTerms D world σ [list, out] [some fun ω => prefixed zs (t ω), none])
    (left : Bounded inTerms D world σ [rest] [some t]) :
    OnlyCalls inTerms world σ [some t, none]
      [rest, ((termStore (σ := terms) id arithmetic).fresh σ 1).1 0]
        ((termStore (σ := terms) id arithmetic).fresh σ 1).2 := by
  obtain ⟨-, fresh, keeps⟩ := inTerms.fresh_good 1 called.good
  refine fresh_onlyCalls (p := 1) called.good called.stable (fun s member => ?_) (fun v member => ?_) rfl
  · rcases List.mem_cons.mp member with rfl | member
    · exact keeps _ (left.known _ (List.mem_singleton_self _))
    · obtain rfl := List.mem_singleton.mp member
      exact fresh 0
  · exact .cons (List.forall₂_cons.mp (left.inside v member).2).1 (.cons nofun .nil)

/-- **After a piece of `positives/2`, if nobody reads the result**: beside the terms `ts` that are still of
use, and the rest of the list, one cell is needed, for the new variable. How many numbers the piece went
through, and how many it has kept, cannot be seen. -/
theorem positives_unread
    (called : Called inTerms D world σ [list, out] [some fun ω => prefixed zs (t ω), none])
    (left : Bounded inTerms D world σ [rest] [some t])
    (fits : ∀ ω ∈ D, ∀ l, Meets [some t, none] ω l →
      Meets [some fun ω => prefixed zs (t ω), none] ω (K ω l))
    (handed : HandedOn inTerms world σ [list, out] [some t, none] K
      [rest, ((termStore (σ := terms) id arithmetic).fresh σ 1).1 0] σ')
    (known : ∀ s ∈ ts, inTerms.Knows σ s)
    (unread : Unread inTerms world σ [list, out] [some fun ω => prefixed zs (t ω), none] {s | s ∈ ts}) :
    cellsOf (([rest, ((termStore (σ := terms) id arithmetic).fresh σ 1).1 0] ++ ts).map σ'.1.applyTerm) =
      cellsOf ((rest :: ts).map σ.1.applyTerm) + 1 := by
  have same := cells_unread handed (positives_onlyCalls called left) called fits known unread
  refine same.trans ?_
  change cellsOf (σ.1.applyTerm rest :: σ.1.applyTerm _ :: ts.map σ.1.applyTerm) =
    cellsOf (σ.1.applyTerm rest :: ts.map σ.1.applyTerm) + 1
  rw [cellsOf_cons, cellsOf_cons, cellsOf_cons, new_is_one_cell called.good]
  omega

/-- **If somebody reads the result**, what was made of it is needed, too: two cells for each number that was
kept, and one for the new variable. -/
theorem positives_read
    (called : Called inTerms D world σ [list, out] [some fun ω => prefixed zs (t ω), none])
    (left : Bounded inTerms D world σ [rest] [some t])
    (values : ∀ ω y, K ω [t ω, y] = [prefixed zs (t ω), chosen zs y])
    (fits : ∀ ω ∈ D, ∀ l, Meets [some t, none] ω l →
      Meets [some fun ω => prefixed zs (t ω), none] ω (K ω l))
    (handed : HandedOn inTerms world σ [list, out] [some t, none] K
      [rest, ((termStore (σ := terms) id arithmetic).fresh σ 1).1 0] σ') :
    (σ'.1.applyTerm out).size = 2 * (zs.filter (0 < ·)).length + 1 := by
  have none_ : Unread inTerms world σ [list, out] [some fun ω => prefixed zs (t ω), none]
      (∅ : Set (Term terms)) := fun v member l meets =>
    let ⟨v', inside, sameWorld, same⟩ := called.free v member l meets
    ⟨v', inside, sameWorld, fun _ impossible => (Set.notMem_empty _ impossible).elim, same⟩
  have one := (handed.unread (others := (∅ : Set (Term terms))) (positives_onlyCalls called left) called
    fits (fun _ impossible => (Set.notMem_empty _ impossible).elim) none_).read_eq
      (cellsOf_blind (sg := terms)) (.cons (.inr (List.mem_cons_of_mem _ (List.mem_singleton_self _))) .nil)
  have new : (σ'.1.applyTerm (((termStore (σ := terms) id arithmetic).fresh σ 1).1 0)).size = 1 := by
    have small := new_is_one_cell called.good
    change cellsOf (σ'.1.applyTerm _ :: []) = cellsOf (σ.1.applyTerm _ :: []) at one
    rw [cellsOf_cons, cellsOf_cons, small] at one
    exact Nat.add_right_cancel one
  obtain ⟨-, meets, made⟩ := handed.sound σ'.1 handed.good.1
  have rest_is : σ'.1.applyTerm rest = t (world σ'.1) := (List.forall₂_cons.mp
    (show Meets [some t, none] (world σ'.1) [σ'.1.applyTerm rest, σ'.1.applyTerm _] from meets)).1 t rfl
  have whole : [σ'.1.applyTerm list, σ'.1.applyTerm out] = _ :=
    (show _ = K (world σ'.1) [σ'.1.applyTerm rest, σ'.1.applyTerm _] from made).trans
      ((congrArg (fun x => K (world σ'.1) [x, σ'.1.applyTerm _]) rest_is).trans
        (values (world σ'.1) _))
  have result : σ'.1.applyTerm out = chosen zs (σ'.1.applyTerm
      (((termStore (σ := terms) id arithmetic).fresh σ 1).1 0)) := (List.cons.inj (List.cons.inj whole).2).1
  rw [result, chosen, cells_numbers, new]

/-- **With numbers.** `p(L, S)` is asked, where `L` begins with the numbers `zs` and `z`, and the numbers
`ws` come after them. After a piece that ends behind `z`, the call that is left needs two cells for each
number of `ws` and two more, whatever `zs` was; and the result needs two for each number that was kept, and
one more. So if nobody reads `S`, a search with pieces holds no more than a part of `L`, one piece, and a
few cells. -/
theorem positives_held (zs : List ℤ) (z : ℤ) (ws : List ℤ) : ∃ σ', unifyAll
      (termStore (σ := terms) id arithmetic) [.var (0 : ℕ)] [chosen (zs ++ [z]) (.var (1 : ℕ))]
        (Subst.id terms, 2) = some σ' ∧
    cellsOf ([listT (ws.map numT), .var (1 : ℕ)].map σ'.1.applyTerm) = 2 * ws.length + 2 ∧
      (σ'.1.applyTerm (.var (0 : ℕ))).size = 2 * ((zs ++ [z]).filter (0 < ·)).length + 1 := by
  have good : inTerms.Good (Subst.id terms, 1) := empty_good arithmetic 1
  have whole : prefixed (zs ++ [z]) (listT (ws.map numT)) = listT ((zs ++ [z] ++ ws).map numT) := by
    rw [prefixed, listT, listT, List.map_append (l₁ := zs ++ [z]), List.foldr_append]
  have closed : ∀ (v : Subst terms) (l : List ℤ), v.applyTerm (listT (l.map numT)) = listT (l.map numT) :=
    fun v l => value_numbers v l _
  have knownList : ∀ l : List ℤ, inTerms.Knows (Subst.id terms, 1) (listT (l.map numT)) := fun l =>
    knows_numbers (inTerms.knows_inst (k := 0) (ofTree (.atom "[]")) (frame := Fin.elim0) nofun) l
  have free : inTerms.Free (Subst.id terms, 1) [.var (0 : ℕ)] ∅ :=
    (substitution_free_iff good.1).mpr ⟨[(0 : ℕ)], rfl, List.nodup_singleton _, fun _ no => no.elim⟩
  have called : Called inTerms Set.univ (fun _ => ()) (Subst.id terms, 1)
      [listT ((zs ++ [z] ++ ws).map numT), .var (0 : ℕ)]
        [some fun _ => prefixed (zs ++ [z]) (listT (ws.map numT)), none] :=
    { good := good
      known := fun a member => by
        rcases List.mem_cons.mp member with rfl | member
        · exact knownList _
        · obtain rfl := List.mem_singleton.mp member
          exact knows_earlier (name := id) arithmetic Nat.one_pos _
      inside := fun v _ => ⟨Set.mem_univ _, .cons (fun x same => by
        obtain rfl := Option.some.inj same
        exact (closed v _).trans whole.symm) (.cons nofun .nil)⟩
      free := fun v member l meets => by
        rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
        · cases meets
        · cases (List.forall₂_cons.mp meets).2
        · obtain rfl := (List.forall₂_cons.mp meets).1 _ rfl
          obtain ⟨v', inside, -, same⟩ := free v member [y] rfl
          exact ⟨v', inside, rfl, List.cons_eq_cons.mpr ⟨(closed v' _).trans whole.symm, same⟩⟩
        · cases (List.forall₂_cons.mp (List.forall₂_cons.mp meets).2).2
      stable := fun _ _ _ => rfl }
  have left : Bounded inTerms Set.univ (fun _ => ()) (Subst.id terms, 1) [listT (ws.map numT)]
      [some fun _ => listT (ws.map numT)] :=
    { good := good
      known := fun a member => by
        obtain rfl := List.mem_singleton.mp member
        exact knownList ws
      inside := fun v _ => ⟨Set.mem_univ _, .cons (fun x same => by
        obtain rfl := Option.some.inj same
        exact closed v ws) .nil⟩ }
  obtain ⟨m, m', n, n', as', K, K', -, -, loops, turn, values⟩ := positives_piece (D := Set.univ)
    (d := .only) (P := positives) (tries := allTried positives Unit) rfl (fun _ => rfl) zs z
      fun _ => listT (ws.map numT)
  have fits := fun ω inside l meets => loops.meets (fun _ _ => atomT "[]") ω inside _
    (turn.meets (fun _ _ => atomT "[]") ω inside l meets)
  obtain ⟨σ', unified, handed⟩ := positives_store (K := fun ω l => K ω (K' ω l)) called left values fits
  refine ⟨σ', unified, ?_,
    positives_read (K := fun ω l => K ω (K' ω l)) called left values fits handed⟩
  have none_ := positives_unread (ts := []) called left fits handed (fun _ member =>
    (List.not_mem_nil member).elim) fun v member l meets =>
      let ⟨v', inside, sameWorld, same⟩ := called.free v member l meets
      ⟨v', inside, sameWorld, fun _ member => (List.not_mem_nil member).elim, same⟩
  refine none_.trans ?_
  have size : (listT (ws.map numT)).size = 2 * ws.length + 1 := cells_numbers ws _
  change ((Subst.id terms).applyTerm (listT (ws.map numT))).size + 0 + 1 = _
  rw [closed, size]

end Held

/-! ## Examples that the kernel runs -/

/-- `cleaningUp` after its first step: the call is the next goal. -/
def calledNow (P : Clauses) (l : List ℤ) : MixedState :=
  askingStep heights (extras.questions.agenda _)
    (prologAmong kernelStore (changing P P) extras .inr).rules (fromBottom (cleaningUp l))

/-- **A piece of two elements** of `p([3, 0, 5, 2], S)`: after two units of time it hands over `S = [3|Y]`
and the call `p([5, 2], Y)`. With this the search writes the same as without it. (This search looks at no
clause before it tries it. So at the end of the list the second one still waits, and `c` comes last. A search
with an index writes `c` first, with this piece and without it.) -/
theorem piece_of_two :
    (((pieceOf kernelStore 2 (calledNow positives [3, 0, 5, 2])).bind (·.result)).map fun r =>
        (r.2, match r.1.pending with
          | (_, .inr ⟨.inl (.atom (.call _ args)) :: _, σ⟩) :: _ =>
              (.var 0 :: args).map fun a => tree (σ.1.applyTerm a)
          | _ => [])) =
        some (2, [.pair (.num 3) (.var 1), .pair (.num 5) (.pair (.num 2) (.atom "[]")), .var 1]) ∧
      ((pieceOf kernelStore 2 (calledNow positives [3, 0, 5, 2])).bind (·.result)).map
          (fun r => written positives positives 80 [0] r.1) =
        some (written positives positives 80 [0] (calledNow positives [3, 0, 5, 2])) ∧
      written positives positives 80 [0] (calledNow positives [3, 0, 5, 2]) =
        [.inl "r", .inr [.pair (.num 3) (.pair (.num 5) (.pair (.num 2) (.atom "[]")))], .inl "c"] := by
  decide +kernel

/-- `p([X|Xs], [X|Ys]) :- 0 < X, p(Xs, Ys).  p([X|Xs], Ys) :- X < 1, p(Xs, Ys).  p([], []).` For a positive
number the second clause still waits, and fails at its test. -/
def sieve : Clauses :=
  [clause .p 3 [cons (.slot 0) (.slot 1), cons (.slot 0) (.slot 2)]
      (less (.num 0) (.slot 0) ,, call .p [.slot 1, .slot 2]),
    clause .p 3 [cons (.slot 0) (.slot 1), .slot 2]
      (less (.slot 0) (.num 1) ,, call .p [.slot 1, .slot 2]),
    clause .p 0 [nil, nil]]

/-- **The next call hands over in the middle.** Its result so far is `made`, with a new variable where it
is open, and the call for the list `left` with this variable is still to be made. If `mark`, a goal that
fails takes the place of the call. -/
def handing (mark : Bool) (made : Term terms → Term terms) (left : List ℤ) (x : MixedState) :
    Option MixedState :=
  match x.pending with
  | (j, .inr ⟨.inl (.atom (.call rel [_, out])) :: goals, σ⟩) :: rest =>
      (kernelStore.unify out (made (.var σ.2)) (σ.1, σ.2 + 1)).map fun σ' =>
        ⟨x.found, answerOn j mark ⟨.inl (.atom (.call rel [listT (left.map numT), .var σ.2])) :: goals, σ'⟩
          ⟨.inl .fail :: goals, σ⟩ ++ rest, x.raised⟩
  | _ => none

/-- **Wherever the loop hands over, the same is written.** `p([3, 0, 2], S)` leaves alternatives behind, so
`c` is written after `r` and the answer `S = [3, 2]`. So it is if the loop hands over after `3`, with
`S = [3|Y]`; after `0`, with the same; and after `2`, with `S = [3, 2|Y]`. -/
theorem any_cut :
    written sieve sieve 60 [0] (calledNow sieve [3, 0, 2]) =
        [.inl "r", .inr [.pair (.num 3) (.pair (.num 2) (.atom "[]"))], .inl "c"] ∧
      ((handing true (pairT (numT 3)) [0, 2] (calledNow sieve [3, 0, 2])).map (written sieve sieve 60 [0])) =
        some [.inl "r", .inr [.pair (.num 3) (.pair (.num 2) (.atom "[]"))], .inl "c"] ∧
      ((handing true (pairT (numT 3)) [2] (calledNow sieve [3, 0, 2])).map (written sieve sieve 60 [0])) =
        some [.inl "r", .inr [.pair (.num 3) (.pair (.num 2) (.atom "[]"))], .inl "c"] ∧
      ((handing true (fun y => pairT (numT 3) (pairT (numT 2) y)) [] (calledNow sieve [3, 0, 2])).map
          (written sieve sieve 60 [0])) =
        some [.inl "r", .inr [.pair (.num 3) (.pair (.num 2) (.atom "[]"))], .inl "c"] := by
  decide +kernel

/-- **A piece has to say whether anything was left.** In `p([3], S)` the first turn leaves the second clause
waiting, and the rest leaves nothing. If the piece keeps this to itself, the cleanup finds nothing, and
writes `c` before `r`. -/
theorem without_the_mark :
    written sieve sieve 60 [0] (calledNow sieve [3]) =
        [.inl "r", .inr [.pair (.num 3) (.atom "[]")], .inl "c"] ∧
      ((handing true (pairT (numT 3)) [] (calledNow sieve [3])).map (written sieve sieve 60 [0])) =
        some [.inl "r", .inr [.pair (.num 3) (.atom "[]")], .inl "c"] ∧
      ((handing false (pairT (numT 3)) [] (calledNow sieve [3])).map (written sieve sieve 60 [0])) =
        some [.inl "c", .inl "r", .inr [.pair (.num 3) (.atom "[]")]] := by
  decide +kernel

/-- **An error in a later piece is the error of the call.** `positives([3, foo], S)` raises an error at the
second element. If the loop has handed over `S = [3|Y]` before, the call `positives([foo], Y)` raises the
same one. -/
theorem error_in_a_later_piece :
    shows (termStore (σ := terms) id arithmetic) (fixed positives)
        (ask 1 (call .p [cons (.num 3) (cons (.atom "foo") nil), .slot 0])) 40 =
          ([], true, some .notNumber) ∧
      shows (termStore (σ := terms) id arithmetic) (fixed positives)
        (ask 2 (same (.slot 0) (cons (.num 3) (.slot 1)) ,, call .p [cons (.atom "foo") nil, .slot 1])) 40 =
          ([], true, some .notNumber) := by
  rw [← kernelStore_is]
  decide +kernel

/-- **A piece is handed over too early**, if a later clause could still answer. `p(1, S)` answers `[]` by
its second clause, when `q(1, T)` in the first one has failed. If `S = [1|T]` and the call of `q` are handed
over in the place of the call, there is no answer. -/
theorem handed_over_too_early :
    shows (termStore (σ := terms) id arithmetic) (fixed early) (ask 1 (call .p [.num 1, .slot 0])) 20 =
        ([[.atom "[]"]], true, none) ∧
      shows (termStore (σ := terms) id arithmetic) (fixed early)
        (ask 2 (same (.slot 0) (cons (.num 1) (.slot 1)) ,, call .q [.num 1, .slot 1])) 20 =
          ([], true, none) := by
  rw [← kernelStore_is]
  decide +kernel

/-- A store in which the goal `X₀ = [_|T], var(T)` waits for the variable `X₀`, as after `freeze/2`. The
unification that gives `X₀` a value wakes it, and fails if it fails. -/
def lookingStore : StoreAlgebra (Term terms) (Subst terms × ℕ) Op :=
  { kernelStore with
    unify := fun p a store => (kernelStore.unify p a store).filter fun store' =>
      match tree (store.1.applyTerm (.var 0)), tree (store'.1.applyTerm (.var 0)) with
      | .var _, .var _ => true
      | .var _, .pair _ (.var _) => true
      | .var _, _ => false
      | _, _ => true }

/-- **A goal that waits for the result sees how far the piece has gone.** With `S = [_|T], var(T)` waiting
for `S`, the call `positives([3, 2], S)` answers `[3, 2]`: when `S` gets its first cell, the rest is not
known yet. The same holds after a piece of one element. A piece of two elements gives `S` two cells at
once; the goal fails, and there is no answer. So a result for which a goal waits is no place. -/
theorem waiting_goal_sees_the_piece :
    shows lookingStore (fixed positives)
        (ask 1 (call .p [cons (.num 3) (cons (.num 2) nil), .slot 0])) 40 =
          ([[.pair (.num 3) (.pair (.num 2) (.atom "[]"))]], true, none) ∧
      shows lookingStore (fixed positives)
        (ask 2 (same (.slot 0) (cons (.num 3) (.slot 1)) ,, call .p [cons (.num 2) nil, .slot 1])) 40 =
          ([[.pair (.num 3) (.pair (.num 2) (.atom "[]")), .pair (.num 2) (.atom "[]")]], true, none) ∧
      shows lookingStore (fixed positives)
        (ask 2 (same (.slot 0) (cons (.num 3) (cons (.num 2) (.slot 1))) ,, call .p [nil, .slot 1])) 40 =
          ([], true, none) := by
  decide +kernel

end ISOProlog.ClausesWithControl.PlaceControls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.PlaceControls.positives_piece
#print axioms ISOProlog.ClausesWithControl.PlaceControls.positives_store
#print axioms ISOProlog.ClausesWithControl.PlaceControls.pieces_never_tell
#print axioms ISOProlog.ClausesWithControl.PlaceControls.positives_in_pieces
#print axioms ISOProlog.ClausesWithControl.PlaceControls.cleaning_up_in_pieces
#print axioms ISOProlog.ClausesWithControl.PlaceControls.positives_unread
#print axioms ISOProlog.ClausesWithControl.PlaceControls.positives_read
#print axioms ISOProlog.ClausesWithControl.PlaceControls.positives_held
#print axioms ISOProlog.ClausesWithControl.PlaceControls.piece_of_two
#print axioms ISOProlog.ClausesWithControl.PlaceControls.any_cut
#print axioms ISOProlog.ClausesWithControl.PlaceControls.without_the_mark
#print axioms ISOProlog.ClausesWithControl.PlaceControls.error_in_a_later_piece
#print axioms ISOProlog.ClausesWithControl.PlaceControls.handed_over_too_early
#print axioms ISOProlog.ClausesWithControl.PlaceControls.waiting_goal_sees_the_piece

end Axioms
