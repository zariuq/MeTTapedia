module

public import Mettapedia.GSLT.Compilation.EvaluationComparisonStrategy
public import Mettapedia.OSLF.Framework.GeneralCanonicalQueryOccurrences
public import Mettapedia.Languages.Megalodon.AuthoredConversion

/-!
# The comparison evaluates Megalodon's terms by the authored strategy

`AuthoredConversion` is about the comparison derived from Megalodon's module. Its evaluation of one term is the one that
the module's strategy defines (`ends_iff_evaluates`): the strategy visits the function of an application, at most one
rewrite fires at a root, and the comparison finds the function where the strategy does. The refocusing machine derived
from the strategy has exactly these runs (`LocalStrategy.machine_iff`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.AuthoredConversion

open Mettapedia.GSLT.Compilation
open Mettapedia.GSLT.Control.Comparison
open Mettapedia.GSLT.Control.LocalStrategy (Item Word Evaluates)
open Mettapedia.GSLT.Control.AuthoredEvaluation.Named (parameters)
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.OSLF.Framework.GeneralCanonicalAgreement (matchArgs_length_le_one)
open EvaluationComparison (Theory Field Slot split join join_split)

variable {S : Theory}

namespace Reads

theorem mem_of_lookup {α : Type} {c : String} {w : α} : ∀ {l : List (String × α)}, l.lookup c = some w → (c, w) ∈ l
  | (d, v) :: l, found => by
      by_cases same : c == d
      · simp only [List.lookup_cons, same] at found
        cases found
        rw [eq_of_beq same]
        exact List.mem_cons_self
      · simp only [List.lookup_cons, same] at found
        exact List.mem_cons_of_mem _ (mem_of_lookup found)

/-- What the strategy does at a term: it tries the root, after the function of an application. -/
theorem visits (reads : Reads S) (t : Pattern) : S.program.interface.word S.mode t = [.root] ∨
    ∃ c args, t = .apply c args ∧ c ∈ ["App", "TypeApp"] ∧
      S.program.interface.word S.mode t = [.field "function" none, .root] := by
  cases t with
  | apply c args =>
      rw [reads.word_eq]
      cases found : words.lookup c with
      | none => exact .inl rfl
      | some w =>
          have listed := mem_of_lookup found
          simp only [words, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at listed
          rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            first | exact .inl rfl | exact .inr ⟨_, args, rfl, by simp, rfl⟩
  | _ => exact .inl rfl

/-- The strategy visits fields plainly. -/
theorem plain_visits (reads : Reads S) : S.Plain := by
  intro t item member
  rcases reads.visits t with word | ⟨_, _, _, _, word⟩ <;> rw [word] at member
  · exact .inl (List.mem_singleton.mp member)
  · rcases List.mem_cons.mp member with rfl | member
    · exact .inr ⟨_, rfl⟩
    · exact .inl (List.mem_singleton.mp member)

theorem matches_lambda (x : String) (t : Pattern) : (matchPattern (.lambda none (.fvar x)) t).length ≤ 1 := by
  cases t <;> simp [matchPattern]

theorem matches_apply {c : String} {ps : List Pattern} (each : ∀ p ∈ ps, ∀ t, (matchPattern p t).length ≤ 1)
    (t : Pattern) : (matchPattern (.apply c ps) t).length ≤ 1 := by
  cases t with
  | apply d ts =>
      simp only [matchPattern]
      split
      · exact matchArgs_length_le_one each ts
      · simp
  | _ => simp [matchPattern]

/-- A beta has at most one match, and it is at its own application. -/
theorem fired_beta (i : ℕ) (t : Pattern) : (fired i betaLeft t).length ≤ 1 ∧
    ((∀ args, t ≠ .apply "App" args) → fired i betaLeft t = []) := by
  constructor
  · simp only [fired, List.length_map, betaLeft]
    refine matches_apply (fun p member => ?_) t
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · refine matches_apply fun q member => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · intro t; simp [matchPattern]
      · exact matches_lambda "body"
    · intro t; simp [matchPattern]
  · intro other
    cases t with
    | apply d args =>
        have ne : "App" ≠ d := by rintro rfl; exact other args rfl
        simp [fired, betaLeft, matchPattern, ne]
    | _ => simp [fired, betaLeft, matchPattern]

theorem fired_typeBeta (i : ℕ) (t : Pattern) : (fired i typeBetaLeft t).length ≤ 1 ∧
    ((∀ args, t ≠ .apply "TypeApp" args) → fired i typeBetaLeft t = []) := by
  constructor
  · simp only [fired, List.length_map, typeBetaLeft]
    refine matches_apply (fun p member => ?_) t
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · refine matches_apply fun q member => ?_
      obtain rfl := List.mem_singleton.mp member
      exact matches_lambda "body"
    · intro t; simp [matchPattern]
  · intro other
    cases t with
    | apply d args =>
        have ne : "TypeApp" ≠ d := by rintro rfl; exact other args rfl
        simp [fired, typeBetaLeft, matchPattern, ne]
    | _ => simp [fired, typeBetaLeft, matchPattern]

/-- At most one rewrite fires at a root. -/
theorem single (reads : Reads S) : S.Single := by
  intro t
  rw [reads.roots]
  by_cases app : ∃ args, t = .apply "App" args
  · obtain ⟨args, rfl⟩ := app
    rw [(fired_typeBeta 1 _).2 fun _ eq => by simp at eq, List.append_nil]
    exact (fired_beta 0 _).1
  · rw [(fired_beta 0 t).2 fun args eq => app ⟨args, eq⟩, List.nil_append]
    exact (fired_typeBeta 1 t).1

/-- The comparison finds the function of an application where the strategy does. -/
theorem follows (reads : Reads S) : S.Follows := by
  intro t f mode rest visited
  rcases reads.visits t with word | ⟨c, args, rfl, listed, word⟩
  · rw [word] at visited
    simp at visited
  · rw [word] at visited
    obtain ⟨rfl, rfl⟩ : f = "function" ∧ mode = none := by simpa using visited
    have shape := reads.function c listed
    unfold plainFields at shape
    cases read : parameters S.program.presentation c with
    | error _ => simp [read, Except.toOption] at shape
    | ok ps =>
        simp only [read, Except.toOption, Option.map_some, Option.some.injEq] at shape
        obtain ⟨q₁, q₂, rfl⟩ : ∃ q₁ q₂, ps = [q₁, q₂] := by
          have := congrArg List.length shape
          simp only [List.length_map, List.length_cons, List.length_nil] at this
          exact List.length_eq_two.mp this
        simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at shape
        obtain ⟨⟨name₁, plain₁⟩, name₂, -⟩ := shape
        obtain ⟨more, fields, names⟩ : ∃ more, S.fields c = .term :: more ∧ (S.partNames c).idxOf "function" = 0 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
          rcases listed with rfl | rfl
          · refine ⟨[.term], reads.fields_eq (fs := [("function", .term), ("argument", .term)]) (by simp [constructors]), ?_⟩
            rw [reads.partNames_eq (c := "App") (fs := [("function", .term), ("argument", .term)]) (by simp [constructors])]
            rfl
          · refine ⟨[.fixed], reads.fields_eq (fs := [("function", .term), ("argument", .fixed)]) (by simp [constructors]), ?_⟩
            rw [reads.partNames_eq (c := "TypeApp") (fs := [("function", .term), ("argument", .fixed)])
              (by simp [constructors])]
            rfl
        cases q₁ with
        | simple name type =>
            cases args with
            | nil =>
                have none : S.focus (.apply c []) "function" rest = none := by simp [Theory.focus, split]
                rw [none]
                have missing : S.program.interface.locate (.apply c []) "function" = Option.none := by
                  simp [EvaluationLocalWords.Program.interface, EvaluationLocalWords.Program.strategies,
                    EvaluationLocalWords.Strategies.interface, EvaluationLocalWords.place, read, Except.toOption,
                    Option.bind]
                  split <;> simp
                rw [missing]
                exact .none
            | cons x xs =>
                have found : S.focus (.apply c (x :: xs)) "function" rest =
                    some (x, ⟨c, .part none :: (split more xs).1, some (0, rest)⟩, (split more xs).2) := by
                  simp [Theory.focus, fields, names, split]
                have place : S.program.interface.locate (.apply c (x :: xs)) "function" =
                    some ⟨x, fun v => .apply c (v :: xs)⟩ := by
                  have slot : Mettapedia.GSLT.Control.LocalStrategy.namedSlot [.simple name type, q₂] "function" =
                      some ⟨0, by simp⟩ := by
                    have first : (TermParam.simple name type).bodyName = "function" := name₁
                    simp [Mettapedia.GSLT.Control.LocalStrategy.namedSlot, List.finRange_succ, first, name₂]
                  simp [EvaluationLocalWords.Program.interface, EvaluationLocalWords.Program.strategies,
                    EvaluationLocalWords.Strategies.interface, EvaluationLocalWords.place, read, Except.toOption, slot]
                rw [found, place]
                exact .some ⟨rfl, fun v => by simp [EvaluationComparison.fill, EvaluationComparison.Key.form, join, join_split]⟩
        | _ => simp at plain₁

end Reads

/-- **The comparison evaluates a term to a value exactly when the authored strategy does.** -/
theorem ends_iff_evaluates (reads : Reads S) {t : Pattern} {c : String} {args : List Pattern} :
    (∃ k ps, S.language.Ends t [] (.value k ps) ∧ k.form ps = .apply c args) ↔
      ∃ events, Evaluates S.program.interface S.mode t (S.program.interface.word S.mode t) events (.apply c args) := by
  constructor
  · rintro ⟨k, ps, ends, eq⟩
    exact eq ▸ Theory.evaluates_of_ends reads.follows ends
  · rintro ⟨events, gives⟩
    exact Theory.ends_of_evaluates reads.follows reads.plain_visits reads.single gives

#print axioms ends_iff_evaluates

end Mettapedia.Languages.Megalodon.AuthoredConversion
