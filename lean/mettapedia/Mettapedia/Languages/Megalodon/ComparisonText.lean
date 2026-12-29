module

public import Mettapedia.GSLT.Compilation.ScopeLibrary
import all Mettapedia.GSLT.Compilation.ScopeLibrary
public import Mettapedia.GSLT.Compilation.ProgramText.PositiveText

/-!
# A positive Transform presentation for Megalodon conversion

The comparison uses a machine for reduction, questions about pairs of
terms and the library of scope operations. The presentation names each
contraction used by the observation semantics. The reading theorem
applies to arbitrary labels, including changes to administrative names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.ComparisonText

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.Compilation.ProgramText
open Mettapedia.GSLT.Compilation.ProgramText.Scope (zero succ two three clauses)
open Mettapedia.GSLT.Compilation.EvaluationLocalWords.Publication (form)
open Mettapedia.GSLT.Compilation.EvaluationLocalWords.PortRules (str cells)

/-! ## The atoms of the program -/

/-- The sort of the terms that compute. -/
def tm : Atom := str "Tm"
/-- The end of a list. -/
def nil : Atom := .symbol "nil"
/-- A list. -/
def cell (a b : Atom) : Atom := form "cell" [a, b]
/-- A constructor and its arguments. -/
def ap (c arguments : Atom) : Atom := form "ap" [c, arguments]
/-- A constructor of the module. -/
def con (c : String) (arguments : List Atom) : Atom := ap (str c) (cells arguments)
/-- A bound variable. -/
def bv (i : Atom) : Atom := form "bv" [i]
/-- A free name. -/
def fv (i : Atom) : Atom := form "fv" [i]
/-- An application to a term. -/
def app (f a : Atom) : Atom := con "App" [f, a]
/-- An application to a type. -/
def typeApp (f a : Atom) : Atom := con "TypeApp" [f, a]
/-- An abstraction over terms. -/
def lam (a b : Atom) : Atom := con "Lam" [a, form "lam" [.symbol "none", b]]
/-- An abstraction over types. -/
def typeLam (b : Atom) : Atom := con "TypeLam" [form "lam" [.symbol "none", b]]
/-- An implication. -/
def imp (p q : Atom) : Atom := con "Imp" [p, q]
/-- A quantification over terms. -/
def all (a b : Atom) : Atom := con "All" [a, form "lam" [.symbol "none", b]]
/-- A quantification over types. -/
def typeAll (b : Atom) : Atom := con "TypeAll" [form "lam" [.symbol "none", b]]

/-- No frames. -/
def halt : Atom := con "CekHalt_Tm" []
/-- A frame of an application to a term, and the frames outside. -/
def appFrame (a k : Atom) : Atom := con "CekFrame_App_0" [a, k]
/-- A frame of an application to a type, and the frames outside. -/
def typeAppFrame (a k : Atom) : Atom := con "CekFrame_TypeApp_0" [a, k]
/-- A term is evaluated under frames. -/
def eval (t k : Atom) : Atom := con "CekEval_Tm" [t, k]
/-- A value goes back to the frames. -/
def returned (t k : Atom) : Atom := con "CekApply_Tm" [t, k]
/-- A rewrite is tried at an application to a value. -/
def reduce (t k : Atom) : Atom := con "CekReduce_Tm" [t, k]
/-- An evaluation has given a value. -/
def finished (t : Atom) : Atom := con "CekDone_Tm" [t]

/-- The evaluation that began at `start` is at `c`. -/
def state (start c : Atom) : Atom := form "at" [start, c]
/-- It has ended. -/
def ended (start e : Atom) : Atom := form "ended" [start, e]
/-- The end is a value. -/
def done (t : Atom) : Atom := form "done" [t]
/-- The end is a head under frames. -/
def stuck (h k : Atom) : Atom := form "stuck" [h, k]
/-- What waits at a head. -/
def entry (h e : Atom) : Atom := form "entry" [h, e]
/-- A definition, with its place in the order of declaration. -/
def body (place t : Atom) : Atom := form "body" [place, t]
/-- Nothing. -/
def none_ : Atom := .symbol "none"
/-- An atom of a relation, with its place. -/
def holds (relation place fields : Atom) : Atom := form "holds" [relation, place, fields]
/-- A constructor that no equation is about. -/
def plain (c : Atom) : Atom := form "plain" [c]
/-- Are two terms convertible? -/
def compare (s a b : Atom) : Atom := form "compare" [s, a, b]
/-- They are, or they are not. -/
def compared (s a b r : Atom) : Atom := form "compared" [s, a, b, r]
/-- Yes. -/
def yes : Atom := .symbol "yes"
/-- No. -/
def no : Atom := .symbol "no"
/-- Two ends are awaited. -/
def wait (s a b x y : Atom) : Atom := form "wait" [s, a, b, x, y]
/-- The left end is awaited. -/
def waitLeft (s a b x w : Atom) : Atom := form "wait-left" [s, a, b, x, w]
/-- The right end is awaited. -/
def waitRight (s a b v y : Atom) : Atom := form "wait-right" [s, a, b, v, y]
/-- Two ends meet. -/
def meet (s a b v w : Atom) : Atom := form "meet" [s, a, b, v, w]
/-- Two terms to compare. -/
def pair (s a b : Atom) : Atom := form "pair" [s, a, b]
/-- The pairs of parts that are left to compare. -/
def pairs (s a b ps : Atom) : Atom := form "pairs" [s, a, b, ps]
/-- The frames that are left to compare, under one head. -/
def spine (s a b h k l m n : Atom) : Atom := form "spine" [s, a, b, h, k, l, m, n]
/-- The same, with the parts of one frame left. -/
def along (s a b h k l ps m n : Atom) : Atom := form "along" [s, a, b, h, k, l, ps, m, n]
/-- The frames differ. -/
def differ (s a b h k l : Atom) : Atom := form "differ" [s, a, b, h, k, l]
/-- The term of a head under frames: `t` under `r` is left to put together. -/
def whole (h k t r : Atom) : Atom := form "whole" [h, k, t, r]
/-- The question of the run. -/
def question (s a b : Atom) : Atom := form "question" [s, a, b]
/-- Its answer. -/
def verdict (r : Atom) : Atom := form "verdict" [r]
/-- Two atoms differ. -/
def apart (a b : Atom) : Atom := form "/=" [a, b]
/-- A number is below another. -/
def below (a b : Atom) : Atom := form "<" [a, b]

/-! ## The rules -/

section Rules

abbrev a : Atom := .var "a"
abbrev b : Atom := .var "b"
abbrev c : Atom := .var "c"
abbrev d : Atom := .var "d"
abbrev g : Atom := .var "g"
abbrev h : Atom := .var "h"
abbrev k : Atom := .var "k"
abbrev l : Atom := .var "l"
abbrev m : Atom := .var "m"
abbrev n : Atom := .var "n"
abbrev r : Atom := .var "r"
abbrev s : Atom := .var "s"
abbrev t : Atom := .var "t"
abbrev v : Atom := .var "v"
abbrev v0 : Atom := .var "v0"
abbrev v1 : Atom := .var "v1"
abbrev v2 : Atom := .var "v2"
abbrev v3 : Atom := .var "v3"
abbrev v4 : Atom := .var "v4"
abbrev v5 : Atom := .var "v5"
abbrev v6 : Atom := .var "v6"
abbrev v7 : Atom := .var "v7"
abbrev v8 : Atom := .var "v8"
abbrev v9 : Atom := .var "v9"
abbrev w : Atom := .var "w"
abbrev x : Atom := .var "x"
abbrev xs : Atom := .var "xs"
abbrev y : Atom := .var "y"
abbrev ys : Atom := .var "ys"

/-- The evaluation of one term. -/
def machine : List Rule :=
  [⟨[state v0 (reduce (app (lam v1 v2) v3) v4)], [], [ask "instantiate" (three zero v3 v2)]⟩,
    ⟨[state v0 (reduce (app (lam v1 v2) v3) v4), reply "instantiate" (three zero v3 v2) v5], [],
      [state v0 (eval v5 v4)]⟩,
    ⟨[state v0 (reduce (typeApp (typeLam v1) v2) v3)], [], [ask "instantiate" (three zero v2 v1)]⟩,
    ⟨[state v0 (reduce (typeApp (typeLam v1) v2) v3), reply "instantiate" (three zero v2 v1) v4], [],
      [state v0 (eval v4 v3)]⟩,
    ⟨[state v0 (eval (lam v1 v2) v3)], [], [state v0 (returned (lam v1 v2) v3)]⟩,
    ⟨[state v0 (eval (typeLam v1) v2)], [], [state v0 (returned (typeLam v1) v2)]⟩,
    ⟨[state v0 (eval (imp v1 v2) v3)], [], [state v0 (returned (imp v1 v2) v3)]⟩,
    ⟨[state v0 (eval (all v1 v2) v3)], [], [state v0 (returned (all v1 v2) v3)]⟩,
    ⟨[state v0 (eval (typeAll v1) v2)], [], [state v0 (returned (typeAll v1) v2)]⟩,
    ⟨[state v0 (eval (app v1 v2) v3)], [], [state v0 (eval v1 (appFrame v2 v3))]⟩,
    ⟨[state v0 (returned v1 (appFrame v2 v3))], [], [state v0 (reduce (app v1 v2) v3)]⟩,
    ⟨[state v0 (eval (typeApp v1 v2) v3)], [], [state v0 (eval v1 (typeAppFrame v2 v3))]⟩,
    ⟨[state v0 (returned v1 (typeAppFrame v2 v3))], [], [state v0 (reduce (typeApp v1 v2) v3)]⟩,
    ⟨[state v0 (returned v1 halt)], [], [state v0 (finished v1)]⟩,
    ⟨[state v0 (finished v1)], [], [ended v0 (done v1)]⟩,
    ⟨[state v0 (eval (bv v1) v2)], [], [ended v0 (stuck (bv v1) v2), entry (bv v1) none_]⟩,
    ⟨[state v0 (eval (fv v1) v2)], [], [ended v0 (stuck (fv v1) v2), entry (fv v1) none_]⟩,
    ⟨[state v0 (eval (ap (str "Named") v1) v2)], [], [ended v0 (stuck (ap (str "Named") v1) v2)]⟩,
    ⟨[state v0 (eval (ap (str "Prim") v1) v2)], [],
      [ended v0 (stuck (ap (str "Prim") v1) v2), entry (ap (str "Prim") v1) none_]⟩,
    ⟨[state v0 (reduce (app (ap v1 v2) v3) v4)], [apart v1 (str "Lam")],
      [ended v0 (stuck (ap v1 v2) (appFrame v3 v4)), entry (ap v1 v2) none_]⟩,
    ⟨[state v0 (reduce (typeApp (ap v1 v2) v3) v4)], [apart v1 (str "TypeLam")],
      [ended v0 (stuck (ap v1 v2) (typeAppFrame v3 v4)), entry (ap v1 v2) none_]⟩]

/-- Two values, and two frames, part by part. -/
def parts : List Rule :=
  [⟨[meet v0 v1 v2 (done (lam v3 v4)) (done (lam v3 v5))], [], [pairs v0 v1 v2 (cell (pair tm v4 v5) nil)]⟩,
    ⟨[meet v0 v1 v2 (done (lam v3 v4)) (done (lam v5 v6))], [apart v3 v5], [compared v0 v1 v2 no]⟩,
    ⟨[meet v0 v1 v2 (done (typeLam v3)) (done (typeLam v4))], [], [pairs v0 v1 v2 (cell (pair tm v3 v4) nil)]⟩,
    ⟨[meet v0 v1 v2 (done (imp v3 v4)) (done (imp v5 v6))], [],
      [pairs v0 v1 v2 (cell (pair tm v3 v5) (cell (pair tm v4 v6) nil))]⟩,
    ⟨[meet v0 v1 v2 (done (all v3 v4)) (done (all v3 v5))], [], [pairs v0 v1 v2 (cell (pair tm v4 v5) nil)]⟩,
    ⟨[meet v0 v1 v2 (done (all v3 v4)) (done (all v5 v6))], [apart v3 v5], [compared v0 v1 v2 no]⟩,
    ⟨[meet v0 v1 v2 (done (typeAll v3)) (done (typeAll v4))], [], [pairs v0 v1 v2 (cell (pair tm v3 v4) nil)]⟩,
    ⟨[spine v0 v1 v2 v3 v4 v5 (appFrame v6 v7) (appFrame v8 v9)], [],
      [along v0 v1 v2 v3 v4 v5 (cell (pair tm v6 v8) nil) v7 v9]⟩,
    ⟨[whole v0 v1 v2 (appFrame v3 v4)], [], [whole v0 v1 (app v2 v3) v4]⟩,
    ⟨[spine v0 v1 v2 v3 v4 v5 (typeAppFrame v6 v7) (typeAppFrame v6 v8)], [], [along v0 v1 v2 v3 v4 v5 nil v7 v8]⟩,
    ⟨[whole v0 v1 v2 (typeAppFrame v3 v4)], [], [whole v0 v1 (typeApp v2 v3) v4]⟩,
    ⟨[spine v0 v1 v2 v3 v4 v5 (typeAppFrame v6 v7) (typeAppFrame v8 v9)], [apart v6 v8], [differ v0 v1 v2 v3 v4 v5]⟩]

/-- What a question asks, and which contraction that waits fires. -/
def questions : List Rule :=
  [⟨[compare tm v0 v1], [apart v0 v1],
      [state (eval v0 halt) (eval v0 halt), state (eval v1 halt) (eval v1 halt),
      wait tm v0 v1 (eval v0 halt) (eval v1 halt)]⟩,
    ⟨[differ tm v0 v1 v2 v3 v4, entry v2 (body v5 v6)], [],
      [state (eval v6 v3) (eval v6 v3), state (eval v6 v4) (eval v6 v4), wait tm v0 v1 (eval v6 v3) (eval v6 v4)]⟩,
    ⟨[meet tm v0 v1 (stuck v2 v3) (stuck v4 v5), entry v2 (body v6 v7), entry v4 (body v8 v9)],
      [apart v2 v4, below v6 v8], [state (eval v9 v5) (eval v9 v5), waitRight tm v0 v1 (stuck v2 v3) (eval v9 v5)]⟩,
    ⟨[meet tm v0 v1 (stuck v2 v3) (stuck v4 v5), entry v2 (body v6 v7), entry v4 (body v8 v9)],
      [apart v2 v4, below v8 v6], [state (eval v7 v3) (eval v7 v3), waitLeft tm v0 v1 (eval v7 v3) (stuck v4 v5)]⟩,
    ⟨[meet tm v0 v1 (stuck v2 v3) (stuck v4 v5), entry v2 (body v6 v7), entry v4 (body v6 v8)], [apart v2 v4],
      [state (eval v7 v3) (eval v7 v3), waitLeft tm v0 v1 (eval v7 v3) (stuck v4 v5)]⟩,
    ⟨[meet tm v0 v1 (stuck v2 v3) (stuck v4 v5), entry v2 none_, entry v4 (body v6 v7)], [],
      [state (eval v7 v5) (eval v7 v5), waitRight tm v0 v1 (stuck v2 v3) (eval v7 v5)]⟩,
    ⟨[meet tm v0 v1 (stuck v2 v3) (stuck v4 v5), entry v2 (body v6 v7), entry v4 none_], [],
      [state (eval v7 v3) (eval v7 v3), waitLeft tm v0 v1 (eval v7 v3) (stuck v4 v5)]⟩,
    ⟨[meet tm v0 v1 (done (ap v2 v3)) (stuck v4 v5), plain v2, entry v4 (body v6 v7)], [],
      [state (eval v7 v5) (eval v7 v5), waitRight tm v0 v1 (done (ap v2 v3)) (eval v7 v5)]⟩,
    ⟨[meet tm v0 v1 (stuck v2 v3) (done (ap v4 v5)), plain v4, entry v2 (body v6 v7)], [],
      [state (eval v7 v3) (eval v7 v3), waitLeft tm v0 v1 (eval v7 v3) (done (ap v4 v5))]⟩]

/-- A term read as an abstraction. -/
def etas : List Rule :=
  [⟨[whole v0 v1 v2 halt], [], [ask "lift" (three zero (succ zero) v2)]⟩,
    ⟨[meet v0 v1 v2 (done (lam v3 v4)) (stuck v5 v6)], [], [whole v5 v6 v5 v6]⟩,
    ⟨[meet v0 v1 v2 (stuck v3 v4) (done (lam v5 v6))], [], [whole v3 v4 v3 v4]⟩,
    ⟨[meet v0 v1 v2 (done (lam v3 v4)) (stuck v5 v6),
      whole v5 v6 v7 halt, reply "lift" (three zero (succ zero) v7) v8], [],
      [pairs v0 v1 v2 (cell (pair tm v4 (app v8 (bv zero))) nil)]⟩,
    ⟨[meet v0 v1 v2 (stuck v3 v4) (done (lam v5 v6)),
      whole v3 v4 v7 halt, reply "lift" (three zero (succ zero) v7) v8], [],
      [pairs v0 v1 v2 (cell (pair tm (app v8 (bv zero)) v6) nil)]⟩,
    ⟨[meet v0 v1 v2 (done (typeLam v3)) (stuck v4 v5)], [], [whole v4 v5 v4 v5]⟩,
    ⟨[meet v0 v1 v2 (stuck v3 v4) (done (typeLam v5))], [], [whole v3 v4 v3 v4]⟩,
    ⟨[meet v0 v1 v2 (done (typeLam v3)) (stuck v4 v5),
      whole v4 v5 v6 halt, reply "lift" (three zero (succ zero) v6) v7], [],
      [pairs v0 v1 v2 (cell (pair tm v3 (typeApp v7 (bv zero))) nil)]⟩,
    ⟨[meet v0 v1 v2 (stuck v3 v4) (done (typeLam v5)),
      whole v3 v4 v6 halt, reply "lift" (three zero (succ zero) v6) v7], [],
      [pairs v0 v1 v2 (cell (pair tm (typeApp v7 (bv zero)) v5) nil)]⟩]

/-- Definitions, and how answers come together. -/
def common : List Rule :=
  [⟨[holds (str "defined") v0 (cell v1 (cell v2 nil))], [], [entry (con "Named" [v1]) (body v0 v2)]⟩,
    ⟨[compare s a a], [], [compared s a a yes]⟩,
    ⟨[wait s a b x y, ended x v, ended y w], [], [meet s a b v w]⟩,
    ⟨[waitLeft s a b x w, ended x v], [], [meet s a b v w]⟩,
    ⟨[waitRight s a b v y, ended y w], [], [meet s a b v w]⟩,
    ⟨[meet s a b (done (ap c xs)) (done (ap d ys))], [apart c d], [compared s a b no]⟩,
    ⟨[pairs s a b nil], [], [compared s a b yes]⟩,
    ⟨[pairs s a b (cell (pair t x y) r)], [], [compare t x y]⟩,
    ⟨[pairs s a b (cell (pair t x y) r), compared t x y yes], [], [pairs s a b r]⟩,
    ⟨[pairs s a b (cell (pair t x y) r), compared t x y no], [], [compared s a b no]⟩,
    ⟨[meet s a b (stuck h k) (stuck h l)], [], [spine s a b h k l k l]⟩,
    ⟨[spine s a b h k l (ap c nil) (ap c nil)], [], [compared s a b yes]⟩,
    ⟨[spine s a b h k l (ap c xs) (ap d ys)], [apart c d], [differ s a b h k l]⟩,
    ⟨[along s a b h k l nil m n], [], [spine s a b h k l m n]⟩,
    ⟨[along s a b h k l (cell (pair t x y) r) m n], [], [compare t x y]⟩,
    ⟨[along s a b h k l (cell (pair t x y) r) m n, compared t x y yes], [], [along s a b h k l r m n]⟩,
    ⟨[along s a b h k l (cell (pair t x y) r) m n, compared t x y no], [], [differ s a b h k l]⟩,
    ⟨[differ s a b h k l, entry h none_], [], [compared s a b no]⟩,
    ⟨[meet s a b (stuck h k) (stuck g l), entry h none_, entry g none_], [apart h g], [compared s a b no]⟩,
    ⟨[meet s a b (done (ap c xs)) (stuck h k), plain c, entry h none_], [], [compared s a b no]⟩,
    ⟨[meet s a b (stuck h k) (done (ap c xs)), plain c, entry h none_], [], [compared s a b no]⟩,
    ⟨[question s a b, compared s a b r], [], [verdict r]⟩]

end Rules

/-- **The rules of the comparison.** -/
def comparison : List Rule := machine ++ parts ++ questions ++ etas ++ common

/-! ## The positive presentation -/

open PositiveText (statements prepend)

/-- Names of the contractions observed during comparison. The auxiliary
transitions have local names, disjoint from the contractions. -/
def machineName : Nat → String
  | 1 => "Beta"
  | 3 => "TypeBeta"
  | i => "reduce/" ++ toString i

def questionName : Nat → String
  | 1 => "again/Tm"
  | 2 => "first/Tm/right"
  | 3 => "first/Tm/left"
  | 4 => "same-place/Tm"
  | 5 => "only/Tm/right"
  | 6 => "only/Tm/left"
  | 7 => "unfold/Tm/right"
  | 8 => "unfold/Tm/left"
  | i => "ask/" ++ toString i

def etaName : Nat → String
  | 3 => "Eta/right"
  | 4 => "Eta/left"
  | 7 => "TypeEta/right"
  | 8 => "TypeEta/left"
  | i => "expand/" ++ toString i

def initialFacts := [plain (str "Imp"), plain (str "All"), plain (str "TypeAll")]

def presentation (reduce ask expand : Nat → String) : List Atom :=
  form "space" [.symbol "set"] :: form "step" [.symbol "every"] ::
    (statements reduce machine ++ (statements (fun i => "field/" ++ toString i) parts ++
      (statements ask questions ++ (statements expand etas ++
        (statements (fun i => "compare/" ++ toString i) common ++
          (statements (fun i => "scope/" ++ toString i) ((clauses id).flatMap Clause.rules) ++
            initialFacts))))))

theorem presentation_read (reduce ask expand : Nat → String) :
    program (presentation reduce ask expand) =
      some ⟨comparison ++ (clauses id).flatMap Clause.rules,initialFacts⟩ := by
  have base : program initialFacts = some ⟨[],initialFacts⟩ := by
    apply PositiveText.initial
    intro x h
    simp only [initialFacts,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl
  have scope := prepend (fun i => "scope/" ++ toString i) ((clauses id).flatMap Clause.rules) base
  have shared := prepend (fun i => "compare/" ++ toString i) common scope
  have extra := prepend expand etas shared
  have demands := prepend ask questions extra
  have fields := prepend (fun i => "field/" ++ toString i) parts demands
  simpa only [presentation,comparison,List.append_assoc,List.append_nil] using
    PositiveText.settings (prepend reduce machine fields)

def comparisonForms := presentation machineName questionName etaName

theorem readable : (program comparisonForms).isSome := by
  rw [comparisonForms,presentation_read]
  rfl

def text : Program := (program comparisonForms).get readable

theorem text_read : program comparisonForms = some text := (Option.some_get _).symm

theorem text_spec : text = ⟨comparison ++ (clauses id).flatMap Clause.rules,initialFacts⟩ := by
  exact Option.some.inj (text_read.symm.trans (presentation_read _ _ _))

theorem text_rules (r : Rule) : r ∈ text.rules ↔ r ∈ comparison ∨ ∃ c ∈ clauses id, r ∈ c.rules := by
  rw [text_spec]
  simp only [List.mem_append,List.mem_flatMap]

theorem text_facts : text.facts = [plain (str "Imp"), plain (str "All"), plain (str "TypeAll")] := by
  rw [text_spec]
  rfl

end Mettapedia.Languages.Megalodon.ComparisonText
