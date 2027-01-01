module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Merge
public import Mettapedia.GSLT.Compilation.AnswerSearch.Linking

/-!
# Compiling before the other equations arrive

The head matcher returns an ordered list of environments. One
environment interprets the open requests of the clause, including
calls under binders. A clause is compiled with its requests still
open. At a call the compiled bodies are instantiated and combined
as alternatives in occurrence order.

This is a fixed-cut result. The request interpretation can depend
on the call, but the code built for an occurrence cannot have
silently specialized a call to the current body of a neighbour.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

namespace Programs

open AnswerSearch

variable {H K X Q V : Type*}

def bindQuestions (env : X → Q) : Clause X V → Clause Q V
  | .fail => .fail
  | .give x => .give x
  | .alt a b => .alt (bindQuestions env a) (bindQuestions env b)
  | .use x k => .use (env x) fun v => bindQuestions env (k v)
  | .one x k => .one (env x) fun v => bindQuestions env (k v)
  | .absent x body => .absent (env x) (bindQuestions env body)
  | .collect x k => .collect (env x) fun b => bindQuestions env (k b)

def instantiate (env : X → Q) (body : Code X V) : Code Q V :=
  body.subst fun r => .call (env r)

theorem early (env : X → Q) (body : Clause X V) :
    instantiate env (translate body) = translate (bindQuestions env body) := by
  induction body with
  | fail | give => rfl
  | alt a b left right =>
    simp only [instantiate,translate,bindQuestions,Code.subst] at *
    rw [left,right]
  | use x k ih | one x k ih | collect x k ih =>
    simp only [instantiate,translate,bindQuestions,Code.subst] at *
    rw [funext ih]
  | absent x rest ih =>
    simp only [instantiate,translate,bindQuestions,Code.subst] at *
    congr 1
    funext b
    split
    · exact ih
    · rfl

abbrev Rule (H X V : Type*) := H × Clause X V
abbrev Plan (H X V : Type*) := H × Code X V

def build (r : Rule H X V) : Plan H X V := (r.1,translate r.2)

variable (matchHead : H → Q → List (X → Q))

def source (q : Q) (r : Rule H X V) :=
  (matchHead r.1 q).map fun env => bindQuestions env r.2

def emitted (q : Q) (p : Plan H X V) :=
  (matchHead p.1 q).map fun env => instantiate env p.2

theorem row (r : Rule H X V) (q : Q) :
    emitted matchHead q (build r) = (source matchHead q r).map translate := by
  simp [emitted,source,build,List.map_map,Function.comp_def,early]

def combine (xs : List (Clause Q V)) := xs.foldr Clause.alt .fail

def generate (xs : List (Code Q V)) := xs.foldr Code.superpose .empty

theorem alternatives (xs : List (Clause Q V)) :
    generate (xs.map translate) = translate (combine xs) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change Code.superpose (translate a) (generate (rest.map translate)) =
      .superpose (translate a) (translate (combine rest))
    rw [ih]

def definition (rows : Book (Rule H X V)) : Definition Q V :=
  fun q => combine (rows.reverse.flatMap fun e => source matchHead q e.2)

variable (route : H → Option K) (asked : Q → K)

def Covers := ∀ h q, matchHead h q ≠ [] → allowed route (asked q) h

def machine (db : Index K (Plan H X V)) : Equations Q V :=
  fun q => generate ((candidates db (asked q)).flatMap fun e => emitted matchHead q e.2)

def key (r : Rule H X V) := route r.1

variable [DecidableEq K] {rows : Book (Rule H X V)}

/-- The lookup path uses only precompiled bodies. The comparison
is with rebuilding the source definition in full. -/
theorem compiled (ord : Ordered rows) (cover : Covers matchHead route asked) :
    machine matchHead asked (index (key route) build rows) =
      compile (definition matchHead rows) := by
  funext q
  have found := answers (key route) build rows ord (asked q) (emitted matchHead q)
    (fun r => (source matchHead q r).map translate) (fun r => row matchHead r q)
    (by
      intro r alive
      apply cover
      intro miss
      simp [source,miss] at alive)
  rw [machine,found,compile,definition,← alternatives,List.map_flatMap]

theorem reports (ord : Ordered rows) (cover : Covers matchHead route asked) (o : Order) :
    (machine matchHead asked (index (key route) build rows)).runs o =
      Reported (Definition.step (definition matchHead rows) o) := by
  rw [compiled matchHead route asked ord cover,compile_reports]

theorem added (ord : Ordered rows) (cover : Covers matchHead route asked)
    (serial : Nat) (new : Before serial rows) (r : Rule H X V) (o : Order) :
    (machine matchHead asked (insert (key route) build (serial,r)
      (index (key route) build rows))).runs o =
      Reported (Definition.step (definition matchHead ((serial,r)::rows)) o) := by
  rw [inserted, reports matchHead route asked (ord.add new) cover]

theorem removed (ord : Ordered rows) (cover : Covers matchHead route asked)
    (e : Row (Rule H X V)) (member : e ∈ rows) (o : Order) :
    (machine matchHead asked (retire e.1 (key route e.2)
      (index (key route) build rows))).runs o =
      Reported (Definition.step (definition matchHead (dropAt e.1 rows)) o) := by
  rw [retired _ _ (ord.owns _ member),reports matchHead route asked (ord.dropAt e.1) cover]

end Programs

end Mettapedia.GSLT.Compilation.BottomUp.Growing
