module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationConversion

/-!
# Separating terms at the head of an equation

A partition of constructor names can distinguish two terms without
exhausting search for a conversion. Check the partition on both matchers
of every equation, for every possible reading of a collection literal.
A successful check covers arbitrary substitutions and recursive guards.
An unknown head or an unverified partition leaves the question open.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.HeadSeparation

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open DerivedContexts (OneHoleContext)
open ScopedPatterns (Template Matcher run runWith Result emit Writer build)
open EquationFirings (Reading)
open ResolvedEquations (Tables Visit equality)
open ConversionReads (Firing)

variable (marked : String → Bool)

def observes : Pattern → Bool
  | .apply f _ => marked f
  | _ => false

/-- Substitution can expose a new head. The check makes no prediction
for an unknown or the result of an explicit substitution. -/
def predicts {α : Type} : Template α → Option Bool
  | .node c _ => some (marked c)
  | .unknown _ | .openAt .. => none
  | _ => some false

def result : Result → Option Bool
  | .move p => predicts marked p
  | .apply _ p => predicts marked p
  | .compute p => predicts marked p

def agrees (x y : Option Bool) : Bool :=
  match x, y with
  | some a, some b => a == b
  | _, _ => false

def stable : Reading → Bool
  | .disabled => true
  | .rule _ code => agrees (predicts marked code.left.pattern) (result marked code.right)
  | .scoped _ _ p _ q => agrees (predicts marked p) (predicts marked q)

private theorem ordinary {s : Pattern} {m : Matcher} {bs} (matched : bs ∈ run m s)
    {b} (known : predicts marked m.pattern = some b) : observes marked s = b := by
  obtain ⟨cmp,p⟩ := m
  unfold run at matched
  cases p <;> simp only [predicts,Option.some.injEq,reduceCtorEq] at known <;>
    subst b
  all_goals
    cases s <;> first | rfl | simp [runWith] at matched
  rw [matched.1.1]
  rfl

private theorem captured {s : Pattern} {mode depth p σ}
    (matched : σ ∈ EquationPatterns.collect mode depth [] p s)
    {b} (known : predicts marked p = some b) : observes marked s = b := by
  have found : EquationPatterns.choices p s ≠ [] := by
    intro no
    cases mode <;> simp [EquationPatterns.collect, ContextualMatching.immediate,no] at matched
  clear matched
  cases p <;> simp only [predicts,Option.some.injEq,reduceCtorEq] at known <;>
    subst b
  all_goals
    cases s <;> first | rfl | simp [EquationPatterns.choices] at found
  rw [found.1]
  rfl

private theorem built {α : Type} {p : Template α} {w : Writer α} {s b}
    (seen : build w p = some s) (known : predicts marked p = some b) : observes marked s = b := by
  cases p <;> simp only [predicts,Option.some.injEq,reduceCtorEq] at known <;>
    subst b
  all_goals
    simp only [build,Option.map_eq_some_iff,Option.some.injEq] at seen
    first
    | subst s; rfl
    | obtain ⟨_,_,rfl⟩ := seen; rfl
    | obtain ⟨_,_,second⟩ := Option.bind_eq_some_iff.mp seen
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp second
      cases h; rfl

private theorem emitted {r bs t b} (out : emit r bs = some t)
    (known : result marked r = some b) : observes marked t = b := by
  cases r <;> exact built marked out known

private theorem both {a b} (ok : agrees a b = true) :
    ∃ c, a = some c ∧ b = some c := by
  cases a <;> cases b <;> simp [agrees] at *
  exact ok.symm

theorem firing {l depth s t op p} (hit : Firing l depth s t op p)
    (safe : stable marked op) : observes marked s = observes marked t := by
  cases hit with
  | plain _ _ matched _ out =>
    obtain ⟨_,left,right⟩ := both safe
    exact (ordinary marked matched left).trans (emitted marked out right).symm
  | direct _ _ matched _ out | «scoped» _ _ matched _ _ _ out =>
    obtain ⟨_,left,right⟩ := both safe
    exact (captured marked matched left).trans (built marked out right).symm

open ScopedEquationExecution (Orientation orientedRule)

def container (rule : GrammarRule) : Bool :=
  match rule.collectionRepresentation with
  | .bare => false
  | .wrapped => marked rule.label

def structural (r : GrammarRule) : Bool :=
  r.algebra?.all fun alg =>
    !alg.flatten && alg.unit.all fun u => container marked r == marked u

theorem on_collection (r : GrammarRule) (k : CollType) (xs : List Pattern) :
    observes marked (collectionValue r k xs) = container marked r := by
  cases h : r.collectionRepresentation <;> simp [collectionValue,container,h,observes]

private theorem derived {L : LanguageDef.Source} (ok : L.terms.all (structural marked) = true)
    {s t : Pattern} (edge : DerivedInstance L s t) : observes marked s = observes marked t := by
  have algebra {r k alg} (a : AlgebraRule L r k alg) :
      alg.flatten = false ∧ ∀ u, alg.unit = some u → container marked r = marked u := by
    have read := List.all_eq_true.mp ok _ a.authored
    simpa [structural,a.declared,Option.all_eq_true] using read
  cases edge with
  | bagPerm | setPerm | setDedup => rfl
  | flatten a flag _ | singleton a flag _ => rw [(algebra a).1] at flag; contradiction
  | unitElim => rw [on_collection,on_collection]
  | emptyUnit a unit _ => rw [on_collection]; exact (algebra a).2 _ unit

def atLaw (base l : LanguageDef.Source) (q : Equation) : Bool :=
  (CollectionViews.choices base (ResolvedCollections.body (orientedRule q .forward))).all fun cs =>
    match ResolvedEquations.resolve base l q cs with
    | .error _ => true
    | .ok e =>
      let code := EquationFirings.declareWith .schematic e
      stable marked code.forward && stable marked code.reverse

def check (base l : LanguageDef.Source) : Bool :=
  l.terms.all (structural marked) && l.equations.all (atLaw marked base l)

variable {base l : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}

theorem checked (ok : check marked base l) (v : Visit base R) (side : Orientation) :
    stable marked (v.compiled.atSide side) := by
  have atPos := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _
    (List.get_mem l.equations v.offer.position)
  obtain ⟨_,placed,_⟩ := ResolvedEquations.resolved base v.choices.1
  have here := List.all_eq_true.mp atPos _ placed.offered
  simp only [v.choices.1] at here
  cases side
  · exact (Bool.and_eq_true_iff.mp here).1
  · exact (Bool.and_eq_true_iff.mp here).2

/-- An equality changes the root only when its hole is the whole
expression. No strength assumption on the relation provider is needed. -/
theorem invariant (ok : check marked base l) {env : Engine.RelationEnv} {s t}
    (same : (equality base R env).r s t) :
    observes marked s = observes marked t := by
  obtain ⟨B,h⟩ := same
  have atRoot {x y : Pattern} (edge : DerivedInstance B.language x y ∨
      ∃ e ∈ B.language.equations, ∃ dir d, EquationClosure.Instance .schematic env B.language
        (equivalentSetoid env B.language) e dir d x y) :
      observes marked x = observes marked y := by
    rcases edge with structural | ⟨e,occurs,side,d,step⟩
    · exact derived marked (L := B.language) (Bool.and_eq_true_iff.mp ok).1 structural
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp occurs
      obtain ⟨_,⟨used⟩,_⟩ := (v.ports_iff ..).mp step
      exact firing marked used (checked marked ok v side)
  rw [← equivalent_fixed] at h
  change Relation.EqvGen _ s t at h
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jk => exact ih.trans jk
  | rel _ _ edge =>
    cases edge with
    | apply c arg =>
      cases c <;> first | rfl | exact atRoot arg

theorem separates (ok : check marked base l) (env : Engine.RelationEnv)
    {s t : Pattern} (different : observes marked s ≠ observes marked t) :
    ¬ (equality base R env).r s t := fun same => different (invariant marked ok same)

#print axioms invariant
#print axioms separates
#print axioms firing

end Mettapedia.GSLT.Compilation.Correctness.HeadSeparation
