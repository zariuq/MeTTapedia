module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.RuleSpecialization

/-!
# Recovering ordered premises of a root action

For a rule whose premises are ordinary calls or unscoped comparisons
with stable operands, the original source determines the formal list of
requests. The actual lowered premise function is an evaluator, so this
agreement is proved at every substitution and every caller context.
Fresh binders, member loops and tests that consume binders keep their
own premise semantics.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr)
open ModuleSource
open ParametricDecode (Hypothesis)

variable {ds : Signature} {n m : Nat}

def simpleRequest (e : Entry) (ds : Signature) (guess : Suggestions) (s : Scope m) :
    Hypothesis TypeExpr → Option (Goal ds m)
  | .call fact => return .judgment (← readCall e ds s.names fact)
  | .proving k [] ends x y => do
    let a ← comparison ds guess s k ends (← expression e s.names x) (← expression e s.names y)
    if Guard.unaltered a then some a else none
  | .absent x term => do
    let v ← s.names x
    let t ← expression e s.names term
    let a : Goal ds m := .absent ⟨← guess s.context v,v⟩ ⟨← guess s.context t,t⟩
    if Guard.unaltered a then some a else none
  | _ => none

theorem ask_unchanged {g : Goal ds m} (ok : Guard.unaltered g) (σ : Assignment m n)
    (Γ : Context n) (hs : List (Call ds n)) :
    Guard.ask g σ Γ hs = formalAsk g σ Γ hs := by
  unfold Guard.ask formalAsk
  rw [Guard.unaltered_at ok]
  cases g <;> rfl

theorem simpleRequest_eq {e : Entry} {guess : Suggestions} {s : Scope m}
    {item : Hypothesis TypeExpr} {branch : Branch ds m} {q : Goal ds m}
    (read : premise e ds guess s item = some (@branch))
    (flat : simpleRequest e ds guess s item = some q)
    (σ : Assignment m n) (Γ : Context n) (hs : List (Call ds n)) :
    branch σ Γ hs = formalAsk q σ Γ hs := by
  cases item with
  | call fact =>
    rw [premise] at read
    rw [simpleRequest] at flat
    obtain ⟨_,seen,eq⟩ := Option.bind_eq_some_iff.mp read
    cases Option.some.inj eq
    rw [seen] at flat
    cases Option.some.inj flat
    simp [formalAsk,structural,one]
  | absent x t =>
    rw [premise] at read
    rw [simpleRequest] at flat
    obtain ⟨v,left,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨z,right,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨a,first,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨b,last,read⟩ := Option.bind_eq_some_iff.mp read
    cases Option.some.inj read
    rw [left,right] at flat
    simp only [first,last,bind,Option.bind] at flat
    split at flat <;> try contradiction
    cases flat
    exact ask_unchanged (by assumption) σ Γ hs
  | proving k bs ends x y =>
    cases bs with
    | cons => cases flat
    | nil =>
      rw [premise,List.reverse_nil,below] at read
      rw [simpleRequest] at flat
      obtain ⟨a,left,read⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b,right,read⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨g,found,read⟩ := Option.bind_eq_some_iff.mp read
      cases Option.some.inj read
      rw [left,right] at flat
      simp only [found,bind,Option.bind] at flat
      split at flat <;> try contradiction
      cases flat
      exact ask_unchanged (by assumption) σ Γ hs
  | _ => cases flat

theorem requests_cons (q : Goal ds m) (ps : List (Goal ds m)) (σ : Assignment m n)
    (Γ : Context n) (hs : List (Call ds n)) :
    Tasks.all [formalAsk q σ Γ hs, requests ps σ Γ hs] = requests (q :: ps) σ Γ hs := by
  simp [requests,together,Tasks.all]

theorem simpleRequests_eq {e : Entry} {guess : Suggestions} {s : Scope m}
    {items : List (Hypothesis TypeExpr)} {branch : Branch ds m} {ps : List (Goal ds m)}
    (read : premises e ds guess s items = some (@branch))
    (flat : items.mapM (simpleRequest e ds guess s) = some ps)
    (σ : Assignment m n) (Γ : Context n) (hs : List (Call ds n)) :
    branch σ Γ hs = requests ps σ Γ hs := by
  induction items generalizing branch ps with
  | nil =>
    rw [premises] at read
    cases read
    cases flat
    rfl
  | cons item rest ih =>
    rw [premises] at read
    rw [List.mapM_cons] at flat
    obtain ⟨head,seen,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨tail,later,eq⟩ := Option.bind_eq_some_iff.mp read
    cases Option.some.inj eq
    obtain ⟨p,first,flat⟩ := Option.bind_eq_some_iff.mp flat
    obtain ⟨qs,last,flat⟩ := Option.bind_eq_some_iff.mp flat
    cases Option.some.inj flat
    change Tasks.all [head σ Γ hs,tail σ Γ hs] = _
    rw [simpleRequest_eq seen first,ih later last,requests_cons]

/-- Retain the declaration position. A later block may have introduced
a second spelling for the same operation. -/
def rootRequests (T : Theory) (i : T.Index) :
    Option (List (Goal T.judgments (T.atIndex i).size)) := do
  let site := T.original i
  let .none := LocalReplies.column site.statement | none
  let current ← T.entry.atPosition (some site.afterObjects)
  let c ← clause site.statement
  let p ← parameters current c.arguments
  let s : Scope p.size := ⟨p.context,p.names,p.sorts⟩
  let qs ← c.premises.mapM (simpleRequest current T.judgments (T.advice T.entry site) s)
  if eq : p.size = (T.atIndex i).size then return eq ▸ qs else none

theorem rootRequests_sound {T : Theory} {i : T.Index} {ps : List (Goal T.judgments (T.atIndex i).size)}
    (seen : rootRequests T i = some ps) : HasRequests (T.atIndex i) ps := by
  obtain ⟨e,atSite,c,p,source,scope,branch,g,read,_,computed⟩ :=
    written _ _ _ (T.occurred i)
  unfold rootRequests at seen
  dsimp only at seen
  cases column : LocalReplies.column (T.original i).statement with
  | some => rw [column] at seen; contradiction
  | none =>
    simp only [LocalReplies.adapt,column,Option.some.injEq] at computed
    simp only [column,atSite,source,scope,bind,Option.bind] at seen
    revert ps
    generalize (T.atIndex i) = actual at computed ⊢
    cases computed
    intro ps seen
    obtain ⟨goals,found,eq⟩ := Option.bind_eq_some_iff.mp seen
    simp only [dite_true,pure,Option.some.injEq] at eq
    cases eq
    exact fun _ Γ hs => simpleRequests_eq read found _ Γ hs

#print axioms rootRequests_sound

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
