module

public import Mettapedia.GSLT.Compilation.Correctness.Families.RouteReading

/-!
# Reading a family question in a common language

One list of rigid parameters is shared by the two ends of a path or by
the conclusion and local hypotheses of a sequent. Explicit caller
bindings are different from these rigid names. Each assignment is read
in the caller's context and checked against the corresponding type in
the formal telescope, after the earlier assignments have been applied.

A question denotes a typed sequent. Search, and in particular the choice
of any actual intermediate actions, comes later.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Questions

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments IndCompiler.Contextual
open ProviderTables (Parameters)
open LbnfDecode (Decode)

def parameterName (x : Atom) : Decode String := do
  let .symbol s := x | throw "expected a numbered parameter"
  unless s.startsWith "@" do throw "expected a numbered parameter"
  let some i := (s.drop 1).toString.toNat? | throw "invalid parameter number"
  unless s = s!"@{i}" do throw "expected a canonical parameter number"
  return s

def bind (P : Program) (env : Parameters) (row : Atom) : Decode Parameters := do
  let [x,t] ← fields "binding" row | throw "expected a caller slot and its type"
  let name ← parameterName x
  if env.names.contains (some name) then throw s!"repeated caller slot {name}"
  let a ← SourceOperands.typeOf P.root env.size env.names t
  return ⟨_,env.context.snoc a,some name :: env.names⟩

/-- The order of the fields determines the de Bruijn slots. A parameter
number is a local name, not an array subscript. -/
structure Instance (env : Parameters) where
  formal : Parameters
  values : Assignment formal.size env.size

/-- Rigid objects precede both the caller's slots and the formal
arguments. The assignment on this common prefix is weakening. -/
def shared (seed env : Parameters) : Decode (Instance env) :=
  if h : seed.size ≤ env.size then
    .ok ⟨seed,fun i => .var ⟨env.size - seed.size + i.val,by omega⟩⟩
  else .error "the caller omitted a rigid parameter"

def assign (P : Program) (keys : List ProviderTables.Key)
    (env : Parameters) (before : Instance env) (row : Atom) :
    Decode (Instance env) := do
  let [x,t,v] ← fields "assign" row | throw "expected a formal, its type and its value"
  let name ← parameterName x
  let s := before.formal
  if s.names.contains (some name) then throw s!"repeated assignment {name}"
  let label ← ProviderTables.openUnder P.root keys (s.size - keys.length) [] t
  let value ← ProviderTables.openUnder P.root keys (env.size - keys.length) [] v
  let a ← SourceOperands.typeOf P.root s.size s.names label
  let (_,u) ← SourceOperands.endpoint P.root env.context env.names (subst before.values a) value
  return ⟨⟨_,s.context.snoc a,some name :: s.names⟩,Fin.cases u.value before.values⟩

structure Typed (P : Program) (env : Parameters) extends Instance env where
  formed : Valid P.root.entry (slots formal.context env.context values)

def instantiate (P : Program) (keys : List ProviderTables.Key) (seed env : Parameters)
    (rows : List Atom) : Decode (Typed P env) := do
  let values ← rows.foldlM (assign P keys env) (← shared seed env)
  let qs := slots values.formal.context env.context values.values
  match checked : ApplicationFormation.issue P.root.entry (Motion.allowanceFor P.root.entry qs) qs with
  | none => throw "ill-typed instantiation of a formal telescope"
  | some _ => return ⟨values,ApplicationFormation.issued _ checked⟩

theorem Typed.composes {P : Program} {env : Parameters} (a : Typed P env) {k : Nat}
    (Δ : Context k) (τ : Assignment env.size k)
    (later : FormationSensitive.CtxMor (rules P.root.entry) env.context Δ τ) :
    FormationSensitive.CtxMor (rules P.root.entry) a.formal.context Δ
      (fun i => subst τ (a.values i)) :=
  typedSubstitution ((slots_iff ..).mp a.formed).2 later

def call (P : Program) (env : Parameters) (raw : Atom) :
    Decode (Call P.root.judgments env.size) := do
  let .expression (.symbol name :: xs) := raw | throw "expected a named judgment"
  let terms ← SourceOperands.values P.root env.size env.names xs
  let some c := readCall P.root.entry P.root.judgments (n := env.size) (fun _ => none)
      ⟨name,terms.map Prod.fst⟩ | throw s!"unresolved judgment {name}"
  unless forward c.values = terms.map Prod.snd do throw s!"wrong fields at {name}"
  return c

/-- A single claim can use the enclosing frame directly or give a
typed instantiation of its own formal fields. -/
def applyCall (P : Program) (keys : List ProviderTables.Key) (seed env : Parameters) (row : Atom) :
    Decode (Call P.root.judgments env.size) := do
  match row with
  | .expression [.symbol "apply",.expression (.symbol "assignments" :: rows),body] =>
    let a ← instantiate P keys seed env rows
    let shown ← ProviderTables.openUnder P.root keys (a.formal.size - keys.length) [] body
    let c ← call P a.formal shown
    let _ ← SourceOperands.form P.root ⟨a.formal.size,a.formal.context,[],.judgment c⟩
    return c.atSub a.values
  | _ => call P env (← ProviderTables.openUnder P.root keys (env.size - keys.length) [] row)

def sequent (P : Program) (bindings : List Atom) (facts : List Atom) (ask : Atom) :
    Decode P.Claim := do
  let raw := Atom.expression (bindings ++ facts ++ [ask])
  let keys := ProviderTables.freshNames P.root raw
  let seed ← ProviderTables.parameters P keys
  let env ← bindings.foldlM (fun (env : Parameters) row => do
    bind P env (← ProviderTables.openUnder P.root keys (env.size - seed.size) [] row)) seed
  let hs ← facts.mapM (applyCall P keys seed env)
  let q ← applyCall P keys seed env ask
  SourceOperands.form P.root ⟨env.size,env.context,hs,.judgment q⟩

def between (P : Program) (t x u y : Atom) : Decode P.Claim := do
  let sorts := Atom.expression [.symbol "sorts",t,u]
  let raw := Atom.expression [.symbol "prove",sorts,x,.symbol "~>*",y]
  let keys := ProviderTables.freshNames P.root raw
  let env ← ProviderTables.parameters P keys
  let opened := ProviderTables.opened P.root keys 0
  let q ← ProviderTables.query P env (← opened sorts) (← opened x) (.symbol "~>*") (← opened y)
  SourceOperands.form P.root q

/-- Positive requests exclude absence and inequality. A proper step
and a universal observation also have separate semantics. -/
def request (P : Program) (raw : Atom) : Decode P.Claim := do
  match raw with
  | .expression [.symbol "between",.expression [.symbol "endpoint",t,x],
      .expression [.symbol "endpoint",u,y]] => between P t x u y
  | .expression [.symbol "sequent-at",.expression (.symbol "context" :: bindings),
      .expression (.symbol "assumptions" :: hs),q] => sequent P bindings hs q
  | _ => throw "expected a path or a judgment in its context"

/-- A path has a common context for its two ends and no extra hypotheses. -/
theorem path_context {P : Program} {t x u y : Atom} {q : P.Claim}
    (ok : between P t x u y = .ok q) :
    ∃ n Γ a b, q.val = ⟨n,Γ,[],.path a b⟩ := by
  unfold between at ok
  obtain ⟨env,_,ok⟩ := SortReadback.bind_ok ok
  dsimp only at ok
  obtain ⟨s,_,ok⟩ := SortReadback.bind_ok ok
  obtain ⟨l,_,ok⟩ := SortReadback.bind_ok ok
  obtain ⟨r,_,ok⟩ := SortReadback.bind_ok ok
  obtain ⟨p,seen,ok⟩ := SortReadback.bind_ok ok
  unfold ProviderTables.query at seen
  obtain ⟨⟨a,b⟩,_,seen⟩ := SortReadback.bind_ok seen
  obtain ⟨⟨_,left⟩,_,seen⟩ := SortReadback.bind_ok seen
  obtain ⟨⟨_,right⟩,_,seen⟩ := SortReadback.bind_ok seen
  cases Except.ok.inj seen
  unfold SourceOperands.form at ok
  split at ok
  · contradiction
  · cases Except.ok.inj ok
    exact ⟨_,_,_,_,rfl⟩

theorem path_shape {P : Program} {t x u y : Atom} {q : P.Claim}
    (ok : between P t x u y = .ok q) :
    ∃ a b, Motion.observe q.val = .path a b := by
  obtain ⟨_,_,_,_,seen⟩ := path_context ok
  rw [seen]
  exact ⟨_,_,rfl⟩

theorem judgment_shape {P : Program} {bs hs : List Atom} {g : Atom} {q : P.Claim}
    (ok : sequent P bs hs g = .ok q) :
    ∃ n Γ, ∃ (facts : List (Call P.root.judgments n)), ∃ c, q.val = ⟨n,Γ,facts,.judgment c⟩ ∧
      facts.length = hs.length := by
  unfold sequent at ok
  obtain ⟨_,_,ok⟩ := SortReadback.bind_ok ok
  obtain ⟨_,_,ok⟩ := SortReadback.bind_ok ok
  obtain ⟨facts,formed,ok⟩ := SortReadback.bind_ok ok
  obtain ⟨c,_,ok⟩ := SortReadback.bind_ok ok
  unfold SourceOperands.form at ok
  split at ok
  · contradiction
  · cases Except.ok.inj ok
    exact ⟨_,_,facts,c,rfl,(Mettapedia.Data.List.mapM_success_forall₂ _ _ _ formed).length_eq.symm⟩

#print axioms Typed.composes
#print axioms path_shape
#print axioms judgment_shape

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Questions
