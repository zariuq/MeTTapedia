module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricReplacements
public import Mettapedia.GSLT.LanguageDef.ModuleSource.SortInference
public import Mettapedia.GSLT.LanguageDef.ScopedSchemaTyping

/-!
# Names and collection rests omitted from a parameterized declaration

A rest has the type of its collection. A clause with omitted parameters
allocates one shared sort variable for each of them. A sole unused sort
parameter can name one residual sort variable. All entries must then be
determined by the resulting equations. The ordinary rule reader checks
the extended telescope.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricRemainders

open Parametric
open Parametric.Unification
open ParametricDecode (Rule Hypothesis heads)
open ParametricDeclarations (Written)
open SortedRewriting (restNames restNamesList)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open LbnfDecode (Decode)

variable {S : Type} {H : Sorts} {V : Type}

/-- Names local to a condition do not become parameters of the rule. -/
def inCondition : Hypothesis S → List String
  | .call c => restNamesList c.args
  | .proving _ _ _ l r => restNames l ++ restNames r
  | .fresh x _ ps => (ps.flatMap inCondition).filter (· != x)
  | .assuming h ps => restNamesList h.args ++ ps.flatMap inCondition
  | .each _ x p => (inCondition p).filter (· != x)
  | .absent .. => []

/-- A rest occurring only on the produced side of a rewrite is not
a source of values. An equation can be read from either side. -/
def missing (r : Rule S) : List String :=
  let written := r.context.map Prod.fst
  let ends := match r.goal with
    | .rewriting l _ => restNames l
    | .equation x y => restNames x ++ restNames y
    | .judgment c => restNamesList c.args
  (ends ++ r.hypotheses.flatMap inCondition).eraseDups.filter (!written.contains ·)

def free (p : Pattern) := (Mettapedia.OSLF.MeTTaIL.CoreReduction.bindNames [] p).freeFvarNames

def termsIn : Hypothesis S → List String
  | .call c => c.args.flatMap free
  | .proving _ _ _ l r => free l ++ free r
  | .fresh x _ ps => (ps.flatMap termsIn).filter (· != x)
  | .assuming h ps => h.args.flatMap free ++ ps.flatMap termsIn
  | .each c x p => c :: (termsIn p).filter (· != x)
  | .absent _ t => free t

/-- Local binders have already been resolved. A bare name of a
nullary constructor refers to that constant unless shadowed by a
declaration. A rest used for the first time on the produced side
cannot be inferred from that side. -/
def parameters (d : ParametricDecode.Context) (r : Rule S) : List String :=
  let written := r.context.map Prod.fst
  let constants := d.signature.constructors.filterMap fun c =>
    if c.body.fields.isEmpty then some c.body.label else none
  let (ends,later) := match r.goal with
    | .rewriting x y => (free x ++ free y,restNames y)
    | .equation x y => (free x ++ free y,[])
    | .judgment c => (c.args.flatMap free,[])
  let names := ends ++ r.hypotheses.flatMap termsIn
  (missing r ++ names.filter fun x =>
    !(written.contains x || constants.contains x || later.contains x)).eraseDups

def support : SortExpr V → List V
  | .param x => [x]
  | .con _ ts => ts.flatMap support
  | .arrow a b => support a ++ support b
  | .multiBinder a | .collection _ a => support a

/-- Use the single named parameter only where it was not used in the
context and there is exactly one unsolved sort among the omitted names.
For example in a head with arguments `x` and `Cons(x,xs)` those are
the same unknown element sort, at two different nesting depths. -/
def assign [DecidableEq V] (formal : List V) (ctx : List (String × SortExpr V))
    (p : SortInference.Problem H V) (n : Nat) : SortInference.Problem H V := Id.run do
  let [x] := formal | return p
  if ctx.any (fun a => (support a.2).contains x) then return p
  let some σ := solve p.constraints | return p
  let pending := (List.range n).flatMap fun i => (support (σ i).expr).filterMap Sum.getRight?
  let [k] := pending.eraseDups | return p
  return {p with constraints := (Ty.param (.inr k),Ty.param (.inl x)) :: p.constraints}

theorem retains_equations [DecidableEq V] (formal : List V) (ctx : List (String × SortExpr V))
    (p : SortInference.Problem H V) (n : Nat) {σ : Assignment H V}
    (solution : Solves σ (assign formal ctx p n).constraints) : Solves σ p.constraints := by
  unfold assign at solution
  simp only [Id.run,pure] at solution
  split at solution <;> try exact solution
  split at solution <;> try exact solution
  split at solution <;> try exact solution
  split at solution <;> try exact solution
  exact fun pair mem => solution pair (List.mem_cons_of_mem _ mem)

def determine [DecidableEq V] (p : SortInference.Problem H V) (n : Nat) :
    Option (List (Ty H V)) := do
  let σ ← solve p.constraints
  (List.range n).mapM fun i => close? (σ i)

/-- Any solution for the actual clause has the same sorts for these
names, including names used on both sides and under binders. -/
theorem every_solution [DecidableEq V] {p : SortInference.Problem H V} {n i : Nat}
    {ts : List (Ty H V)} {s : Ty H V} (ok : determine p n = some ts)
    (slot : ts[i]? = some s) {τ : Assignment H V} (solution : Solves τ p.constraints) :
    τ i = rigid s := by
  obtain ⟨σ,solved,read⟩ := Option.bind_eq_some_iff.mp ok
  have paired := List.mapM_eq_some_iff_forall₂.mp read
  obtain ⟨length,each⟩ := List.forall₂_iff_get.mp paired
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp slot
  have found := each i (bound.trans_eq length.symm) bound
  simp only [List.get_eq_getElem,List.getElem_range] at found
  exact determined solved found solution

def additions (d : ParametricDecode.Context) (w : Written Rule) :
    Decode (List (String × SortExpr (Parameter w.names))) := do
  let xs := parameters d w.body
  if xs.isEmpty then return []
  let r ← ParametricDeclarations.rule (ParametricDeclarations.confirm (heads d.families)) w.body
  let p ← SortInference.collectWith d.signature r xs
  let filled := assign w.names.attach w.body.context (p.atPosition .root) xs.length
  let some types := determine filled xs.length
    | throw s!"cannot determine omitted parameter sorts in {w.body.label}"
  return xs.zip (types.map (·.expr))

def extend (d : ParametricDecode.Context) (w : Written Rule) : Decode (Written Rule) := do
  return {w with body := {w.body with context := w.body.context ++ (← additions d w)}}

#print axioms every_solution
#print axioms retains_equations

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricRemainders
