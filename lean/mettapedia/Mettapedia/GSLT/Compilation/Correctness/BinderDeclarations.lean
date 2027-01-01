module

public import Mettapedia.GSLT.Compilation.Correctness.BinderArguments
public import Mettapedia.GSLT.Compilation.Correctness.LocalFreshness
public import Mettapedia.GSLT.Compilation.Correctness.EquationFormation

/-!
# Reading binder dependencies at typed source occurrences

The binding site supplies the dependency list. A use can project the
same dependency several times. To recover a value there must still be a
binding occurrence with distinct projections. An equation may supply
such an occurrence on either side. A one-way rule uses its input before
its output. Explicit argument terms are interpreted in their own
right and are retained verbatim.

Binder hints are taken from the written syntax and checked against the
context inferred at that same address. Terms in the scope of a
hypothetical step inherit the agreed labels of its matching sources.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderArguments

open Mettapedia.OSLF.MeTTaIL
open Syntax
open TypedOccurrenceReader (Reading SiteUse Occurrences)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open CoreReduction (Site)
open RuleBinding (sitePattern? siteBinderDepth? quantifiedBody?)

variable {l : LanguageDef.Source} {r : RewriteRule}

open CoreReduction (Call)
open CoreReduction.Call (read depth)

namespace Call

def telescope (r : RewriteRule) (ctx : CaptureContexts.Context) (site : RulePatternSite) :
    Decode (Scope × List TypeExpr) := do
  let some p := read r site | return ([],[])
  if p.inherited == 0 then return ([],[])
  let some x := p.owner | throw s!"{r.name} has no binding for its inherited scope"
  let some ts := ctx.lookup x | throw s!"{r.name} has no typing context for {x}"
  unless ts.length == p.inherited do throw s!"{r.name} changes the scope of {x}"
  return (CoreReduction.premiseSourceNames (.fvar x) ts.length r.left,ts)

theorem telescope_length {ctx site names sorts}
    (ok : telescope r ctx site = .ok (names,sorts)) : sorts.length = depth r site := by
  simp only [telescope,depth,bind,Except.bind] at ok ⊢
  split at ok
  · rename_i p hp
    simp [hp]
    split at ok
    · rename_i zero
      cases ok
      exact (eq_of_beq zero).symm
    · split at ok
      · split at ok
        · split at ok
          · rename_i valid
            cases ok
            exact eq_of_beq valid
          · contradiction
        · contradiction
      · contradiction
  · rename_i hp
    cases ok
    cases eq : read r site with
    | none => rfl
    | some p => exact (hp p eq).elim

end Call

def surrounding (r : RewriteRule) (site : RulePatternSite) : Option Scope := do
  let .premise i depth _ := site | return []
  let p ← r.premises[i]?
  let .scopedStep step ← quantifiedBody? depth p | return []
  return CoreReduction.premiseSourceNames step.source step.binders.length r.left

def labelsAt (r : RewriteRule) (o : MetavariableOccurrence) : Option Scope := do
  let p ← sitePattern? r o.site
  let labels ← surrounding r o.site
  let found ← (CoreReduction.sites o.site labels [] p).find?
    (fun s => s.name == o.name && s.path == o.path)
  return found.names

structure Place where
  name : String
  site : RulePatternSite
  path : List Nat
  labels : Scope
  sorts : List TypeExpr
  size : labels.length = sorts.length

def locate (written : Option RuleBindingSpec) (ctx : CaptureContexts.Context) (v : SiteUse r) : Decode Place := do
  let o := v.occurrence
  let some names := labelsAt r o | throw s!"unresolved binder labels of {o.name}"
  let (outer,domains) ← Call.telescope {r with bindings := written} ctx o.site
  if length : (names ++ outer).length = (v.scope ++ domains).length then
    return ⟨o.name,o.site,o.path,names ++ outer,v.scope ++ domains,length⟩
  else throw s!"the lexical and typed scopes of {o.name} differ"

def projection (sorts : List TypeExpr) (indices : List Nat) : Option (List TypeExpr) :=
  indices.mapM fun i => sorts[i]?

theorem projection_iff {scope : List TypeExpr} {args : List Nat} {types : List TypeExpr} :
    projection scope args = some types ↔
      List.Forall₂ (fun i s => scope[i]? = some s) args types :=
  List.mapM_eq_some_iff_forall₂

structure Labelled where
  labels : Scope
  sorts : List TypeExpr
  anchored : Bool
  positional : Bool := false

/-- Drop only genuinely excluded labels. An anonymous dependency has
a position even beside another anonymous dependency. -/
def Place.binding (p : Place) (excluded : List String) : Labelled :=
  let slots := (p.labels.zip p.sorts).filter fun pair =>
    pair.1.all (fun name => !excluded.contains name)
  Labelled.mk (slots.map Prod.fst) (slots.map Prod.snd) (!excluded.isEmpty) false

/-- An unnamed telescope supplied by a local judgment is positional. Moving
its reply beneath another binder weakens every outer slot. Labels on
the receiving term cannot designate a different argument. -/
def Labelled.weakens (a : Labelled) : Bool :=
  a.positional && a.labels.all Option.isNone

def Labelled.indices (a : Labelled) (ys : Scope) : Option (List Nat) :=
  if a.weakens then
    if a.labels.length ≤ ys.length then some (positions a.labels.length ys.length) else none
  else select a.labels ys

theorem Labelled.within {a : Labelled} {ys : Scope} {js : List Nat}
    (given : a.indices ys = some js) :
    js.length = a.labels.length ∧ ∀ j ∈ js, j < ys.length := by
  unfold indices at given
  split at given
  · split at given
    · cases given
      refine ⟨by simp [positions],?_⟩
      intro j mem
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      have := List.mem_range.mp hi
      omega
    · contradiction
  · exact bounds given

theorem Labelled.weakening {a : Labelled} (anon : a.weakens) (ys : Scope)
    (room : a.labels.length ≤ ys.length) :
    (a.indices ys).map (List.map Pattern.bvar) =
      some (CaptureBindingSpec.captureSpine a.labels.length ys.length) := by
  simp [indices,anon,room,BinderArguments.positional]

theorem Labelled.no_escape {a : Labelled} (anon : a.weakens) {ys : Scope}
    (short : ys.length < a.labels.length) : a.indices ys = none := by
  simp [indices,anon,Nat.not_le.mpr short]

def Labelled.atPlace (a : Labelled) (p : Place) : Option (List Nat) := do
  let js ← a.indices p.labels
  guard (!a.anchored || named a.labels p.labels == some js)
  guard (projection p.sorts js = some a.sorts)
  return js

theorem Labelled.interpreted {a : Labelled} {p : Place} {js : List Nat}
    (found : a.atPlace p = some js) :
    a.indices p.labels = some js ∧
    List.Forall₂ (fun i s => p.sorts[i]? = some s) js a.sorts := by
  simp [Labelled.atPlace,Option.bind_eq_some_iff] at found
  exact ⟨found.1,projection_iff.mp found.2.2⟩

theorem Labelled.injective {a : Labelled} {p : Place} {js : List Nat}
    (found : a.atPlace p = some js) (unique : Unambiguous a.labels) :
    js.Nodup := by
  have pick := (interpreted found).1
  unfold indices at pick
  split at pick
  · split at pick
    · cases pick; exact positional_distinct _ _
    · contradiction
  · exact distinct pick unique

theorem Labelled.agrees {a : Labelled} {p : Place} {js : List Nat}
    (found : a.atPlace p = some js) {name : String} {i j : Nat} (declared : a.labels[i]? = some (some name))
    (seen : index p.labels name = some j) : js[i]? = some j :=
  by
    have pick := (interpreted found).1
    unfold indices at pick
    split at pick
    · rename_i anon
      have missing := List.all_eq_true.mp (Bool.and_eq_true_iff.mp anon).2
        _ (List.mem_of_getElem? declared)
      contradiction
    · exact shared pick declared seen

structure Use where
  place : Place
  indices : List Nat

def Use.occurrence (u : Use) : MetavariableOccurrence :=
  ⟨u.place.name,u.place.site,u.place.path,u.indices.map Pattern.bvar⟩

def Use.invertible (u : Use) := decide u.indices.Nodup

abbrev Orientation := CoreReduction.Direction

def Orientation.input (dir : Orientation) (side : RulePatternSite) : Bool :=
  match side with
  | .left => true
  | .right => match dir with | .rewrite => false | .equation => true
  | .premise .. => false

/-- A parameter occurring only in premise calls can first be introduced
there. A parameter matched at an endpoint must have a genuine source
of its value at an endpoint. -/
def starts (dir : Orientation) (places : List Place) : List Place :=
  let fixed := places.filter (fun p => dir.input p.site)
  if fixed.isEmpty then places.filter (fun p => match p.site with | .premise .. => true | _ => false)
  else fixed

def recoverable (dir : Orientation) (uses : List Use) : Bool :=
  let eligible := uses.filter fun u => dir.input u.place.site
  if eligible.isEmpty then
    uses.any fun u => match u.place.site with | .premise .. => u.invertible | _ => false
  else eligible.any Use.invertible

theorem recovered {dir : Orientation} {uses : List Use} (ok : recoverable dir uses) :
    ∃ u ∈ uses, u.indices.Nodup := by
  simp only [recoverable] at ok
  split at ok
  · obtain ⟨u,h,valid⟩ := List.any_eq_true.mp ok
    refine ⟨u,h,?_⟩
    split at valid <;> first | contradiction | exact of_decide_eq_true valid
  · obtain ⟨u,h,valid⟩ := List.any_eq_true.mp ok
    exact ⟨u,(List.mem_filter.mp h).1,of_decide_eq_true valid⟩

structure Family where
  name : String
  dependencies : Labelled
  uses : List Use

/-- Every occurrence must be able to supply a dependency. Use the
largest possible length before testing labels and then sorts. This
retains a full named permutation even across differently sorted slots. -/
def width (first : Nat) (places : List Place) : Nat :=
  places.foldl (fun w p => min w p.labels.length) first

theorem width_iff (k first : Nat) (places : List Place) :
    k ≤ width first places ↔ k ≤ first ∧ ∀ p ∈ places, k ≤ p.labels.length := by
  induction places generalizing first with
  | nil => simp [width]
  | cons p ps ih =>
    change k ≤ width (min first p.labels.length) ps ↔ _
    rw [ih]
    simp [and_assoc]

def restrict (a : Labelled) (places : List Place) : Labelled :=
  let drop := a.labels.length - width a.labels.length places
  Labelled.mk (a.labels.drop drop) (a.sorts.drop drop) a.anchored a.positional

theorem restrict_length (a : Labelled) (places : List Place) :
    (restrict a places).labels.length = width a.labels.length places := by
  have fit := ((width_iff _ _ places).mp (Nat.le_refl (width a.labels.length places))).1
  simp only [restrict,List.length_drop]
  omega

/-- The left operand of a freshness condition is observed as an
atom at the call. It contributes no path in the subject pattern.
A quantified element with the same spelling is a local name instead. -/
def nameAtCall (x : String) : Premise → Bool
  | .freshness c => c.varName == x
  | .forAll _ localName p => x != localName && nameAtCall x p
  | _ => false

def localReply (r : RewriteRule) (site : RulePatternSite) : Bool :=
  match site with
  | .premise _ _ 1 => (Call.read r site).any fun c =>
    match c.body with
    | .scopedStep s => !s.binders.isEmpty
    | _ => false
  | _ => false

/-- A new input to a step belongs to the caller. Binders inside the
request can scope a use of a previously captured value, but cannot
supply new arguments to this input. A quantified call retains the
ambient context of its carrier, outside the request's own binders. -/
def Place.request (p : Place) (r : RewriteRule) : Option Labelled := do
  let .premise _ _ 0 := p.site | none
  let c ← Call.read r p.site
  let _ ← ReferenceStep.stepEndpoints c.body
  let Γ := p.sorts.drop (p.sorts.length - c.frame.depth)
  return ⟨List.replicate Γ.length none,Γ,false,true⟩

theorem Place.request_scope {p : Place} {r : RewriteRule} {c : CoreReduction.Call}
    {i q : Nat} {s t : Pattern} (port : p.site = .premise i q 0)
    (call : Call.read r p.site = some c) (step : ReferenceStep.stepEndpoints c.body = some (s,t)) :
    ∃ a, p.request r = some a ∧ a.weakens ∧ a.sorts.length ≤ c.frame.depth ∧
      a.sorts <:+ p.sorts := by
  rw [port] at call
  simp only [request,port,call,step,bind,pure,Option.bind_some,Option.some.injEq,exists_eq_left']
  refine ⟨?_,?_,List.drop_suffix ..⟩
  · simp [Labelled.weakens]
  · simp only [List.length_drop]; omega

def dependencies (dir : Orientation) (r : RewriteRule) (home : Place) (places : List Place) (x : String) : Labelled :=
  if r.premises.any (fun p => LocalFreshness.retain dir r p && nameAtCall x p) then ⟨[],[],false,false⟩
  else if let some request := home.request r then request
  else
    let deps := home.binding (CoreReduction.excluded (LocalFreshness.anchors dir r) r.premises x)
    if deps.anchored then deps
    else if localReply r home.site then {deps with positional := true}
    else restrict deps places

theorem call_requires_atom (dir : Orientation) {r : RewriteRule} {x : String} {c : Premise}
    (mem : c ∈ r.premises) (visible : LocalFreshness.retain dir r c)
    (atom : nameAtCall x c) (home : Place) (places : List Place) :
    (dependencies dir r home places x).sorts = [] := by
  have required : r.premises.any (fun p => LocalFreshness.retain dir r p && nameAtCall x p) :=
    List.any_eq_true.mpr ⟨c,mem,Bool.and_eq_true_iff.mpr ⟨visible,atom⟩⟩
  simp [dependencies,required]

theorem input_at_root (dir : Orientation) {r : RewriteRule} {home : Place}
    {c : CoreReduction.Call} {i q} {s t : Pattern} (places : List Place) (x : String)
    (port : home.site = .premise i q 0) (call : Call.read r home.site = some c)
    (step : ReferenceStep.stepEndpoints c.body = some (s,t)) (root : c.frame.depth = 0) :
    (dependencies dir r home places x).sorts = [] := by
  obtain ⟨a,seen,_,size,_⟩ := home.request_scope port call step
  have empty : a.sorts = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp only [dependencies,seen]
  split <;> first | rfl | exact empty

def project (r : RewriteRule) (dir : Orientation) (all : List Place) (x : String) : Decode Family := do
  let places := all.filter (·.name == x)
  let some home := (starts dir places).head? | throw s!"missing binding for {x}"
  let deps := dependencies dir r home places x
  let uses ← places.mapM fun p => do
    let some js := deps.atPlace p | throw s!"incompatible binder arguments for {x}"
    return Use.mk p js
  unless recoverable dir uses do throw s!"no injective binding occurrence for {x}"
  return ⟨x,deps,uses⟩

def augment (base : RuleBindingSpec) (groups : List Family) : RuleBindingSpec where
  dependencies := base.dependencies ++ groups.map (fun g => (g.name,g.dependencies.sorts))
  occurrences := base.occurrences ++ groups.flatMap (fun g => g.uses.map Use.occurrence)

theorem stated (base : RuleBindingSpec) (groups : List Family) :
    base.occurrences <+: (augment base groups).occurrences ∧
    base.dependencies <+: (augment base groups).dependencies :=
  ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

/-- Use the authored declaration here. The optional type proposer may
have inserted a declaration in its output, but only a declaration in
the original syntax counts as an explicit application. -/
def explicit (written : Option RuleBindingSpec) : RuleBindingSpec := written.getD ⟨[],[]⟩

/-- A support observation opens a bare contextual variable in its own
telescope. Only an explicit application supplies occurrence arguments. -/
def pending (dir : Orientation) (written : Option RuleBindingSpec) (v : SiteUse r) : Bool :=
  LocalFreshness.active dir r v.occurrence.site && !CoreReduction.quantified r v.occurrence &&
    !CoreReduction.supportTest r.premises v.occurrence.site &&
    !((explicit written).dependencies.any fun dep => dep.1 == v.occurrence.name)

/-- A directed rule supplies its own inputs. An equation may supply
them at either endpoint. A premise can supply the first occurrence
of a parameter seen on neither input. -/
def receives (dir : Orientation) (spec : RuleBindingSpec) (o : MetavariableOccurrence) :=
  if spec.occurrences.any (fun p => p.name == o.name && dir.input p.site) then dir.input o.site
  else match o.site with
    | .premise .. => true
    | _ => false

def guardedAt (r : RewriteRule) (dir : Orientation) (spec : RuleBindingSpec)
    (o : MetavariableOccurrence) : Bool :=
  if !LocalFreshness.active dir r o.site then false
  else
    let blocked := CoreReduction.excluded
      (LocalFreshness.anchors dir r) r.premises o.name
    if blocked.isEmpty || !receives dir spec o then true
    else
      match labelsAt r o with
      | none => false
      | some names =>
        o.arguments.all (LocalFreshness.independent (LocalFreshness.unavailable blocked names))

/-- A fresh variable is a condition on an input dependency. An
explicit argument at a binding occurrence must satisfy it too. -/
def permitted (r : RewriteRule) (dir : Orientation) (spec : RuleBindingSpec) : Bool :=
  (r.premises.findSome? (CoreReduction.conflict (LocalFreshness.anchors dir r))).isNone &&
    (r.premises.all (LocalFreshness.retain dir r) || spec.occurrences.all (guardedAt r dir spec))

def infer (written : Option RuleBindingSpec) (dir : Orientation) (uses : Occurrences r) :
    Decode RuleBindingSpec := do
  let base := explicit written
  let ctx := TypedOccurrenceReader.captureTable uses.sites
  let places ← (uses.sites.filter (pending dir written)).mapM (locate written ctx)
  let groups ← (places.map Place.name).eraseDups.mapM (project r dir places)
  let spec := augment base groups
  unless permitted r dir spec do throw "a supplied dependency violates local freshness"
  return spec

theorem written_first {written dir} {uses : Occurrences r} {spec}
    (ok : infer written dir uses = .ok spec) :
    (explicit written).occurrences <+: spec.occurrences ∧ (explicit written).dependencies <+: spec.dependencies := by
  simp only [infer,bind,Except.bind] at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · split at ok
      · cases ok
        exact stated _ _
      · contradiction

def rewrite {R : Reading l} (e : ModuleGrammar.Entry) (chosen : R.Selection) : Decode RuleBindingSpec := do
  let some original := e.language.rewrites[chosen.position.val]? | throw "no such source rule"
  unless TypedSourceContexts.ruleBody original == TypedSourceContexts.ruleBody chosen.result.source do
    throw s!"the selected rule differs from its source at {chosen.position.val}"
  unless LocalFreshness.sameScope .rewrite original chosen.result.source do
    throw "the proposed variable types change local freshness"
  infer original.bindings .rewrite chosen.result.scopedUses

def equation {R : Reading l} {origin : EquationFormation.Origin} {q : Equation}
    (chosen : EquationFormation.ReadingAt R origin q) : Decode RuleBindingSpec := do
  unless LocalFreshness.sameScope .equation (ScopedEquationExecution.orientedRule origin.projected .forward)
      (ScopedEquationExecution.orientedRule q .forward) do
    throw "the proposed variable types change local freshness"
  infer origin.projected.bindings .equation chosen.choice.occurrences

end Mettapedia.GSLT.Compilation.Correctness.BinderArguments

#print axioms Mettapedia.GSLT.Compilation.Correctness.BinderArguments.Call.telescope_length
#print axioms Mettapedia.GSLT.Compilation.Correctness.BinderArguments.Labelled.weakening
#print axioms Mettapedia.GSLT.Compilation.Correctness.BinderArguments.Labelled.no_escape
#print axioms Mettapedia.GSLT.Compilation.Correctness.BinderArguments.Labelled.injective
#print axioms Mettapedia.GSLT.Compilation.Correctness.BinderArguments.Labelled.agrees
#print axioms Mettapedia.GSLT.Compilation.Correctness.BinderArguments.Place.request_scope
#print axioms Mettapedia.GSLT.Compilation.Correctness.BinderArguments.input_at_root
#print axioms Mettapedia.GSLT.Compilation.Correctness.BinderArguments.written_first
