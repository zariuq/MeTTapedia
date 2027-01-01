module

public import Mettapedia.GSLT.LanguageDef.CollectionRunRequests
public import Mettapedia.GSLT.LanguageDef.TypedSlotCoverage

/-!
# Two readings of an applied binding

The contextual environment keeps the abstraction. The occurrence
environment keeps an instance at the binding site. The first is used
by scoped instantiation, the second by the reference request machine.
The binding arguments must admit recovery. At a use there is no such
requirement, and an argument can itself be a whole collection.

A cell records one typed body and the two tuples. Each occurrence
of a name must read the same stored body from the same environment.
Repetitions need neither use the same arguments nor lie at the same
binder depth.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.TypedSlots

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding OccurrenceDependencies
open WellSorted CollectionRun

structure Cell (l : LanguageDef.Source) (f : FreeTypeContext) (A Γ : List TypeExpr) (s : TypeExpr) where
  ds : List TypeExpr
  origin : List TypeExpr
  body : OpenPattern l f (ds ++ A) s
  binders : Ports l f ds A origin
  invertible : Invertible binders
  args : Ports l f ds A Γ

abbrev Operands := String → List ℕ → ℕ → Option (List Pattern)
abbrev Routes := String → List ℕ → ℕ → Passage

def written (r : RewriteRule) (b : RuleBindingSpec) (site : RulePatternSite) : Operands :=
  fun x path _ => arguments? r b x site path

def instanceAt (ambient : ℕ) (values : ScopedRuleMatching.Assignment) (fields : Operands)
    (x : String) (path : List ℕ) (d : ℕ) : Option Pattern := do
  let body ← ScopedRuleMatching.lookup values x
  let args ← fields x path d
  instantiateValue? body ambient d args

variable {l : LanguageDef.Source} {f : FreeTypeContext} {A Γ : List TypeExpr}
    {s : TypeExpr} {x : String} {path : List ℕ} {k : CollType}
    {bs : Bindings} {values : ScopedRuleMatching.Assignment} {fields : Operands} {routes : Routes}

namespace Cell

variable (c : Cell l f A Γ s)

def closure : ContextualValue := ⟨c.ds,A.length,c.body.val⟩
def captured := (plug c.binders).act c.body
def output := (plug c.args).act c.body
def inputs : List Pattern := (supplied c.args).raw
def link := passage c.binders c.args

/-- Recovering a cell at the declaration's full ambient width gives
exactly the stored body, even if some ambient variables go unused. -/
theorem recover :
    recoverValue? c.ds A.length c.origin.length (supplied c.binders).raw c.captured.val =
      some c.closure := by
  obtain ⟨is,spine,arity⟩ := c.invertible.spine c.binders
  have scope : c.body.val.isWellScopedAt (c.ds.length + A.length) := by
    simpa only [ScopeSafeAt, List.length_append] using c.body.property.2.2.2
  exact recoverValue?_substitute spine arity scope

theorem contextual :
    instantiateValue? c.closure A.length Γ.length c.inputs = some c.output.val :=
  plug_exact c.args c.body

theorem occurrence : c.link.act c.captured.val = some c.output.val :=
  act_from_binding c.binders c.args c.invertible c.body

theorem ambient {width : ℕ} (room : extraScope Γ.length c.inputs ≤ width) :
    difference (.apply c.ds c.origin.length (supplied c.binders).raw Γ.length c.inputs width) c.link =
      none := by
  rw [difference_none]
  funext p
  obtain ⟨is,spine,arity⟩ := c.invertible.spine c.binders
  have count : c.inputs.length = c.ds.length := by simp [inputs, TypedOccurrenceArguments.raw]
  rw [← analyse_exact, ← analyse_exact c.link]
  change run _ p = run (analyse (.apply c.ds c.origin.length (supplied c.binders).raw
    Γ.length c.inputs (extraScope Γ.length c.inputs))) p
  simp [analyse, spine, arity, count, run, Analysis.act, Analysis.applying, Analysis.minimum, room]

/-- At the final position after the explicit collection members the
result of the application has to expose the requested sequence. -/
def Exposes (kind : Option CollType) : Prop :=
  ∀ k, kind = some k → ∃ t, s = .collection k t ∧
    ∃ vs : Run l f (Γ ++ A) t, c.output.val = .collection k (raw vs) none

theorem exposes_term : c.Exposes none := by intro k h; contradiction

theorem exposes_iff (d : Cell l f A Γ (.collection k s)) :
    d.Exposes (some k) ↔ (atUse d.args d.body).isSome := by
  constructor
  · intro h
    obtain ⟨t,eq,vs,shape⟩ := h k rfl
    cases eq
    exact Option.isSome_iff_exists.mpr ⟨vs,unpack_iff.mpr shape⟩
  · intro h a eq
    cases eq
    obtain ⟨vs,shape⟩ := Option.isSome_iff_exists.mp h
    exact ⟨s,rfl,vs,unpack_iff.mp shape⟩

/-- No comparison of results is a premise. The route test compares
the partial operations independently of the stored value. -/
structure At (bs : Bindings) (values : ScopedRuleMatching.Assignment) (fields : Operands)
    (routes : Routes) (x : String) (path : List ℕ) : Prop where
  found : bs.lookup x = some c.captured.val
  abstracted : ScopedRuleMatching.lookup values x = some c.closure
  arguments : fields x path Γ.length = some c.inputs
  compatible : difference (routes x path Γ.length) c.link = none

variable {c}

theorem At.direct (h : c.At bs values fields routes x path) :
    instanceAt A.length values fields x path Γ.length = some c.output.val := by
  simp only [instanceAt, h.abstracted, h.arguments, Option.bind_eq_bind, Option.bind_some, contextual]

theorem At.applied (h : c.At bs values fields routes x path) :
    (bs.lookup x).bind (routes x path Γ.length).act = some c.output.val := by
  rw [h.found, Option.bind_some, (difference_none _ _).mp h.compatible, occurrence]

theorem At.ready (h : c.At bs values fields routes x path) :
    OccurrenceDependencies.ready (routes x path Γ.length) := by
  rw [OccurrenceDependencies.ready, (difference_none _ _).mp h.compatible]
  exact ready_passage c.binders c.args c.invertible

theorem At.sameBody {Δ : List TypeExpr} {u : TypeExpr} {q : List ℕ}
    {other : Cell l f A Δ u} {otherArgs : Operands} {otherRoutes : Routes}
    (h : c.At bs values fields routes x path)
    (g : other.At bs values otherArgs otherRoutes x q) : c.closure = other.closure :=
  Option.some.inj (h.abstracted.symm.trans g.abstracted)

end Cell

/-- A typed occurrence may appear in any conclusion or premise.
An unresolved sequence is distinguished from a supplied empty one. -/
def Applies (l : LanguageDef.Source) (f : FreeTypeContext) (A : List TypeExpr)
    (bs : Bindings) (values : ScopedRuleMatching.Assignment) (fields : Operands)
    (routes : Routes) : Test :=
  fun x path Γ t kind => ∃ c : Cell l f A Γ t, c.At bs values fields routes x path ∧ c.Exposes kind

end Mettapedia.GSLT.LanguageDef.TypedSlots
