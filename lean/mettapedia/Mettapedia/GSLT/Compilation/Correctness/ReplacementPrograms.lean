module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementContexts
public import Mettapedia.GSLT.Compilation.Correctness.DeclarationOrder

/-!
# Checked rule occurrences and transported evidence

A firing identifies a declaration occurrence, the values captured at
its head, and the ordered subderivations, including each member of
a quantified premise. A change of signature acts on these data and
allows different orders for an assignment with the same keys.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term)

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)
  {u v : Pattern} (same : Guarded.together u v)

open Engine

/-- Linear at a single capture, with arbitrary sharing between captures. -/
def accepts (q : RewriteRule) : Bool :=
  q.bindings.isNone && decide q.left.freeFvarNames.Nodup && q.premises.all Sites.linear

/-- The extra condition for an external relation is positive transport
of its rows on the translated tuple of inputs. -/
def Supplies (f : Control.OperatorTemplates.Action) (env next : RelationEnv) :=
  ∀ label request row, row ∈ env.tuples label request →
    row.map (term f) ∈ next.tuples label (request.map (term f))

theorem Supplies.empty (f : Control.OperatorTemplates.Action) (next : RelationEnv) :
    Supplies f .empty next := fun _ _ _ h => nomatch h

def Preserves (f : Control.OperatorTemplates.Action) (T U : Setoid Pattern) :=
  ∀ ⦃x y⦄, T.r x y → U.r (term f x) (term f y)

structure Program (r : Image old new) (l k : Syntax.LanguageDef.Source) where
  named : namedArguments? old new
  checked : l.rewrites.all accepts
  index : Nat → Nat
  lookup : ∀ i q, l.rewrites[i]? = some q →
    ∃ ys, DeclarationOrder.check q.typeContext ys ∧
      k.rewrites[index i]? = some (DeclarationOrder.atRule (r.clause q) ys)

inductive Carries (f : Control.OperatorTemplates.Action) (index : Nat → Nat) : Witness → Witness → Prop
  | base {bs cs} : Assignment f bs cs → Carries f index (.base bs) (.base cs)
  | step {d e a b bs cs} (y : Pattern) :
      Carries f index d e → Assignment f a b → Assignment f bs cs →
      Carries f index (.premiseStep d y a bs) (.premiseStep e (term f y) b cs)
  | rule {bs cs ds es} (i : Nat) :
      Assignment f bs cs → List.Forall₂ (Carries f index) ds es →
      Carries f index (.rule i bs ds) (.rule (index i) cs es)
  | all {ds es} : List.Forall₂ (Carries f index) ds es →
      Carries f index (.forAll ds) (.forAll es)

variable {q : RewriteRule} {s : Pattern} {bs cs : Bindings}

theorem shape (good : accepts q) :
    q.bindings = none ∧ q.left.freeFvarNames.Nodup ∧ q.premises.all Sites.linear := by
  simpa only [accepts,Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq,and_assoc] using good

theorem clause_bindings (good : accepts q) : (r.clause q).bindings = none := by
  simp [Image.clause,(shape good).1]

include named in
theorem head (good : accepts q) (hit : bs ∈ Inputs.schematic.matchLeft q s) :
    ∃ cs ∈ Inputs.schematic.matchLeft (r.clause q) (term r.action s), Assignment r.action bs cs := by
  obtain ⟨eq,ok,_⟩ := shape good
  simp only [Inputs.matchLeft,Inputs.leftValue,Inputs.equality,clause_bindings r good,eq] at hit ⊢
  exact Replies.output r named (Sites.root r named _ ok) 0 0 q.left s ok (before := none)
    (after := none) hit

theorem initial {q : RewriteRule} (a : q.bindings = none) :
    Inputs.schematic.start q = implicitFrame (Inputs.schematic.sites q) 0 := by
  simp [Inputs.start,Address.start,implicitFrame,a]

include named in
theorem frames (good : accepts q) :
    Guarded.together (Inputs.schematic.sites q) (Inputs.schematic.sites (r.clause q)) := by
  obtain ⟨a,b,c⟩ := shape good
  have simple {p : RewriteRule} (h : p.bindings = none) : dependencySites p = [] := by
    simp [dependencySites,h]
  simp only [Inputs.sites,simple a,simple (clause_bindings r good)]
  exact Sites.history r named _ _ b c

include named in
theorem finish {t : Pattern} (good : accepts q) (paired : Assignment r.action bs cs)
    (value : ruleReduct? q bs .schematic = some t) :
    ruleReduct? (r.clause q) cs .schematic = some (term r.action t) := by
  simp only [ruleReduct?,(shape good).1,clause_bindings r good] at value ⊢
  change applyBindingsMoved? (Inputs.schematic.sites (r.clause q)) cs 0 (term r.action q.right) = _
  rw [Assignment.moved r named paired (fun x _ => frames r named good x) 0 q.right,value]
  rfl

theorem pair {p : Premise} {x y : Pattern} (ok : Sites.linear p)
    (ends : stepEndpoints p = some (x,y)) :
    stepEndpoints (r.premise p) = some (term r.action x,term r.action y) ∧ y.freeFvarNames.Nodup := by
  cases p <;> cases ends <;> exact ⟨rfl,of_decide_eq_true ok⟩

theorem collection {f : Control.OperatorTemplates.Action} (paired : Assignment f bs cs)
    {x : String} {k : CollType} {xs : List Pattern}
    (seen : bs.lookup x = some (.collection k xs none)) :
    cs.lookup x = some (.collection k (xs.map (term f)) none) := by
  rw [paired.lookup,seen,Option.map_some,term,Control.OperatorTemplates.args]

include named same in
theorem check {p : FreshnessCondition} {result : Bindings}
    (paired : Assignment r.action bs cs)
    (n : Nat) (ok : result ∈ Guard.fresh (some (implicitFrame u n)) bs p) :
    result = bs ∧ cs ∈ Guard.fresh (some (implicitFrame v n)) cs ⟨p.varName,term r.action p.term⟩ := by
  have eq : result = bs := by
    unfold Guard.fresh at ok
    split at ok
    · split at ok
      · exact List.mem_singleton.mp ok
      · contradiction
    · contradiction
  refine ⟨eq,?_⟩
  rw [Assignment.fresh r named paired same]
  exact List.mem_map.mpr ⟨_,ok,rfl⟩

#print axioms frames
#print axioms head
#print axioms finish

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
