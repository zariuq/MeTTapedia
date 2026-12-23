module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.EmbeddingActions
public import Mettapedia.GSLT.Compilation.Correctness.DependentArguments

/-!
# The type of a hole beneath a new binder

When a map encloses a computation in an abstraction, the newly
bound variable is fresh for the original computation. A field declared
at a dependent product may have acquired its displayed type by
conversion. Open it by application at the newest variable and use
subject reduction to recover the actual body at the displayed type.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving.Column

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint AtPoint Query observe)
open Program (Alternatives SameFibre Stationary Segment Parts Level)

open FormationSensitive (ContextFormation Typing)
variable {n k m : Nat} {P : Program} {Γ : Context n} {hs : List (Call P.root.judgments n)}
    {x y : P.State} {u v : Endpoint n} {c : Column} {active : Bool}

theorem visible (here : c ∈ available P active) : Visible P c := by
  cases active with
  | false => exact visible_field here
  | true =>
    obtain ⟨sel,_⟩ := List.mem_filter.mp here
    obtain ⟨i,_,atSite⟩ := List.mem_filterMap.mp sel
    exact visible_position atSite

theorem argument (current : Visible P c) (ok : AtPoint P.root ⟨n,Γ,hs,v⟩)
    {σ : Assignment c.head.before.arity n} (read : unpack c.head v.value = some σ) :
    AtPoint P.root ⟨n,Γ,hs,⟨subst σ c.sort,σ c.slot⟩⟩ := by
  obtain ⟨pos,e,seen,mem⟩ := current
  obtain ⟨facts,_,typed⟩ := formed_iff.mp ok
  rw [← unpack_head _ _ _ read] at typed
  have item := (constructor_fields seen mem typed).1 c.slot
  obtain ⟨l,level,formed⟩ := item.regularity (DependentFormation.regular P.root.entry.registration)
    typed.context
  exact formed_iff.mpr ⟨facts,.snoc typed.context formed level,typed.context,item⟩

theorem abstraction {a : Term n} {b t : Term (n+1)}
    (ok : AtPoint P.root ⟨n,Γ,hs,⟨.pi a b,.lam t⟩⟩) :
    AtPoint P.root ⟨n+1,Γ.snoc a,hs.map Call.weaken,⟨b,t⟩⟩ := by
  obtain ⟨facts,_,typed⟩ := formed_iff.mp ok
  have regular := DependentFormation.regular P.root.entry.registration
  have action : Typing (rules P.root.entry) Γ (.lam t) (.pi a b) := typed.typing
  obtain ⟨_,_,product⟩ := action.regularity regular typed.context
  obtain ⟨_,_,_,domain,low,codomain,high,_⟩ := product.piFormation
  have context : ContextFormation (rules P.root.entry) (Γ.snoc a) :=
    .snoc typed.context domain low
  let e := Embedding.add (P := P) context
  have lifted : Typing (rules P.root.entry) (Γ.snoc a) (.lam (rename (liftRen wk) t))
      (.pi (rename wk a) (rename (liftRen wk) b)) := action.weaken
  have applied := Typing.appElim lifted (Typing.var 0)
  rw [DependentArguments.restore] at applied
  have body := applied.betaPi regular (EmptyRootConversion.piConversionBoundary _
    rfl LevelTower.headEq_symmetric) context
  rw [DependentArguments.restore] at body
  refine formed_iff.mpr ⟨?_,.snoc context codomain high,context,body⟩
  have ready := e.facts typed.context facts
  change Valid P.root.entry ((hs.map (Call.atSub (renSub wk))).flatMap (Call.requirements (Γ.snoc a))) at ready
  rwa [show Call.atSub (ds := P.root.judgments) (renSub (Head := Tower.Head) (wk (n := n))) =
    Call.weaken from Reopening.call_weaken] at ready

/-- An opening identifies its two inside endpoints by the sequent read
under its local binders. -/
def View (k : Nat) (Γ : Context n) (hs : List (Call P.root.judgments n))
    (u v : Endpoint n) (x y : P.State) :=
  ∃ q, under k Γ hs u v = some q ∧ observe q = .step x.val y.val

theorem View.atSlot {V : AtPoint P.root ⟨n,Γ,hs,u⟩} {W : AtPoint P.root ⟨n,Γ,hs,v⟩}
    {σ τ : Assignment c.head.before.arity n}
    (l : unpack c.head u.value = some σ) (r : unpack c.head v.value = some τ)
    (off : (forward σ).eraseIdx c.slot.rev.val = (forward τ).eraseIdx c.slot.rev.val)
    (inside : View c.width Γ hs ⟨subst σ c.sort,σ c.slot⟩ ⟨subst τ c.sort,τ c.slot⟩ x y) :
    Opening c ⟨_,V⟩ x ⟨_,W⟩ y := by
  obtain ⟨⟨m,Δ,ks,g⟩,seen,link⟩ := inside
  obtain ⟨X,p⟩ := x
  obtain ⟨Y,q⟩ := y
  cases g <;> try contradiction
  obtain ⟨rfl,rfl⟩ := PathPremises.Shape.step.inj link
  exact .atSlot σ τ l r off seen

theorem View.deeper (h : Reopening.Admissible P) {t : Term n}
    (scope : ContextFormation (rules P.root.entry) (Γ.snoc t))
    (inside : View k Γ hs u v x y) :
    ∃ X Y, View k (Γ.snoc t) (hs.map Call.weaken) (u.atSub (renSub wk))
      (v.atSub (renSub wk)) X Y ∧ Passage active x y X Y := by
  let e := Embedding.add (P := P) scope
  obtain ⟨f,choice⟩ := Reopening.at_context e
  obtain ⟨q,read,seen⟩ := inside
  obtain ⟨g,found⟩ := f.beneath _ read
  rw [choice] at found
  refine ⟨g.state x,g.state y,⟨g.sequent q,?_,by rw [g.shape,seen]; rfl⟩,g.permits h x y⟩
  change under k _ (hs.map (Call.atSub (fun i => .var (wk i)))) _ _ = _ at found
  rwa [Reopening.call_weaken] at found

#print axioms abstraction
#print axioms View.deeper

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving.Column
