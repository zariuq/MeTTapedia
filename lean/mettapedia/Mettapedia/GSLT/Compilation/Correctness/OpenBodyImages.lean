import Mettapedia.GSLT.Compilation.Correctness.BindingPathAction
import Mettapedia.GSLT.Compilation.Correctness.DerivedCertifiedFirings

/-!
# Body and Give at arbitrary ambient substitutions

In all three collection entries the body of Box can contain the freshly
bound variable and any surrounding variables. Substitution acts on the
latter. One derivation schema for the pair of rules handles every such
body, including expressions containing variables beneath further binders.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings.Body

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open EngineCoded.Schematic.Uniform
open Conversion (rules dataOf)
open CertifiedStages.Partitions (first)
open AuthoredStages AuthoredStages.Derived
open BindingField (Schema)
open Control.OperatorTemplates (term substitution shift)
open ContextSubstitution (substitute lift)

def box : Schema := ⟨"Body","Box",[("S",.base "T"),("U",.base "T")],6⟩
def ret (x : Pattern) := Pattern.apply "Return" [x]
def returns (x : Pattern) := Witness.rule 3 [("x",x)] []
def give : RewriteRule := ⟨"Give",[("x",.base "T")],[],ret (.fvar "x"),.fvar "x",none⟩
def evidence (x : Pattern) := box.proof (ret x) x (returns x)

theorem sites (k : CollType) :
    (language k).rewrites[box.index]? = some box.written ∧
    (language k).rewrites[3]? = some give := by
  cases k <;> decide +kernel

theorem guards (t : Pattern) :
    [("x",t)] ∈ Inputs.schematic.matchLeft give (ret t) ∧
    ruleReduct? give [("x",t)] .schematic = some t := by
  change [("x",t)] ∈ [[("x",Substitution.liftBVars 0 0 t)]] ∧
    some (Substitution.liftBVars 0 0 t) = some t
  rw [Substitution.liftBVars_zero]
  exact ⟨List.mem_singleton_self _,rfl⟩

theorem contract (k : CollType) (t : Pattern) :
    StepValid .empty (language k) (ret t) (returns t) t :=
  .rule (sites k).2 (guards t).1 (.nil _) (guards t).2

/-- Give supplies the caller slot of Body for every instance. -/
theorem derive (k : CollType) {D : Type} (value : D → Pattern) (display : Option String) :
    Open .empty (language k) [] (fun σ => .step (box.wrap (ret (value σ)) display)
      (evidence (value σ)) (box.wrap (value σ))) := by
  refine box.lift (sites k).1 (fun σ => ret (value σ)) value
    (fun σ => returns (value σ)) display ?_
  refine Open.rule (fun σ => ret (value σ)) value (fun σ => returns (value σ))
    (fun σ => [("x",value σ)]) (fun σ =>
      .premises (Inputs.schematic.start give) [("x",value σ)] [] [] [("x",value σ)]) ?_
    (Open.nil (fun _ => Inputs.schematic.start give) (fun σ => [("x",value σ)]))
  intro σ
  obtain ⟨head,out⟩ := guards (value σ)
  simp only [rules,Conversion.stepRule,returns,Conversion.witnessRule,dataOf,(sites k).2,
    Conversion.listed_iff.mpr head,out,decide_true,Bool.and_self,ite_true]
  rfl

variable {k : CollType} {n m : Nat}

def translate (k : CollType) (v : View) := term (v.images k)

theorem wrappers (v : View) (t : Pattern) (display : Option String) :
    translate k v (ret t) = ret (translate k v t) ∧
    translate k v (box.wrap t display) = box.wrap (translate k v t) display := by
  cases v <;> exact ⟨rfl,rfl⟩

theorem local_action (v : View) (t : Pattern) (σ : Context n m) :
    translate k v (under 1 t σ) =
      substitute (lift 1 (translate k v ∘ σ.val)) (translate k v t) := by
  unfold translate under
  rw [substitution]
  congr 1
  funext i
  simp only [Function.comp_apply,lift]
  split
  · rfl
  · exact shift _ _ _ _

theorem uses (t : Pattern) (σ : Context n m) (display : Option String) :
    under 0 (box.wrap (ret t) display) σ = box.wrap (ret (under 1 t σ)) display ∧
    under 0 (box.wrap t) σ = box.wrap (under 1 t σ) := by
  rw [box.substitutes,box.substitutes]
  exact ⟨rfl,rfl⟩

/-- One parse, no bound on either context, no restriction on the
external input term beyond its scope. The original and the receiving
firings are both commits of installed programs. -/
theorem from_text (k : CollType) :
    ∃ a : Input k, first (owner k) = some a ∧
    ∀ {n m} (t : Pattern), t.isWellScopedAt (n+1) →
    ∀ (σ : Context n m) (display : Option String) (v : View) (order : Nat → Bool),
      let x := under 0 (box.wrap (ret t) display) σ
      let y := under 0 (box.wrap t) σ
      let f := translate k v
      let d := substitute (lift 1 (f ∘ σ.val)) (f t)
      let fires := ScopedContexts.fires .equational order (a.result .empty).program
      x.isWellScopedAt m ∧ y.isWellScopedAt m ∧
        fires x (evidence (under 1 t σ)) y ∧
        fires (f x) (evidence d) (f y) := by
  obtain ⟨a,choice,eq⟩ := received k
  refine ⟨a,choice,?_⟩
  intro n m t scope σ display v order
  have act (value : Context n m → Pattern) :
      ScopedContexts.fires .equational order (a.result .empty).program
        (box.wrap (ret (value σ)) display) (evidence (value σ)) (box.wrap (value σ)) := by
    apply (a.firings _ _ _ _ _ _).mpr
    rw [eq]
    exact (derive k value display).holds σ (fun i => Fin.elim0 i)
  have wf := (local_binders 1 σ scope).1
  dsimp only
  rw [(uses t σ display).1,(uses t σ display).2,
    (wrappers v _ display).2,(wrappers v _ none).2,(wrappers v _ display).1,
    ← local_action v t σ]
  refine ⟨?_,?_,act (under 1 t),act (fun τ => translate k v (under 1 t τ))⟩ <;>
    simp [Schema.wrap,ret,Pattern.isWellScopedAt,Pattern.isWellScopedListAt,wf]

/-- At one local binder the ambient variable zero has index one.
Supplying its unshifted version changes the actual proof obligation. -/
def assignment : Context 1 1 :=
  ⟨fun _ => ret (.bvar 0),fun _ _ => rfl⟩
def termAt := Pattern.apply "View" [.bvar 0,.bvar 1]
def captured := Pattern.apply "View" [.bvar 0,ret (.bvar 0)]

theorem no_capture :
    under 1 termAt assignment = .apply "View" [.bvar 0,ret (.bvar 1)] ∧
    let x := under 1 termAt assignment
    checkStep .empty (language .hashBag) (box.wrap (ret x) (some "z")) (evidence x) =
      some (box.wrap x) ∧
    checkStep .empty (language .hashBag) (box.wrap (ret x) (some "z"))
      (box.proof (ret x) x (returns captured)) = none := by
  decide +kernel

section Actions

open Structural (Event)

variable {A : Stage} (env : A.provider = .empty) (selected : A.definition = language k)
  (mode : A.reading = .equational) (v : View) (t : Pattern)

def receivedStep (A : Stage) (k : CollType) (v : View) (t : Pattern) :
    Action A A (translate k v) :=
  fun e h =>
    let f := translate k v
    (issue A (f (ret t)) (returns (f t)) (f t)).bind fun p =>
      Action.selected (A := A) (B := A) (f := f) (x := ret t) (y := t) (returns t) p e h

include env selected in
theorem available :
    StepValid A.provider A.definition (ret t) (returns t) t := by
  rw [env,selected]
  exact contract k t

theorem delivers :
    ∃ p, Schema.fromChild (receivedStep A k v t) (returns t) (available env selected t) = some p ∧
      (p.val.sites _).map (fun e => (e : Firing A).val) =
        [root (translate k v (ret t)) (returns (translate k v t)) (translate k v t)] := by
  have yes : checkStep A.provider A.definition (translate k v (ret t))
      (returns (translate k v t)) = some (translate k v t) := by
    rw [(wrappers v t none).1,env,selected]
    exact (checkStep_eq_some_iff _ _ _).mpr (contract k _)
  let p : Block A (translate k v (ret t)) (translate k v t) :=
    single ⟨_,root_program ((checkStep_eq_some_iff _ _ _).mp yes)⟩ rfl
  refine ⟨p,?_,rfl⟩
  simp [Schema.fromChild,receivedStep,issue,yes,Action.selected,p]

theorem at_box (selected : A.definition = language k) :
    A.definition.rewrites[box.index]? = some box.written := by rw [selected]; exact (sites k).1

/-- On the exact source event the promoted action fires the prescribed
receiving premise once, at the same binder depth. -/
theorem promoted :
    let site := at_box selected
    let child := available env selected t
    let change : Action A A (translate k v) := receivedStep A k v t
    let law : ∀ t : State A, translate k v (box.enclosure A t) =
        box.enclosure A (translate k v t) := fun t => (wrappers v t none).2
    ∃ q, box.expand site mode change (returns t) child = some q ∧
      (q.val.sites _).map (fun e => (e : Firing A).val) =
        [root (box.wrap (ret (translate k v t))) (evidence (translate k v t))
          (box.wrap (translate k v t))] ∧
      Action.walk (box.promote box site mode change (returns t) child law)
        (single (A := A) (x := box.enclosure A (ret t)) (y := box.enclosure A t)
          ⟨_,box.parent site (returns t) child⟩ rfl).val =
        some (box.adjust box law q).val := by
  intro site child change law
  obtain ⟨p,hit,events⟩ := delivers env selected v t
  have all : ∀ e ∈ p.val.sites _, (e : Firing A).val.place = [] := by
    intro e mem
    have mem' := List.mem_map_of_mem (f := fun e => (e : Firing A).val) mem
    rw [events,List.mem_singleton] at mem'
    rw [mem']
    rfl
  obtain ⟨q,good,acted,_,replay⟩ := box.promotion site box site mode change (returns t) child law hit all
  refine ⟨q,good,acted.trans ?_,replay⟩
  have moved := congrArg (List.map box.inside) events
  erw [List.map_map,List.map_singleton] at moved
  refine moved.trans ?_
  rw [(wrappers v t none).1]
  rfl

end Actions

#print axioms promoted
#print axioms derive
#print axioms from_text
#print axioms no_capture

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings.Body
