module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBagPresentations
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.LocalModalSearch
public import Mettapedia.OSLF.MeTTaIL.MatchedOccurrences

/-!
# All scoped bag reactions are represented

Reacting components have rigid heads and data arguments. Variables may
occur repeatedly. A reaction carries the untouched remainder through the
outer bag. Its other products can be arbitrary terms with binders. Any
congruence rule must use the declared restriction slot in place.

A successful check of the presented result is enough to reconstruct
typing of the original result, since the only difference is in the
unchanged remainder and enclosing restrictions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec ReferenceStep
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.BagNormalForm

variable {language : LanguageDef.Source} {carrier : GrammarRule} {unit restrict name : String}
    {env : RelationEnv} {bound : List TypeExpr} {s t : Pattern}

structure Reaction (language : LanguageDef.Source) (carrier : GrammarRule) (unit restrict : String)
    (r : RewriteRule) (inputs outputs : List Pattern) (rest : String) : Prop where
  left : r.left = .collection .hashBag inputs (some rest)
  right : r.right = .collection .hashBag outputs (some rest)
  noPremises : r.premises = []
  nonempty : inputs ≠ []
  heads : ∀ p ∈ inputs, atomic language carrier.category unit restrict p
  separate : ∀ p ∈ inputs, rest ∉ MatchOrder.pattern p
  independent : Frames.independent rest outputs
  capture : leftByCapture r
  reads : readsByCapture r
  supplied : MatchedOccurrences.supports r.left r.right

def action (language : LanguageDef.Source) (carrier : GrammarRule) (unit restrict : String) (r : RewriteRule) : Bool :=
  match r.left,r.right with
  | .collection .hashBag inputs (some rest),.collection .hashBag outputs (some tail) =>
    tail == rest && r.premises.isEmpty && !inputs.isEmpty &&
      inputs.all (atomic language carrier.category unit restrict) &&
      inputs.all (fun p => decide (rest ∉ MatchOrder.pattern p)) && Frames.independent rest outputs &&
      leftByCapture r && readsByCapture r && MatchedOccurrences.supports r.left r.right
  | _,_ => false

def under (r : RewriteRule) (restrict : String) : Bool :=
  match r.premises with
  | [.scopedStep p] =>
    match p.source,p.target with
    | .fvar x,.fvar y => delegate r restrict x y p
    | _,_ => false
  | _ => false

theorem action_checked {r : RewriteRule} (ok : action language carrier unit restrict r) :
    ∃ inputs outputs rest, Reaction language carrier unit restrict r inputs outputs rest := by
  unfold action at ok
  split at ok
  · rename_i inputs rest outputs tail left right
    simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,Bool.not_eq_true',List.all_eq_true,
      decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl,empty⟩,nonempty⟩,heads⟩,separate⟩,independent⟩,capture⟩,reads⟩,supplied⟩ := ok
    exact ⟨_,_,_,left,right,empty,by simpa using nonempty,heads,separate,independent,capture,reads,supplied⟩
  · contradiction

theorem under_checked {r : RewriteRule} (ok : under r restrict) :
    ∃ x y p, Delegates r restrict x y p := by
  unfold under at ok
  split at ok
  · split at ok
    · exact ⟨_,_,_,Delegates.checked ok⟩
    · contradiction
  · contradiction

structure Profile (language : LanguageDef.Source) (carrier : GrammarRule) (unit restrict name : String) : Prop
    extends Grammar language carrier unit where
  data : dataClosed language carrier.category
  slot : binding language carrier.category name restrict
  rows : ∀ r ∈ language.rewrites, action language carrier unit restrict r = true ∨ under r restrict = true

/-- A representative of the same step, retaining every rule label and
recovering the original target when the listed target has the required sort. -/
def Simulated (env : RelationEnv) (language : LanguageDef.Source) (carrier : GrammarRule)
    (unit restrict : String) (bound : List TypeExpr) (s : Pattern) (w : Witness) (t : Pattern) : Prop :=
  ∃ w' t', StepValid env language (present unit restrict s) w' t' ∧
    (∀ l : StepLabel, l.admits w = l.admits w') ∧
    (Good language carrier bound t' → Good language carrier bound t ∧
      normalize unit t' = normalize unit t)

theorem atom_match {p : Pattern} {bs : Bindings}
    (atom : atomic language carrier.category unit restrict p)
    (hit : MatchRel p t bs) : atomic language carrier.category unit restrict t := by
  cases p with
  | apply => cases hit; exact atom
  | _ => contradiction

theorem Reaction.simulation {r : RewriteRule} {inputs outputs : List Pattern} {rest : String}
    (row : Reaction language carrier unit restrict r inputs outputs rest)
    (g : Grammar language carrier unit) (closed : dataClosed language carrier.category)
    {i : ℕ} {initial : Bindings} (found : language.rewrites[i]? = some r)
    (valid : Good language carrier bound s)
    (hit : initial ∈ Inputs.schematic.matchLeft r s)
    (out : ruleReduct? r initial .schematic = some t) :
    Simulated env language carrier unit restrict bound s (.rule i initial []) t := by
  rw [Fixed.left (.inr row.capture) valid.canonical,matchRule_eq_matchPattern row.capture] at hit
  rw [MatchedOccurrences.schematic_reduct row.noPremises hit row.supplied row.reads,row.right] at out
  rw [row.left,matchPattern_iff_matchRel] at hit
  cases hit with
  | @collection _ _ _ xs tail _ _ matched =>
    obtain ⟨rfl,well⟩ := g.good_bag.mp valid
    obtain ⟨chosen,kept,split,atoms,count,located,transfer⟩ :=
      Frames.decompose (atomic language carrier.category unit restrict) row.separate
        (fun p hp _ _ h => atom_match (carrier := carrier) (row.heads p hp) h) matched
    have nonempty : chosen ≠ [] := by
      intro eq
      rw [eq,List.length_nil] at count
      exact row.nonempty (List.length_eq_zero_iff.mp count.symm)
    obtain ⟨ys,shown,perm⟩ := g.picked closed valid split nonempty atoms
    obtain ⟨others,like,moved⟩ := transfer _ _ perm
    let final := Frames.replace rest (Frames.bag others) initial
    have matched' : final ∈ matchPattern r.left (Frames.bag ys) := by
      rw [row.left,matchPattern_iff_matchRel]
      exact .collection (by decide) moved
    obtain ⟨built,original,changed⟩ := Frames.preserved (captureSites r) row.independent located others
    rw [original] at out
    cases out
    refine ⟨.rule i final [],Frames.bag (built ++ others),?_,?_,?_⟩
    · rw [shown]
      refine .rule (final := final) found ?_ ?_ ?_
      · apply (Fixed.included row.capture _).subset
        rwa [matchRule_eq_matchPattern row.capture]
      · rw [row.noPremises]
        exact .nil _
      · rw [MatchedOccurrences.schematic_reduct row.noPremises matched' row.supplied row.reads,row.right,changed]
    · intro l
      cases l <;> rfl
    · intro typed
      have made := (g.good_bag.mp typed).2
      refine ⟨g.good_bag.mpr ⟨rfl,?_⟩,reassemble unit like built⟩
      intro item member
      rcases List.mem_append.mp member with left | right
      · exact made item (List.mem_append_left _ left)
      · exact well item (split.symm.subset (List.mem_append_right _ right))

private theorem smaller {outer inner : Pattern} {label : String} (eq : outer = scope label inner) :
    sizeOf inner < sizeOf outer := by
  rw [eq]
  simp only [scope,Pattern.apply.sizeOf_spec,Pattern.lambda.sizeOf_spec,List.cons.sizeOf_spec]
  omega

theorem Profile.simulation (profile : Profile language carrier unit restrict name)
    {bound : List TypeExpr} {s t : Pattern} {w : Witness} (ok : Good language carrier bound s)
    (step : StepValid env language s w t) : Simulated env language carrier unit restrict bound s w t := by
  cases step with
  | @rule _ _ i r initial final ws found matched premises out =>
    rcases profile.rows r (List.mem_of_getElem? found) with reaction | binder
    · obtain ⟨_,_,_,row⟩ := action_checked reaction
      rw [row.noPremises] at premises
      cases premises
      exact row.simulation profile.toGrammar profile.data found ok matched out
    · obtain ⟨x,y,p,d⟩ := under_checked binder
      obtain ⟨a,b,child,rfl,rfl,valid,same⟩ := d.invert (i := i) ok.canonical matched premises out
      obtain ⟨next,target,reached,labels,closed⟩ :=
        profile.simulation (scope_body profile.slot ok) valid
      rw [same]
      refine ⟨Delegates.above x y i (present unit restrict a) target next,scope restrict target,
        ?_,Delegates.labels _ _ _ _ _ labels,?_⟩
      · rw [present_scope]
        exact d.lift found reached
      · intro sorted
        obtain ⟨typed,canonical⟩ := closed (scope_body profile.slot sorted)
        exact ⟨scope_replace profile.slot sorted typed,by rw [normalized_scope,normalized_scope,canonical]⟩
termination_by sizeOf s
decreasing_by
  exact smaller (label := restrict) (by assumption)

def presentations (unit restrict : String) (t : Pattern) := [view unit restrict t]

theorem Profile.transfer (profile : Profile language carrier unit restrict name) :
    LocalModalSearch.Transfers env language reading (canon language carrier unit)
      (domain language carrier unit) (presentations unit restrict) (fun _ => true) := by
  intro s w t admitted valid
  have good := AlgebraForms.domain_iff.mp (Bool.and_eq_true_iff.mp admitted).1
  obtain ⟨w',t',step,same,agree⟩ := profile.simulation good valid
  rw [canon,ite_eq_left admitted]
  refine ⟨_,List.mem_singleton_self _,w',t',step,fun l _ => same l,?_⟩
  intro target
  have inside := (Bool.and_eq_true_iff.mp target).1
  obtain ⟨original,equivalent⟩ := agree (AlgebraForms.domain_iff.mp inside)
  exact (profile.equivalent_iff inside (AlgebraForms.domain_iff.mpr original)).mpr equivalent

def Profile.decider (profile : Profile language carrier unit restrict name) (env : RelationEnv)
    (fuel rounds : ℕ) : Decider env language reading :=
  LocalModalSearch.bounded (LocalModalSearch.compact profile.canonical
    (LocalModalSearch.successors fuel profile.canonical rfl profile.transfer))
    (namedDecider _ _ profile.canonical) rounds

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBags
