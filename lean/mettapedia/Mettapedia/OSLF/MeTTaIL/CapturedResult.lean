module

public import Mettapedia.OSLF.MeTTaIL.FixedInputAgreement

/-!
# Successful results supply every declared occurrence

An explicit result has to open all of its arguments. A splice in that
result has to produce a closed remainder of the declared kind. Under
the capture convention the argument at such an occurrence is simply
a shift of the captured term. Thus a successful result provides the
coverage needed to move the evidence to another presentation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.CapturedResult

open Syntax Match RuleBinding CaptureBindingSpec ScopedRuleMatching DeclaredInstantiation Substitution

def Supplied (r : RewriteRule) (spec : RuleBindingSpec) (n : Nat)
    (env : Assignment) (o : SpineOccurrence) : Prop :=
  ∃ v args t, lookup env o.occurrence.name = some v ∧
    arguments? r spec o.occurrence.name .right o.occurrence.path = some args ∧
    instantiateValue? v n o.depth args = some t ∧
    ∀ k, o.restKind = some k → ∃ xs, t = .collection k xs none

variable {r : RewriteRule} {spec : RuleBindingSpec} {n : Nat} {env : Assignment}
  {op : Pattern → Pattern → Pattern}

mutual
theorem term : ∀ (p : Pattern) (path : List Nat) (d : Nat) {t : Pattern},
    instantiateWith? op r spec n .right path d env p = some t →
    ∀ o ∈ spineOccurrences (captureOf r) .right path d p, Supplied r spec n env o
  | .fvar x,path,d,t,ok,o,m => by
    obtain rfl := List.mem_singleton.mp m
    simp only [instantiateWith?,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,h,args,g,k⟩ := ok
    exact ⟨v,args,t,h,g,k,by simp⟩
  | .bvar _,_,_,_,_,_,m => by cases m
  | .apply c ps,path,d,_,ok,o,m => by
    obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp ok
    exact arguments ps path d 0 h o m
  | .lambda _ b,path,d,_,ok,o,m => by
    obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp ok
    exact term b (path ++ [0]) (d+1) h o m
  | .multiLambda e _ b,path,d,_,ok,o,m => by
    obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp ok
    exact term b (path ++ [0]) (d+e) h o m
  | .subst b v,path,d,_,ok,o,m => by
    obtain ⟨_,h,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,g,_⟩ := Option.bind_eq_some_iff.mp more
    rw [spineOccurrences] at m
    exact (List.mem_append.mp m).elim (term b (path ++ [0]) (d+1) h o)
      (term v (path ++ [1]) d g o)
  | .collection k ps rest,path,d,_,ok,o,m => by
    rw [instantiateWith?] at ok
    obtain ⟨_,h,more⟩ := Option.bind_eq_some_iff.mp ok
    rw [spineOccurrences,List.mem_append] at m
    rcases m with item | tail
    · exact arguments ps path d 0 h o item
    cases rest with
    | none => cases tail
    | some x =>
      obtain rfl := List.mem_singleton.mp tail
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at more
      obtain ⟨v,b,args,g,value,j,done⟩ := more
      refine ⟨v,args,value,b,g,j,?_⟩
      change ∀ kind, some k = some kind → ∃ xs, value = .collection kind xs none
      rintro kind eq
      cases eq
      split at done <;> try contradiction
      split at done <;> try contradiction
      rename_i same
      exact ⟨_,by rw [beq_iff_eq.mp same]⟩
termination_by structural p _ _ _ _ _ _ => p

theorem arguments : ∀ (ps : List Pattern) (path : List Nat) (d i : Nat) {ts : List Pattern},
    instantiateArgsWith? op r spec n .right path d env i ps = some ts →
    ∀ o ∈ spineOccurrencesList (captureOf r) .right path d i ps, Supplied r spec n env o
  | [],_,_,_,_,_,_,m => by cases m
  | p :: ps,path,d,i,_,ok,o,m => by
    obtain ⟨_,h,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,g,_⟩ := Option.bind_eq_some_iff.mp more
    rw [spineOccurrencesList,List.mem_append] at m
    exact m.elim (term p (path ++ [i]) d h o) (arguments ps path d (i+1) g o)
termination_by structural ps _ _ _ _ _ _ _ => ps
end

private theorem collection_of_lift {k : CollType} {vs : List Pattern} {v : Pattern} {d : Nat}
    (h : liftBVars 0 d v = .collection k vs none) : ∃ xs, v = .collection k xs none := by
  cases v <;> simp [liftBVars] at h ⊢
  exact ⟨h.1,h.2.2⟩

variable {bs : Bindings} {t : Pattern}

/-- The converse of the coverage condition for a declared result. -/
theorem covered (declared : r.bindings = some spec) (reads : readsByCapture r)
    (same : Fixed.SameDepths (captureSites r) (Inputs.schematic.sites r))
    (ok : ruleReduct? r bs .schematic = some t) : CoverRight r bs := by
  simp only [ruleReduct?,declared,computedResult,reads,Bool.not_true,Bool.false_and,
    Bool.false_eq_true,ite_false,declaredReduct?,reduct?,instantiateAt?] at ok
  simp only [readsByCapture,declared,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq] at reads
  intro o m
  obtain ⟨value,args,actual,atKey,atSite,applied,rest⟩ := term r.right [] 0 ok o m
  obtain ⟨⟨⟨spine,binding⟩,_⟩,fits⟩ := reads o m
  cases Option.some.inj (atSite.symm.trans spine)
  obtain ⟨ds,domains,length⟩ := arguments?_length spine
  have arity : ds.length = captureOf r o.occurrence.name := by simpa using length.symm
  rw [lookup_assignment] at atKey
  obtain ⟨entry,loc,atKey⟩ := Option.bind_eq_some_iff.mp atKey
  have found : entry.1 = o.occurrence.name := by simpa using List.find?_some loc
  have reach := reach_le_support (sites := Inputs.schematic.sites r) (List.mem_of_find?_eq_some loc)
  rw [found,← same] at reach
  have recovered := contextualValue?_captureSpine (rule := r) (sites := Inputs.schematic.sites r)
    (ambient := support (Inputs.schematic.sites r) bs) (value := entry.2) domains
    (by rw [← same]; exact binding) (by rw [← same]; exact arity) (by rw [← same]; exact reach)
  cases Option.some.inj (atKey.symm.trans recovered)
  refine ⟨entry.2,by simp [Bindings.lookup,loc],?_⟩
  intro k kind
  obtain ⟨vs,rfl⟩ := rest k kind
  let ambient := support (Inputs.schematic.sites r) bs
  have within : entry.2.isWellScopedAt (ds.length + ambient) := by
    apply (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr
    rw [arity]
    unfold captureOf
    unfold ambient
    omega
  rw [← arity] at applied fits
  have lifted := instantiateValue?_captureSpine ⟨ds,ambient,entry.2⟩ ambient o.depth rfl fits within
  exact collection_of_lift (Option.some.inj (lifted.symm.trans applied))

theorem complete (reads : readsByCapture r)
    (same : Fixed.SameDepths (captureSites r) (Inputs.schematic.sites r))
    (ok : ruleReduct? r bs .schematic = some t) : Fixed.CompleteRight r bs :=
  fun _ h => ⟨by simp [computedResult,reads],fun _ => covered h reads same ok⟩

theorem emit (reads : readsByCapture r)
    (same : Fixed.SameDepths (captureSites r) (Inputs.schematic.sites r))
    (full : Fixed.CompleteRight r bs) :
    ruleReduct? r bs .schematic = some (applyBindingsScoped (captureSites r) bs 0 r.right) :=
  (Fixed.reduct same full).symm.trans (ruleReduct?_of_readsByCapture reads _)

theorem result (reads : readsByCapture r)
    (same : Fixed.SameDepths (captureSites r) (Inputs.schematic.sites r))
    (ok : ruleReduct? r bs .schematic = some t) :
    applyBindingsScoped (captureSites r) bs 0 r.right = t :=
  Option.some.inj ((emit reads same (complete reads same ok)).symm.trans ok)

theorem empty (h : r.premises = []) :
    Fixed.SameDepths (captureSites r) (Inputs.schematic.sites r) := by
  intro x
  simp [captureSites,captureSitesOf,Inputs.sites,Inputs.sitesOf,dependencySites,h]

/-- In a template of constants and one rest, the rest is the only
variable, regardless of how often a constant occurs. -/
theorem collection_linear {k : CollType} {rest : String} {labels : List String}
    (shape : r.left = .collection k (labels.map (fun x => .apply x [])) (some rest)) :
    r.left.freeFvarNames.Nodup := by
  have emptyFields : Pattern.freeFvarNamesList (labels.map (fun x => .apply x [])) = [] := by
    clear shape
    induction labels with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,Pattern.freeFvarNamesList,ih]; rfl
  rw [shape,Pattern.freeFvarNames,emptyFields]
  exact List.nodup_singleton _

/-- All the explicit constants are independent of the assignment.
The recorded remainder alone suffices to form the result. -/
theorem collection_emit {k : CollType} {rest : String} {labels : List String}
    (shape : r.right = .collection k (labels.map (fun x => .apply x [])) (some rest))
    (no : r.premises = []) (reads : readsByCapture r) (residual : List Pattern) :
    let assignment : Bindings := [(rest,.collection k residual none)]
    ruleReduct? r assignment .schematic =
      some (applyBindingsScoped (captureSites r) assignment 0 r.right) := by
  have terms (i : Nat) :
      spineOccurrencesList (captureOf r) .right [] 0 i (labels.map (fun x => .apply x [])) = [] := by
    clear shape
    induction labels generalizing i with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,spineOccurrencesList,spineOccurrences,spineOccurrencesList,ih]
      rfl
  refine emit reads (empty no) fun _ _ => ⟨by simp [computedResult,reads],fun _ o member => ?_⟩
  rw [shape,spineOccurrences,terms] at member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨.collection k residual none,by simp [Bindings.lookup],by intro kind h; cases h; exact ⟨residual,rfl⟩⟩

#print axioms collection_emit

#print axioms covered
#print axioms result

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.CapturedResult
