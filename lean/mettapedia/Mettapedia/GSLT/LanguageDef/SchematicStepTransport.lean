module

public import Mettapedia.GSLT.LanguageDef.SchematicGuardTransport

/-!
# An interpretation of the schematic step

An arrow acts on the constructor syntax and on the positions of
declarations. The lookup condition checks the actual declaration at
each destination. A proof tree follows that same action at every rule
occurrence, including the children of quantified and scoped premises.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchematicTransport

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep Engine
open StructuralRenamingSemantics (mapBindings)
open SymbolMapSimulation (lookup_mapBindings_collection mapBindings_bindParameter)

structure Rules (s : LanguageDefSymbolMap) (env other : RelationEnv) (l k : Syntax.LanguageDef.Source) where
  reserved : Reserved s
  providers : Providers s env other
  index : Nat → Nat
  lookup : ∀ i r, l.rewrites[i]? = some r →
    k.rewrites[index i]? = some (mapRewriteRule s r)

variable {s u : LanguageDefSymbolMap} {env other last : RelationEnv} {l k w : Syntax.LanguageDef.Source}

namespace Rules

def id (env l) : Rules LanguageDefSymbolMap.id env env l l where
  reserved _ := rfl
  providers := .ident env
  index := _root_.id
  lookup i r h := by rw [mapRewriteRule_id]; exact h

def comp (f : Rules s env other l k) (g : Rules u other last k w) :
    Rules (s.comp u) env last l w where
  reserved c := (g.reserved (s.constructor c)).trans (f.reserved c)
  providers := f.providers.comp g.providers
  index := g.index ∘ f.index
  lookup i r h := by rw [mapRewriteRule_comp]; exact g.lookup _ _ (f.lookup i r h)

variable (f : Rules s env other l k)

mutual
def carry : Witness → Witness
  | .base bs => .base (mapBindings s bs)
  | .premiseStep d y bs result =>
    .premiseStep (carry d) (mapPattern s y) (mapBindings s bs) (mapBindings s result)
  | .rule i bs ds => .rule (f.index i) (mapBindings s bs) (carryList ds)
  | .forAll ds => .forAll (carryList ds)
termination_by structural d => d

def carryList : List Witness → List Witness
  | [] => []
  | d :: ds => carry d :: carryList ds
termination_by structural ds => ds
end

@[simp] theorem identityIndex (env l i) : (id env l).index i = i := rfl

@[simp] theorem composedIndex (g : Rules u other last k w) (i : Nat) :
    (f.comp g).index i = g.index (f.index i) := rfl

mutual
theorem identity (env l) : ∀ d, (id env l).carry d = d
  | .base _ => by simp [carry]
  | .premiseStep d _ _ _ => by simp [carry,identity env l d]
  | .rule _ _ ds => by simp [carry,identityList env l ds]
  | .forAll ds => by simp [carry,identityList env l ds]
termination_by structural d => d

theorem identityList (env l) : ∀ ds, (id env l).carryList ds = ds
  | [] => rfl
  | d :: ds => congrArg₂ List.cons (identity env l d) (identityList env l ds)
termination_by structural ds => ds
end

mutual
theorem composition (g : Rules u other last k w) :
    ∀ d, g.carry (f.carry d) = (f.comp g).carry d
  | .base _ => by simp [carry]
  | .premiseStep d _ _ _ => by simp [carry,composition g d]
  | .rule _ _ ds => by simp [carry,compositionList g ds]
  | .forAll ds => by simp [carry,compositionList g ds]
termination_by structural d => d

theorem compositionList (g : Rules u other last k w) :
    ∀ ds, g.carryList (f.carryList ds) = (f.comp g).carryList ds
  | [] => rfl
  | d :: ds => congrArg₂ List.cons (composition g d) (compositionList g ds)
termination_by structural ds => ds
end

theorem endpoints {premise a b} (s : LanguageDefSymbolMap)
    (ends : stepEndpoints premise = some (a,b)) :
    stepEndpoints (mapPremise s premise) = some (mapPattern s a,mapPattern s b) := by
  cases premise <;> cases ends <;> rfl

variable {T U : Setoid Pattern}

mutual
theorem step (le : Maps s T U) {x y} (d : Witness)
    (valid : Inputs.StepValid .schematic env l x d y (.equational T)) :
    Inputs.StepValid .schematic other k (mapPattern s x) (f.carry d)
      (mapPattern s y) (.equational U) := by
  cases valid with
  | @equationalRule _ _ _ i rule bs final ds atRule hit ok result =>
    let m := declared s rule
    have children := ports le m.start ds ok
    rw [← m.premises] at children
    exact .equationalRule (f.lookup i rule atRule) ((m.matchLeft x).mem hit)
      children (m.result f.reserved final result)
termination_by sizeOf d

theorem premise (le : Maps s T U) {α β} (m : Frames s α β) {bs out q} (d : Witness)
    (valid : Inputs.PremiseValid .schematic env l α bs q d out (.equational T)) :
    Inputs.PremiseValid .schematic other k β (mapBindings s bs) (mapPremise s q)
      (f.carry d) (mapBindings s out) (.equational U) := by
  cases valid with
  | equationalFreshness fresh =>
    exact .equationalFreshness (m.fresh f.reserved _ _ _ fresh)
  | equationalQuery query =>
    exact .equationalQuery (m.presented f.reserved f.providers le query)
  | equationalStep ends moved before inner after matched merged =>
    obtain ⟨shown,same,found⟩ := matched
    have sent := m.request f.reserved _ _ _ _ moved
    have reply := (m.outputs f.reserved _ _ shown _ (enter s _ _ _)).mem found
    refine .equationalStep (endpoints s ends) ?_ (le before) (step le _ inner) (le after)
      ⟨_,le same,?_⟩ (resolve s _ _ _ _ merged)
    · rw [m.level]; exact sent
    · rw [m.level]; exact reply
  | equationalForAll captured checks =>
    exact .equationalForAll (lookup_mapBindings_collection s captured)
      (members le (m.localSites _ _ _) _ checks)
termination_by sizeOf d

theorem ports (le : Maps s T U) {α β} (m : Frames s α β) {bs out qs} (ds : List Witness)
    (valid : Inputs.PremisesValid .schematic env l α bs qs ds out (.equational T)) :
    Inputs.PremisesValid .schematic other k β (mapBindings s bs) (qs.map (mapPremise s))
      (f.carryList ds) (mapBindings s out) (.equational U) := by
  cases valid with
  | equationalNil => exact .equationalNil _
  | equationalCons head tail => exact .equationalCons (premise le m _ head) (ports le m.next _ tail)
termination_by sizeOf ds

theorem members (le : Maps s T U) {α β} (m : Frames s α β) {bs x q xs} (ds : List Witness)
    (valid : Inputs.ForAllValid .schematic env l α bs x q xs ds (.equational T)) :
    Inputs.ForAllValid .schematic other k β (mapBindings s bs) x (mapPremise s q)
      (xs.map (mapPattern s)) (f.carryList ds) (.equational U) := by
  cases valid with
  | equationalNil => exact .equationalNil
  | equationalCons head tail =>
    have child := premise le m _ head
    rw [mapBindings_bindParameter] at child
    exact .equationalCons child (members le m _ tail)
termination_by sizeOf ds
end

#print axioms identity
#print axioms composition
#print axioms step
#print axioms ports

end Rules
end Mettapedia.GSLT.LanguageDef.SchematicTransport
