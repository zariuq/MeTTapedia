module

public import Mettapedia.GSLT.Compilation.Correctness.FormationImages

/-!
# Transport of typed derivations at selected occurrences

The receiving signature can choose a formation independently at
each visit, including two visits to the same rule position. The
formation lists are split by the actual proof tree. Local calls,
iteration scopes and the assignments after each return are carried
through the mapped frame.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationImages

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open Mettapedia.GSLT.LanguageDef
open WellSorted (HasType FreeTypeContext)
open StructuralRenamingSemantics (mapBindings)
open SymbolMapSimulation (lookup_mapBindings_collection mapBindings_bindParameter)
open SchematicTransport (PresentationMap Frames)
open TypedOccurrences (Formation Assigned CallForm Demand nested compatible Sites Trace Port Ports Members)
open TypedFirings (visits childVisits portVisits memberVisits)

variable {env next : RelationEnv} {l k : Syntax.LanguageDef.Source}
  (f : PresentationMap env next l k)
  {S : Sites l} {T : Sites k} {F : FreeTypeContext}

mutual
theorem trace {Γ a b x w y} (r : TypedOccurrences.Trace env l S F Γ a b x w y)
    {ys : List T.Site} (ok : List.Forall₂ (aligned f S T) (visits r) ys) :
    ∃ tr : TypedOccurrences.Trace next k T (F.map f.symbols) (types f.symbols Γ)
      (mapTypeExpr f.symbols a) (mapTypeExpr f.symbols b) (f.term x) (f.rules.carry w) (f.term y),
      visits tr = ys :=
  match r with
  | .rule (initial := initial) (final := final) (proofs := proofs) i source matched initially children made target => by
    rw [visits] at ok
    obtain ⟨j,rest,atSite,tail,rfl⟩ := List.forall₂_cons_left_iff.mp ok
    have mapped := rule f S T atSite
    have send := ports children mapped.start tail
    have form : T.formation j = formation f.symbols (S.formation i) := atSite.2.1
    have pair : ∃ cs : Ports next k T (F.map f.symbols) (types f.symbols Γ)
        (Inputs.schematic.start (T.rule j)) (T.formation j).locals (mapBindings f.symbols initial)
          (T.rule j).premises (T.formation j).premises (f.rules.carryList proofs) (mapBindings f.symbols final),
        portVisits cs = rest := by
      rw [mapped.premises,form]
      exact send
    obtain ⟨cs,points⟩ := pair
    have before : HasType k (F.map f.symbols) (types f.symbols Γ) (f.term x) (T.formation j).input := by
      rw [form]
      exact f.terms.typed source
    have after : HasType k (F.map f.symbols) (types f.symbols Γ) (f.term y) (T.formation j).output := by
      rw [form]
      exact f.terms.typed target
    have entered : Assigned k (F.map f.symbols) (types f.symbols Γ) (T.formation j).locals
        (mapBindings f.symbols initial) := by
      rw [form]
      exact assigned f initially
    have aEq : (T.formation j).input = mapTypeExpr f.symbols (S.formation i).input :=
      congrArg Formation.input form
    have bEq : (T.formation j).output = mapTypeExpr f.symbols (S.formation i).output :=
      congrArg Formation.output form
    rw [← aEq,← bEq,SchematicTransport.Rules.carry,← atSite.1]
    refine ⟨.rule j before ((mapped.matchLeft _).mem matched) entered cs
      (mapped.result f.rules.reserved final made) after,?_⟩
    rw [visits,points]
termination_by structural r

theorem port {Γ Ω α bs p d w out} (r : Port env l S F Γ Ω α bs p d w out)
    {β : Frame} (m : Frames f.symbols α β)
    {ys : List T.Site} (ok : List.Forall₂ (aligned f S T) (childVisits r) ys) :
    ∃ tr : Port next k T (F.map f.symbols) (types f.symbols Γ) (types f.symbols Ω) β
      (mapBindings f.symbols bs) (mapPremise f.symbols p) (demand f.symbols d)
        (f.rules.carry w) (mapBindings f.symbols out), childVisits tr = ys :=
  match r with
  | .fresh (c := c) holds => by
    rw [childVisits,List.forall₂_nil_left_iff] at ok
    subst ys
    exact ⟨.fresh (m.guard f.rules.reserved f.rules.providers (q := .freshness c) rfl holds),rfl⟩
  | .relation (j := name) (args := args) holds typed => by
    rw [childVisits,List.forall₂_nil_left_iff] at ok
    subst ys
    obtain ⟨tuple,seen,good⟩ := typed
    have offer := m.offer f.rules.reserved _ 0 args seen
    exact ⟨.relation (m.guard f.rules.reserved f.rules.providers (q := .relationQuery name args) rfl holds)
      ⟨_,offer,values f good⟩,rfl⟩
  | .call ends form depth sent child got merged => by
    rw [childVisits] at ok
    have sub := trace child ok
    rw [types,List.map_append] at sub
    obtain ⟨tr,order⟩ := sub
    have input := m.request f.rules.reserved _ _ _ _ sent
    have output := (m.outputs f.rules.reserved _ _ _ _ (SchematicTransport.enter f.symbols _ _ _)).mem got
    refine ⟨.call (SchematicTransport.Rules.endpoints _ ends) (call _ form) ?_ ?_ tr ?_
      (SchematicTransport.resolve f.symbols _ _ _ _ merged),?_⟩
    · rw [types,List.length_map,depth,m.level]
    · rw [m.level];exact input
    · rw [m.level];exact output
    · exact order
  | .each (c := c) (x := x) (p := p) lookup common children => by
    rw [childVisits] at ok
    have sub := members children (m.localSites c x p) ok
    rw [shared] at sub
    obtain ⟨cs,order⟩ := sub
    have same := scopes f.symbols common
    refine ⟨.each (lookup_mapBindings_collection _ lookup) ?_ cs,?_⟩
    · rw [m.sites c];exact same
    · exact order
termination_by structural r

theorem members {Γ Ω Λ α before x a p d elems ws}
    (r : Members env l S F Γ Ω Λ α before x a p d elems ws)
    {β : Frame} (m : Frames f.symbols α β)
    {ys : List T.Site} (ok : List.Forall₂ (aligned f S T) (memberVisits r) ys) :
    ∃ tr : Members next k T (F.map f.symbols) (types f.symbols Γ) (types f.symbols Ω)
      (types f.symbols Λ) β (mapBindings f.symbols before) x (mapTypeExpr f.symbols a)
      (mapPremise f.symbols p) (demand f.symbols d) (elems.map f.term)
      (f.rules.carryList ws),memberVisits tr = ys :=
  match r with
  | .nil => by
    rw [memberVisits,List.forall₂_nil_left_iff] at ok
    subst ys
    exact ⟨.nil,rfl⟩
  | .cons result typed child tail => by
    rw [memberVisits] at ok
    obtain ⟨front,back,rfl,head,rest⟩ := divide ok
    have one := port child m head
    rw [mapBindings_bindParameter] at one
    obtain ⟨q,hq⟩ := one
    obtain ⟨qs,hqs⟩ := members tail m rest
    have good := f.terms.typed typed
    rw [List.map_append] at good
    exact ⟨.cons _ good q qs,by erw [memberVisits,hq,hqs]⟩
termination_by structural r

theorem ports {Γ α xs before ps ds ws after}
    (r : Ports env l S F Γ α xs before ps ds ws after)
    {β : Frame} (m : Frames f.symbols α β)
    {ys : List T.Site} (ok : List.Forall₂ (aligned f S T) (portVisits r) ys) :
    ∃ tr : Ports next k T (F.map f.symbols) (types f.symbols Γ) β
      (locals f.symbols xs) (mapBindings f.symbols before) (ps.map (mapPremise f.symbols))
      (ds.map (demand f.symbols)) (f.rules.carryList ws) (mapBindings f.symbols after),
      portVisits tr = ys :=
  match r with
  | .nil values => by
    rw [portVisits,List.forall₂_nil_left_iff] at ok
    subst ys
    exact ⟨.nil (carryFillers f.symbols (dst := HasType k (F.map f.symbols))
      (fun _ _ _ typed => f.terms.typed typed) values),rfl⟩
  | .cons middle head valid tail => by
    rw [portVisits] at ok
    obtain ⟨front,back,rfl,first,rest⟩ := divide ok
    obtain ⟨q,hq⟩ := port head m first
    obtain ⟨qs,hqs⟩ := ports tail m.next rest
    exact ⟨.cons _ q (assigned f valid) qs,by erw [portVisits,hq,hqs]⟩
termination_by structural r
end

#print axioms trace
#print axioms port

end Mettapedia.GSLT.Compilation.Correctness.FormationImages
