module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementFormations

/-!
# Transporting each selected type derivation

Every child of a typed proof retains its formation and all of its
local typing checks. Different visits to the same rule may choose
different compatible formations. When a witness is reconstructed,
its visit order is still the specified one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Visits

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match Engine
open LanguageDef.ModuleSource LanguageDef.WellSorted
open LanguageDef.ModuleSource.ReplacementTransport (Signature)
open Control.OperatorTemplates (term)
open TypedOccurrences (Formation Assigned CallForm Demand nested compatible Sites Trace Port Ports Members)
open TypedFirings (visits childVisits portVisits memberVisits)

variable {old new : GrammarRule} {r : Image old new}
    {l k : Syntax.LanguageDef.Source} (g : Program r l k) (signature : Signature l k old new)
    {env next : RelationEnv} (provider : Supplies r.action env next)
    {S : Sites l} {T : Sites k} {F : FreeTypeContext}

open FormationImages (divide)

mutual
theorem trace (signature : Signature l k old new) (provider : Supplies r.action env next)
    {Γ a b x w y} (source : TypedOccurrences.Trace env l S F Γ a b x w y)
    {ys : List T.Site} (ok : List.Forall₂ (respects g S T) (visits source) ys) :
    ∃ d, Carries r.action g.index w d ∧
      ∃ tr : TypedOccurrences.Trace next k T F Γ a b (term r.action x) d (term r.action y),
        visits tr = ys :=
  match source with
  | .rule (initial := seed) (final := final) (proofs := ds) i before found typed children made after => by
    rw [visits] at ok
    obtain ⟨j,rest,matchAt,tail,rfl⟩ := List.forall₂_cons_left_iff.mp ok
    obtain ⟨good,orderAt,clause⟩ := atSite g matchAt
    have no := clause_bindings r good
    obtain ⟨cs,input,a⟩ := head r g.named good found
    obtain ⟨pos,s,t,ps,locals,-⟩ := matchAt
    obtain ⟨es,out,paired,result,sub,points⟩ :=
      ports signature provider children (start g good) a locals (shape good).2.2 tail
    have current : ∃ cs' : Ports next k T F Γ (Inputs.schematic.start (T.rule j))
        (T.formation j).locals cs (T.rule j).premises (T.formation j).premises es out,
        portVisits cs' = rest := by
      rw [clause,ps,DeclarationOrder.incoming no]
      exact ⟨sub,points⟩
    obtain ⟨cs',order⟩ := current
    have captured : cs ∈ Inputs.schematic.matchLeft (T.rule j) (term r.action x) := by
      rw [clause,DeclarationOrder.left no]
      exact input
    have produced : ruleReduct? (T.rule j) out .schematic = some (term r.action y) := by
      rw [clause,DeclarationOrder.right no]
      exact finish r g.named good result made
    have left := r.carriesType g.named signature before
    have right := r.carriesType g.named signature after
    have assigned := exchangeLocals locals (localTypes g signature typed a)
    rw [← s] at left ⊢
    rw [← t] at right ⊢
    refine ⟨.rule (T.index j).val cs es,?_,.rule j left captured assigned cs' produced right,?_⟩
    · rw [pos]
      exact .rule _ a paired
    · rw [visits,order]
termination_by structural source

theorem port (signature : Signature l k old new) (provider : Supplies r.action env next)
    {Γ Ω α bs p d w out} (source : Port env l S F Γ Ω α bs p d w out)
    {β : Frame} {cs : Bindings} (m : Paired α β) (a : Assignment r.action bs cs)
    (linear : Sites.linear p) {ys : List T.Site}
    (ok : List.Forall₂ (respects g S T) (childVisits source) ys) :
    ∃ e result, Carries r.action g.index w e ∧ Assignment r.action out result ∧
      ∃ tr : Port next k T F Γ Ω β cs (r.premise p) d e result, childVisits tr = ys :=
  match source with
  | .fresh (c := c) holds => by
    rw [childVisits,List.forall₂_nil_left_iff] at ok
    subst ys
    cases m with
    | atDepth n here =>
      obtain ⟨eq,proof⟩ := check r g.named here (p := c) a n holds
      subst out
      exact ⟨.base cs,cs,.base a,a,.fresh proof,rfl⟩
  | .relation holds typed => by
    rw [childVisits,List.forall₂_nil_left_iff] at ok
    subst ys
    obtain ⟨result,after,read,valid⟩ := table g signature provider m a linear holds typed
    exact ⟨.base result,result,.base after,after,.relation read valid,rfl⟩
  | .call ends form depth sent child got merged => by
    rw [childVisits] at ok
    obtain ⟨step,childPair,proof,visitsAt⟩ := trace signature provider child ok
    obtain ⟨endpoints,replyLinear⟩ := pair r linear ends
    cases m with
    | atDepth n here =>
      obtain ⟨reply,result,paired,done,ask,answer,joined⟩ :=
        exchange r g.named here a replyLinear sent got merged
      refine ⟨_,result,.step _ childPair paired done,done,
        .call endpoints (stepForm _ form) ?_ ?_ proof ?_ joined,?_⟩
      · rw [depth,Sites.level r g.named here]
      · rw [← Sites.level r g.named here]
        exact ask
      · rw [← Sites.level r g.named here]
        exact answer
      · exact visitsAt
  | .each (c := c) (x := x) (p := p) lookup common children => by
    rw [childVisits] at ok
    have sub := members signature provider children (nestedAt g m c x p linear) a linear ok
    obtain ⟨es,paired,visitsAt,ordered⟩ := sub
    refine ⟨.forAll es,cs,.all paired,a,.each (collection a lookup) ?_ visitsAt,?_⟩
    · cases m with
      | atDepth n here =>
        simp only [here c] at common ⊢
        exact common
    · erw [childVisits]
      exact ordered
termination_by structural source

theorem members (signature : Signature l k old new) (provider : Supplies r.action env next)
    {Γ Ω Λ α bs x a p d elems ws}
    (source : Members env l S F Γ Ω Λ α bs x a p d elems ws)
    {β : Frame} {cs : Bindings} (m : Paired α β) (same : Assignment r.action bs cs)
    (linear : Sites.linear p) {ys : List T.Site}
    (ok : List.Forall₂ (respects g S T) (memberVisits source) ys) :
    ∃ es, List.Forall₂ (Carries r.action g.index) ws es ∧
      ∃ tr : Members next k T F Γ Ω Λ β cs x a (r.premise p) d (elems.map (term r.action)) es,
        memberVisits tr = ys :=
  match source with
  | .nil => by
    rw [memberVisits,List.forall₂_nil_left_iff] at ok
    subst ys
    exact ⟨[],.nil,.nil,rfl⟩
  | .cons result typed child tail => by
    rw [memberVisits] at ok
    obtain ⟨front,back,rfl,head,rest⟩ := divide ok
    obtain ⟨e,_,carried,_,tr,h⟩ := port signature provider child m (same.shadow x _) linear head
    obtain ⟨es,paired,more,t⟩ := members signature provider tail m same linear rest
    refine ⟨e :: es,.cons carried paired,.cons _ (r.carriesType g.named signature typed) tr more,?_⟩
    erw [memberVisits,h,t]
termination_by structural source

theorem ports (signature : Signature l k old new) (provider : Supplies r.action env next)
    {Γ α xs bs ps ds ws out}
    (source : Ports env l S F Γ α xs bs ps ds ws out)
    {β : Frame} {cs : Bindings} (m : Paired α β) (same : Assignment r.action bs cs)
    {locals : TypedOccurrences.Context} (names : locals.Perm xs)
    (linear : ps.all Sites.linear) {ys : List T.Site}
    (ok : List.Forall₂ (respects g S T) (portVisits source) ys) :
    ∃ es result, List.Forall₂ (Carries r.action g.index) ws es ∧ Assignment r.action out result ∧
      ∃ tr : Ports next k T F Γ β locals cs (ps.map r.premise) ds es result, portVisits tr = ys :=
  match source with
  | .nil values => by
    rw [portVisits,List.forall₂_nil_left_iff] at ok
    subst ys
    have sourceValues := TypedOccurrences.fillers_iff.mp ⟨values⟩
    have targetValues : TypedOccurrences.Residual (HasType k F) Γ locals cs := by
      intro x Δ a mem missing
      rw [same.lookup,Option.map_eq_none_iff] at missing
      obtain ⟨p,h⟩ := sourceValues x Δ a (names.mem_iff.mp mem) missing
      exact ⟨term r.action p,r.carriesType g.named signature h⟩
    obtain ⟨carried⟩ := TypedOccurrences.fillers_iff.mpr targetValues
    exact ⟨[],cs,.nil,same,.nil carried,rfl⟩
  | .cons middle head typed tail => by
    rw [portVisits] at ok
    rw [List.all_cons,Bool.and_eq_true] at linear
    obtain ⟨front,back,rfl,first,rest⟩ := divide ok
    obtain ⟨e,mid,one,still,h,hv⟩ := port signature provider head m same linear.1 first
    obtain ⟨es,final,more,after,t,tv⟩ := ports signature provider tail m.nextAt still names linear.2 rest
    have valid := exchangeLocals names (localTypes g signature typed still)
    refine ⟨e :: es,final,.cons one more,after,.cons mid h valid t,?_⟩
    erw [portVisits,hv,tv]
termination_by structural source
end

#print axioms trace
#print axioms port

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Visits
