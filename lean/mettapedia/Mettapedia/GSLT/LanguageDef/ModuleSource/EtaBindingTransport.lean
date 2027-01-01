module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceTransport

/-! # Admission of a binding declaration transported across eta expansion

The declaration retains its dependency arities. Its old dependency
arguments are weakened by the additional binder depth of each occurrence.
Unique source sites stay unique even when several occurrences share a name.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses
open Mettapedia.OSLF.MeTTaIL
open Syntax CaptureBindingSpec RuleBinding CoreReduction

abbrev Key := String × RulePatternSite × List Nat

def key (row : MetavariableOccurrence) : Key := (row.name,row.site,row.path)

/-- The old row key read back from a new endpoint address. -/
def sourceKey? (l : LanguageDef.Source) (r : RewriteRule) (k : Key) : Option Key :=
  let seek := fun side => (backward? l r side k.2.2).map fun pair => (k.1,k.2.1,pair.1.occurrence.path)
  match k.2.1 with | .left => seek .left | .right => seek .right | .premise .. => none

structure Move (l : LanguageDef.Source) (r : RewriteRule) (old new_ : MetavariableOccurrence) : Prop where
  inverse : sourceKey? l r (key new_) = some (key old)
  site : new_.site = old.site
  name : new_.name = old.name
  declared : occurrenceDeclared (etaLongRule l r) new_ = true
  depths : ∃ before after_, occurrenceDepthAtSite? r old.site old.path = some before ∧
    occurrenceDepthAtSite? (etaLongRule l r) new_.site new_.path = some after_ ∧ before ≤ after_ ∧
    new_.arguments = old.arguments.map (Substitution.liftBVars 0 (after_ - before))

private theorem total_at (l : LanguageDef.Source) (r : RewriteRule) (side : End) (old : MetavariableOccurrence)
    (site : old.site = side.site) (given : occurrenceDeclared r old = true) :
    ∃ new_, relocate? l r old = some new_ ∧ Move l r old new_ := by
  have found : occurrenceAt? (side.term r) old.path = some old.name := by
    cases side <;> simpa only [occurrenceDeclared,site,End.site,End.term,sitePattern?,Option.bind_some,beq_iff_eq] using given
  obtain ⟨a,b,forward,addr,name,back,existsAt,le⟩ := forward_total (l := l) found
  have member : (a,b) ∈ table l r side := List.mem_of_find?_eq_some forward
  have details := pair_reads member
  let row : MetavariableOccurrence := {old with
    path := b.occurrence.path
    arguments := old.arguments.map (Substitution.liftBVars 0 (b.depth-a.depth))}
  have moved : relocateAt? l r side old = some row := by
    simp [relocateAt?_eq,forward,name,row]
  have fetch : sourceKey? l r (key row) = some (key old) := by
    cases side <;> simp [sourceKey?,key,row,site,End.site,back,addr]
  have inScope : occurrenceDepthAtSite? r old.site old.path = some a.depth := by
    have d := addr ▸ details.2.2.1
    cases side <;> simpa only [site,End.site,End.term,occurrenceDepthAtSite?_left,occurrenceDepthAtSite?_right] using d
  have outScope : occurrenceDepthAtSite? (etaLongRule l r) row.site row.path = some b.depth := by
    cases side <;> simpa only [row,site,End.site,End.term,occurrenceDepthAtSite?_left,occurrenceDepthAtSite?_right] using details.2.2.2.2
  have belongs : occurrenceDeclared (etaLongRule l r) row = true := by
    cases side <;> simpa only [row,site,End.site,End.term,occurrenceDeclared,sitePattern?,Option.bind_some,beq_iff_eq] using existsAt
  refine ⟨row,?_,fetch,rfl,rfl,belongs,a.depth,b.depth,inScope,outScope,le,rfl⟩
  cases side <;> simpa only [relocate?,site,End.site] using moved

private theorem map_all {α β : Type} (f : α → Option β) (R : α → β → Prop) (xs : List α)
    (each : ∀ a ∈ xs, ∃ b, f a = some b ∧ R a b) :
    ∃ ys, xs.mapM f = some ys ∧ List.Forall₂ R xs ys := by
  induction xs with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons a xs ih =>
    obtain ⟨b,hb,ab⟩ := each a List.mem_cons_self
    obtain ⟨ys,hy,rest⟩ := ih (fun x mem => each x (List.mem_cons_of_mem _ mem))
    exact ⟨b::ys,by simp [List.mapM_cons,hb,hy],.cons ab rest⟩

private theorem unique_moves {l : LanguageDef.Source} {r : RewriteRule} {xs ys : List MetavariableOccurrence}
    (pairs : List.Forall₂ (Move l r) xs ys) (unique : (xs.map key).Nodup) : (ys.map key).Nodup := by
  have back : (ys.map key).map (sourceKey? l r) = (xs.map key).map some := by
    clear unique
    induction pairs with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons,h.inverse,ih]
  exact ((back.symm ▸ unique.map (Option.some_injective _)) : ((ys.map key).map (sourceKey? l r)).Nodup).of_map

private theorem move_lookup {α β : Type} {R : α → β → Prop} {xs ys} (pairs : List.Forall₂ R xs ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction pairs with
  | nil => intro _ h; cases h
  | cons h _ ih =>
    intro y mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨x,inside,known⟩ := ih _ later
      exact ⟨x,List.mem_cons_of_mem _ inside,known⟩

/-- All explicit left and right occurrence rows of an admitted declaration
are transported successfully. Their paths, dependency counts and argument
groundness pass the production declaration validator on the eta-long rule. -/
theorem admitted_transport (l : LanguageDef.Source) (r : RewriteRule) (d : RuleBindingSpec)
    (source : admittedFor r d = true)
    (sides : ∀ e ∈ d.occurrences, e.site = .left ∨ e.site = .right) :
    ∃ d', relocateSpec? l r d = some d' ∧ d'.dependencies = d.dependencies ∧
      List.Forall₂ (Move l r) d.occurrences d'.occurrences ∧ admittedFor (etaLongRule l r) d' = true := by
  simp only [admittedFor,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at source
  obtain ⟨⟨⟨⟨⟨context,deps⟩,unique⟩,length⟩,covered⟩,each⟩ := source
  obtain ⟨os,built,paired⟩ := map_all (relocate? l r) (Move l r) d.occurrences (by
    intro e mem
    rcases sides e mem with a | b
    · exact total_at l r .left e a (each e mem).1
    · exact total_at l r .right e b (each e mem).1)
  let d' : RuleBindingSpec := {d with occurrences := os}
  refine ⟨d',by simp [relocateSpec?_eq,built,d'],rfl,paired,?_⟩
  simp only [admittedFor,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨⟨⟨context,deps⟩,unique_moves paired unique⟩,length⟩,covered⟩,?_⟩
  intro e mem
  obtain ⟨old,inside,move⟩ := move_lookup paired e mem
  refine ⟨move.declared,?_⟩
  obtain ⟨before,after_,oldDepth,newDepth,le,shift⟩ := move.depths
  have prior := (each old inside).2
  rw [oldDepth] at prior
  have depsEq : dependencies? d' e.name = dependencies? d old.name := by rw [move.name]; rfl
  rw [depsEq,newDepth]
  cases known : dependencies? d old.name with
  | none => rw [known] at prior; contradiction
  | some tys =>
    rw [known] at prior
    obtain ⟨arity,bounded⟩ := Bool.and_eq_true_iff.mp prior
    simp only [Bool.and_eq_true,shift,List.length_map,arity,true_and,List.all_map,List.all_eq_true,Function.comp_apply]
    intro arg h
    have oldGround := List.all_eq_true.mp bounded arg h
    have lifted := Substitution.liftBVars_isGroundAt (ambient := before) (cutoff := 0) (shift := after_-before)
      (by simpa using oldGround)
    simpa [Nat.add_sub_of_le le] using lifted

#print axioms admitted_transport
end Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses
