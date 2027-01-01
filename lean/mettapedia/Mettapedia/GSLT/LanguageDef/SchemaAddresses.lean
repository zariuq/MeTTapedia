module

public import Mettapedia.GSLT.LanguageDef.SchemaPremises

/-!
# The addresses read by a reconstructed rule

The intrinsic subterms are projected in written order. Each carries
its local telescope and every contextual application. The resulting
site selects exactly that part of the rule under the source address
operation, including through nested quantifiers and repeated premises.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchemaReadback

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.RuleBinding (sitePattern? quantifiedBody?)
open EquationSemantics (BinderScope)

variable {l : LanguageDef.Source} {r : RewriteRule} {relations : List LogicRelationDecl}
  {D : BinderScope} {c : Convention} {δ : Declarations} {Γ : List TypeExpr}
  {i q j : Nat} {s : TypeExpr} {p : Pattern} {site : RulePatternSite}

structure Occurrence where
  address : RulePatternSite
  binders : List TypeExpr
  term : Option Pattern
  calls : Ports

def Occurrence.observation (o : Occurrence) : RulePatternSite × Option Pattern × List String :=
  (o.address,o.term,o.calls.map Prod.fst)

def Reading.occurrence (w : Reading l c δ Γ site p s) : Occurrence :=
  ⟨site,Γ,project w.body,visits c.locals w.body⟩

def written (site : RulePatternSite) (p : Pattern) := (site,some p,p.freeFvarNames)

theorem Reading.written (w : Reading l c δ Γ site p s) :
    w.occurrence.observation = SchemaReadback.written site p := by
  simp only [occurrence,Occurrence.observation,SchemaReadback.written,w.source,visit_names,w.names]

def Fields.locations :
    {j : Nat} → {xs : List Pattern} → {ts : List TypeExpr} →
      Fields (Reading l) c δ Γ i q j xs ts → List Occurrence
  | _,_,_,.nil => []
  | _,_,_,.cons a as => a.occurrence :: as.locations

def Condition.locations :
    {D : BinderScope} → {c : Convention} → {δ : Declarations} →
      {Γ : List TypeExpr} → {q : Nat} → {p : Premise} →
      Condition (Reading l) relations i D c δ Γ q p → List Occurrence
  | _,_,_,_,_,_,.call _ s t => [s.occurrence,t.occurrence]
  | _,_,_,_,_,_,.localStep s t => [s.occurrence,t.occurrence]
  | _,_,_,_,_,_,.relation _ fs => fs.locations
  | _,_,_,_,_,_,.fresh _ t => [t.occurrence]
  | _,_,_,_,_,_,.each _ _ p => p.locations

def Conditions.locations :
    {i : Nat} → {ps : List Premise} →
      Conditions (Reading l) relations D c δ i ps → List Occurrence
  | _,_,.nil => []
  | _,_,.cons p ps => p.locations ++ ps.locations

def Schema.locations {a b} (x : Schema (Reading l) relations r D a b) : List Occurrence :=
  x.left.occurrence :: x.premises.locations ++ [x.right.occurrence]

abbrev Record := RulePatternSite × Option Pattern × List String

def fieldsAt (i q : Nat) : Nat → List Pattern → List Record
  | _,[] => []
  | j,x :: xs => written (.premise i q j) x :: fieldsAt i q (j+1) xs

def premiseAt (i : Nat) : Nat → Premise → List Record
  | q,.forAll _ _ p => premiseAt i (q+1) p
  | q,p => fieldsAt i q 0 (LanguageDef.Source.premisePatterns p)

def premisesAt : Nat → List Premise → List Record
  | _,[] => []
  | i,p :: ps => premiseAt i 0 p ++ premisesAt (i+1) ps

def records (r : RewriteRule) : List Record :=
  written .left r.left :: premisesAt 0 r.premises ++ [written .right r.right]

theorem Fields.order :
    ∀ {j xs ts} (fs : Fields (Reading l) c δ Γ i q j xs ts),
      fs.locations.map Occurrence.observation = fieldsAt i q j xs
  | _,_,_,.nil => rfl
  | _,_,_,.cons head tail => by
    rw [locations,fieldsAt,List.map_cons,head.written,tail.order]

theorem Condition.order :
    ∀ {D c δ Γ q p} (h : Condition (Reading l) relations i D c δ Γ q p),
      h.locations.map Occurrence.observation = premiseAt i q p
  | _,_,_,_,_,_,.call _ s t => by
    simp only [locations,List.map_cons,List.map_nil,s.written,t.written]
    rfl
  | _,_,_,_,_,_,.localStep s t => by
    simp only [locations,List.map_cons,List.map_nil,s.written,t.written]
    rfl
  | _,_,_,_,_,_,.relation _ fs => fs.order
  | _,_,_,_,_,_,.fresh _ t => by
    simp only [locations,List.map_cons,List.map_nil,t.written]
    rfl
  | _,_,_,_,_,_,.each _ _ child => child.order

theorem Conditions.order :
    ∀ {i ps} (xs : Conditions (Reading l) relations D c δ i ps),
      xs.locations.map Occurrence.observation = premisesAt i ps
  | _,_,.nil => rfl
  | _,_,.cons h hs => by
    rw [locations,premisesAt,List.map_append,h.order,hs.order]

/-- Every part of the rule is read in its original place, with the
exact names, order and multiplicity of the formals used there. -/
theorem Schema.order {a b} (x : Schema (Reading l) relations r D a b) :
    x.locations.map Occurrence.observation = records r := by
  simp only [locations,records,List.map_cons,List.map_append,List.map_nil,
    x.left.written,x.right.written,x.premises.order]

theorem deeper {body : Premise} {xs x : String} : ∀ {q p},
    quantifiedBody? q p = some (.forAll xs x body) →
    quantifiedBody? (q+1) p = some body
  | 0,_,h => by cases h; rfl
  | q+1,.forAll _ _ p,h => deeper (q := q) (p := p) h

def validAt (rule : RewriteRule) (record : Record) : Prop :=
  ∃ t, sitePattern? rule record.1 = some t ∧ record.2 = (some t,t.freeFvarNames)

theorem fieldsAt_mem {rec : Record} {xs : List Pattern} :
    ∀ {j ys}, rec ∈ fieldsAt i q j ys →
      (∀ k t, ys[k]? = some t → xs[j+k]? = some t) →
      ∃ k t, rec = written (.premise i q k) t ∧ xs[k]? = some t
  | _,[],h,_ => by contradiction
  | j,y :: ys,h,select => by
    rw [fieldsAt,List.mem_cons] at h
    rcases h with rfl | rest
    · exact ⟨j,y,rfl,select 0 _ rfl⟩
    · refine fieldsAt_mem rest (fun k t found => ?_)
      rw [Nat.add_right_comm j 1 k,Nat.add_assoc]
      exact select (k+1) _ found

theorem premiseAt_valid {rec : Record} {outer : Premise} (selected : r.premises[i]? = some outer) :
    ∀ {q p}, quantifiedBody? q outer = some p → rec ∈ premiseAt i q p → validAt r rec
  | _,.forAll _ _ p,h,m => premiseAt_valid selected (p := p) (deeper h) m
  | _,.congruence s t,h,m => by
    simp only [premiseAt,LanguageDef.Source.premisePatterns,fieldsAt,List.mem_cons,List.not_mem_nil,
      or_false] at m
    rcases m with rfl | rfl
    · exact ⟨s,by simp [sitePattern?,written,selected,h],rfl⟩
    · exact ⟨t,by simp [sitePattern?,written,selected,h],rfl⟩
  | _,.scopedStep st,h,m => by
    simp only [premiseAt,LanguageDef.Source.premisePatterns,fieldsAt,List.mem_cons,List.not_mem_nil,
      or_false] at m
    rcases m with rfl | rfl
    · exact ⟨st.source,by simp [sitePattern?,written,selected,h],rfl⟩
    · exact ⟨st.target,by simp [sitePattern?,written,selected,h],rfl⟩
  | _,.freshness g,h,m => by
    simp only [premiseAt,LanguageDef.Source.premisePatterns,fieldsAt,List.mem_singleton] at m
    subst rec
    exact ⟨g.term,by simp [sitePattern?,written,selected,h],rfl⟩
  | q,.relationQuery j xs,h,m => by
    change rec ∈ fieldsAt i q 0 xs at m
    obtain ⟨k,t,rfl,found⟩ := fieldsAt_mem (xs := xs) m (fun k _ h => by simpa using h)
    exact ⟨t,by simp [sitePattern?,written,selected,h,found],rfl⟩
termination_by structural _ p _ _ => p

theorem premisesAt_valid {rec : Record} :
    ∀ {i ps}, rec ∈ premisesAt i ps →
      (∀ k p, ps[k]? = some p → r.premises[i+k]? = some p) → validAt r rec
  | _,[],m,_ => by contradiction
  | i,p :: ps,m,select => by
    rw [premisesAt,List.mem_append] at m
    rcases m with first | rest
    · exact premiseAt_valid (select 0 _ rfl) (q := 0) rfl first
    · refine premisesAt_valid rest (fun k x found => ?_)
      rw [Nat.add_right_comm i 1 k,Nat.add_assoc]
      exact select (k+1) x found

theorem Schema.located {a b} (x : Schema (Reading l) relations r D a b)
    {o : Occurrence} (inside : o ∈ x.locations) :
    ∃ t, sitePattern? r o.address = some t ∧ o.term = some t ∧ o.calls.map Prod.fst = t.freeFvarNames := by
  have observed : o.observation ∈ records r := x.order ▸ List.mem_map_of_mem inside
  have h : validAt r o.observation := by
    rw [records,List.cons_append,List.mem_cons,List.mem_append,List.mem_singleton] at observed
    rcases observed with e | m | e
    · rw [e]; exact ⟨r.left,rfl,rfl⟩
    · exact premisesAt_valid m (fun k _ h => by simpa using h)
    · rw [e]; exact ⟨r.right,rfl,rfl⟩
  obtain ⟨t,found,body⟩ := h
  exact ⟨t,found,congrArg Prod.fst body,congrArg Prod.snd body⟩

end Mettapedia.GSLT.LanguageDef.SchemaReadback

#print axioms Mettapedia.GSLT.LanguageDef.SchemaReadback.Schema.order
#print axioms Mettapedia.GSLT.LanguageDef.SchemaReadback.Schema.located
