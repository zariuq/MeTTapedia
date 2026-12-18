module

public import Mettapedia.GSLT.LanguageDef.SchematicFrameTransport

/-!
# Transport along the spine of a contextual unknown

A use of an unknown can have a different argument order from the
binding occurrence. The two orders and the surrounding object scope
must survive the map together. The results here concern successful
passages. The new presentation can own additional solutions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchematicTransport

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep RuleBinding DeclaredInstantiation
open ScopedMatchingMaps (dependencies?_map arguments?_map recoverValue?_map instantiateValue?_map)
open CaptureScope (CaptureAlike)
open StructuralRenamingSemantics (mapBindings)
open SymbolMapSimulation (lookup_mapBindings)

variable (s : LanguageDefSymbolMap)

def passage : Passage → Passage
  | .keep => .keep
  | .move d e => .move d e
  | .apply ds d args e ps outer =>
    .apply (ds.map (mapTypeExpr s)) d (args.map (mapPattern s)) e (ps.map (mapPattern s)) outer
  | .blocked => .blocked

theorem act (p : Passage) {x y : Pattern} (h : p.act x = some y) :
    (passage s p).act (mapPattern s x) = some (mapPattern s y) := by
  cases p with
  | keep => cases h; rfl
  | blocked => cases h
  | move d e => exact move s h
  | apply ds d args e ps outer =>
    obtain ⟨v,hv,ok⟩ := Option.bind_eq_some_iff.mp h
    simp only [passage,Passage.act,loose,Option.bind_eq_bind]
    rw [recoverValue?_map s hv,Option.bind_some,instantiateValue?_map]
    exact congrArg (Option.map (mapPattern s)) ok

theorem extra (d : Nat) (args : List Pattern) :
    extraScope d (args.map (mapPattern s)) = extraScope d args := by
  induction args with
  | nil => rfl
  | cons p ps ih =>
    simp only [extraScope,List.map_cons,List.foldr_cons,loose] at ih ⊢
    rw [ih]

theorem supply (p : Passage) (args : List Pattern) :
    (passage s p).supply (args.map (mapPattern s)) = passage s (p.supply args) := by
  cases p <;> simp only [passage,Passage.supply,List.isEmpty_map,extra]
  all_goals split <;> rfl

def parameters (p : List TypeExpr × Nat × List Pattern) :=
  (p.1.map (mapTypeExpr s),p.2.1,p.2.2.map (mapPattern s))

variable {s} {a b : RewriteRule} {f g : Frame}

theorem Image.parameters (m : Image s a b) (spec : RuleBindingSpec) (i k) (xs place) (x d) :
    Address.binding? ⟨b,mapRuleBindingSpec s spec,i,k,xs,place⟩ x d =
      (Address.binding? ⟨a,spec,i,k,xs,place⟩ x d).map (parameters s) := by
  simp only [Address.binding?,dependencies?_map]
  cases dependencies? spec x with
  | none => rfl
  | some ds =>
    cases place with
    | occurrence =>
      simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,m.binding]
      cases bindingArguments? a spec d x <;> rfl
    | parameters =>
      simp [SchematicTransport.parameters,spine]

theorem Addresses.usage {u v : Pattern} {first last : Option Address}
    (m : Addresses s first last) (h : CaptureAlike v u)
    (port receiving x path d) :
    atUse v last port receiving x path d = passage s (atUse u first port receiving x path d) := by
  have defaultUse :
      (if receiving then Passage.move d ((captureDepth x 0 u).getD 0)
       else match captureDepth x 0 u with | .some e => Passage.move e d | .none => .keep) =
      passage s (if receiving then Passage.move d ((captureDepth x 0 u).getD 0)
       else match captureDepth x 0 u with | .some e => Passage.move e d | .none => .keep) := by
    cases receiving <;> cases captureDepth x 0 u <;> rfl
  cases m with
  | none =>
    simp only [atUse,h x]
    exact defaultUse
  | @some a b rule spec i k xs place =>
    have empty : ((dependencies? spec x).map (List.map (mapTypeExpr s))).all List.isEmpty =
        (dependencies? spec x).all List.isEmpty := by
      cases dependencies? spec x <;> simp [List.isEmpty_map]
    simp only [atUse,h x,premiseUse,dependencies?_map,empty,rule.parameters,
      arguments?_map rule.toRuleMaps]
    split
    · exact defaultUse
    · cases Address.binding? ⟨a,spec,i,k,xs,place⟩ x ((captureDepth x 0 u).getD 0) with
      | none => rfl
      | some p =>
        obtain ⟨domains,depth,args⟩ := p
        cases arguments? a spec x (.premise i k port) path <;> cases receiving <;> rfl

theorem Frames.parameter (m : Frames s f g) (x d) :
    g.parameter x d = passage s (f.parameter x d) := by
  obtain ⟨u,i,e⟩ := f
  obtain ⟨v,j,e'⟩ := g
  obtain ⟨h,address,_⟩ := m
  have use :
      (match captureDepth x 0 u with | some c => Passage.move c d | none => .keep) =
      passage s (match captureDepth x 0 u with | some c => Passage.move c d | none => .keep) := by
    cases captureDepth x 0 u <;> rfl
  change Addresses s i j at address
  cases address with
  | none =>
    simp only [Frame.parameter,h x]
    exact use
  | @some a b rule spec i k xs place =>
    simp only [Frame.parameter,h x,rule.parameters]
    split
    · exact use
    · cases Address.binding? ⟨a,spec,i,k,xs,place⟩ x ((captureDepth x 0 u).getD 0) with
      | none => exact use
      | some p => obtain ⟨_,_,_⟩ := p; rfl

theorem Frames.production (m : Frames s f g) (x path d) :
    g.production x path d = passage s (f.production x path d) := by
  have param := m.parameter x d
  obtain ⟨u,i,e⟩ := f
  obtain ⟨v,j,e'⟩ := g
  obtain ⟨h,address,_⟩ := m
  change Addresses s i j at address
  cases address with
  | none => rfl
  | @some a b rule spec i k xs place =>
    simp only [Frame.production,h x,rule.parameters,rule.implicit,arguments?_map rule.toRuleMaps]
    split
    · exact param
    · cases Address.binding? ⟨a,spec,i,k,xs,place⟩ x ((captureDepth x 0 u).getD 0) with
      | none => rfl
      | some p =>
        obtain ⟨_,_,_⟩ := p
        cases arguments? a spec x .right path <;> rfl

theorem Frames.call (m : Frames s f g) (bs d x args) {v} (h : f.call bs d x args = some v) :
    g.call (mapBindings s bs) d x (args.map (mapPattern s)) = some (mapPattern s v) := by
  obtain ⟨w,seen,ok⟩ := Option.bind_eq_some_iff.mp h
  simp only [Frame.call,lookup_mapBindings,seen,Option.map_some,Option.bind_eq_bind,
    Option.bind_some,m.parameter,supply]
  exact act s _ ok

#print axioms Frames.production
#print axioms Frames.call

end Mettapedia.GSLT.LanguageDef.SchematicTransport
