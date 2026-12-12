module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientNestedSearch
public import Mettapedia.GSLT.Compilation.Hosting.Nested.WorldProcesses

@[expose] public section

/-!
# Typed ambient syntax supplies the literal header observations

The source type discipline makes an object of sort Name a variable.
Collection equations cannot change that variable. We derive the view
alignment from this and the existing constructor inversions. Neither
the type environment nor the comparison rule is changed by transport.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (Same canon same_apply same_collection
  same_bvar same_fvar perm_of_sortLex_eq)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext isObjectPattern isObjectPatternList)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Members)
open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (ambientBlock)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding
  (procType nameType amb_inv bag_inv prefix_inv name_cases_ambient)
open Search (child Grant)

def TypedObject (free : FreeTypeContext) (bound : List TypeExpr) (p : Pattern) : Prop :=
  HasType ambientCoreCalc free bound p procType ∧ isObjectPattern p = true

def TypedRead (free : FreeTypeContext) (bound : List TypeExpr) (p : Option Pattern) : Prop :=
  ∀ a, p = some a → TypedObject free bound a

variable {free : FreeTypeContext} {bound : List TypeExpr}

theorem typed_name_rigid {n n' : Pattern}
    (typed : HasType ambientCoreCalc free bound n nameType)
    (obj : isObjectPattern n = true) (same : Same n n') : n = n' := by
  rcases name_cases_ambient typed rfl obj with ⟨i,rfl,_⟩ | ⟨x,rfl,_⟩
  · exact (same_bvar same).symm
  · exact (same_fvar same).symm

private theorem binary_shape {op : String} {a b q : Pattern} (s : Same (.apply op [a,b]) q) :
    ∃ a' b', q = .apply op [a',b'] ∧ Same a a' ∧ Same b b' := by
  obtain ⟨args,rfl,observed⟩ := same_apply s
  match args with
  | [] | [_] => simp at observed
  | [a',b'] => exact ⟨a',b',rfl,List.cons.inj observed |>.1,List.cons.inj (List.cons.inj observed |>.2) |>.1⟩
  | _::_::_::_ => simp at observed

private theorem body_shape {p q : Pattern} {n : Pattern} {xs : List Pattern}
    (s : Same p q) (old : parts p = some (n,xs)) :
    ∃ n' ys, parts q = some (n',ys) ∧ Same n n' ∧ BagSame xs ys := by
  obtain rfl := (parts_exact ..).mp old
  obtain ⟨n',body,rfl,sameName,sameBody⟩ := binary_shape s
  obtain ⟨ys,rfl,contents⟩ := same_collection (kind := .hashBag) (elements := xs) (rest := none) sameBody
  exact ⟨n',ys,rfl,sameName,perm_of_sortLex_eq contents⟩

private theorem object_binary {op : String} {a b : Pattern} (obj : isObjectPattern (.apply op [a,b]) = true) :
    isObjectPattern a = true ∧ isObjectPattern b = true := by
  simpa [isObjectPattern,isObjectPatternList] using obj

private theorem object_member {xs : List Pattern} {p : Pattern}
    (obj : isObjectPattern (bag xs) = true) (hit : p ∈ xs) : isObjectPattern p = true := by
  have all_ : isObjectPatternList xs = true := by simpa [bag,isObjectPattern] using obj
  induction xs with
  | nil => cases hit
  | cons a xs ih =>
    have both : isObjectPattern a = true ∧ isObjectPatternList xs = true := by
      simpa [isObjectPatternList] using all_
    rcases List.mem_cons.mp hit with rfl | inRest
    · exact both.1
    · exact ih (by simpa [bag,isObjectPattern] using both.2) inRest both.2

private theorem typed_at {xs : List Pattern}
    (typed : ∀ a ∈ xs, TypedObject free bound a) (i : Nat) : TypedRead free bound xs[i]? := by
  intro a hit
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  exact typed _ (List.getElem_mem lt)

private theorem payload_of_typed {p q : Pattern}
    (typed : TypedObject free bound p) (s : Same p q) :
    Option.Rel CapSame (capabilityParts p) (capabilityParts q) := by
  cases h : capabilityParts p with
  | none =>
    cases right : capabilityParts q with
    | none => exact .none
    | some cap =>
      rcases cap with ⟨op,n,k⟩
      obtain ⟨listed,rfl⟩ := (capabilityParts_exact ..).mp right
      obtain ⟨a,b,rfl,_,_⟩ := binary_shape s.symm
      have impossible := (capabilityParts_exact (.apply op [a,b]) op a b).mpr ⟨listed,rfl⟩
      rw [h] at impossible
      cases impossible
  | some cap =>
    rcases cap with ⟨op,n,k⟩
    obtain ⟨listed,rfl⟩ := (capabilityParts_exact ..).mp h
    obtain ⟨a,b,rfl,name,continuation⟩ := binary_shape s
    have equalName := typed_name_rigid (prefix_inv listed typed.1).1 (object_binary typed.2).1 name
    rw [(capabilityParts_exact (.apply op [a,b]) op a b).mpr ⟨listed,rfl⟩]
    exact .some ⟨rfl,equalName,continuation⟩

private theorem capabilities_of_read {a b : Option Pattern} (typed : TypedRead free bound a)
    (aligned : Option.Rel Same a b) :
    Option.Rel CapSame (a.bind capabilityParts) (b.bind capabilityParts) := by
  cases aligned with
  | none => exact .none
  | some equal => exact payload_of_typed (typed _ rfl) equal

/-- Every header needed at this ambient view comes from the source
typing derivation, including the target names of its capabilities. -/
theorem views_of_typed_read {a b : Option Pattern} (typed : TypedRead free bound a)
    (aligned : Option.Rel Same a b) : ∃ e : Equiv.Perm Nat, Views e a b := by
  cases aligned with
  | none => exact ⟨Equiv.refl _,.none⟩
  | @some source target equal =>
    have typedSource := typed source rfl
    cases left : parts source with
    | none =>
      cases right : parts target with
      | none =>
        refine ⟨Equiv.refl _,?_⟩
        simp [Views,left,right]
      | some pair =>
        rcases pair with ⟨m,ys⟩
        obtain ⟨_,_,impossible,_,_⟩ := body_shape equal.symm right
        rw [left] at impossible
        cases impossible
    | some pair =>
      rcases pair with ⟨n,xs⟩
      obtain ⟨m,ys,right,name,contents⟩ := body_shape equal left
      have shape := (parts_exact ..).mp left
      rw [shape] at typedSource
      have sourceTyped : HasType ambientCoreCalc free bound (.apply "AAmb" [n,bag xs]) procType := typedSource.1
      obtain ⟨tn,tb⟩ := amb_inv sourceTyped
      have objs := object_binary typedSource.2
      have rigid := typed_name_rigid tn objs.1 name
      obtain ⟨e,align⟩ := aligns_of_bag_same contents
      have bodyTyped : ∀ p ∈ xs, TypedObject free bound p :=
        fun p inside => ⟨(bag_inv tb) p inside,object_member objs.2 inside⟩
      refine ⟨e,?_⟩
      unfold Views
      simp only [Option.bind_some,left,right]
      exact .some ⟨rigid,align,fun i => capabilities_of_read (typed_at bodyTyped i) (reads_same align i)⟩

theorem child_typed_read {a : Option Pattern} (typed : TypedRead free bound a) (i : Nat) :
    TypedRead free bound (child a i) := by
  intro p found
  obtain ⟨⟨name,xs⟩,atBox,atMember⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨w,read,shape⟩ := Option.bind_eq_some_iff.mp atBox
  have typedWorld := typed w read
  rw [(parts_exact ..).mp shape] at typedWorld
  have members : HasType ambientCoreCalc free bound (bag xs) procType := (amb_inv typedWorld.1).2
  refine typed_at (fun a inside => ⟨(bag_inv members) a inside,?_⟩) i p atMember
  exact object_member (object_binary typedWorld.2).2 inside

theorem child_aligned_read {e : Equiv.Perm Nat} {a b : Option Pattern}
    (views : Views e a b) (i : Nat) : Option.Rel Same (child a i) (child b (e i)) := by
  unfold Views at views
  unfold child
  generalize l : a.bind parts = left at views ⊢
  generalize r : b.bind parts = right at views ⊢
  cases views with
  | none => exact .none
  | some body => exact reads_same body.members i

/-- Construct all the nested maps from the typed source and the bag
equations. No separate header equality certificate is required of a
caller. This existence result does not choose a runtime index. -/
theorem typed_transport {xs ys : List Pattern} (typed : ∀ p ∈ xs, TypedObject free bound p)
    (same : BagSame xs ys) : Nonempty (Transport xs ys) := by
  classical
  obtain ⟨e,root⟩ := aligns_of_bag_same same
  have boxes (i : Nat) : ∃ f : Equiv.Perm Nat, Views f xs[i]? ys[e i]? :=
    views_of_typed_read (typed_at typed i) (reads_same root i)
  choose body boxRead using boxes
  have children (i j : Nat) : ∃ f : Equiv.Perm Nat,
      Views f (child xs[i]? j) (child ys[e i]? (body i j)) :=
    views_of_typed_read (child_typed_read (typed_at typed i) j) (child_aligned_read (boxRead i) j)
  choose deeper memberRead using children
  exact ⟨⟨e,body,deeper,root,boxRead,memberRead⟩⟩

theorem typed_choice_transport (g : Grant) (law : Respects g) {xs ys : List Pattern}
    (typed : ∀ p ∈ xs, TypedObject free bound p) (same : BagSame xs ys) :
    ∃ t : Transport xs ys, ∀ d,
      (Search.search g xs d).map (t.key d).toEmbedding = Search.search g ys d ∧
      Search.observations g xs d = Search.observations g ys d := by
  obtain ⟨t⟩ := typed_transport typed same
  exact ⟨t,fun d => ⟨search_transport g law t d,observations_transport g law t d⟩⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment

end
