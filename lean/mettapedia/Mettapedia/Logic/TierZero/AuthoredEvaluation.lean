module

public import Mettapedia.OSLF.MeTTaIL.Syntax

/-! # Strict positions and generated value guards

A strictness declaration orders the positions of a constructor. Its root
rules require values at every strict position. A step at a child requires
values at the earlier strict positions. A generated rule specializes each
required value test to one of the constructors of the appropriate sort.
This comparison is on ground rule instances, with guest root reduction
left as a parameter. An object-language lambda can be a value constructor
with a binder field; its outer constructor is sufficient for the test.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.AuthoredEvaluation
open Mettapedia.OSLF.MeTTaIL.Syntax

abbrev Guard := List (Nat × String)

def tag : Pattern → Option String
  | .apply c _ => some c
  | _ => none

def atTag (args : List Pattern) (i : Nat) := args[i]?.bind tag

def Ready (values : Nat → List String) (args : List Pattern) (i : Nat) :=
  ∃ h ∈ values i, atTag args i = some h

def Matches (args : List Pattern) (g : Guard) :=
  ∀ pair ∈ g, atTag args pair.1 = some pair.2

/-- All the head-constructor specializations for one vector of strict positions. -/
def guards (values : Nat → List String) : List Nat → List Guard
  | [] => [[]]
  | i :: rest => (values i).flatMap fun h => (guards values rest).map ((i,h) :: ·)

theorem guards_iff (vs : Nat → List String) (args : List Pattern) (is : List Nat) :
    (∃ g ∈ guards vs is, Matches args g) ↔ ∀ i ∈ is, Ready vs args i := by
  induction is with
  | nil => simp [guards,Matches]
  | cons i is ih =>
    constructor
    · rintro ⟨g,m,ok⟩
      obtain ⟨h,hv,mg⟩ := List.mem_flatMap.mp m
      obtain ⟨gs,hs,rfl⟩ := List.mem_map.mp mg
      have tail := ih.mp ⟨gs,hs,fun p hp => ok p (List.mem_cons_of_mem _ hp)⟩
      intro j hj; rcases List.mem_cons.mp hj with rfl | inTail
      · exact ⟨h,hv,ok _ List.mem_cons_self⟩
      · exact tail _ inTail
    · intro ready
      obtain ⟨h,hv,head⟩ := ready i List.mem_cons_self
      obtain ⟨g,m,tail⟩ := ih.mpr (fun j hj => ready j (List.mem_cons_of_mem _ hj))
      refine ⟨(i,h) :: g,List.mem_flatMap.mpr ⟨h,hv,List.mem_map.mpr ⟨g,m,rfl⟩⟩,?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | m
      · exact head
      · exact tail _ m

/-- Enumerate one contextual rule per selected position and combination of
preceding value heads. Accumulating the prefix preserves declaration order. -/
def contexts (vs : Nat → List String) (before : List Nat) : List Nat → List (Nat × Guard)
  | [] => []
  | i :: rest => (guards vs before).map (i,·) ++ contexts vs (before ++ [i]) rest

private theorem contexts_from (vs : Nat → List String) (args : List Pattern) (before positions : List Nat) (i : Nat) :
    (∃ g, (i,g) ∈ contexts vs before positions ∧ Matches args g) ↔
      ∃ pre post, positions = pre ++ i :: post ∧ ∀ j ∈ before ++ pre, Ready vs args j := by
  induction positions generalizing before with
  | nil =>
    constructor
    · simp [contexts]
    · rintro ⟨_ | pre,post,h,_⟩ <;> contradiction
  | cons k ks ih =>
    constructor
    · rintro ⟨g,m,ok⟩
      rcases List.mem_append.mp m with first | later
      · obtain ⟨g',mg,eq⟩ := List.mem_map.mp first
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨[],ks,rfl,by simpa using (guards_iff vs args before).mp ⟨_,mg,ok⟩⟩
      · obtain ⟨pre,post,h,ready⟩ := (ih (before ++ [k])).mp ⟨g,later,ok⟩
        exact ⟨k :: pre,post,by simp [h],by simpa [List.append_assoc] using ready⟩
    · rintro ⟨pre,post,eq,ready⟩
      cases pre with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        obtain ⟨g,member,match_⟩ := (guards_iff vs args before).mpr (by simpa using ready)
        exact ⟨g,List.mem_append_left _ (List.mem_map.mpr ⟨g,member,rfl⟩),match_⟩
      | cons j pre =>
        obtain ⟨rfl,tail⟩ := List.cons.inj eq
        obtain ⟨g,member,match_⟩ := (ih (before ++ [k])).mpr
          ⟨pre,post,tail,by simpa [List.append_assoc] using ready⟩
        exact ⟨g,List.mem_append_right _ member,match_⟩

structure Policy where
  positions : String → List Nat
  values : String → Nat → List String

variable (d : Policy) (root : Pattern → Pattern → Prop)

inductive Declared : Pattern → Pattern → Prop
  | root {c args t} : root (.apply c args) t →
      (∀ j ∈ d.positions c, Ready (d.values c) args j) → Declared (.apply c args) t
  | child {c args i p q pre post} : d.positions c = pre ++ i :: post →
      (∀ j ∈ pre, Ready (d.values c) args j) → args[i]? = some p →
      Declared p q → Declared (.apply c args) (.apply c (args.set i q))

inductive Generated : Pattern → Pattern → Prop
  | root {c args t g} : root (.apply c args) t →
      g ∈ guards (d.values c) (d.positions c) → Matches args g → Generated (.apply c args) t
  | child {c args i p q g} : (i,g) ∈ contexts (d.values c) [] (d.positions c) →
      Matches args g → args[i]? = some p → Generated p q →
      Generated (.apply c args) (.apply c (args.set i q))

/-- The selected redex can have arbitrarily many enclosing evaluation contexts.
Order and value specialization agree at every depth. -/
theorem generated_iff (s t : Pattern) : Generated d root s t ↔ Declared d root s t := by
  constructor
  · intro step
    induction step with
    | root raw member ok => exact .root raw ((guards_iff _ _ _).mp ⟨_,member,ok⟩)
    | child member ok atPos _ sub =>
      obtain ⟨pre,post,h,earlier⟩ := (contexts_from _ _ [] _ _).mp ⟨_,member,ok⟩
      exact .child h (by simpa using earlier) atPos sub
  · intro step
    induction step with
    | root raw ready =>
      obtain ⟨g,m,ok⟩ := (guards_iff _ _ _).mpr ready
      exact .root raw m ok
    | child pos ready atPos _ ih =>
      obtain ⟨g,m,ok⟩ := (contexts_from _ _ [] _ _).mpr ⟨_,_,pos,by simpa using ready⟩
      exact .child m ok atPos ih

end Mettapedia.Logic.TierZero.AuthoredEvaluation
