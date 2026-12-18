module

public import Mettapedia.GSLT.Control.TemplateAddresses

/-!
# Transport of raw addressed contractions

A root contraction and permission to enter the relevant places suffice.
The image may change the head, nest arbitrarily many constructors, and
reorder their arguments. The proof transports every binder opening at
the same computed address. At collection cuts only nullary equations
can interfere with the designated unit of a linear interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.OperatorTemplates

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextSubstitution (substitute substituteList_eq_map)
open CollectionLaws (splice)
open LanguageDef.NamedFreeContext (openNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Selector Address partOf_map restOf_map)

variable (f : Action) (k : CollType) (unit : Option String)

def inert : Pattern → Bool
  | .collection kind _ none => kind != k
  | .apply op [] => unit != some op
  | _ => true

def compatible :=
  f.all fun a => (a.arity != 0) ||
    if unit = some a.symbol then a.image == .apply a.symbol [] else inert k unit a.image

private theorem fixed {x : Pattern} (yes : inert k unit x) : splice ⟨k,unit⟩ x = [x] := by
  cases x with
  | apply c args => cases args <;> simp [inert,splice] at yes ⊢; assumption
  | collection c xs rest => cases rest <;> simp [inert,splice] at yes ⊢; exact fun hit => False.elim (yes hit)
  | _ => rfl

variable {f k unit}

theorem nullary (good : compatible f k unit) (c : String) :
    if unit = some c then term f (.apply c []) = .apply c []
    else inert k unit (term f (.apply c [])) = true := by
  have empty : slots [] = Pattern.bvar := funext fun i => by simp [slots]
  simp only [term,args,List.map_nil,build]
  cases atOp : lookup f c 0 with
  | none => split <;> simp_all [inert]
  | some a =>
    have inside := List.mem_of_find?_eq_some atOp
    have test := List.all_eq_true.mp good a inside
    have same := List.find?_some atOp
    simp only [Bool.and_eq_true,beq_iff_eq] at same
    simp only [same.2,bne_self_eq_false,Bool.false_or,same.1] at test
    simp only [empty,ContextSubstitution.substitute_id]
    split <;> simp_all

theorem packed (good : compatible f k unit) : ∀ xs,
    term f (packPart k unit xs) = packPart k unit (xs.map (term f))
  | [] => by
    cases unit with
    | none => rfl
    | some op => simpa [packPart] using nullary good op
  | [_] => rfl
  | _::_::_ => by simp only [packPart,term,args,List.map_cons]

theorem nonempty (linear : Linear f) (op : String) (x : Pattern) (xs : List Pattern) :
    ∃ c a b, term f (.apply op (x :: xs)) = .apply c (a :: b) := by
  simp only [term,args,List.map_cons,build,List.length_cons,List.length_map]
  cases seen : lookup f op (xs.length + 1) with
  | none => exact ⟨_,_,_,rfl⟩
  | some rule =>
    obtain ⟨visit,ne⟩ := locatedAt linear (Nat.zero_lt_succ _) seen
    dsimp only
    generalize position f op (xs.length + 1) 0 = r at visit ne
    generalize rule.image = t at visit ⊢
    cases visit with
    | here => contradiction
    | @through c x left right trail lo hi inner =>
      cases left <;> simp only [substitute,substituteList_eq_map,List.cons_append,
        List.nil_append,List.map_cons] <;> exact ⟨_,_,_,rfl⟩

theorem splices_of_nonempty (present : ∀ op x xs, ∃ c a b,
    term f (.apply op (x :: xs)) = .apply c (a :: b)) (good : compatible f k unit) (x : Pattern) :
    (splice ⟨k,unit⟩ x).map (term f) = splice ⟨k,unit⟩ (term f x) := by
  cases x with
  | apply c args =>
    cases args with
    | nil =>
      have hit := nullary good c
      split at hit
      · rename_i eq; simp [splice,hit,eq]
      · rename_i ne; rw [fixed _ _ hit]; simp [splice,ne]
    | cons x xs =>
      obtain ⟨op,a,b,h⟩ := present c x xs
      rw [h]; simp [splice,h]
  | collection ct xs tail =>
    cases tail <;> by_cases same : ct = k <;> simp [splice,term,same]
  | _ => simp [splice,term]

theorem splices (linear : Linear f) (good : compatible f k unit) (x : Pattern) :
    (splice ⟨k,unit⟩ x).map (term f) = splice ⟨k,unit⟩ (term f x) :=
  splices_of_nonempty (nonempty linear) good x

/-- Every intervening application accepts a child. A port accepts a
binder at the end of the computed route. The remaining two clauses
depend only on the chosen collection positions. -/
structure Frames (f : Action) (F G : FrameSet) : Prop where
  linear : Linear f
  argument : ∀ c xs i, G.argument () c xs i = some ()
  port : ∀ c xs i, G.port () c xs i = some (fun _ => ())
  element : ∀ {k xs r i}, F.element () k xs r i = some () →
    G.element () k (xs.map (term f)) r i = some ()
  group : ∀ {k xs r u}, F.group () k xs r = some (u,()) →
    G.group () k (xs.map (term f)) r = some (u,()) ∧ compatible f k u

namespace Frames

variable {F G : FrameSet} {P Q : Pattern → Pattern → Prop} (m : Frames f F G)
include m

theorem around (c left right x y p) (inside : FramedAt G Q x p y) :
    FramedAt G Q (.apply c (left ++ x :: right)) (.argument left.length :: p)
      (.apply c (left ++ y :: right)) := by
  have hit := FramedAt.argument (i := left.length)
    (m.argument c (left ++ x :: right) _)
    (by rw [List.getElem?_append_right le_rfl,Nat.sub_self]; rfl) inside
  rwa [List.set_append_right _ _ le_rfl,Nat.sub_self,List.set_cons_zero] at hit

end Frames

/-- At each permitted cut, packing the selected part and splicing the
actual result commute with the change of signature. The target unit
can have a different name. The law concerns the results of this root
relation, which can carry its own typing or support restriction. -/
structure Slices (f : Action) (F G : FrameSet) (P : Pattern → Pattern → Prop) : Prop where
  ordinary : Frames f {F with group := fun _ _ _ _ => none} G
  group : ∀ {k xs r u}, F.group () k xs r = some (u,()) →
    ∃ v, G.group () k (xs.map (term f)) r = some (v,()) ∧
      ∀ {part y}, P (packPart k u part) y →
        term f (packPart k u part) = packPart k v (part.map (term f)) ∧
        (splice ⟨k,u⟩ y).map (term f) = splice ⟨k,v⟩ (term f y)

variable {F G : FrameSet} {P Q : Pattern → Pattern → Prop}

theorem Frames.slices (m : Frames f F G) (P : Pattern → Pattern → Prop) : Slices f F G P := by
  refine ⟨⟨m.linear,m.argument,m.port,?_,?_⟩,?_⟩
  · intro _ _ _ _ h;exact m.element h
  · intro _ _ _ _ h;contradiction
  · intro k xs r u ok
    obtain ⟨hit,law⟩ := m.group ok
    exact ⟨u,hit,fun _ => ⟨packed law _,splices m.linear law _⟩⟩

theorem Slices.addressed (m : Slices f F G P) (root : ∀ x y, P x y → Q (term f x) (term f y))
    {x y : Pattern} {p : Address} (step : FramedAt F P x p y) :
    FramedAt G Q (term f x) (address f x p) (term f y) := by
  induction step with
  | root h => exact .root (root _ _ h)
  | @argument c xs i x y p allowed atX _ ih =>
    simp only [term,args,List.map_set,address,descend,atX,Option.map_some]
    rw [show xs.length = (xs.map (term f)).length by rw [List.length_map]]
    refine lift_build Selector.argument Selector.argument m.ordinary.around m.ordinary.linear c
      (xs := xs.map (term f)) (i := i) (x := term f x) (by rw [List.getElem?_map,atX];rfl) ?_
    exact fun op left right => m.ordinary.around _ _ _ _ _ _ ih
  | @port c xs i b n body out p opened avoid allowed atB binder _ ih =>
    simp only [term,args,List.map_set,address,descend,atB,Option.bind_eq_bind,Option.bind_some,binder,
      Option.pure_def,replace f binder]
    rw [show xs.length = (xs.map (term f)).length by rw [List.length_map]]
    refine lift_build Selector.argument Selector.port m.ordinary.around m.ordinary.linear c
      (xs := xs.map (term f)) (i := i) (x := term f b) (by rw [List.getElem?_map,atB];rfl) ?_
    intro op left right
    have all : ∀ ns : List String, ns.length = n → ns.Nodup → (∀ a ∈ ns, a ∉ avoid) →
        FramedAt G Q (openNames 0 ns (term f body)) (address f body p) (openNames 0 ns (term f out)) :=
      fun ns len distinct fresh => by simpa only [names,address_names] using ih ns len distinct fresh
    have hit := FramedAt.port (i := left.length) avoid
      (m.ordinary.port op (left ++ term f b :: right) _)
      (by rw [List.getElem?_append_right le_rfl,Nat.sub_self]; rfl)
      (bind f binder) all
    rwa [List.set_append_right _ _ le_rfl,Nat.sub_self,List.set_cons_zero] at hit
  | consume ok atX _ ih =>
    simp only [term,args,List.map_set,address,descend,atX,Option.map_some,List.singleton_append]
    exact .consume (m.ordinary.element ok) (by rw [List.getElem?_map,atX]; rfl) ih
  | keep ok atX _ ih =>
    simp only [term,args,List.map_cons,address,descend,atX,Option.map_some,List.singleton_append]
    exact .keep (m.ordinary.element ok) (by rw [List.getElem?_map,atX]; rfl) ih
  | group ok kind cut h =>
    obtain ⟨v,frame,law⟩ := m.group ok
    obtain ⟨pack,splice⟩ := law h
    simp only [term,args,List.map_append,← restOf_map,splice]
    exact .group frame kind (by rwa [List.length_map])
      (by simpa only [pack,← partOf_map] using root _ _ h)
  | segment ok seg h =>
    obtain ⟨v,frame,law⟩ := m.group ok
    obtain ⟨pack,splice⟩ := law h
    simp only [term,args,List.map_append,List.map_take,List.map_drop,splice]
    exact .segment frame (by rwa [List.length_map])
      (by simpa only [pack,List.map_take,List.map_drop] using root _ _ h)

theorem Frames.addressed (m : Frames f F G) (root : ∀ x y, P x y → Q (term f x) (term f y))
    {x y : Pattern} {p : Address} (step : FramedAt F P x p y) :
    FramedAt G Q (term f x) (address f x p) (term f y) :=
  (m.slices P).addressed root step

#print axioms Slices.addressed
#print axioms Frames.addressed

end Mettapedia.GSLT.Control.OperatorTemplates
