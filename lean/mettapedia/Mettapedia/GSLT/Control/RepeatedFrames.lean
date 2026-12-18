module

public import Mettapedia.GSLT.Control.RepeatedPositions

/-!
# Copied contractions as finite paths

The path traverses each copy of an operand, with a single opening
for all its uses beneath a binder. A retained set occurrence is
handled by keeping the original at the first move and then consuming
the intermediate at each subsequent move.

Consequently this result concerns paths, with no promise to preserve
the number of steps. Every source contraction has a nonempty image.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.OperatorTemplates.Repetition

open Mettapedia.OSLF.MeTTaIL Syntax
open Substitution (freeVars)
open LanguageDef.NamedFreeContext (openNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address partOf_map restOf_map)
open Relation (TransGen ReflTransGen)

variable {G F : FrameSet} {P R : Pattern → Pattern → Prop}
    {x y : Pattern} {k : CollType} {tail : Option String} {xs : List Pattern}
    {i n : Nat} {f : Action}

theorem changed (lt : i < xs.length) (ok : Clear n xs) (fresh : Vacant 0 n x) :
    Clear n (xs.set i x) := by
  intro z mem
  obtain ⟨j,p⟩ := List.mem_iff_getElem?.mp mem
  by_cases same : i = j
  · subst j
    rw [List.getElem?_set_self lt] at p
    exact Option.some.inj p ▸ fresh
  · rw [List.getElem?_set_ne same] at p
    exact ok _ (List.mem_iff_getElem?.mpr ⟨j,p⟩)

theorem inside (ok : Clear n xs) (atX : xs[i]? = some x) : Vacant 0 n x :=
  ok _ (List.mem_iff_getElem?.mpr ⟨i,atX⟩)

theorem moved (start : xs[i]? = some x) (ok : Clear n (xs.set i y)) : Vacant 0 n y :=
  inside ok (List.getElem?_set_self (lt_of_getElem? start))

theorem images (f : Action) (ok : Clear n xs) : Clear n (xs.map (term f)) :=
  clear_map fun x h => (ok x h).image f

theorem member (places : Places G) (lt : i < xs.length) (ok : Clear n xs)
    (one : Move G R n x y) :
    Move G R n (.collection k (xs.set i x) tail) (.collection k (xs.set i y) tail) := by
  obtain ⟨a,b,p,step⟩ := one
  have taken := FramedAt.consume (places.member k (xs.set i x) tail i)
    (List.getElem?_set_self lt) step
  rw [set_set_self] at taken
  exact ⟨(Vacant.collection_iff ..).mpr (changed lt ok a),
    (Vacant.collection_iff ..).mpr (changed lt ok b),_,taken⟩

theorem retained (places : Places G) (atX : xs[i]? = some x) (ok : Clear n xs)
    (along : TransGen (Move G R n) x y) :
    TransGen (Move G R n) (.collection .hashSet xs tail)
      (.collection .hashSet (y :: xs) tail) := by
  obtain ⟨z,⟨_,middle,p,hit⟩,after⟩ := TransGen.head'_iff.mp along
  have extended : Clear n (z :: xs) := by
    unfold Clear
    rw [List.forall_mem_cons]
    exact ⟨middle,ok⟩
  refine TransGen.head' (b := .collection .hashSet (z::xs) tail)
    ⟨(Vacant.collection_iff ..).mpr ok,(Vacant.collection_iff ..).mpr extended,_,
      .keep (places.member _ _ _ _) atX hit⟩ ?_
  exact ReflTransGen.lift (fun t => Pattern.collection .hashSet ((z :: xs).set 0 t) tail)
    (fun _ _ => member places (by simp) extended) _ _ after

def Cuts (f : Action) (F G : FrameSet) :=
  ∀ {k xs r u}, F.group () k xs r = some (u,()) →
    G.group () k (xs.map (term f)) r = some (u,()) ∧ compatible f k u

theorem copy (routing : Admitted f) (places : Places G) (cuts : Cuts f F G)
    {literals : List String} (namesOk : FrameEnumeration.Supported G R literals)
    (root : ∀ a b, P a b → R (term f a) (term f b))
    {address : Address} (atSource : FramedAt F P x address y)
    (hx : Vacant 0 n x) (hy : Vacant 0 n y) :
    TransGen (Move G R n) (term f x) (term f y) := by
  induction atSource generalizing n with
  | root contracted => exact .single ⟨hx.image f,hy.image f,_,.root (root _ _ contracted)⟩
  | @argument c xs i x y a _ atX _ ih =>
    rw [Vacant.apply_iff] at hx hy
    simp only [term,args,List.map_set]
    exact operation c routing (i := i) (x := term f x)
      (by rw [List.getElem?_map,atX];rfl)
      (images f hx) (underArg places (ih (inside hx atX) (moved atX hy)))
  | @port c xs i b m u v a opened avoid _ atB binder _ ih =>
    rw [Vacant.apply_iff] at hx hy
    have old : Vacant m n u := by
      have valid := inside hx atB
      rcases binderOf_eq_some binder with ⟨_,rfl,rfl⟩ | ⟨_,rfl⟩ <;> simpa using valid
    have new : Vacant m n v := by
      have valid := moved atB hy
      rcases binderOf_eq_some binder with ⟨_,rfl,rfl⟩ | ⟨_,rfl⟩ <;> simpa using valid
    obtain ⟨ns,len,distinct,avoidAll⟩ := exists_fresh_names m
      (avoid ++ (literals ++ (freeVars (term f u) ++ freeVars (term f v))))
    have good (x) (mem : x ∈ ns) := (show x ∉ avoid ∧ x ∉ literals ∧
        x ∉ freeVars (term f u) ∧ x ∉ freeVars (term f v) by
      simpa only [List.mem_append,not_or] using avoidAll x mem)
    have under := ih ns len distinct (fun x mem => (good x mem).1)
      (Vacant.opening (d := 0) (n := n) ns (by simpa [len] using old))
      (Vacant.opening (d := 0) (n := n) ns (by simpa [len] using new))
    rw [names,names,len] at under
    have lifted := underPort places namesOk (bind f binder) ns len distinct
      (fun x mem => (good x mem).2) under
    simp only [term,args,List.map_set,replace f binder]
    exact operation c routing (i := i) (x := term f b)
      (by rw [List.getElem?_map,atB];rfl) (images f hx) lifted
  | @consume k xs tail i x y a _ atX _ ih =>
    rw [Vacant.collection_iff] at hx hy
    have sub := ih (inside hx atX) (moved atX hy)
    have same : (xs.map (term f))[i]? = some (term f x) := by rw [List.getElem?_map,atX];rfl
    have path := TransGen.lift (p := Move G R n)
      (fun t => Pattern.collection k ((xs.map (term f)).set i t) tail)
      (fun _ _ => member places (lt_of_getElem? same) (images f hx)) _ _ sub
    simp only [term,args,List.map_set]
    simpa only [Function.onFun,set_getElem?_self same] using! path
  | @keep xs tail i x y a _ atX _ ih =>
    rw [Vacant.collection_iff] at hx hy
    have sub := ih (inside hx atX) (hy _ List.mem_cons_self)
    simp only [term,args,List.map_cons]
    exact retained places (i := i) (by rw [List.getElem?_map,atX];rfl) (images f hx) sub
  | group ok kind cut h =>
    obtain ⟨frame,law⟩ := cuts ok
    refine .single ⟨hx.image f,hy.image f,?_⟩
    simp only [term,args,List.map_append,← restOf_map,splices routing law]
    exact ⟨_,.group frame kind (by rwa [List.length_map])
      (by simpa only [packed law,← partOf_map] using root _ _ h)⟩
  | segment ok seg h =>
    obtain ⟨frame,law⟩ := cuts ok
    refine .single ⟨hx.image f,hy.image f,?_⟩
    simp only [term,args,List.map_append,List.map_take,List.map_drop,splices routing law]
    exact ⟨_,.segment frame (by rwa [List.length_map])
      (by simpa only [packed law,List.map_take,List.map_drop] using root _ _ h)⟩

#print axioms copy

end Mettapedia.GSLT.Control.OperatorTemplates.Repetition
