module

public import Mettapedia.OSLF.MeTTaIL.LinearCongruence

/-!
# Repeated variables at rigid arguments

A communication pattern can repeat a channel variable while binding
arbitrary processes, including abstractions with display names. If each
use of the channel occupies a position of atomic sort, the only values
ever compared twice are rigid. We establish agreement of the two match
lists, including their order and the actual unmodified captures.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.RigidArguments

open Syntax Match

/-- Some operations take a rigid first argument. -/
abbrev Positions := String → Bool

def First (required : Bool) (ts : List Pattern) : Prop :=
  ∀ v vs, ts = v :: vs → required → v.hasCanonicalBinderMetadata

mutual
def Safe (ops : Positions) : Pattern → Prop
  | .fvar _ | .bvar _ => True
  | .apply op ts => First (ops op) ts ∧ Each ops ts
  | .lambda _ t | .multiLambda _ _ t => Safe ops t
  | .subst p q => Safe ops p ∧ Safe ops q
  | .collection _ ts _ => Each ops ts

def Each (ops : Positions) : List Pattern → Prop
  | [] => True
  | v :: vs => Safe ops v ∧ Each ops vs
end

theorem each_iff {ops : Positions} {ts : List Pattern} :
    Each ops ts ↔ ∀ v ∈ ts, Safe ops v := by
  induction ts <;> simp [Each, *]

/- At every occurrence of a repeated key there must be a rigid slot.
The remaining occurrences are linear. -/
mutual
def located (ops key : Positions) (slot : Bool) : Pattern → Bool
  | .fvar x => !key x || slot
  | .bvar _ => true
  | .apply op ps => fields ops key (ops op) ps
  | .lambda _ t | .multiLambda _ _ t => located ops key false t
  | .subst p q => located ops key false p && located ops key false q
  | .collection _ ps rest => fields ops key false ps && !rest.any key

def fields (ops key : Positions) (slot : Bool) : List Pattern → Bool
  | [] => true
  | v :: vs => located ops key slot v && fields ops key false vs
end

variable {ops key : Positions}

def unmarked (key : Positions) (names : List String) : List String :=
  names.filter fun x => !key x

@[simp] theorem unmarked_append (key : Positions) (a b : List String) :
    unmarked key (a ++ b) = unmarked key a ++ unmarked key b := List.filter_append a b

def Values (ops key : Positions) (bs : Bindings) : Prop :=
  ∀ b ∈ bs, Safe ops b.2 ∧ (key b.1 → b.2.hasCanonicalBinderMetadata)

theorem values_cons {b : String × Pattern} {bs : Bindings} :
    Values ops key (b :: bs) ↔
      (Safe ops b.2 ∧ (key b.1 → b.2.hasCanonicalBinderMetadata)) ∧ Values ops key bs := by
  simp [Values]

/-- Only marked keys can occur on both sides. -/
theorem merge {a b : Bindings} (left : Values ops key a) (right : Values ops key b)
    (ok : (unmarked key (a.map Prod.fst ++ b.map Prod.fst)).Nodup) :
    mergeBindingsWith Frame.agrees a b = mergeBindings a b ∧
    ∀ c, mergeBindings a b = some c → Values ops key c ∧
      (unmarked key (c.map Prod.fst)).Perm (unmarked key (a.map Prod.fst ++ b.map Prod.fst)) := by
  induction b generalizing a with
  | nil =>
    refine ⟨rfl, ?_⟩
    intro c h
    cases Option.some.inj (show some a = some c from h)
    simp [left]
  | cons p xs ih =>
    obtain ⟨x,v⟩ := p
    obtain ⟨here,tail⟩ := values_cons.mp right
    simp only [mergeBindings, mergeBindingsWith,List.foldlM_cons]
    have perm : (unmarked key (((x,v)::a).map Prod.fst ++ xs.map Prod.fst)).Perm
        (unmarked key (a.map Prod.fst ++ ((x,v)::xs).map Prod.fst)) := by
      exact List.perm_middle.symm.filter _
    cases found : a.find? (·.1 == x) with
    | none =>
      obtain ⟨eq,h⟩ := ih (values_cons.mpr ⟨here,left⟩) tail (perm.nodup_iff.mpr ok)
      refine ⟨eq, fun c m => ?_⟩
      exact ⟨(h c m).1,(h c m).2.trans perm⟩
    | some p =>
      have prior := left p (List.mem_of_find?_eq_some found)
      obtain ⟨y,u⟩ := p
      have names : y = x := by simpa using List.find?_some found
      subst y
      have marked : key x := by
        by_contra h
        have m : x ∈ a.map Prod.fst := List.mem_map.mpr ⟨(x,u),List.mem_of_find?_eq_some found,rfl⟩
        have dup := perm.nodup_iff.mpr ok
        have no : key x = false := Bool.eq_false_iff.mpr h
        simp [unmarked,no,m] at dup
      have eq : Frame.agrees u v = (u == v) := by
        rw [Frame.agrees,Pattern.eraseBinderMetadata_eq_self_of_canonical (prior.2 marked),
          Pattern.eraseBinderMetadata_eq_self_of_canonical (here.2 marked)]
      have drop : unmarked key (a.map Prod.fst ++ ((x,v)::xs).map Prod.fst) =
          unmarked key (a.map Prod.fst ++ xs.map Prod.fst) := by simp [unmarked,marked]
      rw [drop] at ok ⊢
      simp only [eq]
      cases test : u == v
      · exact ⟨rfl,fun _ h => by cases h⟩
      · exact ih left tail ok

structure Same (ops key : Positions) (names : List String) (alpha literal : List Bindings) : Prop where
  agree : alpha = literal
  values : ∀ bs ∈ literal, Values ops key bs
  free : ∀ bs ∈ literal, (unmarked key (bs.map Prod.fst)).Perm (unmarked key names)

theorem Same.nil {names} : Same ops key names [] [] := ⟨rfl,by simp,by simp⟩
theorem Same.unit : Same ops key [] [[]] [[]] := ⟨rfl,by simp [Values],by simp⟩

theorem Same.flat {α : Type} {xs : List α} {f g : α → List Bindings} {names : List String}
    (h : ∀ x ∈ xs, Same ops key names (f x) (g x)) :
    Same ops key names (xs.flatMap f) (xs.flatMap g) := by
  refine ⟨List.flatMap_congr fun x m => (h x m).agree,?_,?_⟩
  · intro bs mem
    obtain ⟨x,m,k⟩ := List.mem_flatMap.mp mem
    exact (h x m).values bs k
  · intro bs mem
    obtain ⟨x,m,k⟩ := List.mem_flatMap.mp mem
    exact (h x m).free bs k

theorem Same.join {a b c d : List Bindings} {xs ys} (ok : (unmarked key (xs ++ ys)).Nodup)
    (left : Same ops key xs a b) (right : Same ops key ys c d) :
    Same ops key (xs ++ ys) (a.flatMap fun x => c.filterMap (mergeBindingsWith Frame.agrees x))
      (b.flatMap fun x => d.filterMap (mergeBindingsWith (· == ·) x)) := by
  rw [left.agree, right.agree]
  apply Same.flat
  intro x m
  have perm y (n : y ∈ d) : (unmarked key (x.map Prod.fst ++ y.map Prod.fst)).Perm
      (unmarked key (xs ++ ys)) := by
    rw [unmarked_append,unmarked_append]
    exact (left.free x m).append (right.free y n)
  have joined y n := merge (left.values x m) (right.values y n) ((perm y n).nodup_iff.mpr ok)
  refine ⟨List.filterMap_congr fun y n => (joined y n).1,?_,?_⟩
  · intro z member
    obtain ⟨y,n,h⟩ := List.mem_filterMap.mp member
    exact ((joined y n).2 z h).1
  · intro z member
    obtain ⟨y,n,h⟩ := List.mem_filterMap.mp member
    exact ((joined y n).2 z h).2.trans (perm y n)

private theorem unneeded (vs : List Pattern) : First false vs := by simp [First]

theorem single {x : String} {t : Pattern} (safe : Safe ops t)
    (known : key x → t.hasCanonicalBinderMetadata) :
    Same ops key [x] [[(x,t)]] [[(x,t)]] :=
  ⟨rfl,by simpa [Values,safe] using known,by simp [unmarked]⟩

private theorem residual {a b : List Bindings} {xs : List String} {x : String}
    (ok : (unmarked key (xs ++ [x])).Nodup) (left : Same ops key xs a b)
    (rigid : ¬key x) {v : Pattern} (safe : Safe ops v) :
    Same ops key (xs ++ [x]) (a.filterMap fun bs => mergeBindingsWith Frame.agrees bs [(x,v)])
      (b.filterMap fun bs => mergeBindingsWith (· == ·) bs [(x,v)]) := by
  rw [left.agree]
  have right := single (x := x) (key := key) safe (fun h => False.elim (rigid h))
  have seen := right.values _ (List.mem_singleton_self _)
  have perm z (m : z ∈ b) : (unmarked key (z.map Prod.fst ++ [x])).Perm (unmarked key (xs ++ [x])) := by
    rw [unmarked_append,unmarked_append]
    exact (left.free z m).append (List.Perm.refl _)
  have h z m := merge (left.values z m) seen ((perm z m).nodup_iff.mpr ok)
  refine ⟨List.filterMap_congr fun z m => (h z m).1,?_,?_⟩
  · intro out m
    obtain ⟨z,k,j⟩ := List.mem_filterMap.mp m
    exact ((h z k).2 out j).1
  · intro out m
    obtain ⟨z,k,j⟩ := List.mem_filterMap.mp m
    exact ((h z k).2 out j).2.trans (perm z k)

mutual
theorem term (path : List Nat) (d : Nat) (slot : Bool) :
    ∀ (p t : Pattern), (unmarked key p.freeFvarNames).Nodup →
    located ops key slot p → Safe ops t → (slot → t.hasCanonicalBinderMetadata) →
    Same ops key p.freeFvarNames (matchPatternReading Frame.agrees identityReading path d p t)
      (matchPatternReading (· == ·) identityReading path d p t)
  | .fvar x,t,_,a,v,f => by
    simp [located] at a
    refine single v ?_
    intro isKey
    exact f (by simpa [isKey] using a)
  | .bvar i,t,_,_,_,_ => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.nil
    split
    · exact Same.unit
    · exact Same.nil
  | .apply op ps,t,h,a,v,_ => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.nil
    split
    · rename_i eq
      cases beq_iff_eq.mp (Bool.and_eq_true_iff.mp eq).1
      exact ordered path d 0 (ops op) ps _ h a v.2 v.1
    · exact Same.nil
  | .lambda _ p,t,h,a,v,_ => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.nil
    exact term _ _ false p _ h a v (by simp)
  | .multiLambda _ _ p,t,h,a,v,_ => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.nil
    split
    · exact term _ _ false p _ h a v (by simp)
    · exact Same.nil
  | .subst p q,t,h,a,v,_ => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.nil
    rw [Pattern.freeFvarNames, unmarked_append] at h
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp a
    apply Same.join ((unmarked_append key _ _).symm ▸ h)
    · exact term _ _ false p _ h.of_append_left l v.1 (by simp)
    · exact term _ _ false q _ h.of_append_right r v.2 (by simp)
  | .collection k ps tail,t,h,a,v,_known => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.nil
    rename_i kind ts _
    change Each ops ts at v
    rw [Pattern.freeFvarNames] at h
    obtain ⟨f,r⟩ := Bool.and_eq_true_iff.mp a
    split
    · split
      · cases tail with
        | none =>
          simp only [Pattern.freeFvarNames,Option.toList_none,List.append_nil] at h ⊢
          exact ordered path d 0 false ps _ h f v (unneeded _)
        | some x =>
          have near : Each ops (ts.take ps.length) :=
            each_iff.mpr fun _ m => each_iff.mp v _ (List.mem_of_mem_take m)
          have far : Each ops (ts.drop ps.length) :=
            each_iff.mpr fun _ m => each_iff.mp v _ (List.mem_of_mem_drop m)
          have dups := h
          rw [unmarked_append] at dups
          exact residual h (ordered path d 0 false ps _ dups.of_append_left f near (unneeded _))
            (by simpa using r) (v := .collection .vec (ts.drop ps.length) none) far
      · exact unordered path d 0 ps tail _ ts h f r v
    · exact Same.nil
termination_by structural p _ _ _ _ _ => p

theorem ordered (path : List Nat) (d i : Nat) (slot : Bool) : ∀ (ps ts : List Pattern),
    (unmarked key (Pattern.freeFvarNamesList ps)).Nodup →
    fields ops key slot ps → Each ops ts → First slot ts →
    Same ops key (Pattern.freeFvarNamesList ps) (matchArgsReading Frame.agrees identityReading path d i ps ts)
      (matchArgsReading (· == ·) identityReading path d i ps ts)
  | [],[],_,_,_,_ => Same.unit
  | [],_::_,_,_,_,_ | _::_,[],_,_,_,_ => Same.nil
  | p::ps,t::ts,h,a,v,f => by
    simp only [Pattern.freeFvarNamesList,matchArgsReading] at h ⊢
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp a
    have nd := h
    rw [unmarked_append] at nd
    exact Same.join h (term _ d slot p t nd.of_append_left l v.1 (f t ts rfl))
      (ordered path d (i+1) false ps ts nd.of_append_right r v.2 (unneeded _))
termination_by structural ps _ _ _ _ _ => ps

theorem unordered (path : List Nat) (d i : Nat) :
    ∀ (ps : List Pattern) (tail : Option String) (k : CollType) (ts : List Pattern),
    (unmarked key (Pattern.freeFvarNamesList ps ++ tail.toList)).Nodup →
    fields ops key false ps → (!tail.any key) = true → Each ops ts →
    Same ops key (Pattern.freeFvarNamesList ps ++ tail.toList)
      (matchBagReading Frame.agrees identityReading path d i ps tail k ts)
      (matchBagReading (· == ·) identityReading path d i ps tail k ts)
  | [],none,_,[],_,_,_,_ => Same.unit
  | [],none,_,_::_,_,_,_,_ => Same.nil
  | [],some x,k,ts,_,_,r,v => single (t := .collection k ts none) v (by simp_all)
  | p::ps,tail,k,ts,h,a,r,v => by
    simp only [matchBagReading,Pattern.freeFvarNamesList,List.append_assoc] at h ⊢
    obtain ⟨l,a⟩ := Bool.and_eq_true_iff.mp a
    have nd := h
    rw [unmarked_append] at nd
    apply Same.flat
    rintro ⟨t,j⟩ m
    have inside : t ∈ ts := by
      obtain ⟨_,_,eq⟩ := List.mem_zipIdx m
      rw [eq]
      exact List.getElem_mem _
    exact Same.join h (term _ d false p t nd.of_append_left l (each_iff.mp v _ inside) (by simp))
      (unordered path d (i+1) ps tail k (ts.eraseIdx j) nd.of_append_right a r
        (each_iff.mpr fun _ n => each_iff.mp v _ (List.mem_of_mem_eraseIdx n)))
termination_by structural ps _ _ _ _ _ _ _ => ps
end

#print axioms term

open LinearCongruence

def repeated (p : Pattern) : Positions :=
  fun x => decide (1 < p.freeFvarNames.count x)

def checks (ops : Positions) (p : Pattern) : Bool :=
  let keys := repeated p
  decide (unmarked keys p.freeFvarNames).Nodup && located ops keys false p

variable {r : RewriteRule} {s : Pattern} {bs : Bindings}

/-- The match lists coincide, and an in-place request can use any
captured value as a new subject. -/
theorem match_list (plain : leftByCapture r) (safe : Safe ops s)
    (test : checks ops r.left) :
    (∀ i : Inputs, i.matchLeft r s = matchRule r s) ∧
    ∀ b ∈ matchRule r s, Values ops (repeated r.left) b := by
  obtain ⟨linear,where_⟩ := Bool.and_eq_true_iff.mp test
  have h := term [] 0 false _ s (of_decide_eq_true linear) where_ safe (by simp)
  have old := Fixed.at_capture plain s .literal
  rw [Inputs.left_literal] at old
  constructor
  · rintro (_|_)
    · rfl
    · exact (Fixed.at_capture plain s .schematic).trans (h.agree.trans old.symm)
  · rw [old]; exact h.values

theorem known_safe {x : String} {subject : Pattern}
    (values : Values ops key bs) (sent : known r x bs = some subject) :
    Safe ops subject := by
  simp only [known, inPlaceDepth, applyBindingsMoved?] at sent
  cases h : bs.find? (·.1 == x) with
  | none => rw [h] at sent; cases sent; trivial
  | some a =>
    have clean := (values a (List.mem_of_find?_eq_some h)).1
    rw [h] at sent
    cases a
    cases cap : captureDepth x 0 (captureSites r) <;>
      simp only [cap, Option.getD, moveBVars, le_refl, ite_true, Nat.sub_self,
        Substitution.liftBVars_zero, Option.some.injEq] at sent <;> subst subject <;> exact clean

#print axioms match_list
#print axioms known_safe

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.RigidArguments
