module

public import Mettapedia.OSLF.MeTTaIL.RootQueries

/-!
# Structured query arguments and an existing assignment

The scoped reader tests known components while decomposing an answer.
The plain relation matcher merges the resulting bindings afterward.
These tests commute when both readings are canonical or every
previously bound variable compared by the reply is rigid. In particular, an occurrence chosen from a bag or a vector remainder still
refers to the actual answer of the provider.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.StructuredQueries

open Syntax Match MatchSpec Engine Substitution
open RootQueries (frame)

def Fits (seed xs : Bindings) : Prop :=
  ∀ x a b, seed.find? (·.1 == x) = some (x,a) → xs.find? (·.1 == x) = some (x,b) → a = b

variable {seed a b c : Bindings}

theorem fits_of_merge (h : mergeBindings a b = some c) : Fits a b := by
  intro x u v m n
  exact (Prod.mk.inj (Option.some.inj ((mergeBindings_subsumed_left h m).symm.trans
    (mergeBindings_subsumed_right h n)))).2

theorem Fits.left (ok : Fits seed c) (h : mergeBindings a b = some c) : Fits seed a :=
  fun _ _ _ m n => ok _ _ _ m (mergeBindings_subsumed_left h n)

theorem Fits.right (ok : Fits seed c) (h : mergeBindings a b = some c) : Fits seed b :=
  fun _ _ _ m n => ok _ _ _ m (mergeBindings_subsumed_right h n)

/-- Equality of successful readings after the caller's prior values
are taken into account. -/
def Same (seed : Bindings) (xs ys : List Bindings) : Prop :=
  ∀ out, Fits seed out → (out ∈ xs ↔ out ∈ ys)

theorem Same.refl (xs : List Bindings) : Same seed xs xs := fun _ _ => Iff.rfl

theorem Same.flat {α : Type} {xs : List α} {f g : α → List Bindings}
    (h : ∀ x ∈ xs, Same seed (f x) (g x)) : Same seed (xs.flatMap f) (xs.flatMap g) := by
  intro out ok
  simp only [List.mem_flatMap]
  exact exists_congr fun x => and_congr_right fun m => h x m out ok

theorem Same.join {a b c d : List Bindings} (left : Same seed a b) (right : Same seed c d) :
    Same seed (a.flatMap fun x => c.filterMap (mergeBindingsWith (· == ·) x))
      (b.flatMap fun x => d.filterMap (mergeBindingsWith (· == ·) x)) := by
  intro out ok
  simp only [List.mem_flatMap, List.mem_filterMap, mergeBindingsWith_beq]
  constructor
  · rintro ⟨x,m,y,n,h⟩
    exact ⟨x,(left _ (ok.left h)).mp m,y,(right _ (ok.right h)).mp n,h⟩
  · rintro ⟨x,m,y,n,h⟩
    exact ⟨x,(left _ (ok.left h)).mpr m,y,(right _ (ok.right h)).mpr n,h⟩

variable {sites : Pattern}

theorem forward (root : binderFree sites) (bs : Bindings) (port : Nat) (x : String)
    (path : List Nat) (v : Pattern) :
    ((frame sites).sending bs port x path 0).act v = some v :=
  RootQueries.send root bs port x v

theorem backward (root : binderFree sites) (port : Nat) (x : String) (path : List Nat) (v : Pattern) :
    ((frame sites).backward port x path 0).act v = some v := by
  have zero : (captureDepth x 0 sites).getD 0 = 0 := by
    cases hd : captureDepth x 0 sites with
    | none => rfl
    | some n => exact captureDepth_of_binderFree x 0 sites root n hd
  simp [frame, Frame.backward,atUse,zero,Passage.act,moveBVars,liftBVars_zero]

theorem lookup_clean (ok : Canonical.Values seed) {x : String} {v : Pattern}
    (h : seed.lookup x = some v) : v.hasCanonicalBinderMetadata := by
  obtain ⟨pair,m,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ok pair (List.mem_of_find?_eq_some m)

/-- Only variables actually tested by the reply matter. A field in a
channel position, for example, can be a variable, even though its
neighbouring continuation has arbitrary named binders. -/
def Rigid (bs : Bindings) (keys : List String) : Prop :=
  ∀ x ∈ keys, ∀ u v, bs.lookup x = some u → u.AlphaEquiv v → u = v

def Comparable (bs : Bindings) (keys : List String) (clean : Prop) : Prop :=
  (Canonical.Values bs ∧ clean) ∨ Rigid bs keys

theorem Comparable.restrict {xs ys : List String} {P Q : Prop} (ok : Comparable seed xs P)
    (sub : ys ⊆ xs) (move : P → Q) : Comparable seed ys Q :=
  ok.imp (And.imp_right move) fun locked x m => locked x (sub m)

theorem Comparable.head {xs ys : List String} {P Q : Prop}
    (ok : Comparable seed (xs ++ ys) P) (move : P → Q) : Comparable seed xs Q :=
  ok.restrict (fun _ m => List.mem_append.mpr (.inl m)) move

theorem Comparable.tail {xs ys : List String} {P Q : Prop}
    (ok : Comparable seed (xs ++ ys) P) (move : P → Q) : Comparable seed ys Q :=
  ok.restrict (fun _ m => List.mem_append.mpr (.inr m)) move

theorem Comparable.at_key {x : String} {u v : Pattern}
    (ok : Comparable seed [x] v.hasCanonicalBinderMetadata) (h : seed.lookup x = some u) :
    Frame.agrees u v ↔ u = v := by
  rw [Frame.agrees_iff]
  rcases ok with ⟨prior,clean⟩ | fixed
  · exact Pattern.alphaEquiv_iff_eq_of_canonical (lookup_clean prior h) clean
  · exact ⟨fixed x List.mem_cons_self _ _ h,fun eq => eq ▸ Eq.refl _⟩

open Classical in
theorem exact_at (root : binderFree sites) (port : Nat)
    (x : String) (path : List Nat) (v : Pattern) (ok : Comparable seed [x] v.hasCanonicalBinderMetadata) :
    (frame sites).compareAt seed port x path 0 v =
      if Fits seed [(x,v)] then some v else none := by
  classical
  have one : Fits seed [(x,v)] ↔ ∀ u, seed.lookup x = some u → u = v := by
    constructor
    · intro fit u h
      obtain ⟨⟨y,a⟩,find,rfl⟩ := Option.map_eq_some_iff.mp h
      have eq : y = x := by simpa using List.find?_some find
      subst y
      exact fit x a v find (by simp)
    · intro held y a b find local_
      simp only [List.find?_cons, List.find?_nil] at local_
      split at local_
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj local_)
        exact held _ (by simp [Bindings.lookup,find])
      · contradiction
  rw [Frame.compareAt]
  cases h : seed.lookup x with
  | none => simp [one,h,backward root]
  | some held =>
    have eq : Frame.agrees held v = true ↔ held = v := ok.at_key h
    by_cases same : held = v
    · subst held
      simp [one,h,forward root,Frame.agrees]
    · simp [one,h,forward root,eq,same]

theorem preserves (ok : Canonical.Values seed) (sites : Pattern) (port : Nat) :
    Canonical.Preserves ((frame sites).compareAt seed port) := by
  intro x path d v t canon h
  simp only [Frame.compareAt] at h
  split at h
  · rename_i held found
    cases hv : ((frame sites).sending seed port x path d).act held with
    | none => simp [hv] at h
    | some u =>
      simp only [hv,Option.bind_eq_bind,Option.bind_some] at h
      split at h
      · cases h; exact lookup_clean ok found
      · contradiction
  · exact Canonical.move canon h

theorem one (root : binderFree sites) (port : Nat)
    (x : String) (path : List Nat) (v : Pattern) (ok : Comparable seed [x] v.hasCanonicalBinderMetadata) :
    Same seed (readBinding ((frame sites).compareAt seed port) x path 0 v) [[(x,v)]] := by
  intro out fit
  rw [readBinding,exact_at root port x path v ok]
  split
  · rfl
  · rename_i no
    simpa using fun h : out = [(x,v)] => no (h ▸ fit)

theorem residual {xs ys : List Bindings} (left : Same seed xs ys)
    (root : binderFree sites) (port : Nat)
    (x : String) (path : List Nat) (v : Pattern) (ok : Comparable seed [x] v.hasCanonicalBinderMetadata) :
    Same seed (xs.filterMap fun bs =>
        ((frame sites).compareAt seed port x path 0 v).bind fun t => mergeBindingsWith (· == ·) bs [(x,t)])
      (ys.filterMap fun bs => mergeBindingsWith (· == ·) bs [(x,v)]) := by
  intro out fit
  rw [exact_at root port x path v ok]
  simp only [List.mem_filterMap, mergeBindingsWith_beq]
  constructor
  · rintro ⟨b,mem,h⟩
    split at h
    · exact ⟨b,(left _ (fit.left h)).mp mem,h⟩
    · contradiction
  · rintro ⟨b,mem,h⟩
    exact ⟨b,(left _ (fit.left h)).mpr mem,by rw [ite_eq_left (fit.right h)]; exact h⟩

abbrev Clean (ts : List Pattern) : Prop := ∀ t ∈ ts, t.hasCanonicalBinderMetadata = true

variable (port : Nat)

mutual
theorem term (root : binderFree sites) (path : List Nat) : ∀ (p t : Pattern), binderFree p →
    Comparable seed p.freeFvarNames t.hasCanonicalBinderMetadata →
    Same seed
      (matchPatternReading (· == ·) ((frame sites).compareAt seed port) path 0 p t)
      (matchPatternReading (· == ·) identityReading path 0 p t)
  | .fvar x,t,_,h => one root port x path t h
  | .bvar i,t,_,_ => by
    cases t <;> simp only [matchPatternReading] <;> exact Same.refl _
  | .apply op ps,t,free,h => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.refl _
    split
    · exact ordered root _ _ ps _ free
        (h.restrict (List.Subset.refl _) (Pattern.hasCanonicalBinderMetadataList_eq_true_iff _).mp)
    · exact Same.refl _
  | .lambda _ _,_,free,_ | .multiLambda _ _ _,_,free,_ | .subst _ _,_,free,_ => by cases free
  | .collection k ps tail,t,free,h => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.refl _
    rename_i kind ts _
    have ht : Comparable seed (Pattern.freeFvarNamesList ps ++ tail.toList) (Clean ts) :=
      h.restrict (List.Subset.refl _) (Pattern.hasCanonicalBinderMetadataList_eq_true_iff _).mp
    split
    · split
      · cases tail with
        | none => exact ordered root _ _ ps _ free (ht.head id)
        | some x =>
          refine residual ?_ root port x _ (.collection .vec (ts.drop ps.length) none) ?_
          · exact ordered root _ _ ps _ free (ht.head fun clean _ m => clean _ (List.mem_of_mem_take m))
          · exact ht.tail fun clean => (Pattern.hasCanonicalBinderMetadataList_eq_true_iff _).mpr
              fun _ m => clean _ (List.mem_of_mem_drop m)
      · exact unordered root _ _ ps _ _ _ free ht
    · exact Same.refl _
termination_by structural p _ _ _ => p

theorem ordered (root : binderFree sites) (path : List Nat) (i : Nat) : ∀ (ps ts : List Pattern),
    binderFreeList ps → Comparable seed (Pattern.freeFvarNamesList ps) (Clean ts) →
    Same seed (matchArgsReading (· == ·) ((frame sites).compareAt seed port) path 0 i ps ts)
      (matchArgsReading (· == ·) identityReading path 0 i ps ts)
  | [],[],_,_ | [],_::_,_,_ | _::_,[],_,_ => Same.refl _
  | p::ps,t::ts,free,h => by
    rw [Pattern.freeFvarNamesList] at h
    simp only [matchArgsReading]
    exact Same.join
      (term root _ p t (Bool.and_eq_true_iff.mp free).1 (h.head fun k => k _ List.mem_cons_self))
      (ordered root path (i+1) ps ts (Bool.and_eq_true_iff.mp free).2
        (h.tail fun k _ m => k _ (List.mem_cons_of_mem _ m)))
termination_by structural ps _ _ _ => ps

theorem unordered (root : binderFree sites) (path : List Nat) (i : Nat) :
    ∀ (ps : List Pattern) (tail : Option String) (k : CollType) (ts : List Pattern),
    binderFreeList ps → Comparable seed (Pattern.freeFvarNamesList ps ++ tail.toList) (Clean ts) →
    Same seed (matchBagReading (· == ·) ((frame sites).compareAt seed port) path 0 i ps tail k ts)
      (matchBagReading (· == ·) identityReading path 0 i ps tail k ts)
  | [],none,_,ts,_,_ => Same.refl _
  | [],some x,k,ts,_,h => one root port x _ (.collection k ts none)
      (h.tail (Pattern.hasCanonicalBinderMetadataList_eq_true_iff _).mpr)
  | p::ps,tail,k,ts,free,h => by
    rw [Pattern.freeFvarNamesList,List.append_assoc] at h
    simp only [matchBagReading]
    apply Same.flat
    rintro ⟨t,j⟩ m
    have inside : t ∈ ts := by
      obtain ⟨_,_,eq⟩ := List.mem_zipIdx m
      rw [eq]
      exact List.getElem_mem _
    exact Same.join (term root _ p t (Bool.and_eq_true_iff.mp free).1 (h.head fun k => k _ inside))
      (unordered root path (i+1) ps tail k (ts.eraseIdx j) (Bool.and_eq_true_iff.mp free).2
        (h.tail fun clean _ n => clean _ (List.mem_of_mem_eraseIdx n)))
termination_by structural ps _ _ _ _ _ => ps
end

#print axioms term

theorem capture {p t : Pattern} {bs : Bindings} (clean : t.hasCanonicalBinderMetadata)
    (m : bs ∈ matchPattern p t) : Canonical.Values bs := by
  rw [← matchPatternReading_identity [] 0] at m
  exact (Canonical.matching Canonical.identity [] 0 p t clean).values _ m

theorem single (ok : Canonical.Values seed) (root : binderFree sites)
    (port : Nat) (p t : Pattern) (free : binderFree p) (clean : t.hasCanonicalBinderMetadata) :
    Same seed ((frame sites).receive seed port p t) (matchRelationArgument seed p t) ∧
    ∀ bs ∈ matchRelationArgument seed p t, Canonical.Values bs := by
  have simple : Same seed
      (matchPatternReading Frame.agrees ((frame sites).compareAt seed port) [] 0 p t)
      (matchPattern p t) := by
    rw [(Canonical.matching (preserves ok sites port) [] 0 p t clean).agree,
      ← matchPatternReading_identity [] 0]
    exact term port root [] p t free (.inl ⟨ok,clean⟩)
  cases p <;> try exact ⟨simple,fun _ m => capture clean m⟩
  rename_i x
  rw [RootQueries.receive root, RootQueries.field, matchRelationArgument]
  cases h : seed.lookup x with
  | none => exact ⟨Same.refl _,by simp [Canonical.Values,clean]⟩
  | some v =>
    have eq : Inputs.schematic.equality t v ↔ v = t :=
      (Frame.agrees_iff.trans (Pattern.alphaEquiv_iff_eq_of_canonical clean (lookup_clean ok h))).trans eq_comm
    simp only
    by_cases same : v = t
    · rw [ite_eq_left (eq.mpr same), ite_eq_left same]
      exact ⟨Same.refl _,by simp [Canonical.Values]⟩
    · rw [ite_eq_right (mt eq.mp same), ite_eq_right same]
      exact ⟨Same.refl _,by simp⟩

theorem fields (ok : Canonical.Values seed) (root : binderFree sites)
    (port : Nat) (ps ts : List Pattern) (free : binderFreeList ps) (clean : Clean ts) :
    (∀ x, x ∈ (frame sites).readFields seed port ps ts ↔ x ∈ matchRelationArgs seed ps ts) ∧
    ∀ x ∈ matchRelationArgs seed ps ts, Canonical.Values x := by
  induction ps generalizing ts port seed with
  | nil => cases ts <;> simp [Frame.readFields,matchRelationArgs,Canonical.Values]
  | cons p ps ih =>
    cases ts with
    | nil => simp [Frame.readFields,matchRelationArgs]
    | cons t ts =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp free
      obtain ⟨compare,cleaned⟩ := single ok root port p t head (clean _ List.mem_cons_self)
      have next (x : Bindings) (m : x ∈ matchRelationArgument seed p t)
          (y : Bindings) (k : mergeBindings seed x = some y) :=
        ih ((Canonical.merge ok (cleaned x m)).2 y k) (port+1) ts tail
          (fun _ z => clean _ (List.mem_cons_of_mem _ z))
      rw [Frame.readFields,matchRelationArgs]
      constructor
      · intro x
        rw [List.mem_flatMap, List.mem_flatMap]
        apply exists_congr
        intro first
        cases h : mergeBindings seed first with
        | none => simp
        | some y =>
          rw [compare _ (fits_of_merge h)]
          apply and_congr_right
          intro m
          rw [List.mem_filterMap,List.mem_filterMap]
          exact exists_congr fun _ => and_congr_left fun _ => (next first m y h).1 _
      · intro x hit
        obtain ⟨first,m,k⟩ := List.mem_flatMap.mp hit
        cases h : mergeBindings seed first with
        | none => rw [h] at k; cases k
        | some y =>
          rw [h] at k
          obtain ⟨last,n,j⟩ := List.mem_filterMap.mp k
          exact (Canonical.merge (cleaned first m) ((next first m y h).2 last n)).2 _ j

#print axioms fields

def suffix (seed : Bindings) (k : CollType) (tail : Option String) : List Pattern × Option String :=
  match tail with
  | none => ([],none)
  | some x =>
    match seed.find? (·.1 == x) with
    | some (_, .collection actual xs none) =>
      if actual == k then (xs,none) else ([],some x)
    | _ => ([],some x)

theorem suffix_clean (ok : Canonical.Values seed) (k : CollType) (tail : Option String) :
    Pattern.hasCanonicalBinderMetadataList (suffix seed k tail).1 := by
  unfold suffix
  split
  · rfl
  · split
    · rename_i h
      have yes := ok _ (List.mem_of_find?_eq_some h)
      split
      · exact yes
      · rfl
    · rfl

theorem suffix_sent (root : binderFree sites) (port : Nat) (bs : Bindings) (path : List Nat)
    (k : CollType) (tail : Option String) :
    (frame sites).rest port bs k path 0 tail = some (suffix bs k tail) := by
  cases tail with
  | none => rfl
  | some x =>
    have sent (ts : List Pattern) :
        ts.mapM ((frame sites).sending bs port x path 0).act = some ts := by
      induction ts <;> simp only [List.mapM_nil,List.mapM_cons,forward root, *] <;> rfl
    rw [Frame.rest, suffix]
    cases h : bs.find? (·.1 == x) with
    | none => rfl
    | some a =>
      obtain ⟨_,v⟩ := a
      cases v <;> try rfl
      · simp only [restContribution, forward root]
        rfl
      rename_i actual ts rest
      cases rest <;> simp only [restContribution, sent]
      split <;> rfl

theorem applied (k : CollType) (bs : Bindings) (ps : List Pattern) (tail : Option String) :
    applyBindings bs (.collection k ps tail) =
      .collection k (ps.map (applyBindings bs) ++ (suffix bs k tail).1) (suffix bs k tail).2 := by
  rw [applyBindings.eq_def]
  cases tail <;> rfl

theorem clean_append (xs ys : List Pattern) (h : Clean xs)
    (tail : Pattern.hasCanonicalBinderMetadataList ys) :
    Pattern.hasCanonicalBinderMetadataList (xs ++ ys) :=
  (Pattern.hasCanonicalBinderMetadataList_eq_true_iff _).mpr fun t m =>
    (List.mem_append.mp m).elim (h t) ((Pattern.hasCanonicalBinderMetadataList_eq_true_iff _).mp tail t)

variable (base : binderFree sites)

mutual
theorem argument (base : binderFree sites) (path : List Nat) : ∀ p : Pattern, binderFree p →
    (frame sites).instantiate port seed path 0 p = some (applyBindings seed p) ∧
    (Canonical.Values seed → (applyBindings seed p).hasCanonicalBinderMetadata = true)
  | .fvar x,_ => by
    rw [Frame.instantiate,applyBindings]
    cases h : seed.find? (·.1 == x) with
    | none => exact ⟨rfl,fun _ => rfl⟩
    | some pair =>
      cases pair
      exact ⟨forward base _ _ _ _ _,fun inputs => inputs _ (List.mem_of_find?_eq_some h)⟩
  | .bvar _,_ => by rw [Frame.instantiate,applyBindings]; exact ⟨rfl,fun _ => rfl⟩
  | .apply op ps,h => by
    obtain ⟨sent,clean⟩ := arguments base path 0 ps h
    rw [Frame.instantiate,applyBindings,sent]
    exact ⟨rfl,fun inputs => (Pattern.hasCanonicalBinderMetadataList_eq_true_iff _).mpr (clean inputs)⟩
  | .lambda _ _,h | .multiLambda _ _ _,h | .subst _ _,h => by cases h
  | .collection k ps tail,h => by
    obtain ⟨sent,clean⟩ := arguments base path 0 ps h
    rw [Frame.instantiate,applied,sent,suffix_sent base]
    exact ⟨rfl,fun inputs => clean_append _ _ (clean inputs) (suffix_clean inputs k tail)⟩
termination_by structural p _ => p

theorem arguments (base : binderFree sites) (path : List Nat) (i : Nat) : ∀ ps : List Pattern, binderFreeList ps →
    (frame sites).arguments port seed path 0 i ps = some (ps.map (applyBindings seed)) ∧
    (Canonical.Values seed → Clean (ps.map (applyBindings seed)))
  | [],_ => ⟨rfl,by simp [Clean]⟩
  | p :: ps,h => by
    obtain ⟨m,n⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨sent,clean⟩ := argument base (path ++ [i]) p m
    obtain ⟨rest,cs⟩ := arguments base path (i+1) ps n
    rw [Frame.arguments,sent,rest,List.map_cons]
    exact ⟨rfl,fun inputs => by simpa [Clean] using And.intro (clean inputs) (cs inputs)⟩
termination_by structural ps _ => ps
end

include base in
theorem request (ps : List Pattern) (free : binderFreeList ps) :
    (frame sites).offer seed port ps = some (ps.map (applyBindings seed)) ∧
    (Canonical.Values seed → Clean (ps.map (applyBindings seed))) := by
  induction ps generalizing port with
  | nil => exact ⟨rfl,by simp [Clean]⟩
  | cons p ps ih =>
    obtain ⟨m,n⟩ := Bool.and_eq_true_iff.mp free
    obtain ⟨sent,clean⟩ := argument port base [] p m
    obtain ⟨rest,cs⟩ := ih (port+1) n
    rw [Frame.offer]
    change (do let v ← (frame sites).instantiate port seed [] 0 p
               let vs ← (frame sites).offer seed (port + 1) ps
               pure (v::vs)) = _ ∧ _
    rw [sent,rest,List.map_cons]
    exact ⟨rfl,fun inputs => by simpa [Clean] using And.intro (clean inputs) (cs inputs)⟩

#print axioms request

/-- Columns already supplied by the caller are repeated verbatim. The
last column describes what to recover. Rigid shared variables may be
compared inside that field while new variables retain their displays. -/
inductive Echoed (seed : Bindings) : List Pattern → List Pattern → Prop
  | result {p t : Pattern} : (∀ x, p ≠ .fvar x) → binderFree p →
      p.freeFvarNames.Nodup → Rigid seed p.freeFvarNames → Echoed seed [p] [t]
  | input {x : String} {v : Pattern} {ps ts} :
      seed.lookup x = some v → Echoed seed ps ts → Echoed seed (.fvar x :: ps) (v :: ts)

theorem Echoed.compare {ps ts : List Pattern} (root : binderFree sites)
    (echo : Echoed seed ps ts) :
    ∀ out, out ∈ (frame sites).readFields seed port ps ts ↔ out ∈ matchRelationArgs seed ps ts := by
  induction echo generalizing port with
  | @result p t node free linear rigid =>
    have here : Same seed ((frame sites).receive seed port p t) (matchRelationArgument seed p t) := by
      have same : Same seed
          (matchPatternReading Frame.agrees ((frame sites).compareAt seed port) [] 0 p t)
          (matchPattern p t) := by
        rw [(LinearReading.term Frame.agrees (· == ·) _ [] 0 p t linear).agree,
          ← matchPatternReading_identity [] 0]
        exact term port root [] p t free (.inr rigid)
      cases p <;> try exact same
      exact False.elim (node _ rfl)
    intro out
    rw [Frame.readFields,matchRelationArgs,List.mem_flatMap,List.mem_flatMap]
    apply exists_congr
    intro bs
    cases joined : mergeBindings seed bs with
    | none => simp
    | some next => simp only [here bs (fits_of_merge joined),Frame.readFields,matchRelationArgs]
  | @input x v ps ts held _ ih =>
    intro out
    have empty : mergeBindings seed [] = some seed := rfl
    simp only [Frame.readFields,RootQueries.receive root,RootQueries.field,Inputs.equality,
      Frame.agrees,held,BEq.rfl,ite_true,matchRelationArgs,matchRelationArgument,
      List.flatMap_cons,List.flatMap_nil,List.append_nil, empty,List.mem_filterMap, ih (port+1)]

/-- A provider with an input prefix and one structured result can be
read without testing unrelated names in the returned values. -/
theorem echoed_query {l : LanguageDef.Source} {env : RelationEnv} {n : String} {ps : List Pattern}
    (root : binderFree sites) (free : binderFreeList ps)
    (echo : ∀ ts ∈ builtinRelationTuples l n (ps.map (applyBindings seed)) ++
        env.tuples n (ps.map (applyBindings seed)), Echoed seed ps ts)
    (i : Inputs) (out : Bindings) :
    out ∈ Guard.observe (i.scope (frame sites)) env l seed (.relationQuery n ps) ↔
      out ∈ relationQueryStep env l seed n ps := by
  cases i with
  | literal => rfl
  | schematic =>
    have sent := (request (seed := seed) 0 root ps free).1
    simp only [Guard.read_query,Guard.query,Guard.provided,Guard.offer,Inputs.scope,sent,
      Guard.accept,relationQueryStep,List.mem_flatMap,List.mem_filterMap]
    exact exists_congr fun ts => and_congr_right fun m =>
      exists_congr fun bs => and_congr_left fun _ => Echoed.compare 0 root (echo ts m) bs

#print axioms echoed_query


/-- Only services requested by the rules can contribute binder names. -/
def ClosedAt (env : RelationEnv) (relation : String) : Prop :=
  ∀ args, Clean args → ∀ tuple ∈ env.tuples relation args, Clean tuple

def Closed (env : RelationEnv) : Prop := ∀ relation, ClosedAt env relation

theorem builtin {l : LanguageDef.Source} {n : String} {args tuple : List Pattern} (clean : Clean args)
    (answer : tuple ∈ builtinRelationTuples l n args) : Clean tuple := by
  unfold builtinRelationTuples at answer
  split at answer
  · rcases List.mem_cons.mp answer with rfl | m
    · simp [Clean] at clean ⊢
      exact clean.1
    · obtain rfl := List.mem_singleton.mp m
      simp [Clean] at clean ⊢
      exact clean.2
  · contradiction

variable {env : RelationEnv} {l : LanguageDef.Source} {i j : Inputs}

theorem query {n : String} {ps : List Pattern}
    (service : ClosedAt env n) (ok : Canonical.Values seed) (root : binderFree sites)
    (free : binderFreeList ps)
    (value : b ∈ Guard.observe (i.scope (frame sites)) env l seed (.relationQuery n ps)) :
    b ∈ Guard.observe (j.scope (frame sites)) env l seed (.relationQuery n ps) ∧ Canonical.Values b := by
  obtain ⟨sent,cleanOf⟩ := request (seed := seed) 0 root ps free
  have clean := cleanOf ok
  let asked := ps.map (applyBindings seed)
  have read (k : Inputs) :
      Guard.provided (k.scope (frame sites)) env l seed n ps =
        builtinRelationTuples l n asked ++ env.tuples n asked := by
    have given : Guard.offer (k.scope (frame sites)) seed ps = some asked := by
      cases k
      · rfl
      · exact sent
    simp only [Guard.provided,given]
  rw [Guard.read_query,Guard.query,read] at value
  obtain ⟨tuple,m,ext,a,h⟩ := by
    simpa only [List.mem_flatMap,List.mem_filterMap] using value
  have canon : Clean tuple := (List.mem_append.mp m).elim (builtin clean) (service _ clean _)
  have eq (k : Inputs) : ext ∈ Guard.accept (k.scope (frame sites)) seed ps tuple ↔
      ext ∈ matchRelationArgs seed ps tuple := by
    cases k
    · exact Iff.rfl
    · exact (fields ok root 0 ps tuple free canon).1 _
  constructor
  · rw [Guard.read_query,Guard.query,read]
    exact List.mem_flatMap.mpr ⟨tuple,m,List.mem_filterMap.mpr ⟨ext,(eq j).mpr ((eq i).mp a),h⟩⟩
  · exact (Canonical.merge ok ((fields ok root 0 ps tuple free canon).2 ext ((eq i).mp a))).2 b h

def allowed : Premise → Bool
  | .relationQuery _ ps => binderFreeList ps
  | _ => false

def checkedRule (r : RewriteRule) : Bool :=
  r.bindings.isNone && leftByCapture r && binderFree (captureSites r) && r.premises.all allowed

def checked (l : LanguageDef.Source) := l.rewrites.all checkedRule

/-- Binder-free queries add only binder-free sites. -/
theorem checkedRule_of_queries {r : RewriteRule} (raw : r.bindings = none) (left : binderFree r.left)
    (queries : r.premises.all allowed) : checkedRule r := by
  have append (a b : List Pattern) (p : binderFreeList a) (q : binderFreeList b) :
      binderFreeList (a ++ b) = true := by
    induction a with
    | nil => exact q
    | cons h t ih =>
      obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp p
      simp only [List.cons_append,binderFreeList,first,ih rest,Bool.and_self]
  have sites : ∀ (ps : List Premise) (seen : List Pattern), ps.all allowed → binderFreeList seen →
      binderFreeList (ps.foldl (fun xs p => xs ++ premiseSites xs p) seen) = true := by
    intro ps
    induction ps with
    | nil => exact fun _ _ h => h
    | cons p ps ih =>
      intro seen all h
      obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp all
      apply ih _ rest
      apply append _ _ h
      cases p <;> first | exact first | cases first
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨by simp [raw],leftByCapture_of_binderFree raw left⟩,
    sites _ [r.left] queries (by simp [binderFreeList,left])⟩,queries⟩

theorem premises {ps : List Premise} {ws : List Witness}
    (service : ∀ n args, Premise.relationQuery n args ∈ ps → ClosedAt env n)
    (ok : Canonical.Values seed) (root : binderFree sites)
    (queries : ps.all allowed)
    (evidence : i.PremisesValid env l (frame sites) seed ps ws b) :
    j.PremisesValid env l (frame sites) seed ps ws b := by
  induction ps generalizing seed ws with
  | nil => cases evidence; exact .nil _
  | cons p ps ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp queries
    cases p <;> try cases head
    cases evidence with
    | cons h more =>
      cases h with
      | step ends => cases ends
      | base kind member =>
        have next (m : Inputs) : m.next (frame sites) = frame sites := by cases m <;> rfl
        rw [next] at more
        obtain ⟨reply,values⟩ := query (j := j) (service _ _ List.mem_cons_self) ok root head member
        refine .cons (.base kind reply) ?_
        rw [next]
        exact ih (fun n args h => service n args (List.mem_cons_of_mem _ h)) values tail more

/-- Each query sees the assignment extended by its predecessors. The
shape of later replies is required only on reachable assignments. -/
inductive Replies (env : RelationEnv) (l : LanguageDef.Source) : Bindings → List Premise → Prop
  | nil {bs} : Replies env l bs []
  | query {bs : Bindings} {n : String} {ps : List Pattern} {rest : List Premise} :
      (∀ ts ∈ builtinRelationTuples l n (ps.map (applyBindings bs)) ++ env.tuples n (ps.map (applyBindings bs)),
        Echoed bs ps ts) →
      (∀ next ∈ relationQueryStep env l bs n ps, Replies env l next rest) →
      Replies env l bs (.relationQuery n ps :: rest)

theorem Replies.transfer {ps : List Premise} {ws : List Witness}
    (root : binderFree sites) (all : ps.all allowed) (safe : Replies env l seed ps)
    (evidence : i.PremisesValid env l (frame sites) seed ps ws b) :
    j.PremisesValid env l (frame sites) seed ps ws b := by
  induction safe generalizing ws with
  | nil => cases evidence; exact .nil _
  | @query bs n ps _ echo _ ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp all
    cases evidence with
    | cons h more =>
      cases h with
      | step ends => cases ends
      | base kind member =>
        have next (m : Inputs) : m.next (frame sites) = frame sites := by cases m <;> rfl
        rw [next] at more
        have answer := (echoed_query root head echo i _).mp member
        exact .cons (.base kind ((echoed_query root head echo j _).mpr answer))
          (by rw [next]; exact ih _ answer tail more)

theorem localAgreement {r : RewriteRule} {s : Pattern} (check : checkedRule r)
    (test : s.hasCanonicalBinderMetadata ∨ r.left.freeFvarNames.Nodup)
    (transfer : ∀ {initial final : Bindings} {ws : List Witness}, initial ∈ matchPattern r.left s →
      binderFree (captureSites r) → r.premises.all allowed →
      i.PremisesValid env l (frame (captureSites r)) initial r.premises ws final →
      j.PremisesValid env l (frame (captureSites r)) initial r.premises ws final) :
    LinearCongruence.LocalAgreement env l r s i j := by
  simp only [checkedRule,Bool.and_eq_true,Option.isNone_iff_eq_none] at check
  obtain ⟨⟨⟨raw,plain⟩,root⟩,qs⟩ := check
  have only (p : Premise) (h : allowed p) : Inputs.inputSites p = [] := by
    cases p <;> first | rfl | cases h
  have places := RootQueries.sites_of_inputs only raw qs
  have start := RootQueries.start_of_inputs only raw qs
  intro initial final ws hit ps
  have eq := MatchedOccurrences.identical (s := s) (r := r) (.inr plain) test
  rw [eq] at hit
  rw [start] at ps
  refine ⟨by rwa [eq],?_,?_⟩
  · rw [start]
    exact transfer ((matchRule_eq_matchPattern plain s) ▸ hit) root qs ps
  · cases i <;> cases j <;> simp [ruleReduct?,raw,places]

theorem Replies.agreement {r : RewriteRule} {s : Pattern} (check : checkedRule r)
    (linear : r.left.freeFvarNames.Nodup)
    (safe : ∀ bs ∈ matchPattern r.left s, Replies env l bs r.premises) :
    LinearCongruence.LocalAgreement env l r s i j :=
  localAgreement check (.inr linear) fun hit root all => transfer root all (safe _ hit)

theorem reading_on {s : Pattern} (rules : checked l)
    (service : ∀ r ∈ l.rewrites, ∀ n args, Premise.relationQuery n args ∈ r.premises → ClosedAt env n)
    (source : s.hasCanonicalBinderMetadata) : LocalReading env l s := by
  intro r m k q
  exact localAgreement (List.all_eq_true.mp rules r m) (.inl source)
    fun hit root all => premises (service r m) (capture source hit) root all

theorem reading {s : Pattern} (rules : checked l) (service : Closed env)
    (source : s.hasCanonicalBinderMetadata) : LocalReading env l s :=
  reading_on rules (fun _ _ n _ _ => service n) source

#print axioms reading_on

#print axioms Replies.agreement
#print axioms reading

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.StructuredQueries
