module

public import Mettapedia.GSLT.Compilation.Correctness.PresentedDiagrams

/-!
# Searching finite pieces of a filtered presentation

A rank supplies a word at each origin and an independent path of
equational replacements at each requested generator. The tip is computed
from the first origin. This works even when no listing of all objects or
decision procedure for equality of arrows is available.

A finite observation uses one common rank for its legs and its
commutations. A failure at that rank excludes just that candidate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.GSLT.Scope.DisparitySearch
  (diagonal exists_diagonal_eq listOfRank exists_listOfRank_eq)
open ConeExecution (words words_surjective)
open ListedRepresentatives (ranks ranks_onto)

universe u v w

def editAt (n : Nat) : Edit :=
  let (law,context) := diagonal n
  let (pre,post) := diagonal context
  (law,listOfRank pre,listOfRank post)

def scriptAt (n : Nat) : List Edit := (listOfRank n).map editAt

theorem edit_surjective : Function.Surjective editAt := by
  rintro ⟨law,pre,post⟩
  obtain ⟨a,hp⟩ := exists_listOfRank_eq pre
  obtain ⟨b,hq⟩ := exists_listOfRank_eq post
  obtain ⟨c,hc⟩ := exists_diagonal_eq a b
  obtain ⟨n,h⟩ := exists_diagonal_eq law c
  exact ⟨n,by simp [editAt,h,hc,hp,hq]⟩

theorem script_surjective : Function.Surjective scriptAt := by
  intro edits
  obtain ⟨xs,h⟩ : ∃ xs : List Nat, xs.map editAt = edits := by
    induction edits with
    | nil => exact ⟨[],rfl⟩
    | cons e _ ih =>
      obtain ⟨x,hx⟩ := edit_surjective e
      obtain ⟨xs,he⟩ := ih
      exact ⟨x::xs,by simp [hx,he]⟩
  obtain ⟨n,hn⟩ := exists_listOfRank_eq xs
  exact ⟨n,by simp [scriptAt,hn,h]⟩

namespace Presentation

variable {J : Type u} [SmallCategory J] [DecidableEq J] (P : Presentation J)

/-- Every occurrence of a stage shares its word, including isolated
vertices and stages appearing on several edges. -/
def wordAt (origins : List J) (n : Nat) (i : J) : List Nat :=
  if h : i ∈ origins then words origins.length n ⟨origins.idxOf i,List.idxOf_lt_length_of_mem h⟩
  else []

omit [SmallCategory J] in
theorem wordAt_surjective (origins : List J) (w : J → List Nat) :
    ∃ n, ∀ i ∈ origins, wordAt origins n i = w i := by
  obtain ⟨n,h⟩ := words_surjective origins.length (fun j => w (origins.get j))
  refine ⟨n,fun i hi => ?_⟩
  simp only [wordAt,hi,↓reduceDIte,h,List.get_eq_getElem]
  rw [List.getElem_idxOf]

def checkEdge (origins : List J) (w : J → List Nat) (n : Nat) (edits : List Edit) : Bool :=
  match P.arrows n with
  | none => false
  | some d => decide (d.source ∈ origins ∧ d.target ∈ origins ∧
      P.applyEdits d.source edits (n :: w d.target) = some (w d.source))

def checks (origins : List J) (edges : List Nat) (w : J → List Nat) (n : Nat) : Bool :=
  (List.finRange edges.length).all fun j =>
    P.checkEdge origins w (edges.get j) (scriptAt (ranks edges.length n j))

theorem checks_iff (origins : List J) (edges : List Nat) (w : J → List Nat) :
    (∃ n, P.checks origins edges w n = true) ↔
      ∀ e ∈ edges, ∃ d, P.arrows e = some d ∧ d.source ∈ origins ∧ d.target ∈ origins ∧
        ∃ edits, P.applyEdits d.source edits (e :: w d.target) = some (w d.source) := by
  constructor
  · rintro ⟨n,h⟩ e he
    obtain ⟨j,rfl⟩ := List.get_of_mem he
    have read := List.all_eq_true.mp h j (List.mem_finRange j)
    unfold checkEdge at read
    split at read
    · contradiction
    · rename_i d hd
      obtain ⟨s,t,used⟩ := of_decide_eq_true read
      exact ⟨d,hd,s,t,_,used⟩
  · intro covers
    have one (j : Fin edges.length) : ∃ n,
        P.checkEdge origins w (edges.get j) (scriptAt n) = true := by
      obtain ⟨d,hd,s,t,es,done⟩ := covers _ (List.get_mem edges j)
      obtain ⟨n,hn⟩ := script_surjective es
      refine ⟨n,?_⟩
      simp only [checkEdge,hd,hn]
      exact decide_eq_true ⟨s,t,done⟩
    choose selected ok using one
    obtain ⟨n,hn⟩ := ranks_onto _ selected
    exact ⟨n, List.all_eq_true.mpr (fun j _ => by rw [hn]; exact ok j)⟩

/-- Check only the endpoints of the words, before any equality test.
The starting object supplies the candidate endpoint. -/
def routes (origins : List J) (w : J → List Nat) : Option J := do
  let i ← origins.head?
  let path ← P.read i (w i)
  let k := path.1
  if origins.all (fun a => (P.read a (w a)).map Sigma.fst == some k) then some k else none

theorem routes_iff (origins : List J) (ne : origins ≠ []) (w : J → List Nat) (k : J) :
    P.routes origins w = some k ↔
      ∀ i ∈ origins, (P.read i (w i)).map Sigma.fst = some k := by
  cases origins with
  | nil => contradiction
  | cons a xs =>
    cases h : P.read a (w a) with
    | none => simp [routes,h]
    | some y =>
      obtain ⟨z,f⟩ := y
      simp only [routes, List.head?_cons, Option.bind_eq_bind, Option.bind_some, h,
        List.all_cons, Option.map_some, beq_self_eq_true, Bool.true_and]
      simp only [List.all_eq_true,beq_iff_eq,List.forall_mem_cons,h,Option.map_some,Option.some.injEq]
      by_cases eq : z = k
      · subst z; simp
      · split <;> simp [eq]

def select (origins : List J) (edges : List Nat) (rank : Nat) : Option J := do
  let (paths,script) := diagonal rank
  let w := wordAt origins paths
  let k ← P.routes origins w
  if P.checks origins edges w script then some k else none

theorem selected (origins : List J) (edges : List Nat) (rank : Nat) (k : J) :
    P.select origins edges rank = some k ↔
      P.routes origins (wordAt origins (diagonal rank).1) = some k ∧
      P.checks origins edges (wordAt origins (diagonal rank).1) (diagonal rank).2 = true := by
  unfold select
  cases diagonal rank with
  | mk fst snd =>
    cases h : P.routes origins (wordAt origins fst) <;>
      cases q : P.checks origins edges (wordAt origins fst) snd <;> simp [h,q]

/-- Recover the actual arrow from a well-typed word. The type of its
target is determined by the endpoint test. -/
def leg (i k : J) (w : List Nat) (ok : (P.read i w).map Sigma.fst = some k) :
    i ⟶ k :=
  match h : P.read i w with
  | none => by rw [h] at ok; contradiction
  | some ⟨j,f⟩ => f ≫ eqToHom (by simpa only [h,Option.map_some,Option.some.injEq] using ok)

theorem leg_read {i k : J} {w : List Nat} (ok : (P.read i w).map Sigma.fst = some k) :
    P.read i w = some ⟨k,P.leg i k w ok⟩ := by
  unfold leg
  split
  · rename_i h; rw [h] at ok; contradiction
  · rename_i j f h
    have e : j = k := by simpa only [h,Option.map_some,Option.some.injEq] using ok
    subst j
    simpa using h

private theorem agrees {i k : J} {w : List Nat} {f : i ⟶ k}
    (read : P.read i w = some ⟨k,f⟩) (ok : (P.read i w).map Sigma.fst = some k) :
    P.leg i k w ok = f := by
  have eq := Option.some.inj ((P.leg_read ok).symm.trans read)
  exact eq_of_heq (Sigma.mk.inj eq).2

/-- A nonempty support determines a tip by its first member. -/
def visit (origins : List J) (ne : origins ≠ []) (edges : List Nat) (rank : Nat) :
    Option (Σ k : J, ∀ i ∈ origins.toFinset, i ⟶ k) :=
  match h : P.select origins edges rank with
  | none => none
  | some k =>
    let ok := (P.selected _ _ _ _).mp h
    let hw := (P.routes_iff origins ne _ k).mp ok.1
    some ⟨k,fun i hi => P.leg i k _ (hw _ (List.mem_toFinset.mp hi))⟩

theorem visit_sound {origins : List J} {ne : origins ≠ []} {edges : List Nat} {rank : Nat}
    {k : J} {r : ∀ i ∈ origins.toFinset, i ⟶ k}
    (found : P.visit origins ne edges rank = some ⟨k,r⟩) :
    P.Inside origins.toFinset edges ∧
      P.Certified origins.toFinset edges k (wordAt origins (diagonal rank).1) r := by
  unfold visit at found
  split at found
  · contradiction
  · rename_i j h
    cases (Option.some.inj found)
    have ok := (P.selected _ _ _ _).mp h
    have cert := (P.checks_iff _ _ _).mp ⟨_,ok.2⟩
    refine ⟨?_,fun i hi => P.leg_read _,?_⟩
    · intro n hn
      obtain ⟨e,he,s,t,_⟩ := cert n hn
      exact ⟨e,he,List.mem_toFinset.mpr s,List.mem_toFinset.mpr t⟩
    · intro n hn e he
      obtain ⟨d,hd,_,_,proof,use⟩ := cert n hn
      obtain rfl := Option.some.inj (hd.symm.trans he)
      exact ⟨Encodable.encode proof,by simp [tryRank,use]⟩

theorem visit_complete {origins : List J} (ne : origins ≠ []) {edges : List Nat}
    (good : P.Inside origins.toFinset edges) {k : J} {w : J → List Nat}
    {r : ∀ i ∈ origins.toFinset, i ⟶ k}
    (cert : P.Certified origins.toFinset edges k w r) :
    ∃ rank, P.visit origins ne edges rank = some ⟨k,r⟩ := by
  obtain ⟨n,hw⟩ := wordAt_surjective origins w
  have route (i : J) (hi : i ∈ origins.toFinset) :
      P.read i (wordAt origins n i) = some ⟨k,r i hi⟩ := by
    rw [hw _ (List.mem_toFinset.mp hi)]
    exact cert.1 i hi
  have seen : P.routes origins (wordAt origins n) = some k := by
    apply (P.routes_iff _ ne _ _).mpr
    intro i hi
    rw [route i (List.mem_toFinset.mpr hi)]
    rfl
  obtain ⟨m,works⟩ : ∃ m, P.checks origins edges (wordAt origins n) m = true := by
    apply (P.checks_iff _ _ _).mpr
    intro i hi
    obtain ⟨d,hd,s,t⟩ := good i hi
    obtain ⟨v,hv⟩ := cert.2 i hi d hd
    obtain ⟨proof,_,use⟩ := Option.bind_eq_some_iff.mp hv
    have hs := List.mem_toFinset.mp s
    have ht := List.mem_toFinset.mp t
    exact ⟨_,hd,hs,ht,proof,by rw [hw _ ht,hw _ hs]; exact use⟩
  obtain ⟨rank,eq⟩ := exists_diagonal_eq n m
  have selected : P.select origins edges rank = some k :=
    (P.selected _ _ _ _).mpr (by rw [eq]; exact ⟨seen,works⟩)
  refine ⟨rank,?_⟩
  unfold visit
  split
  · rename_i h; rw [selected] at h; contradiction
  · rename_i j h
    obtain rfl := Option.some.inj (h.symm.trans selected)
    congr 2
    funext a ha
    apply P.agrees
    rw [eq]
    exact route a ha

/-- Enumerating products of words and edit scripts exactly covers the
finite commuting cones. The reverse implication uses the explicit
equation witnesses, without deciding equality of morphisms. -/
theorem visit_iff (origins : List J) (ne : origins ≠ []) (edges : List Nat)
    (k : J) (r : ∀ i ∈ origins.toFinset, i ⟶ k) :
    (∃ n, P.visit origins ne edges n = some ⟨k,r⟩) ↔
      P.Inside origins.toFinset edges ∧ ∃ w, P.Certified origins.toFinset edges k w r := by
  constructor
  · rintro ⟨n,seen⟩
    obtain ⟨inside,checked⟩ := P.visit_sound seen
    exact ⟨inside,_,checked⟩
  · rintro ⟨inside,w,checked⟩
    exact P.visit_complete ne inside checked

#print axioms visit_iff

/-- Filteredness expressed by termination of the positive search for each
requested finite cone. No search for all stages at once is asserted. -/
theorem filtered_search (free : P.Free) :
    IsFiltered (Quotient P.relation) ↔
      Nonempty J ∧ ∀ (origins : List J) (ne : origins ≠ []) (edges : List Nat),
        P.Inside origins.toFinset edges → ∃ n, (P.visit origins ne edges n).isSome := by
  rw [P.filtered_iff free]
  constructor
  · intro cert
    obtain ⟨obj,_⟩ := cert ∅ [] (by simp [Inside])
    refine ⟨⟨obj⟩,fun origins ne edges good => ?_⟩
    obtain ⟨k,w,legs,squares⟩ := cert _ _ good
    choose arrows ok using legs
    obtain ⟨n,h⟩ := P.visit_complete ne good (k := k) (w := w) (r := arrows) ⟨ok,squares⟩
    exact ⟨n,Option.isSome_of_eq_some h⟩
  · rintro ⟨⟨seed⟩,all⟩ S edges good
    by_cases empty : S = ∅
    · subst S
      have empty : edges = [] := by
        cases edges with
        | nil => rfl
        | cons i rest =>
          obtain ⟨_,_,falseAt,_⟩ := good i List.mem_cons_self
          exact (Finset.notMem_empty _ falseAt).elim
      subst edges
      exact ⟨seed,fun _ => [],by simp,by simp⟩
    · obtain ⟨n,h⟩ := all S.toList (by simpa) edges (by simpa using good)
      obtain ⟨⟨k,r⟩,eq⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨_,w,read,squares⟩ := (P.visit_iff _ _ _ k r).mp ⟨n,eq⟩
      exact ⟨k,w,fun i hi => ⟨r i (by simpa),read _ _⟩,squares⟩

/-- Each attempt uses a single candidate and one amount of local search.
The diagonal retries each candidate with arbitrarily large allowances. -/
def search (origins : List J) (ne : origins ≠ []) (edges : List Nat)
    (test : (k : J) → (∀ i ∈ origins.toFinset, i ⟶ k) → Nat → Bool)
    (rank : Nat) : Bool :=
  let (n,d) := diagonal rank
  (P.visit origins ne edges n).any (fun ⟨k,r⟩ => test k r d)

theorem search_iff (origins : List J) (ne : origins ≠ []) (edges : List Nat)
    (test : (k : J) → (∀ i ∈ origins.toFinset, i ⟶ k) → Nat → Bool) :
    (∃ n, P.search origins ne edges test n = true) ↔
      P.Inside origins.toFinset edges ∧
        ∃ k w r, P.Certified origins.toFinset edges k w r ∧ ∃ d, test k r d = true := by
  constructor
  · rintro ⟨n,h⟩
    unfold search at h
    cases visited : P.visit origins ne edges (diagonal n).1 with
    | none => simp [visited] at h
    | some c =>
      obtain ⟨k,r⟩ := c
      obtain ⟨inside,w,cert⟩ := (P.visit_iff _ _ _ _ _).mp ⟨_,visited⟩
      exact ⟨inside,k,w,r,cert,(diagonal n).2,by simpa [visited] using h⟩
  · rintro ⟨inside,k,w,r,cert,d,ok⟩
    obtain ⟨rank,found⟩ := P.visit_complete ne inside cert
    obtain ⟨n,pair⟩ := exists_diagonal_eq rank d
    exact ⟨n,by simp [search,pair,found,ok]⟩

#print axioms filtered_search
#print axioms search_iff

end Presentation
end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes
