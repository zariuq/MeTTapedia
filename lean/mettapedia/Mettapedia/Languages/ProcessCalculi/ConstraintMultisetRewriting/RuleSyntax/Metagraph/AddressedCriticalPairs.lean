module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckInterchange
public import Mettapedia.Logic.Relation.Normalization

/-! # Critical overlaps of literal rules at permitted parts
For finite ground rules on immutable ordered constructors, every interfering
pair is already visible at the left side of one rule. Another rule may
match there or anywhere the constructor's replacement map allows below it.
The other local peaks are siblings or lifts of smaller peaks. This does
not hold for a sibling-sensitive guard or an observable shared-node update. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedCriticalPairs
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open KolmogorovComplexity (BinString)
open RulePositions Relation
local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

abbrev Rule := Tree × Tree
abbrev Map := BinString → Nat → Bool
abbrev At (mu : Map) (rs : List Rule) := ContextStep (replacementMap mu) (fun a b => (a,b) ∈ rs)
def Step (mu : Map) (rs : List Rule) (a b : Tree) := ∃ p, At mu rs a p b

/-- All the results of a single ground contraction, retaining the chosen
path and rule. Repeated rule declarations or equal sibling occurrences
need not give distinct successor values. -/
def choices (mu : Map) (rs : List Rule) (s : Tree) : List (Path × Rule × Tree) :=
  (addresses (replacementMap mu) s).sort.flatMap fun p =>
    rs.filterMap fun r =>
      if probe (replacementMap mu) s p = some r.1 then
        (replace? s p r.2).map (fun v => (p,r,v))
      else none

theorem choices_exact (mu : Map) (rs : List Rule) (s : Tree) (p : Path) (r : Rule) (v : Tree) :
    (p,r,v) ∈ choices mu rs s ↔ r ∈ rs ∧ probe (replacementMap mu) s p = some r.1 ∧ Edit s p r.2 v := by
  constructor
  · intro hm
    obtain ⟨q,_,h⟩ := List.mem_flatMap.mp hm
    obtain ⟨u,mem,hit⟩ := List.mem_filterMap.mp h
    split at hit
    · obtain ⟨b,hb,e⟩ := Option.map_eq_some_iff.mp hit
      cases e; exact ⟨mem,‹_›,(replace_exact ..).mp hb⟩
    · contradiction
  · rintro ⟨mem,look,edit⟩
    have inRange := (address_exact (replacementMap mu) s p).mpr (by simp [look])
    exact List.mem_flatMap.mpr ⟨p,by simpa using inRange,List.mem_filterMap.mpr
      ⟨r,mem,by simp [look,(replace_exact ..).mpr edit]⟩⟩

def next (mu : Map) (rs : List Rule) (s : Tree) := (choices mu rs s).map fun x => x.2.2

theorem next_exact (mu : Map) (rs : List Rule) (s t : Tree) :
    t ∈ next mu rs s ↔ Step mu rs s t := by
  constructor
  · intro h
    obtain ⟨⟨p,r,z⟩,found,rfl⟩ := List.mem_map.mp h
    obtain ⟨mem,look,edit⟩ := (choices_exact ..).mp found
    exact ⟨p,(context_exact ..).mpr ⟨_,_,look,mem,edit⟩⟩
  · rintro ⟨p,step⟩
    obtain ⟨a,b,look,mem,edit⟩ := (context_exact ..).mp step
    exact List.mem_map.mpr ⟨(p,(a,b),t),(choices_exact ..).mpr ⟨mem,look,edit⟩,rfl⟩

private theorem lift_run {mu : Map} {rs : List Rule} {tag : BinString} {i : Nat} {xs : List Tree}
    (lt : i < xs.length) (ok : mu tag i = true) {a b : Tree} (h : ReflTransGen (Step mu rs) a b) :
    ReflTransGen (Step mu rs) (.node tag (xs.set i a)) (.node tag (xs.set i b)) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨p,step⟩ := step
    exact ih.tail ⟨i::p,by simpa only [List.set_set] using
      (ContextStep.child (i := i) (xs := xs.set i _) (List.getElem?_set_self lt) ok step)⟩

abbrev Together (mu : Map) (rs : List Rule) := Join (ReflTransGen (Step mu rs))

/-- The critical pairs include same-site alternative rules, not just
proper inner overlaps. Ground right sides are compared by reachability;
there is no premise that arbitrary larger peaks already agree. -/
theorem local_of_critical {mu : Map} {rs : List Rule}
    (critical : ∀ r ∈ rs, ∀ b ∈ next mu rs r.1, Together mu rs r.2 b)
    {s x y : Tree} {p q : Path} (left : At mu rs s p x) (right : At mu rs s q y) : Together mu rs x y := by
  induction left generalizing q y with
  | root mem => exact critical _ mem _ ((next_exact ..).mpr ⟨q,right⟩)
  | @child xs i a tag p b get ok sub ih =>
    cases right with
    | root mem =>
      obtain ⟨t,xt,yt⟩ := critical _ mem _ ((next_exact ..).mpr ⟨_,.child get ok sub⟩)
      exact ⟨t,yt,xt⟩
    | @child _ j a' _ q b' get' ok' sub' =>
      by_cases e : i = j
      · subst j
        obtain rfl := Option.some.inj (get.symm.trans get')
        obtain ⟨t,l,r⟩ := ih sub'
        have lt := (List.getElem?_eq_some_iff.mp get).choose
        exact ⟨_,lift_run (xs := xs) lt ok l,lift_run (xs := xs) lt ok r⟩
      · refine ⟨.node tag ((xs.set i b).set j b'),.single ⟨j::q,.child (by rwa [List.getElem?_set_ne e]) ok' sub'⟩,
          .single ⟨i::p,?_⟩⟩
        rw [List.set_comm _ _ e]; exact .child (by rwa [List.getElem?_set_ne (Ne.symm e)]) ok sub

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedCriticalPairs
