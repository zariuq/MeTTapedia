module

public import Mettapedia.SetTheory.Hyperuniverse.PlanTower

/-!
# Union and intersection of symbolic positive sets

Ordinary union flattens the descriptions of named members, except
that a single cone already contains the universal point. Intersection
retains the named members admitted by the other side and distributes
the two systems of demands. No complements are used.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.PositivePlans

variable {P : Type} {k : Basis P} {v : P → N}

def top : Plan P := ⟨[],[⟨false,[]⟩]⟩

def join (a b : Plan P) : Plan P :=
  ⟨a.singles ++ b.singles,a.cones ++ b.cones⟩

def Cone.combine (a b : Cone P) : Cone P :=
  ⟨a.loop || b.loop,a.terms ++ b.terms⟩

def meet (k : Table P) (a b : Plan P) : Plan P :=
  ⟨a.singles.filter (test k b) ++ b.singles.filter (test k a),
    a.cones.flatMap fun r => b.cones.map r.combine⟩

theorem mem_top (v : P → N) (x : N) : member x (denote v top) := by
  simp [mem_denote,Accepts,Meets,top]

theorem mem_join (v : P → N) (a b : Plan P) (x : N) :
    member x (denote v (join a b)) ↔ member x (denote v a) ∨ member x (denote v b) := by
  simp only [mem_denote,Accepts,join,List.mem_append]
  grind

theorem meets_both (v : P → N) (r s : Cone P) (x : N) :
    Meets v (r.combine s) x ↔ Meets v r x ∧ Meets v s x := by
  simp only [Meets,Cone.combine,Bool.or_eq_true,List.mem_append]
  grind

theorem mem_meet {t : Table P} (h : Exact t v) (a b : Plan P) (x : N) :
    member x (denote v (meet t a b)) ↔ member x (denote v a) ∧ member x (denote v b) := by
  simp only [mem_denote]
  constructor
  · rintro (⟨p,hp,rfl⟩|⟨s,hs,hit⟩)
    · simp only [meet,List.mem_append,List.mem_filter,test_iff h] at hp
      exact hp.elim (fun l => ⟨Or.inl ⟨p,l.1,rfl⟩,l.2⟩) (fun r => ⟨r.2,Or.inl ⟨p,r.1,rfl⟩⟩)
    · obtain ⟨r,hr,inPair⟩ := List.mem_flatMap.mp hs
      obtain ⟨s,hb,rfl⟩ := List.mem_map.mp inPair
      obtain ⟨l,u⟩ := (meets_both ..).mp hit
      exact ⟨Or.inr ⟨r,hr,l⟩,Or.inr ⟨s,hb,u⟩⟩
  · rintro ⟨left,right⟩
    rcases left with ⟨p,hp,rfl⟩ | ⟨r,hr,l⟩
    · exact Or.inl ⟨p,List.mem_append_left _ (List.mem_filter.mpr
        ⟨hp,(test_iff h ..).mpr right⟩),rfl⟩
    rcases right with ⟨p,hp,rfl⟩ | ⟨s,hs,u⟩
    · exact Or.inl ⟨p,List.mem_append_right _ (List.mem_filter.mpr
        ⟨hp,(test_iff h ..).mpr (Or.inr ⟨r,hr,l⟩)⟩),rfl⟩
    exact Or.inr ⟨_,List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨s,hs,rfl⟩⟩,
      (meets_both ..).mpr ⟨l,u⟩⟩

def spread (k : Basis P) (ps : List P) : Plan P :=
  ⟨ps.flatMap (fun p => (k.expand p).singles),ps.flatMap (fun p => (k.expand p).cones)⟩

def flatten (k : Basis P) (s : Plan P) : Plan P :=
  match s.cones with
  | [] => spread k s.singles
  | _ :: _ => top

theorem mem_spread (h : Correct k v) (ps : List P) (x : N) :
    member x (denote v (spread k ps)) ↔ ∃ p ∈ ps, member x (v p) := by
  induction ps with
  | nil => simp [mem_denote,Accepts,spread]
  | cons p ps ih =>
    change member x (denote v (join (k.expand p) (spread k ps))) ↔ _
    rw [mem_join,h.expand,ih]
    simp

theorem mem_flatten (h : Correct k v) (s : Plan P) (x : N) :
    member x (denote v (flatten k s)) ↔ ∃ y, member y (denote v s) ∧ member x y := by
  cases s with
  | mk ps cs =>
    cases cs with
    | nil =>
      rw [flatten,mem_spread h]
      simp only [mem_denote,Accepts,List.not_mem_nil,false_and,exists_false,or_false]
      exact ⟨fun ⟨p,hp,yes⟩ => ⟨_,⟨p,hp,rfl⟩,yes⟩,
        fun ⟨_,⟨p,hp,e⟩,yes⟩ => ⟨p,hp,e.symm ▸ yes⟩⟩
    | cons r rs =>
      refine iff_of_true (mem_top v x) ⟨univSet,?_,member_univ x⟩
      exact (mem_denote ..).mpr (Or.inr ⟨r,List.mem_cons_self,
        fun _ => member_univ_self,fun _ _ => member_univ _⟩)

end Mettapedia.SetTheory.Hyperuniverse.PositivePlans
