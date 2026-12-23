module

public import Mettapedia.GSLT.Causality.ResourceBasis
public import Mettapedia.GSLT.Causality.OrderedRequests

/-!
# An observer retaining the answer and remaining resources

At a fixed answer, a computation consuming a different multiset
cannot cover a demand, even if it reads less. Persistent reads
compare by inclusion. The criterion refers to possible outcomes,
not to the number or identity of successful instances.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Causality.ResourceInteraction.WaveDemand

universe u v
variable {R : Type u} {A : Type v}

theorem covers_iff (p q : WaveDemand R) :
    (Request.span p).Covers (Request.span q) ↔
      p.consume = q.consume ∧ p.read ≤ q.read := by
  constructor
  · intro ⟨f,input,out⟩
    change q.consume + q.read = p.consume + p.read + f at input
    change q.read = p.read + f at out
    rw [add_assoc,← out] at input
    exact ⟨(add_right_cancel input).symm,by rw [out]; exact Multiset.le_add_right _ _⟩
  · rintro ⟨same,le⟩
    obtain ⟨f,h⟩ := exists_add_of_le le
    exact ⟨f,by rw [Request.span,Request.span]; simp only [same,h,add_assoc],h⟩

abbrev Offer (R : Type u) (A : Type v) := WaveDemand R × A

def Covers (x y : Offer R A) :=
  x.2 = y.2 ∧ x.1.consume = y.1.consume ∧ x.1.read ≤ y.1.read

def outcome (S : Set (Offer R A)) (M : Multiset R) (a : A) (N : Multiset R) :=
  ∃ x ∈ S, x.2 = a ∧ (Request.span x.1).Runs M N

variable {S T : Set (Offer R A)}

theorem included : (∀ M a N, outcome S M a N → outcome T M a N) ↔
    ∀ x ∈ S, ∃ y ∈ T, Covers y x := by
  constructor
  · intro test x hx
    obtain ⟨y,hy,same,run⟩ :=
      test _ _ _ ⟨x,hx,rfl,(Request.span x.1).self⟩
    exact ⟨y,hy,same,(covers_iff y.1 x.1).mp run⟩
  · rintro pass M a N ⟨x,hx,rfl,run⟩
    obtain ⟨y,hy,answer,cover⟩ := pass x hx
    exact ⟨y,hy,answer,((covers_iff _ _).mpr cover).run run⟩

theorem Covers.refl (x : Offer R A) : Covers x x := ⟨rfl,rfl,le_rfl⟩

theorem Covers.trans {x y z : Offer R A} (xy : Covers x y) (yz : Covers y z) : Covers x z :=
  ⟨xy.1.trans yz.1,xy.2.1.trans yz.2.1,xy.2.2.trans yz.2.2⟩

theorem Covers.antisymm {x y : Offer R A} (xy : Covers x y) (yx : Covers y x) : x = y :=
  Prod.ext (WaveDemand.ext xy.2.1 (le_antisymm xy.2.2 yx.2.2)) xy.1

variable [DecidableEq R] [DecidableEq A]

instance (x y : Offer R A) : Decidable (Covers x y) := by
  unfold Covers
  infer_instance

def insert (x : Offer R A) (xs : List (Offer R A)) :=
  if ∃ y ∈ xs, Covers y x then xs else x :: xs.filter (fun y => !decide (Covers x y))

def minimize (xs : List (Offer R A)) := xs.foldl (fun keep x => insert x keep) []

theorem insert_le (x : Offer R A) (xs : List (Offer R A)) :
    insert x xs ⊆ x :: xs := by
  intro y h
  unfold insert at h
  split at h
  · exact .tail _ h
  · rcases List.mem_cons.mp h with rfl|u
    · exact .head _
    · exact .tail _ (List.mem_filter.mp u).1

theorem insert_covers (x : Offer R A) (xs : List (Offer R A)) :
    ∀ y ∈ x::xs, ∃ z ∈ insert x xs, Covers z y := by
  intro y member
  unfold insert
  split
  · rename_i h
    rcases List.mem_cons.mp member with rfl|u
    · exact h
    · exact ⟨_,u,Covers.refl _⟩
  · by_cases test : Covers x y
    · exact ⟨_,List.mem_cons_self,test⟩
    · have old := (List.mem_cons.mp member).resolve_left (by rintro rfl; exact test (Covers.refl _))
      exact ⟨_,.tail _ (List.mem_filter.mpr ⟨old,by simp [test]⟩),Covers.refl _⟩

def Apart (x y : Offer R A) := ¬ Covers x y ∧ ¬ Covers y x

theorem insert_apart (x : Offer R A) (xs : List (Offer R A)) (h : xs.Pairwise Apart) :
    (insert x xs).Pairwise Apart := by
  unfold insert
  split
  · exact h
  · rename_i missing
    rw [List.pairwise_cons]
    refine ⟨?_,h.filter _⟩
    intro y mem
    obtain ⟨old,flag⟩ := List.mem_filter.mp mem
    exact ⟨by simpa using flag,fun he => missing ⟨y,old,he⟩⟩

theorem scan (rest keep : List (Offer R A)) (h : keep.Pairwise Apart) :
    let out := rest.foldl (fun saved y => insert y saved) keep
    out.Pairwise Apart ∧ out ⊆ keep ++ rest ∧
      ∀ p ∈ keep ++ rest, ∃ q ∈ out, Covers q p := by
  induction rest generalizing keep with
  | nil => exact ⟨h,by simp,fun x mem => ⟨x,by simpa using mem,Covers.refl x⟩⟩
  | cons x xs ih =>
    obtain ⟨dis,sub,cover⟩ := ih _ (insert_apart x keep h)
    refine ⟨dis,?_,?_⟩
    · intro p hp
      rcases List.mem_append.mp (sub hp) with m|m
      · have := insert_le x keep m
        simp only [List.mem_append,List.mem_cons] at this ⊢
        grind
      · exact List.mem_append_right _ (.tail _ m)
    · intro p hp
      by_cases last : p ∈ xs
      · exact cover _ (List.mem_append_right _ last)
      · have has : p ∈ x::keep := by
          simp only [List.mem_append,List.mem_cons] at hp ⊢
          grind
        obtain ⟨y,hy,c⟩ := insert_covers x keep p has
        obtain ⟨z,hz,d⟩ := cover y (List.mem_append_left _ hy)
        exact ⟨z,hz,d.trans c⟩

theorem compressed (xs : List (Offer R A)) :
    (minimize xs).Pairwise Apart ∧ minimize xs ⊆ xs ∧
      ∀ p ∈ xs, ∃ q ∈ minimize xs, Covers q p := by
  simpa only [minimize,List.nil_append] using scan xs [] .nil

theorem preserves (xs : List (Offer R A)) :
    outcome {x | x ∈ minimize xs} = outcome {x | x ∈ xs} := by
  obtain ⟨_,sub,cover⟩ := compressed xs
  funext M a N
  exact propext ⟨fun ⟨p,h,run⟩ => ⟨p,sub h,run⟩,
    included.mpr cover _ _ _⟩

theorem indispensable (xs : List (Offer R A)) (h : outcome {x | x ∈ xs} = outcome T) :
    ∀ x ∈ minimize xs, x ∈ T := by
  have eq := (preserves xs).trans h
  have LR := (included (S := {x | x ∈ minimize xs}) (T := T)).mp (by rw [eq]; simp)
  have RL := (included (S := T) (T := {x | x ∈ minimize xs})).mp (by rw [eq]; simp)
  intro x hx
  obtain ⟨y,hy,q⟩ := LR x hx
  obtain ⟨z,hz,r⟩ := RL y hy
  have same : z = x := by
    by_contra ne
    let _ : Std.Symm (Apart (R := R) (A := A)) := ⟨fun _ _ h => h.symm⟩
    have sep := (compressed xs).1.set_pairwise hz hx ne
    exact sep.1 (r.trans q)
  subst z
  exact q.antisymm r ▸ hy

end Mettapedia.GSLT.Causality.ResourceInteraction.WaveDemand
