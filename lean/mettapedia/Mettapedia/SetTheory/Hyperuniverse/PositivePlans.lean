module

public import Mettapedia.SetTheory.Hyperuniverse.PointTests

/-!
# Finite plans for possibly infinite sets

A plan is a finite union of singletons and cones. Each cone requires
certain named members, and may require the candidate to be a member
of itself. Parameters are arbitrary points, not necessarily different,
isolated, or finitely presented. These sets are closed in the compact
model. Inclusion is decidable given just the equality and membership
tables of the parameters. Neither table records syntactic identity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.PositivePlans

open Set

variable {P : Type}

structure Cone (P : Type) where
  loop : Bool
  terms : List P

structure Plan (P : Type) where
  singles : List P
  cones : List (Cone P)

def Meets (v : P → N) (r : Cone P) (x : N) : Prop :=
  (r.loop = true → member x x) ∧ ∀ p ∈ r.terms, member (v p) x

def Accepts (v : P → N) (s : Plan P) (x : N) : Prop :=
  (∃ p ∈ s.singles, v p = x) ∨ ∃ r ∈ s.cones, Meets v r x

theorem closed_meets (v : P → N) (r : Cone P) : IsClosed {x | Meets v r x} := by
  have self : IsClosed {x : N | r.loop = true → member x x} := by
    cases h : r.loop
    · simp
    · simp only [true_implies]
      exact isClosed_member_rel.preimage (continuous_id.prodMk continuous_id)
  have terms : IsClosed {x | ∀ p ∈ r.terms, member (v p) x} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_member_rel.preimage (continuous_const.prodMk continuous_id)
  exact self.inter terms

theorem closed_accepts (v : P → N) (s : Plan P) : IsClosed {x | Accepts v s x} := by
  have named := ((List.finite_toSet s.singles).image v).isClosed
  have cones : IsClosed {x | ∃ r ∈ s.cones, Meets v r x} := by
    convert (List.finite_toSet s.cones).isClosed_biUnion (fun r _ => closed_meets v r) using 1
    ext x; simp
  exact named.union cones

noncomputable def denote (v : P → N) (s : Plan P) : N :=
  codeOfClosed (closed_accepts v s)

theorem mem_denote (v : P → N) (s : Plan P) (x : N) :
    member x (denote v s) ↔ Accepts v s x :=
  member_codeOfClosed _

structure Table (P : Type) where
  same : P → P → Bool
  mem : P → P → Bool

structure Exact (k : Table P) (v : P → N) : Prop where
  same : ∀ a b, k.same a b = true ↔ v a = v b
  mem : ∀ a b, k.mem a b = true ↔ member (v a) (v b)

def test (k : Table P) (s : Plan P) (p : P) : Bool :=
  s.singles.any (fun q => k.same q p) ||
  s.cones.any (fun r => (!r.loop || k.mem p p) && r.terms.all (fun a => k.mem a p))

variable {k : Table P} {v : P → N}

theorem test_iff (h : Exact k v) (s : Plan P) (p : P) :
    test k s p = true ↔ Accepts v s (v p) := by
  simp only [test,Accepts,Meets,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,
    List.all_eq_true,h.same,h.mem,Bool.not_eq_true']
  grind

def covers (k : Table P) (r t : Cone P) : Bool :=
  (!t.loop || r.loop) && t.terms.all (fun a => r.terms.any fun b => k.same b a)

theorem covers_iff (h : Exact k v) (r t : Cone P) :
    covers k r t = true ↔ (t.loop = true → r.loop = true) ∧
      ∀ a ∈ t.terms, ∃ b ∈ r.terms, v b = v a := by
  simp only [covers,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,h.same]
  cases t.loop <;> simp

/-- To cover a whole cone one of the opposing cones must cover it.
A finite collection of exceptions cannot cover the missing cases. -/
theorem covers_some_iff (h : Exact k v) (r : Cone P) (s : Plan P) :
    s.cones.any (covers k r) = true ↔ ∀ x, Meets v r x → Accepts v s x := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t,ht,ok⟩ x hit
    obtain ⟨loop,terms⟩ := (covers_iff h _ _).mp ok
    refine Or.inr ⟨t,ht,fun need => hit.1 (loop need),?_⟩
    intro a ha
    obtain ⟨b,hb,e⟩ := terms a ha
    rw [← e]
    exact hit.2 b hb
  · intro testAll
    let vocabulary := r.terms ++ s.singles ++ s.cones.flatMap Cone.terms
    let named := v '' {p | p ∈ vocabulary}
    let needed := v '' {p | p ∈ r.terms}
    have mentioned (p) (hp : p ∈ r.terms) : v p ∈ named :=
      ⟨p,List.mem_append_left _ (List.mem_append_left _ hp),rfl⟩
    have sub : needed ⊆ named := by
      rintro _ ⟨p,hp,rfl⟩
      exact mentioned p hp
    obtain ⟨x,outside,self,_,choices⟩ := PointTests.generic named needed
      ((List.finite_toSet vocabulary).image v) sub r.loop
    have hit : Meets v r x :=
      ⟨self.mpr,fun p hp => (choices _ (mentioned _ hp)).mpr ⟨p,hp,rfl⟩⟩
    rcases testAll x hit with ⟨p,hp,e⟩ | ⟨t,ht,loop,terms⟩
    · exact (outside ⟨p,List.mem_append_left _ (List.mem_append_right _ hp),e⟩).elim
    refine ⟨t,ht,(covers_iff h r t).mpr ⟨fun need => self.mp (loop need),?_⟩⟩
    intro p hp
    have present : v p ∈ named :=
      ⟨p,List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,ht,hp⟩),rfl⟩
    exact (choices _ present).mp (terms p hp)

def included (k : Table P) (a b : Plan P) : Bool :=
  a.singles.all (test k b) && a.cones.all (fun r => b.cones.any (covers k r))

def equal (k : Table P) (a b : Plan P) : Bool :=
  included k a b && included k b a

theorem included_iff (h : Exact k v) (a b : Plan P) :
    included k a b = true ↔ ∀ x, member x (denote v a) → member x (denote v b) := by
  simp only [included,Bool.and_eq_true,List.all_eq_true,test_iff h,covers_some_iff h,mem_denote]
  constructor
  · rintro ⟨named,free⟩ x (⟨p,hp,rfl⟩|⟨r,hr,m⟩)
    · exact named p hp
    · exact free r hr _ m
  · intro all
    exact ⟨fun p hp => all _ (Or.inl ⟨p,hp,rfl⟩),
      fun r hr x m => all x (Or.inr ⟨r,hr,m⟩)⟩

theorem equal_iff (h : Exact k v) (a b : Plan P) :
    equal k a b = true ↔ denote v a = denote v b := by
  rw [equal,Bool.and_eq_true,included_iff h,included_iff h]
  exact ⟨fun ⟨fw,bw⟩ => member_ext _ _ (fun x => ⟨fw x,bw x⟩),
    fun e => by rw [e]; exact ⟨fun _ h => h,fun _ h => h⟩⟩

theorem diagonal_law (v : P → N) (a : Plan P) :
    member (denote v a) (denote v a) ↔
      (∃ p ∈ a.singles, v p = denote v a) ∨
        ∃ r ∈ a.cones, ∀ p ∈ r.terms, member (v p) (denote v a) := by
  symm
  constructor
  · rintro (hit|⟨r,hr,all⟩)
    · exact (mem_denote ..).mpr (Or.inl hit)
    · apply (AdjoinSelf.fixed_iff _).mp
      apply AdjoinSelf.cancel
      apply (mem_denote ..).mpr
      exact Or.inr ⟨r,hr,fun _ => AdjoinSelf.self _,fun p hp => AdjoinSelf.includes (all p hp)⟩
  · intro self
    rcases (mem_denote ..).mp self with named | ⟨r,hr,hit⟩
    · exact Or.inl named
    · exact Or.inr ⟨r,hr,hit.2⟩

noncomputable def cone (v : P → N) (r : Cone P) : N :=
  denote v ⟨[],[r]⟩

theorem mem_cone (v : P → N) (r : Cone P) (x : N) :
    member x (cone v r) ↔ Meets v r x := by
  simp [cone,mem_denote,Accepts]

/-- The extension of a single cone contains itself exactly when the
required points contain one another, including the diagonal. This is
independent of whether the cone also demands self-membership. -/
theorem cone_diagonal (v : P → N) (r : Cone P) :
    member (cone v r) (cone v r) ↔
      ∀ p ∈ r.terms, ∀ q ∈ r.terms, member (v q) (v p) := by
  have law : member (cone v r) (cone v r) ↔ ∀ p ∈ r.terms, member (v p) (cone v r) := by
    simp [cone,diagonal_law]
  rw [law]
  simp only [mem_cone,Meets]
  exact ⟨fun h p hp => (h p hp).2,fun h p hp => ⟨fun _ => h p hp p hp,h p hp⟩⟩

theorem around (v : P → N) (p : P) (b : Bool) :
    let s := cone v ⟨b,[p]⟩
    member s s ↔ member (v p) (v p) := by
  simp [cone_diagonal]

end Mettapedia.SetTheory.Hyperuniverse.PositivePlans
