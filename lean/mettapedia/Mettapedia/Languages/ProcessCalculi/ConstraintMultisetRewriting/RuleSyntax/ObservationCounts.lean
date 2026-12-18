module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.AnswerCounts
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Equivalence.Renaming
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Equivalence.NameRenaming
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ObservationChanges
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Locality

/-!
# Counting at one source state up to fresh choices

An observer distinguishes the rule site, ordered takes and reads,
and the exact collect claims. A permitted change reopens the rule
freshly and permutes occurrence numbers while fixing every live row.
Each class at a site has a unique representative with any one admitted
choice of opening and allocated numbers at that site.

The comparison is local to one state. Observers of raw output names
or the concrete extension frame can distinguish representatives.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ObservationCounts

open Interface (Frames)
open _root_.Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Equivalence (renameFiring)
open Equivalence.NameRenaming (exists_perm_map_eq)

universe uO uT uH uE uOcc uSite

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Frames Tm Hom} {O : Type uOcc} [DecidableEq O] {E : Extensions.{uO, uH, uE} Hom}
  {P : Program.{uO, uT, uSite} Tm} {s : State Tm O}

/-- The observable data at a fixed source state. -/
def observe {a : Obj} (f : Firing O E P a) : P.Site × List O × List O × List (Finset O) :=
  (f.site, f.selection.taken, f.selection.read, f.seen)

/-- The fresh opening may even use a different extension of the frame.
The permutation has to leave *all* old occurrences alone. -/
def Variant (f g : Admitted X E P s) : Prop :=
  ∃ (ext : E.Ext s.frame) (ω : Hom f.val.rule.locals (E.target ext)) (π : Equiv.Perm O),
    (∀ o ∈ s.present, π o = o) ∧
    (f.val.reopen ext ω f.val.selection.made).Fresh X s ∧
    renameFiring π (f.val.reopen ext ω f.val.selection.made) = g.val

private theorem fixed_map {π : Equiv.Perm O} {os : List O} (fixed : ∀ o ∈ s.present, π o = o)
    (live : os.toFinset ⊆ s.present) : os.map π = os := by
  calc
    _ = os.map id := List.map_congr_left (fun o h => fixed o (live (List.mem_toFinset.mpr h)))
    _ = os := List.map_id _

private theorem fixed_seen (f : Admitted X E P s) {π : Equiv.Perm O}
    (fixed : ∀ o ∈ s.present, π o = o) :
    f.val.seen.map (Finset.map π.toEmbedding) = f.val.seen := by
  obtain ⟨_,⟨_,_,_,_,_,size⟩,_,⟨b,σ,solved⟩,_,collect⟩ :=
    (admits_iff (X := X) (s := s) f.val).mp f.property
  have length : (f.val.collectOpened X).length = f.val.seen.length := (List.length_map ..).trans size
  refine Eq.trans (b := f.val.seen.map id) (List.map_congr_left ?_) (List.map_id _)
  intro seen h
  obtain ⟨p,pair⟩ := exists_mem_zip_right _ _ length seen h
  have old : matchesAt X σ (f.val.row X s) s.present p = seen := collect _ pair b σ solved
  have same (o) (inside : o ∈ seen) : π o = o :=
    fixed o ((mem_matchesAt ..).mp (old.symm ▸ inside)).1
  ext o
  rw [Finset.mem_map]
  exact ⟨fun ⟨x,hx,eq⟩ => (show x = o from (same x hx).symm.trans eq) ▸ hx,
    fun h => ⟨o,h,same o h⟩⟩

private theorem permute_new (live : Finset O) (xs ys : List O)
    (dx : xs.Nodup) (dy : ys.Nodup) (size : xs.length = ys.length)
    (fx : Disjoint xs.toFinset live) (fy : Disjoint ys.toFinset live) :
    ∃ π : Equiv.Perm O, xs.map π = ys ∧ ∀ o ∈ live, π o = o := by
  let w (o : O) := if o ∈ live then some o else none
  have vals (zs : List O) (fresh : Disjoint zs.toFinset live) :
      zs.map w = List.replicate zs.length none := by
    have same : zs.map w = zs.map (fun _ => none) :=
      List.map_congr_left fun o h => by
        simp [w,Finset.disjoint_left.mp fresh (List.mem_toFinset.mpr h)]
    rw [same, List.map_const']
  obtain ⟨π,moves,keeps⟩ := exists_perm_map_eq w xs ys dx dy (by rw [vals xs fx, vals ys fy, size])
  refine ⟨π,moves,?_⟩
  intro o h
  have eq := keeps o
  by_cases now : π o ∈ live <;> simp [w, h,now] at eq
  exact eq

theorem variant_iff (f g : Admitted X E P s) :
    Variant f g ↔ observe f.val = observe g.val := by
  constructor
  · rintro ⟨ext,ω,π,fix,_,eq⟩
    have ok : f.val.Admits X s := f.property
    rw [← eq]
    change _ = (f.val.site, f.val.selection.taken.map π, f.val.selection.read.map π,
      f.val.seen.map (Finset.map π.toEmbedding))
    rw [fixed_map (s := s) fix (os := f.val.selection.taken) ok.2.1.taken_subset,
        fixed_map (s := s) fix (os := f.val.selection.read) ok.2.1.kept_subset,fixed_seen f fix]
    rfl
  · rcases f with ⟨⟨a,⟨i,hi⟩,x,φ,⟨t,r,m⟩,cs⟩,ok⟩
    rcases g with ⟨⟨b,⟨j,hj⟩,y,ψ,⟨u,v,n⟩,ds⟩,yes⟩
    simp only [observe,Firing.site,Prod.mk.injEq]
    rintro ⟨rfl,rfl,rfl,rfl⟩
    subst a b
    let f : Admitted X E P s := ⟨⟨P.rule i,⟨i,rfl⟩,x,φ,⟨t,r,m⟩,cs⟩,ok⟩
    obtain ⟨π,made,fix⟩ := permute_new s.present m n ok.1.2.2.1 yes.1.2.2.1
      (ok.1.2.2.2.2.2.1.symm.trans yes.1.2.2.2.2.2.1) ok.2.1.fresh yes.2.1.fresh
    have seen : cs.map (Finset.map π.toEmbedding) = cs := fixed_seen f fix
    refine ⟨y,ψ,π,fix,yes.1.1,?_⟩
    simp only [renameFiring,Firing.reopen,made,seen,
      fixed_map (s := s) (os := t) fix ok.2.1.taken_subset,
      fixed_map (s := s) (os := r) fix ok.2.1.kept_subset]

#print axioms variant_iff

variable (anchor : Admitted X E P s)

/-- One actual admitted choice fixes the extension, opening and list of
outputs at this site. Its takes and reads are *not* fixed. -/
abbrev Fixed := {f : Firing O E P s.frame //
  sameChoice anchor.val f ∧ (step X O E P).Admits (s := s) f}

abbrev AtSite := {g : Admitted X E P s // g.val.site = anchor.val.site}

def variants : Setoid (AtSite anchor) where
  r f g := Variant f.val g.val
  iseqv := by
    refine ⟨fun f => ?_,fun {f g} h => ?_,fun {f g k} h i => ?_⟩
    · exact (variant_iff ..).mpr rfl
    · exact (variant_iff ..).mpr ((variant_iff ..).mp h).symm
    · exact (variant_iff ..).mpr (((variant_iff ..).mp h).trans ((variant_iff ..).mp i))

/-- Each selection can be executed with the fixed fresh data.
This uses transport of all premises and the precise collect claims. -/
theorem representative (g : AtSite anchor) :
    ∃ h : Fixed anchor, observe h.val = observe g.val.val := by
  rcases anchor with ⟨⟨a,⟨i,hi⟩,x,φ,⟨t,r,m⟩,cs⟩,ok⟩
  rcases g with ⟨⟨⟨b,⟨j,hj⟩,y,ψ,⟨u,v,n⟩,ds⟩,yes⟩,site⟩
  change j = i at site
  subst j
  subst a b
  let f : Firing O E P s.frame := ⟨P.rule i,⟨i,rfl⟩,y,ψ,⟨u,v,n⟩,ds⟩
  have reached := f.reopen_admitted (X := X) (s := s) yes x φ m ok.1.1 ok.1.2.2.1
    (ok.1.2.2.2.2.2.1.symm.trans yes.1.2.2.2.2.2.1) ok.2.1.fresh
  exact ⟨⟨f.reopen x φ m,⟨rfl,HEq.rfl,HEq.rfl,rfl⟩,reached⟩,rfl⟩

theorem unique (f g : Fixed anchor) (h : observe f.val = observe g.val) : f = g := by
  rcases f with ⟨⟨a,⟨i,hi⟩,x,φ,⟨t,r,m⟩,cs⟩,⟨_,hx,hφ,hm⟩,_⟩
  rcases g with ⟨⟨b,⟨j,hj⟩,y,ψ,⟨u,v,n⟩,ds⟩,⟨_,hy,hψ,hn⟩,_⟩
  simp only [observe,Firing.site,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  subst a b
  obtain rfl : x = y := eq_of_heq (hx.trans hy.symm)
  obtain rfl : φ = ψ := eq_of_heq (hφ.trans hψ.symm)
  obtain rfl : m = n := hm.trans hn.symm
  rfl

def classify (g : Fixed anchor) : Quotient (variants anchor) :=
  Quotient.mk _ ⟨⟨g.val,g.property.2⟩,g.property.1.1⟩

theorem bijective : Function.Bijective (classify anchor) := by
  constructor
  · intro f g same
    have h : Variant (⟨f.val,f.property.2⟩ : Admitted X E P s) ⟨g.val,g.property.2⟩ :=
      Quotient.exact same
    exact unique anchor f g ((variant_iff ..).mp h)
  · intro q
    induction q using Quotient.inductionOn with
    | _ g =>
      obtain ⟨f,h⟩ := representative anchor g
      exact ⟨f,Quotient.sound ((variant_iff (⟨f.val,f.property.2⟩ : Admitted X E P s) g.val).mpr h)⟩

/-- Fixing any one admitted allocation realizes precisely the classes
for this observation, even if the original set of firings is infinite. -/
noncomputable def classesEquiv : Fixed anchor ≃ Quotient (variants anchor) :=
  Equiv.ofBijective _ (bijective anchor)

theorem finite_classes : Finite (Quotient (variants anchor)) := by
  have : Finite (Fixed anchor) := (selections_finite (X := X) s anchor.val).to_subtype
  exact Finite.of_surjective _ (bijective anchor).2

theorem count_classes : Nat.card (Fixed anchor) = Nat.card (Quotient (variants anchor)) :=
  Nat.card_congr (classesEquiv anchor)

#print axioms classesEquiv
#print axioms finite_classes
#print axioms count_classes

/-- Finitely many sites give finitely many observations, without
assuming that there are finitely many extensions or fresh names. -/
theorem finite_observations [Finite P.Site] :
    (Set.range fun f : Admitted X E P s => observe f.val).Finite := by
  let values (i : P.Site) := {u | ∃ f : Admitted X E P s, f.val.site = i ∧ observe f.val = u}
  have each (i) : (values i).Finite := by
    by_cases active : ∃ f : Admitted X E P s, f.val.site = i
    · obtain ⟨a,rfl⟩ := active
      have : Finite (Fixed a) := (selections_finite (X := X) s a.val).to_subtype
      apply (Set.finite_range (fun h : Fixed a => observe h.val)).subset
      rintro u ⟨f,site,rfl⟩
      exact representative a ⟨f,site⟩
    · exact Set.finite_empty.subset fun _ ⟨f,h,_⟩ => (active ⟨f,h⟩).elim
  apply (Set.finite_iUnion each).subset
  rintro _ ⟨f,rfl⟩
  exact Set.mem_iUnion.mpr ⟨f.val.site, f, rfl, rfl⟩

/-- Two sites with literally the same rule and the same result remain
different observations. -/
theorem repeated_site (a₀ : Admitted X E P s) :
    ∃ a b : Admitted X E (P + P) s, a.answer = b.answer ∧ ¬ Variant a b := by
  let a : Admitted X E (P + P) s := ⟨a₀.val.inl, a₀.property⟩
  let b : Admitted X E (P + P) s := ⟨a₀.val.inr, a₀.property⟩
  refine ⟨a,b,rfl,?_⟩
  rw [variant_iff]
  intro eq
  have impossible : (Sum.inl a₀.val.site : P.Site ⊕ P.Site) = .inr a₀.val.site :=
    congrArg Prod.fst eq
  exact nomatch impossible

#print axioms finite_observations
#print axioms repeated_site

section Examples

/-- Infinitely many distinct outputs of one rule instance belong to a
single class. -/
theorem infinitely_many_allocations :
    ∃ a : Admitted Examples.X Examples.E Examples.demo Examples.tokenState,
      {b | Variant a b}.Infinite := by
  let one (n : ℕ) : Admitted Examples.X Examples.E Examples.demo Examples.tokenState :=
    ⟨Controls.consumeAt (n+1),Controls.consumeAt_admitted _ (Nat.succ_ne_zero _)⟩
  have injective : Function.Injective one := by
    intro n m h
    have alloc : [n+1] = [m+1] := congrArg (fun u => u.val.selection.made) h
    simpa using alloc
  refine ⟨one 0, Set.infinite_of_injective_forall_mem injective ?_⟩
  exact fun n => (variant_iff ..).mpr rfl

open Firing.Exchange
open Interface.Bridges.Kernel.InterpretedFrames (Frame extensions)

/-- The observer forgets unused environment coordinates. Such an
identification can be strictly coarser than an isomorphism of frames. -/
theorem different_extensions :
    ∃ a b : Admitted action extensions sites world, Variant a b ∧
      ¬ Nonempty (a.answer.frame.Carrier ≃ b.answer.frame.Carrier) := by
  let extra : Frame.{0} := ⟨Bool × Bool,⟨(false,false)⟩⟩
  let first : Admitted action extensions sites world := ⟨look true,look_admitted true⟩
  let g : Firing ℕ extensions sites world.frame :=
    (look true).reopen extra (fun e => e.2.1) []
  have fresh : g.Fresh action world := by
    intro b old localEnv
    exact ⟨fun env => (old env,localEnv env,false),fun _ _ => rfl,fun _ _ => rfl⟩
  have valid : g.Admits action world :=
    (look true).reopen_admitted (look_admitted true) extra (fun e => e.2.1) [] fresh
      List.nodup_nil rfl (by simp)
  refine ⟨first,⟨g,valid⟩,(variant_iff ..).mpr rfl,?_⟩
  rintro ⟨e⟩
  change (PUnit × Bool) ≃ (PUnit × Bool × Bool) at e
  have clash := Fintype.card_congr e
  simp at clash

#print axioms infinitely_many_allocations
#print axioms different_extensions

end Examples

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ObservationCounts
