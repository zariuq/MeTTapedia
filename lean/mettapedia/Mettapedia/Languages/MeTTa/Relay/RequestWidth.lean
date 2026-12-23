module

public import Mettapedia.Languages.MeTTa.Relay.RequestCoverage
public import Mathlib.Data.Fintype.Pi

/-!
# Width of an explicit table of possible returns

Inspect a list of keys, possibly with repetitions, then spend
one reply and return it. Each key has its own reply type and
finite menu. Inspected replies do not steer this particular client.
A compact table must still distinguish all independent choices
of replies that can serve the distinct keys.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.RequestPaths.Outcome.Survey

open Handler Mettapedia.GSLT.Causality.ResourceInteraction
open WaveDemand (Offer Covers)

variable {K : Type} (R : K → Type)

def response : Request K → Type
  | .look i | .spend i => R i

def useKey : Use (response R) (Sigma R)
  | .look i,r => .look ⟨i,r⟩
  | .spend i,r => .spend ⟨i,r⟩

def client (s : K) : List K → Program (Request K) (response R) (R s)
  | [] => .ask (.spend s) .ret
  | i :: ks => .ask (.look i) fun _ => client s ks

variable {R} (menu : Menu R) (s : K)

def choices : Menu (response R)
  | .look i | .spend i => menu i

def Possible (ks : List K) (M : Multiset (Sigma R)) (a : R s) (N : Multiset (Sigma R)) :=
  ∃ ts, Journey (choices menu) (useKey R) (client R s ks) M (ts,a) N

theorem no_inspection (M : Multiset (Sigma R)) (a : R s) (N : Multiset (Sigma R)) :
    Possible menu s [] M a N ↔ a ∈ menu s ∧ M = {⟨s,a⟩} + N := by
  constructor
  · rintro ⟨ts,j⟩
    rw [client] at j
    cases j with
    | ask r hit step run =>
      cases run
      cases step
      exact ⟨hit,rfl⟩
  · rintro ⟨hit,rfl⟩
    exact ⟨_,Perform.ask (q := Request.spend s) (k := fun v => Program.ret v)
      (R := response R) a hit (.spend _ _) (.done a _)⟩

theorem inspection (i : K) (ks : List K) (M : Multiset (Sigma R))
    (a : R s) (N : Multiset (Sigma R)) :
    Possible menu s (i :: ks) M a N ↔
      (∃ r ∈ menu i, (⟨i,r⟩ : Sigma R) ∈ M) ∧ Possible menu s ks M a N := by
  constructor
  · rintro ⟨ts,j⟩
    rw [client] at j
    cases j with
    | ask r hit step run =>
      cases step with
      | look _ _ mem => exact ⟨⟨r,hit,mem⟩,_,run⟩
  · rintro ⟨⟨r,hit,mem⟩,ts,j⟩
    exact ⟨_,Perform.ask (q := Request.look i) (k := fun _ => client R s ks)
      (R := response R) r hit (.look _ _ mem) j⟩

theorem possible_iff (ks : List K) (M : Multiset (Sigma R)) (a : R s) (N : Multiset (Sigma R)) :
    Possible menu s ks M a N ↔ a ∈ menu s ∧ M = {⟨s,a⟩} + N ∧
      ∀ i ∈ ks, ∃ r ∈ menu i, (⟨i,r⟩ : Sigma R) ∈ M := by
  induction ks with
  | nil => simp [no_inspection]
  | cons i ks ih =>
    rw [inspection,ih,List.forall_mem_cons]
    tauto

variable [DecidableEq K] [∀ i, DecidableEq (R i)]

def inspected (ks : List K) : Finset K := ks.toFinset.erase s

omit [∀ i, DecidableEq (R i)] in
theorem inspected_iff (ks : List K) (i : K) :
    i ∈ inspected s ks ↔ i ≠ s ∧ i ∈ ks := by simp [inspected]

abbrev Replies (i : K) := ↥(menu i).toFinset

abbrev Profile (ks : List K) :=
  Replies menu s × ((i : ↥(inspected s ks)) → Replies menu i.val)

def need (ks : List K) (a : Profile menu s ks) : Finset (Sigma R) :=
  (inspected s ks).attach.image (fun i => ⟨i.val,(a.2 i).val⟩)

def entry (ks : List K) (a : Profile menu s ks) : Offer (Sigma R) (R s) :=
  (⟨{⟨s,a.1.val⟩}, (need menu s ks a).val⟩,a.1.val)

theorem need_at (ks : List K) (a : Profile menu s ks) (i : ↥(inspected s ks)) :
    (⟨i.val,(a.2 i).val⟩ : Sigma R) ∈ need menu s ks a :=
  Finset.mem_image.mpr ⟨i,Finset.mem_attach ..,rfl⟩

theorem need_exact (ks : List K) (a : Profile menu s ks) (i : ↥(inspected s ks))
    (r : R i.val) (h : (⟨i.val,r⟩ : Sigma R) ∈ need menu s ks a) :
    (a.2 i).val = r := by
  obtain ⟨⟨j,hj⟩,_,eq⟩ := Finset.mem_image.mp h
  obtain ⟨k,hk⟩ := i
  cases eq
  rfl

theorem apart (ks : List K) {a b : Profile menu s ks}
    (h : Covers (entry menu s ks a) (entry menu s ks b)) : a = b := by
  apply Prod.ext (Subtype.ext h.1)
  have incl := Finset.val_le_iff.mp
    (show (need menu s ks a).val ≤ (need menu s ks b).val from h.2.2)
  funext i
  exact Subtype.ext (need_exact _ _ _ b i _ (incl (need_at _ _ _ a i))).symm

theorem exact_family (ks : List K) (M : Multiset (Sigma R))
    (a : R s) (N : Multiset (Sigma R)) :
    WaveDemand.outcome (Set.range (entry menu s ks)) M a N ↔
      Possible menu s ks M a N := by
  rw [possible_iff]
  constructor
  · rintro ⟨_,⟨b,rfl⟩,rfl,rest,rfl,rfl⟩
    refine ⟨List.mem_toFinset.mp b.1.property,add_assoc _ _ _,?_⟩
    intro i mem
    by_cases h : i = s
    · subst i
      exact ⟨b.1.val,List.mem_toFinset.mp b.1.property,by simp [entry,Request.span]⟩
    · let j : ↥(inspected s ks) := ⟨i,(inspected_iff ..).mpr ⟨h,mem⟩⟩
      exact ⟨_,List.mem_toFinset.mp (b.2 j).property,
        Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (need_at _ _ _ b j))))⟩
  · rintro ⟨hit,rfl,reads⟩
    have witnesses (i : ↥(inspected s ks)) : ∃ r : Replies menu i.val,
        (⟨i.val,r.val⟩ : Sigma R) ∈ N := by
      obtain ⟨ne,inList⟩ := (inspected_iff ..).mp i.property
      obtain ⟨v,hv,m⟩ := reads i.val inList
      refine ⟨⟨v,List.mem_toFinset.mpr hv⟩,(Multiset.mem_add.mp m).resolve_left ?_⟩
      intro one
      exact ne (congrArg Sigma.fst (Multiset.mem_singleton.mp one))
    choose f hf using witnesses
    let b : Profile menu s ks := (⟨a,List.mem_toFinset.mpr hit⟩,f)
    have fit : (need menu s ks b).val ≤ N := by
      apply (Multiset.le_iff_subset (need menu s ks b).nodup).mpr
      intro t h
      rw [Finset.mem_val,need] at h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hf i
    obtain ⟨rest,h⟩ := exists_add_of_le fit
    exact ⟨_,⟨b,rfl⟩,rfl,rest,by rw [h]; exact (add_assoc _ _ _).symm,h⟩

abbrev compiled (ks : List K) :=
  compile (choices menu) (useKey R) (client R s ks)

theorem exact_range (ks : List K) :
    {x | x ∈ compiled menu s ks} = Set.range (entry menu s ks) := by
  let xs := compiled menu s ks
  let T := Set.range (entry menu s ks)
  have eq : visible xs = WaveDemand.outcome T := by
    funext M a N
    exact propext ((correct _ _ _ _ _ _).trans (exact_family _ _ _ _ _ _).symm)
  have left : ∀ x ∈ xs, x ∈ T := by
    obtain ⟨ys,e⟩ := compressed_twice (choices menu) (useKey R) (client R s ks)
    change xs = _ at e
    rw [e] at eq ⊢
    exact WaveDemand.indispensable ys ((WaveDemand.preserves ys).symm.trans eq)
  have back : ∀ x ∈ T, ∃ y ∈ xs, Covers y x :=
    (WaveDemand.included (S := T) (T := {z | z ∈ xs})).mp
      (fun M a N => (congrFun (congrFun (congrFun eq M) a) N).symm.mp)
  refine Set.Subset.antisymm (fun {x} h => left x h) ?_
  rintro _ ⟨v,rfl⟩
  obtain ⟨x,inList,h⟩ := back _ ⟨v,rfl⟩
  obtain ⟨w,rfl⟩ := left x inList
  have same := apart _ _ _ h
  subst w
  exact inList

theorem different (ks : List K) : (compiled menu s ks).Nodup := by
  obtain ⟨xs,eq⟩ := compressed_twice (choices menu) (useKey R) (client R s ks)
  rw [compiled,eq,List.nodup_iff_pairwise_ne]
  apply (WaveDemand.compressed xs).1.imp
  intro x y dis same
  subst y
  exact dis.1 (Covers.refl x)

theorem entry_injective (ks : List K) : Function.Injective (entry menu s ks) := by
  intro a b eq
  apply apart menu s ks
  rw [eq]
  exact Covers.refl _

theorem width (ks : List K) :
    (compiled menu s ks).length =
       (menu s).toFinset.card * ∏ i : ↥(inspected s ks), (menu i.val).toFinset.card := by
  classical
  have same : (compiled menu s ks).toFinset =
      Finset.univ.image (entry menu s ks) := by
    ext x
    have mem := Set.ext_iff.mp (exact_range menu s ks) x
    simpa [Set.mem_range] using mem
  rw [← List.toFinset_card_of_nodup (different menu s ks),same,
    Finset.card_image_of_injective _ (entry_injective menu s ks),Finset.card_univ]
  simp only [Profile,Replies,Fintype.card_prod,Fintype.card_pi,Fintype.card_coe]

/-- This lower bound concerns explicit demand alternatives. A
program or a factored representation need not store that many rows. -/
theorem inevitable (ks : List K) (xs : List (Offer (Sigma R) (R s)))
    (faithful : ∀ M a N, visible xs M a N ↔ Possible menu s ks M a N) :
    (menu s).toFinset.card * ∏ i : ↥(inspected s ks), (menu i.val).toFinset.card ≤
      xs.length := by
  have inside : compiled menu s ks ⊆ xs := by
    apply least
    funext M a N
    exact propext ((faithful M a N).trans (explicit _ _ _ _ _ _).symm)
  rw [← width]
  exact ((different menu s ks).subperm inside).length_le

theorem repeated (n : ℕ) :
    (compiled menu s (List.replicate n s)).length = (menu s).toFinset.card := by
  have empty : inspected s (List.replicate n s) = ∅ := by
    ext x; simp [inspected_iff,List.mem_replicate]; grind
  rw [width]
  let : IsEmpty ↥(inspected s (List.replicate n s)) :=
    ⟨fun i => (Finset.notMem_empty i.val) (empty ▸ i.property)⟩
  rw [Fintype.prod_empty,mul_one]

end Mettapedia.Languages.MeTTa.Relay.RequestPaths.Outcome.Survey
