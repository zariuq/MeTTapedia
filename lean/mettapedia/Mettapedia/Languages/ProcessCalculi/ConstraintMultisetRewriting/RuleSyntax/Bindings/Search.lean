module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Step
public import Mettapedia.GSLT.Control.ResumableSearch.Cursor

/-!
# Resuming a search through a dependent sequence of premises

A transcript retains every bound answer, including answers unused by
the conclusion. Each primitive is given a finite offer at each pair of
description and work indices. The combined presentation is constructed
from syntax. Effectivity of the primitive listings is separate.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Search

open Mettapedia.GSLT.Control.ResumableSearch
section General
variable {Op : Type → Type → Type 1} {Γ R : Type} {I : Meaning Op}

/-- Arguments and results are small even when the type of the syntax
itself belongs to the next universe. -/
def Trace : {G : Type} → Body Op G R → Type
  | _, .ret _ => R
  | _, @Body.bind _ _ _ V _ _ _ rest => Σ _ : V, Trace rest
  | _, @Body.branch _ _ U V _ _ l r => (U × Trace l) ⊕ (V × Trace r)

def Index : {G : Type} → Body Op G R → Type
  | _, .ret _ => Nat
  | _, .bind _ _ rest => Nat × Nat × Index rest
  | _, .branch _ l r => Index l ⊕ Index r

def Last : {G : Type} → (p : Body Op G R) → Trace p → R
  | _, .ret _, t => t
  | _, .bind _ _ rest, t => Last rest t.2
  | _, .branch _ l r, t => Sum.elim (fun x => Last l x.2) (fun y => Last r y.2) t

def alternative {A B L R : Type} (tag : A ⊕ B)
    (left : A → L → Prop) (right : B → R → Prop) : (A × L) ⊕ (B × R) → Prop
  | .inl (a,t) => tag = .inl a ∧ left a t
  | .inr (b,t) => tag = .inr b ∧ right b t

def Valid (I : Meaning Op) : {G : Type} → (p : Body Op G R) → G → Trace p → Prop
  | _, .ret x, g, t => x.get g = t
  | _, .bind op x rest, g, t => I op (x.get g) t.1 ∧ Valid I rest (g,t.1) t.2
  | _, .branch e l r, g, t =>
    alternative (e.get g) (fun x => Valid I l (g,x)) (fun y => Valid I r (g,y)) t

theorem yields_iff (p : Body Op Γ R) (g : Γ) (y : R) :
    p.Yields I g y ↔ ∃ t, Valid I p g t ∧ Last p t = y := by
  induction p with
  | ret x =>
    constructor
    · intro h; exact ⟨y,h,rfl⟩
    · rintro ⟨t,h,rfl⟩; exact h
  | bind op x rest ih =>
    constructor
    · rintro ⟨v,h,r⟩
      obtain ⟨t,tail,last⟩ := (ih _ _).mp r
      exact ⟨⟨v,t⟩,⟨h,tail⟩,last⟩
    · rintro ⟨t,⟨h,r⟩,last⟩
      exact ⟨t.1,h,(ih _ _).mpr ⟨t.2,r,last⟩⟩
  | branch e l r il ir =>
    rw [Body.Yields]
    constructor
    · cases h : e.get g with
      | inl a =>
        intro p
        obtain ⟨t,ok,last⟩ := (il ..).mp p
        exact ⟨Sum.inl (a,t),⟨h,ok⟩,last⟩
      | inr b =>
        intro p
        obtain ⟨t,ok,last⟩ := (ir ..).mp p
        exact ⟨Sum.inr (b,t),⟨h,ok⟩,last⟩
    · rintro ⟨t,h,last⟩
      change (_ × Trace l) ⊕ (_ × Trace r) at t
      rcases t with ⟨a,t⟩ | ⟨b,t⟩
      · change e.get g = .inl a ∧ Valid I l (g,a) t at h
        rw [h.1]
        exact (il ..).mpr ⟨t,h.2,last⟩
      · change e.get g = .inr b ∧ Valid I r (g,b) t at h
        rw [h.1]
        exact (ir ..).mpr ⟨t,h.2,last⟩

/-- Only the side selected by the input can contribute offers. -/
def presentAlternative {A B L R D E : Type} (tag : A ⊕ B)
    {left : A → L → Prop} {right : B → R → Prop}
    (l : ∀ a, Presentation D L (left a)) (r : ∀ b, Presentation E R (right b)) :
    Presentation (D ⊕ E) ((A × L) ⊕ (B × R)) (alternative tag left right) where
  offer d n := match tag,d with
    | .inl a, .inl x => ((l a).offer x n).map fun t => .inl (a,t)
    | .inr b, .inr y => ((r b).offer y n).map fun t => .inr (b,t)
    | _,_ => []
  sound := by
    rintro (x|y) n t h <;> rcases tag with a|b
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact ⟨rfl,(l a).sound _ _ _ hu⟩
    · exact (List.not_mem_nil h).elim
    · exact (List.not_mem_nil h).elim
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact ⟨rfl,(r b).sound _ _ _ hu⟩
  complete := by
    rintro (⟨a,t⟩|⟨b,t⟩) h <;> rw [alternative] at h
    · obtain ⟨rfl,ok⟩ := h
      obtain ⟨x,n,hx⟩ := (l a).complete _ ok
      exact ⟨.inl x,n,List.mem_map.mpr ⟨t,hx,rfl⟩⟩
    · obtain ⟨rfl,ok⟩ := h
      obtain ⟨y,n,hy⟩ := (r b).complete _ ok
      exact ⟨.inr y,n,List.mem_map.mpr ⟨t,hy,rfl⟩⟩

abbrev Providers (I : Meaning Op) :=
  ∀ {U V} (op : Op U V) (x : U), Presentation Nat V (I op x)

def present (π : Providers I) : {G : Type} → (p : Body Op G R) → (g : G) →
    Presentation (Index p) (Trace p) (Valid I p g)
  | _, .ret x, g => {
      offer := fun _ _ => [x.get g]
      sound := fun _ _ _ h => (List.mem_singleton.mp h).symm
      complete := fun _ h => ⟨(0 : Nat),0,List.mem_singleton.mpr (Eq.symm h)⟩ }
  | _, .bind op x rest, g =>
    Presentation.sigma (B := fun _ => Trace rest)
      (ValidB := fun v => Valid I rest (g,v))
      (π op (x.get g)) (fun v => present π rest (g,v))
  | _, .branch e l r, g =>
    presentAlternative (e.get g) (left := fun a => Valid I l (g,a))
      (right := fun b => Valid I r (g,b))
      (fun a => present π l (g,a)) (fun b => present π r (g,b))

@[instance_reducible] def encoding : {G : Type} → (p : Body Op G R) → Encodable (Index p)
  | _, .ret _ => inferInstanceAs (Encodable Nat)
  | _, .bind _ _ rest =>
    letI := encoding rest
    inferInstanceAs (Encodable (Nat × Nat × Index rest))
  | _, .branch _ l r =>
    letI := encoding l
    letI := encoding r
    inferInstanceAs (Encodable (Index l ⊕ Index r))

variable (π : Providers I) (p : Body Op Γ R) (g : Γ)

def schedule (p : Body Op Γ R) : Schedule (Index p) :=
  Schedule.diagonal (@Encodable.decode _ (encoding p))

theorem covers : (schedule p).Covers := by
  let _ := encoding p
  apply Schedule.diagonal_covers
  exact fun d => ⟨Encodable.encode d,Encodable.encodek d⟩

/-- Distinct transcripts that return the same value are separate offers.
Duplicates are suppressed only at equality of whole transcripts. -/
theorem resumed [DecidableEq (Trace p)]
    (c : Cursor (batchOf (present π p g) (schedule p))) (t : Trace p) :
    (∃ k, t ∈ (c.resume k).published) ↔ Valid I p g t := by
  constructor
  · rintro ⟨k,h⟩
    exact (present π p g).published_valid _ (c.resume k) h
  · exact (present π p g).eventually (covers p) c

theorem output [DecidableEq (Trace p)]
    (c : Cursor (batchOf (present π p g) (schedule p))) (y : R) :
    (∃ k, y ∈ (c.resume k).published.map (Last p)) ↔ Nonempty (Derivation I p g y) := by
  rw [derives_iff,yields_iff]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨t,entered,eq⟩ := List.mem_map.mp h
    exact ⟨t,(resumed π p g c t).mp ⟨k,entered⟩,eq⟩
  · rintro ⟨t,h,eq⟩
    obtain ⟨k,entered⟩ := (resumed π p g c t).mpr h
    exact ⟨k,List.mem_map.mpr ⟨t,entered,eq⟩⟩

theorem together [DecidableEq (Trace p)]
    (c : Cursor (batchOf (present π p g) (schedule p))) (xs : List (Trace p))
    (ok : ∀ t ∈ xs, Valid I p g t) :
    ∃ k, ∀ t ∈ xs, t ∈ (c.resume k).published :=
  c.eventually_all (fun _ valid => batchOf_complete (present π p g) (covers p) valid) xs ok

section Application

variable {Obj O Q A : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {Ops : Obj → Type → Type → Type 1} [DecidableEq O]
  (X : Interface.Frames Tm Hom) (L : Language Ops Tm Hom O Q A)
  (s : Snapshot Tm O Q) (providers : Providers (L.meaning s))

/-- The extra legal check on a proposed result is independent of the
enumeration of its derivation. This equivalence is for the given site
and arguments, with no assumption that all sites can be listed. -/
theorem occurrence (i : L.Site s) (a : A)
    [DecidableEq (Trace (L.lookup s i).code)]
    (c : Cursor (batchOf (present providers (L.lookup s i).code ((L.lookup s i).capture,a))
      (schedule (L.lookup s i).code))) (t : Snapshot Tm O Q) :
    (∃ (f : Occurrence L s) (h : (L.execution X).allows f),
      f.site = i ∧ f.input = a ∧ (L.execution X).result f h = t) ↔
    ∃ k, ∃ r ∈ (c.resume k).published, (Last (L.lookup s i).code r).Legal s ∧
        publish X s (Last (L.lookup s i).code r) = t := by
  constructor
  · rintro ⟨⟨j,b,p,d⟩,ok,rfl,rfl,rfl⟩
    obtain ⟨k,yes⟩ := (output providers _ _ c p).mpr ⟨d⟩
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp yes
    refine ⟨k,r,hr,?_,?_⟩
    · rw [eq]; exact ok
    · rw [eq]; rfl
  · rintro ⟨k,r,hr,ok,rfl⟩
    obtain ⟨d⟩ := (output providers _ _ c _).mp
      ⟨k,List.mem_map.mpr ⟨r,hr,rfl⟩⟩
    exact ⟨⟨i,a,_,d⟩,ok,rfl,rfl,rfl⟩

end Application
end General

namespace Example

inductive Op : Type → Type → Type 1
  | mirror : Op Nat Nat

def read : Meaning Op := fun op => match op with
  | .mirror => fun x y => y = x ∨ y = x+1

def source : Providers read := fun op => match op with
  | .mirror => fun x => {
      offer := fun _ n => if n = 0 then [x] else [x,x+1]
      sound := by
        intro _ n y h
        split at h <;> simp [read] at h ⊢ <;> aesop
      complete := fun y h => ⟨0,1,by simpa [read] using h⟩ }

def pair : Body Op Nat Nat := .bind .mirror .here (.ret (.fst .here))

/-- The continuation hides the last answer. The underlying witnesses
still appear together on the same resumed cursor. -/
theorem distinct (x : Nat) [DecidableEq (Trace pair)]
    (c : Cursor (batchOf (present source pair x) (schedule pair))) :
    ∃ k, ∃ t ∈ (c.resume k).published, ∃ u ∈ (c.resume k).published,
      t ≠ u ∧ Last pair t = x ∧ Last pair u = x := by
  let t : Trace pair := ⟨x,x⟩
  let u : Trace pair := ⟨x+1,x⟩
  have ht : Valid read pair x t := ⟨.inl rfl,rfl⟩
  have hu : Valid read pair x u := ⟨.inr rfl,rfl⟩
  obtain ⟨k,h⟩ := together source pair x c [t,u] (by
    intro w mem
    simp at mem
    rcases mem with rfl|rfl <;> assumption)
  refine ⟨k,t,h t (by simp),u,h u (by simp),?_,rfl,rfl⟩
  intro e
  exact Nat.ne_of_lt (Nat.lt_succ_self x) (congrArg (fun z : Σ _ : Nat, Nat => z.1) e)

end Example
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Search
