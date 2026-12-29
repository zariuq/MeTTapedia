module

public import Mathlib.Data.List.Dedup
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.QuestionGroup
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.TypedReduction

/-!
# Repairing a group of dependent calls

A source supplies checked groups, not a proof of an arbitrary request.
Projection and pairing assemble a target in its prescribed order. Distinct
new obligations are counted modulo *written reading* equality, not just
equality of results. This is a bound for whole-reading reuse, not a lower
bound on proof search. Substitution can coalesce exact obligations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.QuestionTelescope.Group.Cover

variable {H : Type} {n m : Nat}

deriving instance DecidableEq for Reading

variable [DecidableEq H]

def remaining (old : List (Grouped H n)) (b : Grouped H n) : List (Reading H n) :=
  b.entries.dedup.filter fun c => decide (c ∉ old.flatMap Grouped.entries)

variable {old : List (Grouped H n)} {b : Grouped H n} {c : Reading H n}

theorem mem_remaining : c ∈ remaining old b ↔
    c ∈ b.entries ∧ c ∉ old.flatMap Grouped.entries := by
  simp [remaining]

theorem least {xs : List (Reading H n)} :
    b.entries ⊆ old.flatMap Grouped.entries ++ xs ↔ remaining old b ⊆ xs := by
  constructor
  · intro cover x hx
    obtain ⟨target,missing⟩ := mem_remaining.mp hx
    exact (List.mem_append.mp (cover target)).resolve_left missing
  · intro enough x hx
    by_cases h : x ∈ old.flatMap Grouped.entries
    · exact List.mem_append_left _ h
    exact List.mem_append_right _ (enough (mem_remaining.mpr ⟨hx,h⟩))

theorem fewest {xs : List (Reading H n)}
    (cover : b.entries ⊆ old.flatMap Grouped.entries ++ xs) :
    (remaining old b).length ≤ xs.length :=
  ((List.nodup_dedup _).filter _).length_le_of_subset (least.mp cover)


variable {has checks : Tm H n → Tm H n → Prop}
    {opens : Tm H n → Tm H n → Tm H (n+1) → Prop}

/-- An exact criterion for supplying a new ordered observation.
Old derivations are reusable only in the judgment stated here. -/
theorem repair_iff
    (ready : ∀ a ∈ old, Observations has opens checks a.source a.shape a.heads a.report) :
    Observations has opens checks b.source b.shape b.heads b.report ↔
      ∀ x ∈ remaining old b, x.Valid has opens checks := by
  rw [valid_iff]
  constructor
  · exact fun all x occ => all x (mem_remaining.mp occ).1
  · intro fresh x occ
    by_cases h : x ∈ old.flatMap Grouped.entries
    · obtain ⟨a,prior,entry⟩ := List.mem_flatMap.mp h
      exact (valid_iff a).mp (ready a prior) x entry
    exact fresh x (mem_remaining.mpr ⟨occ,h⟩)

theorem assemble {extra : List (Grouped H n)}
    (ready : ∀ a ∈ old, Observations has opens checks a.source a.shape a.heads a.report)
    (new : ∀ a ∈ extra, Observations has opens checks a.source a.shape a.heads a.report)
    (enough : remaining old b ⊆ extra.flatMap Grouped.entries) :
    Observations has opens checks b.source b.shape b.heads b.report := by
  apply (repair_iff ready).mpr
  intro x occ
  obtain ⟨a,added,entry⟩ := List.mem_flatMap.mp (enough occ)
  exact (valid_iff a).mp (new a added) x entry

def inst (σ : Sub H n m) (x : Reading H n) : Reading H m where
  head := subst σ x.head
  args := x.args.map (subst σ)
  domains := x.domains.map (subst σ)
  result := subst σ x.result
  count := by simp [x.count]

def move (σ : Sub H n m) : Grouped H n → Grouped H m
  | .one x => .one (inst σ x)
  | .both l r => .both (move σ l) (move σ r)

omit [DecidableEq H] in
theorem move_entries (σ : Sub H n m) (a : Grouped H n) :
    (move σ a).entries = a.entries.map (inst σ) := by
  induction a with
  | one => rfl
  | both x y left right => simp only [move,Grouped.entries,List.map_append,left,right]


variable {has' checks' : Tm H m → Tm H m → Prop}
    {opens' : Tm H m → Tm H m → Tm H (m+1) → Prop}
    {σ : Sub H n m}

/-- The domain of the next check is obtained after substituting its
actual predecessor. Transporting just the first and last types does
not supply this law. -/
structure Change (σ : Sub H n m)
    (has checks : Tm H n → Tm H n → Prop)
    (opens : Tm H n → Tm H n → Tm H (n+1) → Prop)
    (has' checks' : Tm H m → Tm H m → Prop)
    (opens' : Tm H m → Tm H m → Tm H (m+1) → Prop) : Prop where
  head : ∀ {f A}, has f A → has' (subst σ f) (subst σ A)
  operand : ∀ {x A}, checks x A → checks' (subst σ x) (subst σ A)
  product : ∀ {t A B}, opens t A B → opens' (subst σ t) (subst σ A) (subst (liftSub σ) B)

variable (h : Change σ has checks opens has' checks' opens')

include h in
omit [DecidableEq H] in
theorem along {T xs ds U} (path : Questions opens checks T xs ds U) :
    Questions opens' checks' (subst σ T) (xs.map (subst σ)) (ds.map (subst σ)) (subst σ U) := by
  induction path with
  | done => exact .done
  | ask step arg _ later =>
    rw [subst_inst0] at later
    exact .ask (h.product step) (h.operand arg) later

include h in
theorem transport
    (seen : Observations has opens checks b.source b.shape b.heads b.report) :
    Observations has' opens' checks' (move σ b).source (move σ b).shape
      (move σ b).heads (move σ b).report := by
  apply submit
  intro y occ
  rw [move_entries] at occ
  obtain ⟨x,idx,rfl⟩ := List.mem_map.mp occ
  obtain ⟨A,ty,path⟩ := (valid_iff b).mp seen x idx
  exact ⟨_,h.head ty,along h path⟩


omit [DecidableEq H] in
theorem move_flat (σ : Sub H n m) (old : List (Grouped H n)) :
    (old.map (move σ)).flatMap Grouped.entries =
      (old.flatMap Grouped.entries).map (inst σ) := by
  simp only [List.flatMap_map,move_entries,List.map_flatMap]

/-- First transfer the missing rows, then remove precisely the images
that have acquired an older proof. -/
theorem residual {x : Reading H m} :
    x ∈ remaining (old.map (move σ)) (move σ b) ↔
      x ∈ (remaining old b).map (inst σ) ∧
        x ∉ (old.flatMap Grouped.entries).map (inst σ) := by
  rw [mem_remaining,move_entries,move_flat]
  constructor
  · rintro ⟨hit,notOld⟩
    obtain ⟨y,occ,rfl⟩ := List.mem_map.mp hit
    exact ⟨List.mem_map.mpr ⟨y,mem_remaining.mpr ⟨occ,fun prev =>
      notOld (List.mem_map.mpr ⟨y,prev,rfl⟩)⟩,rfl⟩,notOld⟩
  · rintro ⟨hit,notOld⟩
    obtain ⟨y,occ,rfl⟩ := List.mem_map.mp hit
    exact ⟨List.mem_map.mpr ⟨y,(mem_remaining.mp occ).1,rfl⟩,notOld⟩


theorem shrink (σ : Sub H n m) (old : List (Grouped H n)) (b : Grouped H n) :
    (remaining (old.map (move σ)) (move σ b)).length ≤ (remaining old b).length := by
  have sub : remaining (old.map (move σ)) (move σ b) ⊆ (remaining old b).map (inst σ) :=
    fun _ e => (residual.mp e).1
  have nd : (remaining (old.map (move σ)) (move σ b)).Nodup := (List.nodup_dedup _).filter _
  simpa only [List.length_map] using nd.length_le_of_subset sub

/-- No saving exactly when the missing rows remain distinct and
none of them has merged with a row in a retained group. -/
theorem no_saving (σ : Sub H n m) (old : List (Grouped H n)) (b : Grouped H n) :
    (remaining (old.map (move σ)) (move σ b)).length = (remaining old b).length ↔
      ((remaining old b).map (inst σ)).Nodup ∧
        ((remaining old b).map (inst σ)).Disjoint
          ((old.flatMap Grouped.entries).map (inst σ)) := by
  let before := (remaining old b).map (inst σ)
  let after := remaining (old.map (move σ)) (move σ b)
  have size : before.length = (remaining old b).length := List.length_map _
  have sub : after ⊆ before := fun _ e => (residual.mp e).1
  have nd : after.Nodup := (List.nodup_dedup _).filter _
  constructor
  · intro eq
    have same : after.length = before.length := eq.trans size.symm
    constructor
    · exact List.nodup_iff_le_length_dedup.mpr
        (same ▸ nd.length_le_of_subset (sub.trans (List.subset_dedup before)))
    · intro x missing kept
      have more := List.nodup_cons.mpr (And.intro
        (show x ∉ after from fun e => (residual.mp e).2 kept) nd)
      have bound := more.length_le_of_subset (show x :: after ⊆ before from
        fun _ h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ missing) (fun e => sub e))
      rw [List.length_cons,same] at bound
      exact Nat.not_succ_le_self _ bound
  · rintro ⟨single,apart⟩
    refine Nat.le_antisymm (shrink ..) ?_
    rw [← size]
    exact single.length_le_of_subset (fun _ e => residual.mpr ⟨e,apart e⟩)


variable {R : Rules H} {Γ : Ctx H n} {Δ : Ctx H m}

abbrev ProductAt (R : Rules H) (Γ : Ctx H n) (T A : Tm H n) (B : Tm H (n+1)) :=
  TypeEq R Γ T (.pi A B)

omit [DecidableEq H] in
theorem typed (env : SubstMor R Γ Δ σ) :
    Change σ (Typed R Γ) (Typed R Γ) (ProductAt R Γ)
      (Typed R Δ) (Typed R Δ) (ProductAt R Δ) := by
  refine ⟨fun p => Typed.substitute p env,fun p => Typed.substitute p env,?_⟩
  rintro T A B ⟨u,level,e⟩
  exact ⟨u,level,Equal.substitute e env⟩


/-- Repair after a typed change of context. Old proof blocks may
be selected or dropped wholesale before applying this theorem.
There is no requirement that a target leaf be used only once. -/
theorem typed_repair {target : Grouped H m} (env : SubstMor R Γ Δ σ)
    (ready : ∀ a ∈ old, Observations (Typed R Γ) (ProductAt R Γ) (Typed R Γ)
      a.source a.shape a.heads a.report) :
    Observations (Typed R Δ) (ProductAt R Δ) (Typed R Δ)
      target.source target.shape target.heads target.report ↔
    ∀ x ∈ remaining (old.map (move σ)) target,
      x.Valid (Typed R Δ) (ProductAt R Δ) (Typed R Δ) := by
  apply repair_iff
  intro a occ
  obtain ⟨prior,idx,rfl⟩ := List.mem_map.mp occ
  exact transport (typed env) (ready prior idx)


/-- Treat each derivation as indivisible. A local projection can see
a row even when sharing its entire proof would reveal another row. -/
def restricted (old : List (Grouped H n)) (b : Grouped H n) :=
  old.filter fun a => decide (a.entries ⊆ b.entries)

theorem exposed_iff : c ∈ remaining (restricted old b) b ↔
    c ∈ b.entries ∧ ∀ a ∈ old, c ∈ a.entries → ∃ d ∈ a.entries, d ∉ b.entries := by
  rw [mem_remaining]
  refine and_congr_right fun _ => ?_
  constructor
  · intro missing a mem atA
    by_contra no
    have sub : a.entries ⊆ b.entries := by
      intro d pos
      by_contra other
      exact no ⟨d,pos,other⟩
    exact missing (List.mem_flatMap.mpr
      ⟨a,List.mem_filter.mpr ⟨mem,decide_eq_true sub⟩,atA⟩)
  · intro all hit
    obtain ⟨a,ok,atA⟩ := List.mem_flatMap.mp hit
    obtain ⟨mem,fits⟩ := List.mem_filter.mp ok
    obtain ⟨d,used,other⟩ := all a mem atA
    exact other (of_decide_eq_true fits used)

theorem restricted_minimal {kept : List (Grouped H n)} {xs : List (Reading H n)}
    (prior : kept ⊆ old) (limit : ∀ a ∈ kept, a.entries ⊆ b.entries)
    (enough : b.entries ⊆ kept.flatMap Grouped.entries ++ xs) :
    (remaining (restricted old b) b).length ≤ xs.length := by
  apply fewest
  intro x occ
  rcases List.mem_append.mp (enough occ) with saved | supplied
  · obtain ⟨a,mem,pos⟩ := List.mem_flatMap.mp saved
    have fits : a ∈ restricted old b :=
      List.mem_filter.mpr ⟨prior mem,decide_eq_true (limit a mem)⟩
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,fits,pos⟩)
  exact List.mem_append_right _ supplied


/-- With just one joint derivation, withholding one sibling forces
re-derivation of every distinct retained reading at this boundary. -/
theorem one_block {a : Grouped H n} (sub : b.entries ⊆ a.entries)
    (extra : c ∈ a.entries) (out : c ∉ b.entries) :
    remaining [a] b = [] ∧ remaining (restricted [a] b) b = b.entries.dedup := by
  constructor
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro x e
    obtain ⟨hit,miss⟩ := mem_remaining.mp e
    exact miss (List.mem_flatMap.mpr ⟨a,List.mem_cons_self,sub hit⟩)
  have no : ¬ a.entries ⊆ b.entries := fun all => out (all extra)
  simp [remaining,restricted,no]

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.QuestionTelescope.Group.Cover
