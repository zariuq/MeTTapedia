module

public import Mettapedia.Languages.MM0.Kernel.ProofChecking
public import Mettapedia.Languages.MM0.Kernel.ContextExtension

/-!
# Verified Top-Down Dummy-Variable Register Allocator for MM0 `ProofWitness`

Compacts the internal dummy bound variables (`index ≥ ctx.length`) of any
definition-free `Kernel.ProofWitness` by top-down dead-variable collection and
first-fit slot allocation.

At each `.theoremApp` node, any dummy variable from an ancestor that does not
occur in the current node's `arguments` is dead for the entire subtree (since
both the conclusion and every substituted hypothesis mention only variables of
`arguments`, and local hypotheses `hyps` mention only base variables `< ctx.length`).
Reclaiming dead slots reduces peak dummy count from `O(proof_size)` to
`O(max_node_arity * max_binder_depth)` — well within MMB's 55-bound-variable
format limit even on deep beta/delta normalization proofs.

Soundness (`compactProofWitness_checks`) is proved generically against
`Kernel.ProofWitness.Checks` for any base context whose regular variables
depend only on base variables `< ctx.length`.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.DummyCompaction

open Mettapedia.Languages.MM0.Kernel

/-- Context extended with `k` bound dummy variables of sort `dummySort`. -/
def extCtxS (ctx : Context) (dummySort k : Nat) : Context :=
  ctx ++ List.replicate k (.bound dummySort)

theorem extCtxS_length (ctx : Context) (s k : Nat) :
    (extCtxS ctx s k).length = ctx.length + k := by
  simp [extCtxS]

theorem extCtxS_getElem?_lt {ctx : Context} {s k i : Nat} (hi : i < ctx.length) :
    (extCtxS ctx s k)[i]? = ctx[i]? := by
  simp [extCtxS, List.getElem?_append_left hi]

theorem extCtxS_getElem?_ge {ctx : Context} {s k i : Nat}
    (hlo : ctx.length ≤ i) (hhi : i < ctx.length + k) :
    (extCtxS ctx s k)[i]? = some (.bound s) := by
  simp only [extCtxS, List.getElem?_append_right hlo, List.getElem?_replicate]
  have hlt : i - ctx.length < k := by omega
  simp [hlt]

theorem extCtxS_checks_mono {sig : TermSignature} {defs : Definition.Signature}
    {env : TheoremSignature} {ctx : Context} {s k₁ k₂ : Nat} {hyps : List Preterm}
    {pf : ProofWitness} {c : Preterm} (hle : k₁ ≤ k₂)
    (h : ProofWitness.Checks sig defs env (extCtxS ctx s k₁) hyps pf c) :
    ProofWitness.Checks sig defs env (extCtxS ctx s k₂) hyps pf c := by
  have hEq : extCtxS ctx s k₁ ++ List.replicate (k₂ - k₁) (.bound s) = extCtxS ctx s k₂ := by
    simp only [extCtxS, List.append_assoc, ← List.replicate_add]
    congr 2; omega
  rw [← hEq]
  exact h.weakenContext _

theorem extCtxS_checksList_mono {sig : TermSignature} {defs : Definition.Signature}
    {env : TheoremSignature} {ctx : Context} {s k₁ k₂ : Nat} {hyps : List Preterm}
    {pfs : List ProofWitness} {cs : List Preterm} (hle : k₁ ≤ k₂)
    (h : ProofWitness.ChecksList sig defs env (extCtxS ctx s k₁) hyps pfs cs) :
    ProofWitness.ChecksList sig defs env (extCtxS ctx s k₂) hyps pfs cs := by
  cases h with
  | nil => exact .nil
  | cons h1 h2 => exact .cons (extCtxS_checks_mono hle h1) (extCtxS_checksList_mono hle h2)

/-! ## Preterm and `ConvWitness` variable renaming -/

def renameVars (f : Nat → Nat) : Preterm → Preterm
  | .var i => .var (f i)
  | .term t => .term t
  | .app fn arg => .app (renameVars f fn) (renameVars f arg)

def renameConv (f : Nat → Nat) : ConvWitness → ConvWitness
  | .refl e => .refl (renameVars f e)
  | .symm c => .symm (renameConv f c)
  | .trans c₁ c₂ => .trans (renameConv f c₁) (renameConv f c₂)
  | .congruence sym cs => .congruence sym (cs.map (renameConv f))
  | .unfold sym args imgs => .unfold sym (args.map (renameVars f)) (imgs.map f)

theorem renameVars_id_of_eq {f : Nat → Nat} {e : Preterm}
    (heq : ∀ v, Preterm.Occurs v e → f v = v) :
    renameVars f e = e := by
  induction e with
  | var i => simp [renameVars, heq i .var]
  | term _ => rfl
  | app fn arg ih1 ih2 =>
    simp only [renameVars,
      ih1 (fun v hv => heq v (.function hv)),
      ih2 (fun v hv => heq v (.argument hv))]

theorem renameVars_congr {f g : Nat → Nat} {e : Preterm}
    (heq : ∀ v, Preterm.Occurs v e → f v = g v) :
    renameVars f e = renameVars g e := by
  induction e with
  | var i => simp [renameVars, heq i .var]
  | term _ => rfl
  | app fn arg ih1 ih2 =>
    simp only [renameVars,
      ih1 (fun v hv => heq v (.function hv)),
      ih2 (fun v hv => heq v (.argument hv))]

theorem renameVars_applyArgs (f : Nat → Nat) (fn : Preterm) (args : List Preterm) :
    renameVars f (Preterm.applyArgs fn args) =
      Preterm.applyArgs (renameVars f fn) (args.map (renameVars f)) := by
  induction args generalizing fn with
  | nil => rfl
  | cons a rest ih => exact ih (.app fn a)

theorem occurs_of_substitutes {args : List Preterm} {t u : Preterm} {v : Nat}
    (hs : Preterm.Substitutes (Substitution.ofList args) t u) (hv : Preterm.Occurs v u) :
    ∃ a ∈ args, Preterm.Occurs v a := by
  induction hs with
  | var hlk =>
    exact ⟨_, List.mem_of_getElem? hlk, hv⟩
  | term _ => cases hv
  | app _ _ ih1 ih2 =>
    cases hv with
    | function hf => exact ih1 hf
    | argument ha => exact ih2 ha

theorem renameVars_substitutes {f : Nat → Nat} {args : List Preterm} {t u : Preterm}
    (hs : Preterm.Substitutes (Substitution.ofList args) t u) :
    Preterm.Substitutes (Substitution.ofList (args.map (renameVars f))) t (renameVars f u) := by
  induction hs with
  | @var idx val hlk =>
    apply Preterm.Substitutes.var
    unfold Substitution.ofList at hlk
    change (args.map (renameVars f))[idx]? = some (renameVars f val)
    rw [List.getElem?_map, hlk]
    rfl
  | term idx => exact .term idx
  | app _ _ ih1 ih2 => exact .app ih1 ih2

theorem renameVars_substitutesList {f : Nat → Nat} {args ts us : List Preterm}
    (hs : List.Forall₂ (Preterm.Substitutes (Substitution.ofList args)) ts us) :
    List.Forall₂ (Preterm.Substitutes (Substitution.ofList (args.map (renameVars f))))
      ts (us.map (renameVars f)) := by
  induction hs with
  | nil => exact .nil
  | cons h _ ih => exact .cons (renameVars_substitutes h) ih

/-! ## Dummy variable collection -/

def collectDummies (B : Nat) : Preterm → List Nat
  | .var i => if B ≤ i then [i] else []
  | .term _ => []
  | .app fn arg => collectDummies B fn ++ collectDummies B arg

def collectConvDummies (B : Nat) : ConvWitness → List Nat
  | .refl e => collectDummies B e
  | .symm c => collectConvDummies B c
  | .trans c₁ c₂ => collectConvDummies B c₁ ++ collectConvDummies B c₂
  | .congruence _ cs => cs.flatMap (collectConvDummies B)
  | .unfold _ args imgs => args.flatMap (collectDummies B) ++ imgs.filter (fun i => decide (B ≤ i))

theorem mem_collectDummies_iff (B : Nat) (e : Preterm) (v : Nat) :
    v ∈ collectDummies B e ↔ B ≤ v ∧ Preterm.Occurs v e := by
  induction e with
  | var i =>
    unfold collectDummies
    split
    · rename_i hle
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨hle, .var⟩
      · rintro ⟨_, hv⟩; cases hv; rfl
    · rename_i hlt
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨hle, hv⟩; cases hv; exact hlt hle
  | term _ =>
    simp only [collectDummies, List.not_mem_nil, false_iff]
    rintro ⟨_, hv⟩; cases hv
  | app fn arg ih1 ih2 =>
    simp only [collectDummies, List.mem_append, ih1, ih2]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, .function h2⟩
      · exact ⟨h1, .argument h2⟩
    · rintro ⟨h1, h2⟩
      cases h2 with
      | function hf => exact .inl ⟨h1, hf⟩
      | argument ha => exact .inr ⟨h1, ha⟩

theorem mem_collectConvDummies_ge (B : Nat) (w : ConvWitness) (v : Nat)
    (hv : v ∈ collectConvDummies B w) : B ≤ v := by
  match w with
  | .refl e =>
    rw [collectConvDummies] at hv
    exact ((mem_collectDummies_iff B e v).mp hv).1
  | .symm c =>
    rw [collectConvDummies] at hv
    exact mem_collectConvDummies_ge B c v hv
  | .trans c₁ c₂ =>
    simp only [collectConvDummies, List.mem_append] at hv
    rcases hv with h1 | h2
    · exact mem_collectConvDummies_ge B c₁ v h1
    · exact mem_collectConvDummies_ge B c₂ v h2
  | .congruence _ cs =>
    simp only [collectConvDummies, List.mem_flatMap] at hv
    obtain ⟨c, hc, hvc⟩ := hv
    exact mem_collectConvDummies_ge B c v hvc
  | .unfold _ args imgs =>
    simp only [collectConvDummies, List.mem_append, List.mem_flatMap, List.mem_filter,
      decide_eq_true_eq] at hv
    rcases hv with ⟨a, _, hva⟩ | ⟨_, hle⟩
    · exact ((mem_collectDummies_iff B a v).mp hva).1
    · exact hle
termination_by sizeOf w

theorem conv_endpoints_dummies_in {sig : TermSignature} {ctx : Context} {w : ConvWitness}
    {l r : Preterm} {s : Nat} (B : Nat)
    (h : ConvWitness.Checks sig (fun _ => none) ctx w l r s) :
    (∀ v, Preterm.Occurs v l → B ≤ v → v ∈ collectConvDummies B w) ∧
    (∀ v, Preterm.Occurs v r → B ≤ v → v ∈ collectConvDummies B w) := by
  induction h using ConvWitness.Checks.rec
      (motive_2 := fun ws ls rs _ _ =>
        (∀ l ∈ ls, ∀ v, Preterm.Occurs v l → B ≤ v → v ∈ ws.flatMap (collectConvDummies B)) ∧
        (∀ r ∈ rs, ∀ v, Preterm.Occurs v r → B ≤ v → v ∈ ws.flatMap (collectConvDummies B))) with
  | refl _ =>
    exact ⟨fun v hv hle => by rw [collectConvDummies]; exact (mem_collectDummies_iff B _ v).mpr ⟨hle, hv⟩,
           fun v hv hle => by rw [collectConvDummies]; exact (mem_collectDummies_iff B _ v).mpr ⟨hle, hv⟩⟩
  | symm _ ih =>
    exact ⟨fun v hv hle => by rw [collectConvDummies]; exact ih.2 v hv hle,
           fun v hv hle => by rw [collectConvDummies]; exact ih.1 v hv hle⟩
  | trans _ _ ih1 ih2 =>
    exact ⟨fun v hv hle => by rw [collectConvDummies]; exact List.mem_append_left _ (ih1.1 v hv hle),
           fun v hv hle => by rw [collectConvDummies]; exact List.mem_append_right _ (ih2.2 v hv hle)⟩
  | congruence _ _ ih =>
    have hocApply : ∀ {args : List Preterm} {v : Nat} {sym : Nat},
        Preterm.Occurs v (Preterm.applyArgs (.term sym) args) → ∃ a ∈ args, Preterm.Occurs v a := by
      intro args v sym hoc
      have hgo : ∀ (fn : Preterm) (xs : List Preterm),
          Preterm.Occurs v (Preterm.applyArgs fn xs) →
          Preterm.Occurs v fn ∨ ∃ a ∈ xs, Preterm.Occurs v a := by
        intro fn xs
        induction xs generalizing fn with
        | nil => intro h0; exact .inl h0
        | cons x rest ihx =>
          intro h0
          rcases ihx (.app fn x) h0 with hfn | ⟨a, ha, hva⟩
          · cases hfn with
            | function hf => exact .inl hf
            | argument hx => exact .inr ⟨x, List.mem_cons_self, hx⟩
          · exact .inr ⟨a, List.mem_cons_of_mem _ ha, hva⟩
      rcases hgo (.term sym) args hoc with h0 | h1
      · cases h0
      · exact h1
    refine ⟨fun v hv hle => ?_, fun v hv hle => ?_⟩
    · obtain ⟨a, ha, hva⟩ := hocApply hv
      rw [collectConvDummies]
      exact ih.1 a ha v hva hle
    · obtain ⟨a, ha, hva⟩ := hocApply hv
      rw [collectConvDummies]
      exact ih.2 a ha v hva hle
  | unfold _ hunf _ =>
    cases hunf with
    | intro _ hdef _ _ _ => cases hdef
  | nil => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons _ _ _ _ ih1 ih2 =>
    refine ⟨fun a ha v hv hle => ?_, fun a ha v hv hle => ?_⟩
    · rcases List.mem_cons.mp ha with rfl | htl
      · exact List.mem_append_left _ (ih1.1 v hv hle)
      · exact List.mem_append_right _ (ih2.1 a htl v hv hle)
    · rcases List.mem_cons.mp ha with rfl | htl
      · exact List.mem_append_left _ (ih1.2 v hv hle)
      · exact List.mem_append_right _ (ih2.2 a htl v hv hle)

/-! ## First-fit slot allocator and `RenWF` invariant -/

def applyRen (B : Nat) (ρ : List (Nat × Nat)) (i : Nat) : Nat :=
  if i < B then i else (ρ.lookup i).getD i

def firstFreeFrom (used : List Nat) (start : Nat) : Nat → Nat
  | 0 => start
  | fuel + 1 => if used.contains start then firstFreeFrom used (start + 1) fuel else start

def allocFresh (B : Nat) (ρ : List (Nat × Nat)) : List Nat → List (Nat × Nat)
  | [] => ρ
  | v :: vs =>
    if ρ.any (fun p => p.1 == v) then allocFresh B ρ vs
    else
      let used := ρ.map Prod.snd
      let slot := firstFreeFrom used B (used.length + 1)
      allocFresh B ((v, slot) :: ρ) vs

def maxSlot (B : Nat) (ρ : List (Nat × Nat)) : Nat :=
  ρ.foldl (fun acc p => max acc (p.2 + 1)) B

theorem maxSlot_ge (B : Nat) (ρ : List (Nat × Nat)) : B ≤ maxSlot B ρ := by
  have hgo : ∀ (xs : List (Nat × Nat)) (init : Nat),
      init ≤ xs.foldl (fun acc p => max acc (p.2 + 1)) init := by
    intro xs
    induction xs with
    | nil => intro init; exact Nat.le_refl _
    | cons _ tl ih => intro init; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  exact hgo ρ B

theorem maxSlot_gt_of_mem {B : Nat} {ρ : List (Nat × Nat)} {p : Nat × Nat} (hp : p ∈ ρ) :
    p.2 < maxSlot B ρ := by
  have hgo : ∀ (xs : List (Nat × Nat)) (init : Nat), p ∈ xs →
      p.2 + 1 ≤ xs.foldl (fun acc q => max acc (q.2 + 1)) init := by
    intro xs
    induction xs with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
      intro init h
      rcases List.mem_cons.mp h with rfl | htl
      · exact Nat.le_trans (Nat.le_max_right _ _) (maxSlot_ge _ tl)
      · exact ih _ htl
  exact hgo ρ B hp

private theorem filter_ge_succ_le (xs : List Nat) (s : Nat) :
    (xs.filter (fun x => decide (s + 1 ≤ x))).length ≤
    (xs.filter (fun x => decide (s ≤ x))).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a tl ih =>
    simp only [List.filter_cons]
    by_cases h1 : s + 1 ≤ a
    · have h0 : s ≤ a := by omega
      simp only [h1, h0, decide_true, ↓reduceIte, List.length_cons]
      omega
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : s ≤ a
      · simp only [h0, decide_true, ↓reduceIte, List.length_cons]; omega
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem filter_ge_succ_lt {xs : List Nat} {s : Nat} (hmem : s ∈ xs) :
    (xs.filter (fun x => decide (s + 1 ≤ x))).length <
    (xs.filter (fun x => decide (s ≤ x))).length := by
  induction xs with
  | nil => cases hmem
  | cons a tl ih =>
    rcases List.mem_cons.mp hmem with hEq | htl
    · subst hEq
      simp only [List.filter_cons, show ¬ (s + 1 ≤ s) by omega, decide_false, Bool.false_eq_true,
        show s ≤ s by omega, decide_true, ↓reduceIte, List.length_cons]
      have hle := filter_ge_succ_le tl s
      omega
    · simp only [List.filter_cons]
      have hih := ih htl
      by_cases h1 : s + 1 ≤ a
      · have h0 : s ≤ a := by omega
        simp only [h1, h0, decide_true, ↓reduceIte, List.length_cons]; omega
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h0 : s ≤ a
        · simp only [h0, decide_true, ↓reduceIte, List.length_cons]; omega
        · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hih

theorem firstFreeFrom_spec (used : List Nat) (start fuel : Nat)
    (hfuel : (used.filter (fun x => decide (start ≤ x))).length < fuel) :
    firstFreeFrom used start fuel ∉ used ∧ start ≤ firstFreeFrom used start fuel := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    unfold firstFreeFrom
    cases hcont : used.contains start with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : start ∉ used := by simpa using hcont
      exact ⟨hnot, Nat.le_refl _⟩
    | true =>
      simp only [↓reduceIte]
      have hmem : start ∈ used := by simpa using hcont
      have hlt : (used.filter (fun x => decide (start + 1 ≤ x))).length < fuel :=
        Nat.lt_of_lt_of_le (filter_ge_succ_lt hmem) (Nat.le_of_lt_succ hfuel)
      obtain ⟨h1, h2⟩ := ih (start + 1) hlt
      exact ⟨h1, by omega⟩

/-- Well-formedness of an injective finite dummy-variable renaming table `ρ`. -/
structure RenWF (B : Nat) (ρ : List (Nat × Nat)) : Prop where
  keys_ge : ∀ p ∈ ρ, B ≤ p.1
  vals_ge : ∀ p ∈ ρ, B ≤ p.2
  keys_nodup : (ρ.map Prod.fst).Nodup
  vals_nodup : (ρ.map Prod.snd).Nodup

theorem renWF_nil (B : Nat) : RenWF B [] :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil, List.nodup_nil⟩

theorem renWF_filter {B : Nat} {ρ : List (Nat × Nat)} (hwf : RenWF B ρ)
    (pred : Nat × Nat → Bool) : RenWF B (ρ.filter pred) where
  keys_ge p hp := hwf.keys_ge p (List.mem_of_mem_filter hp)
  vals_ge p hp := hwf.vals_ge p (List.mem_of_mem_filter hp)
  keys_nodup := by
    have hsub : ((ρ.filter pred).map Prod.fst).Sublist (ρ.map Prod.fst) :=
      (List.filter_sublist).map Prod.fst
    exact hwf.keys_nodup.sublist hsub
  vals_nodup := by
    have hsub : ((ρ.filter pred).map Prod.snd).Sublist (ρ.map Prod.snd) :=
      (List.filter_sublist).map Prod.snd
    exact hwf.vals_nodup.sublist hsub

theorem lookup_eq_some_of_mem {ρ : List (Nat × Nat)}
    (hnd : (ρ.map Prod.fst).Nodup) {v s : Nat} (hmem : (v, s) ∈ ρ) :
    ρ.lookup v = some s := by
  induction ρ with
  | nil => cases hmem
  | cons hd tl ih =>
    obtain ⟨k, val⟩ := hd
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with hEq | htl
    · cases hEq; simp [List.lookup]
    · have hne : v ≠ k := by
        intro hEq; subst hEq
        exact hnd.1 (List.mem_map.mpr ⟨(v, s), htl, rfl⟩)
      simp [List.lookup, beq_false_of_ne hne, ih hnd.2 htl]

theorem mem_of_lookup_eq_some {ρ : List (Nat × Nat)} {v s : Nat}
    (h : ρ.lookup v = some s) : (v, s) ∈ ρ := by
  induction ρ with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    obtain ⟨k, val⟩ := hd
    unfold List.lookup at h
    split at h
    · rename_i heq
      cases h
      have : v = k := beq_iff_eq.mp heq
      subst this; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem applyRen_of_lt {B : Nat} {ρ : List (Nat × Nat)} {i : Nat} (hi : i < B) :
    applyRen B ρ i = i := by
  simp [applyRen, hi]

theorem applyRen_of_mem {B : Nat} {ρ : List (Nat × Nat)} (hwf : RenWF B ρ)
    {v s : Nat} (hmem : (v, s) ∈ ρ) :
    applyRen B ρ v = s := by
  have hge : B ≤ v := hwf.keys_ge (v, s) hmem
  have hnotlt : ¬ v < B := by omega
  simp [applyRen, hnotlt, lookup_eq_some_of_mem hwf.keys_nodup hmem]

theorem applyRen_mem_range {B : Nat} {ρ : List (Nat × Nat)} (hwf : RenWF B ρ)
    {v : Nat} (hv : v ∈ ρ.map Prod.fst) :
    B ≤ applyRen B ρ v ∧ applyRen B ρ v < maxSlot B ρ := by
  obtain ⟨⟨v', s⟩, hmem, hEq⟩ := List.mem_map.mp hv
  dsimp only at hEq; subst hEq
  rw [applyRen_of_mem hwf hmem]
  exact ⟨hwf.vals_ge _ hmem, maxSlot_gt_of_mem hmem⟩

theorem applyRen_inj {B : Nat} {ρ : List (Nat × Nat)} (hwf : RenWF B ρ)
    {v₁ v₂ : Nat}
    (h₁ : v₁ < B ∨ v₁ ∈ ρ.map Prod.fst) (h₂ : v₂ < B ∨ v₂ ∈ ρ.map Prod.fst)
    (heq : applyRen B ρ v₁ = applyRen B ρ v₂) : v₁ = v₂ := by
  rcases h₁ with h1lt | h1m
  · rcases h₂ with h2lt | h2m
    · rw [applyRen_of_lt h1lt, applyRen_of_lt h2lt] at heq; exact heq
    · obtain ⟨⟨v', s⟩, hmem, hEq⟩ := List.mem_map.mp h2m
      dsimp only at hEq; subst hEq
      rw [applyRen_of_lt h1lt, applyRen_of_mem hwf hmem] at heq
      have hge := hwf.vals_ge _ hmem
      omega
  · rcases h₂ with h2lt | h2m
    · obtain ⟨⟨v', s⟩, hmem, hEq⟩ := List.mem_map.mp h1m
      dsimp only at hEq; subst hEq
      rw [applyRen_of_mem hwf hmem, applyRen_of_lt h2lt] at heq
      have hge := hwf.vals_ge _ hmem
      omega
    · obtain ⟨⟨v₁', s₁⟩, hmem₁, hEq₁⟩ := List.mem_map.mp h1m
      obtain ⟨⟨v₂', s₂⟩, hmem₂, hEq₂⟩ := List.mem_map.mp h2m
      dsimp only at hEq₁ hEq₂; subst hEq₁ hEq₂
      rw [applyRen_of_mem hwf hmem₁, applyRen_of_mem hwf hmem₂] at heq
      subst heq
      -- Both (v₁', s₁) and (v₂', s₁) are in ρ with vals_nodup
      have huniq : ∀ (xs : List (Nat × Nat)), (xs.map Prod.snd).Nodup →
          ∀ {a b c : Nat}, (a, c) ∈ xs → (b, c) ∈ xs → a = b := by
        intro xs
        induction xs with
        | nil => intro _ _ _ _ h; cases h
        | cons hd tl ih =>
          intro hnd a b c ha hb
          rw [List.map_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp ha with rfl | hatl
          · rcases List.mem_cons.mp hb with hEq | hbtl
            · exact (Prod.mk.inj hEq).1.symm
            · exact absurd (List.mem_map.mpr ⟨(b, c), hbtl, rfl⟩) hnd.1
          · rcases List.mem_cons.mp hb with rfl | hbtl
            · exact absurd (List.mem_map.mpr ⟨(a, c), hatl, rfl⟩) hnd.1
            · exact ih hnd.2 hatl hbtl
      exact huniq ρ hwf.vals_nodup hmem₁ hmem₂

theorem allocFresh_spec {B : Nat} {ρ : List (Nat × Nat)} {ds : List Nat}
    (hwf : RenWF B ρ) (hds : ∀ v ∈ ds, B ≤ v) :
    let ρ' := allocFresh B ρ ds
    RenWF B ρ' ∧
    (∀ p ∈ ρ, p ∈ ρ') ∧
    (∀ v ∈ ds, v ∈ ρ'.map Prod.fst) := by
  induction ds generalizing ρ with
  | nil =>
    exact ⟨hwf, fun _ h => h, fun _ h => nomatch h⟩
  | cons v vs ih =>
    unfold allocFresh
    have hvGe : B ≤ v := hds v List.mem_cons_self
    have hvsGe : ∀ w ∈ vs, B ≤ w := fun w hw => hds w (List.mem_cons_of_mem _ hw)
    cases hany : ρ.any (fun p => p.1 == v) with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨hwf', hsub, hcov⟩ := ih hwf hvsGe
      refine ⟨hwf', hsub, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with hEq | htl
      · subst hEq
        obtain ⟨p, hpMem, hpEq⟩ := List.any_eq_true.mp hany
        have hp1 : p.1 = w := beq_iff_eq.mp hpEq
        exact List.mem_map.mpr ⟨p, hsub p hpMem, hp1⟩
      · exact hcov w htl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let used := ρ.map Prod.snd
      have hfiltLe : (used.filter (fun x => decide (B ≤ x))).length < used.length + 1 :=
        Nat.lt_succ_of_le (List.length_filter_le _ _)
      obtain ⟨hnotUsed, hslotGe⟩ := firstFreeFrom_spec used B (used.length + 1) hfiltLe
      have hvNotKey : v ∉ ρ.map Prod.fst := by
        intro hmem
        obtain ⟨p, hpMem, hpEq⟩ := List.mem_map.mp hmem
        have htrue : ρ.any (fun q => q.1 == v) = true :=
          List.any_eq_true.mpr ⟨p, hpMem, beq_iff_eq.mpr hpEq⟩
        rw [hany] at htrue; cases htrue
      let slot := firstFreeFrom used B (used.length + 1)
      have hwf1 : RenWF B ((v, slot) :: ρ) := {
        keys_ge := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | htl
          · exact hvGe
          · exact hwf.keys_ge p htl
        vals_ge := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | htl
          · exact hslotGe
          · exact hwf.vals_ge p htl
        keys_nodup := List.nodup_cons.mpr ⟨hvNotKey, hwf.keys_nodup⟩
        vals_nodup := List.nodup_cons.mpr ⟨hnotUsed, hwf.vals_nodup⟩
      }
      obtain ⟨hwf', hsub, hcov⟩ := ih hwf1 hvsGe
      refine ⟨hwf', fun p hp => hsub p (List.mem_cons_of_mem _ hp), fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with hEq | htl
      · subst hEq
        exact List.mem_map.mpr ⟨(w, slot), hsub _ List.mem_cons_self, rfl⟩
      · exact hcov w htl

/-! ## Preservation of typing, `HasVar`, admissibility, and conversion under `applyRen` -/

theorem renameVars_hasType {sig : TermSignature} {ctx : Context} {s k M : Nat}
    {ρ : List (Nat × Nat)} (hwf : RenWF ctx.length ρ) (hM : maxSlot ctx.length ρ ≤ M)
    {e : Preterm} {rem : Context} {r : Nat}
    (ht : Preterm.HasType sig (extCtxS ctx s k) e rem r)
    (hcov : ∀ v, Preterm.Occurs v e → v < ctx.length ∨ v ∈ ρ.map Prod.fst) :
    Preterm.HasType sig (extCtxS ctx s (M - ctx.length)) (renameVars (applyRen ctx.length ρ) e) rem r := by
  have hBLeM : ctx.length ≤ M := Nat.le_trans (maxSlot_ge ctx.length ρ) hM
  induction ht with
  | @var idx b hlk =>
    rcases hcov idx .var with hlt | hmem
    · rw [renameVars, applyRen_of_lt hlt]
      rw [extCtxS_getElem?_lt hlt] at hlk
      exact .var (by rw [extCtxS_getElem?_lt hlt]; exact hlk)
    · obtain ⟨hge, hltSlot⟩ := applyRen_mem_range hwf hmem
      have hidxGe : ctx.length ≤ idx := by
        obtain ⟨p, hpMem, hpEq⟩ := List.mem_map.mp hmem
        exact hpEq ▸ hwf.keys_ge p hpMem
      have hidxLt : idx < ctx.length + k := by
        have := (List.getElem?_eq_some_iff.mp hlk).1
        rw [extCtxS_length] at this; exact this
      rw [extCtxS_getElem?_ge hidxGe hidxLt, Option.some.injEq] at hlk
      subst hlk
      exact .var (extCtxS_getElem?_ge hge (by omega))
  | term hsig => exact .term hsig
  | @bound fn idx s' res rem' _ hlk ih =>
    have hfn := ih (fun v hv => hcov v (.function hv))
    rcases hcov idx (.argument .var) with hlt | hmem
    · rw [renameVars, renameVars, applyRen_of_lt hlt]
      rw [extCtxS_getElem?_lt hlt] at hlk
      exact .bound hfn (by rw [extCtxS_getElem?_lt hlt]; exact hlk)
    · obtain ⟨hge, hltSlot⟩ := applyRen_mem_range hwf hmem
      have hidxGe : ctx.length ≤ idx := by
        obtain ⟨p, hpMem, hpEq⟩ := List.mem_map.mp hmem
        exact hpEq ▸ hwf.keys_ge p hpMem
      have hidxLt : idx < ctx.length + k := by
        have := (List.getElem?_eq_some_iff.mp hlk).1
        rw [extCtxS_length] at this; exact this
      rw [extCtxS_getElem?_ge hidxGe hidxLt, Option.some.injEq] at hlk
      cases hlk
      exact .bound hfn (extCtxS_getElem?_ge hge (by omega))
  | regular _ _ ih1 ih2 =>
    exact .regular (ih1 (fun v hv => hcov v (.function hv)))
      (ih2 (fun v hv => hcov v (.argument hv)))

theorem renameVars_fitsBinder {sig : TermSignature} {ctx : Context} {s k M : Nat}
    {ρ : List (Nat × Nat)} (hwf : RenWF ctx.length ρ) (hM : maxSlot ctx.length ρ ≤ M)
    {e : Preterm} {b : Binder}
    (hf : Preterm.FitsBinder sig (extCtxS ctx s k) e b)
    (hcov : ∀ v, Preterm.Occurs v e → v < ctx.length ∨ v ∈ ρ.map Prod.fst) :
    Preterm.FitsBinder sig (extCtxS ctx s (M - ctx.length)) (renameVars (applyRen ctx.length ρ) e) b := by
  have hBLeM : ctx.length ≤ M := Nat.le_trans (maxSlot_ge ctx.length ρ) hM
  cases hf with
  | @bound idx s' hlk =>
    rcases hcov idx .var with hlt | hmem
    · rw [renameVars, applyRen_of_lt hlt]
      rw [extCtxS_getElem?_lt hlt] at hlk
      exact .bound (by rw [extCtxS_getElem?_lt hlt]; exact hlk)
    · obtain ⟨hge, hltSlot⟩ := applyRen_mem_range hwf hmem
      have hidxGe : ctx.length ≤ idx := by
        obtain ⟨p, hpMem, hpEq⟩ := List.mem_map.mp hmem
        exact hpEq ▸ hwf.keys_ge p hpMem
      have hidxLt : idx < ctx.length + k := by
        have := (List.getElem?_eq_some_iff.mp hlk).1
        rw [extCtxS_length] at this; exact this
      rw [extCtxS_getElem?_ge hidxGe hidxLt, Option.some.injEq] at hlk
      cases hlk
      exact .bound (extCtxS_getElem?_ge hge (by omega))
  | regular ht => exact .regular (renameVars_hasType hwf hM ht hcov)

theorem renameVars_hasVar_inv {ctx : Context} {s k M : Nat}
    {ρ : List (Nat × Nat)} (hwf : RenWF ctx.length ρ)
    (hregDeps : ∀ (i : Nat) sr deps, ctx[i]? = some (Binder.regular sr deps) → ∀ d ∈ deps, d < ctx.length)
    {y : Nat} {sy : Nat} (hyB : (extCtxS ctx s k)[y]? = some (.bound sy))
    (hyCov : y < ctx.length ∨ y ∈ ρ.map Prod.fst)
    {e : Preterm} (heCov : ∀ v, Preterm.Occurs v e → v < ctx.length ∨ v ∈ ρ.map Prod.fst)
    (hhv : Preterm.HasVar (extCtxS ctx s (M - ctx.length))
      (applyRen ctx.length ρ y) (renameVars (applyRen ctx.length ρ) e)) :
    Preterm.HasVar (extCtxS ctx s k) y e := by
  induction e with
  | var z =>
    simp only [renameVars] at hhv
    generalize hfz : applyRen ctx.length ρ z = fz at hhv
    generalize hfy : applyRen ctx.length ρ y = fy at hhv
    cases hhv with
    | bound _ =>
      have hzy : z = y := applyRen_inj hwf (heCov z .var) hyCov (hfz.trans hfy.symm)
      subst hzy
      exact .bound hyB
    | @regular _ sr deps hlk hmem =>
      have hfzLt : fz < ctx.length := by
        by_contra hge
        have hge' : ctx.length ≤ fz := Nat.le_of_not_lt hge
        have hltLen : fz < ctx.length + (M - ctx.length) := by
          have := (List.getElem?_eq_some_iff.mp hlk).1
          rw [extCtxS_length] at this; exact this
        rw [extCtxS_getElem?_ge hge' hltLen] at hlk
        cases hlk
      have hzLt : z < ctx.length := by
        rcases heCov z .var with hlt | hm
        · exact hlt
        · exact absurd (applyRen_mem_range hwf hm).1 (by omega)
      have hfzEq : fz = z := hfz.symm.trans (applyRen_of_lt hzLt)
      rw [hfzEq, extCtxS_getElem?_lt hzLt] at hlk
      have hfyLt : fy < ctx.length := hregDeps z sr deps hlk _ hmem
      have hyLt : y < ctx.length := by
        rcases hyCov with hlt | hm
        · exact hlt
        · exact absurd (applyRen_mem_range hwf hm).1 (by omega)
      have hfyEq : fy = y := hfy.symm.trans (applyRen_of_lt hyLt)
      rw [hfyEq] at hmem
      exact .regular (by rw [extCtxS_getElem?_lt hzLt]; exact hlk) hmem
  | term _ => simp only [renameVars] at hhv; cases hhv
  | app fn arg ih1 ih2 =>
    simp only [renameVars] at hhv
    cases hhv with
    | function hf => exact .function (ih1 (fun v hv => heCov v (.function hv)) hf)
    | argument ha => exact .argument (ih2 (fun v hv => heCov v (.argument hv)) ha)

theorem renameVars_admissible {sig : TermSignature} {ctx formal : Context} {s k M : Nat}
    {ρ : List (Nat × Nat)} (hwf : RenWF ctx.length ρ) (hM : maxSlot ctx.length ρ ≤ M)
    (hregDeps : ∀ (i : Nat) sr deps, ctx[i]? = some (Binder.regular sr deps) → ∀ d ∈ deps, d < ctx.length)
    {args : List Preterm}
    (hadm : Substitution.Admissible sig formal (extCtxS ctx s k) args)
    (hcov : ∀ a ∈ args, ∀ v, Preterm.Occurs v a → v < ctx.length ∨ v ∈ ρ.map Prod.fst) :
    Substitution.Admissible sig formal (extCtxS ctx s (M - ctx.length))
      (args.map (renameVars (applyRen ctx.length ρ))) := by
  let f := applyRen ctx.length ρ
  have htyped : List.Forall₂ (Preterm.FitsBinder sig (extCtxS ctx s (M - ctx.length)))
      (args.map (renameVars f)) formal := by
    have hfa := hadm.typed
    clear hadm hregDeps
    induction hfa with
    | nil => exact .nil
    | cons hf _ ih =>
      exact .cons (renameVars_fitsBinder hwf hM hf (hcov _ List.mem_cons_self))
        (ih (fun a ha => hcov a (List.mem_cons_of_mem _ ha)))
  refine ⟨htyped, ?_⟩
  have hentriesMap : Substitution.entries formal (args.map (renameVars f)) =
      (Substitution.entries formal args).map (fun e => ((e.1.1, renameVars f e.1.2), e.2)) := by
    unfold Substitution.entries
    have hzip : formal.zip (args.map (renameVars f)) =
        (formal.zip args).map (fun p => (p.1, renameVars f p.2)) := by
      clear hadm htyped hcov hregDeps
      induction formal generalizing args with
      | nil => simp
      | cons b bs ih =>
        cases args with
        | nil => simp
        | cons a rest => simp [ih]
    rw [hzip, List.zipIdx_map]
    rfl
  intro entry hEntryMem
  rw [hentriesMap] at hEntryMem
  obtain ⟨e₀, he₀Mem, rfl⟩ := List.mem_map.mp hEntryMem
  intro sb img hEq other hOtherMem hNotDep hHasVar
  rw [hentriesMap] at hOtherMem
  obtain ⟨o₀, ho₀Mem, rfl⟩ := List.mem_map.mp hOtherMem
  have hpairE : e₀.1 ∈ formal.zip args := List.fst_mem_of_mem_zipIdx he₀Mem
  have hpairO : o₀.1 ∈ formal.zip args := List.fst_mem_of_mem_zipIdx ho₀Mem
  have hfitsE : Preterm.FitsBinder sig (extCtxS ctx s k) e₀.1.2 e₀.1.1 :=
    List.forall₂_zip hadm.typed.flip hpairE
  have hEq1 : e₀.1.1 = .bound sb := (Prod.mk.inj hEq).1
  have hEq2 : renameVars f e₀.1.2 = .var img := (Prod.mk.inj hEq).2
  rw [hEq1] at hfitsE
  generalize he0Eq : e₀.1.2 = e0val at hfitsE hEq2
  cases hfitsE with
  | @bound y _ hyB =>
    rw [renameVars] at hEq2
    have himgEq : f y = img := Preterm.var.inj hEq2
    subst himgEq
    have hyMemArgs : Preterm.var y ∈ args := he0Eq ▸ (List.of_mem_zip hpairE).2
    have hoMemArgs : o₀.1.2 ∈ args := (List.of_mem_zip hpairO).2
    have hHasVarOrig : Preterm.HasVar (extCtxS ctx s k) y o₀.1.2 :=
      renameVars_hasVar_inv hwf hregDeps hyB (hcov _ hyMemArgs y .var)
        (hcov _ hoMemArgs) hHasVar
    have hRow := hadm.independent e₀ he₀Mem sb y (Prod.ext hEq1 he0Eq) o₀ ho₀Mem hNotDep
    exact hRow hHasVarOrig

theorem renameConv_checks {sig : TermSignature} {ctx : Context} {s k M : Nat}
    {ρ : List (Nat × Nat)} (hwf : RenWF ctx.length ρ) (hM : maxSlot ctx.length ρ ≤ M)
    {w : ConvWitness} {l r : Preterm} {sort : Nat}
    (hchk : ConvWitness.Checks sig (fun _ => none) (extCtxS ctx s k) w l r sort)
    (hcov : ∀ v ∈ collectConvDummies ctx.length w, v ∈ ρ.map Prod.fst) :
    ConvWitness.Checks sig (fun _ => none) (extCtxS ctx s (M - ctx.length))
      (renameConv (applyRen ctx.length ρ) w)
      (renameVars (applyRen ctx.length ρ) l)
      (renameVars (applyRen ctx.length ρ) r) sort := by
  let f := applyRen ctx.length ρ
  have hcovTerm : ∀ (e : Preterm), (∀ v ∈ collectDummies ctx.length e, v ∈ ρ.map Prod.fst) →
      ∀ v, Preterm.Occurs v e → v < ctx.length ∨ v ∈ ρ.map Prod.fst := by
    intro e he v hv
    by_cases hlt : v < ctx.length
    · exact .inl hlt
    · exact .inr (he v ((mem_collectDummies_iff ctx.length e v).mpr ⟨Nat.le_of_not_lt hlt, hv⟩))
  induction hchk using ConvWitness.Checks.rec
      (motive_2 := fun ws ls rs bs _ =>
        (∀ v ∈ ws.flatMap (collectConvDummies ctx.length), v ∈ ρ.map Prod.fst) →
        ConvWitness.ChecksArgs sig (fun _ => none) (extCtxS ctx s (M - ctx.length))
          (ws.map (renameConv f)) (ls.map (renameVars f)) (rs.map (renameVars f)) bs) with
  | refl ht =>
    rw [collectConvDummies] at hcov
    rw [renameConv]
    exact .refl (renameVars_hasType hwf hM ht (hcovTerm _ hcov))
  | symm _ ih =>
    rw [collectConvDummies] at hcov
    rw [renameConv]
    exact .symm (ih hcov)
  | trans _ _ ih1 ih2 =>
    rw [collectConvDummies] at hcov
    rw [renameConv]
    exact .trans
      (ih1 (fun v hv => hcov v (List.mem_append_left _ hv)))
      (ih2 (fun v hv => hcov v (List.mem_append_right _ hv)))
  | congruence hsig _ ih =>
    rw [collectConvDummies] at hcov
    simpa [renameConv, renameVars_applyArgs] using .congruence hsig (ih hcov)
  | unfold _ hunf _ =>
    cases hunf with
    | intro _ hdef _ _ _ => cases hdef
  | nil => exact .nil
  | cons hfl hfr hcw _ ih1 ih2 =>
    rename_i hcovL
    have hcov1 : ∀ v ∈ collectConvDummies ctx.length _, v ∈ ρ.map Prod.fst :=
      fun v hv => hcovL v (List.mem_append_left _ hv)
    have hcov2 : ∀ v ∈ List.flatMap (collectConvDummies ctx.length) _, v ∈ ρ.map Prod.fst :=
      fun v hv => hcovL v (List.mem_append_right _ hv)
    have ⟨hEpL, hEpR⟩ := conv_endpoints_dummies_in ctx.length hcw
    exact .cons
      (renameVars_fitsBinder hwf hM hfl (fun v hv =>
        if hlt : v < ctx.length then .inl hlt else .inr (hcov1 v (hEpL v hv (Nat.le_of_not_lt hlt)))))
      (renameVars_fitsBinder hwf hM hfr (fun v hv =>
        if hlt : v < ctx.length then .inl hlt else .inr (hcov1 v (hEpR v hv (Nat.le_of_not_lt hlt)))))
      (ih1 hcov1) (ih2 hcov2)

/-! ## Top-down dummy compaction algorithm and soundness theorem -/

mutual
/-- Compact internal dummies (`≥ B`) of a `ProofWitness` top-down under live renaming `ρ`.
Returns `(compactedWitness, maxUsedSlot)` with `B ≤ maxUsedSlot`. -/
def compactProof (B : Nat) (ρ : List (Nat × Nat)) : ProofWitness → ProofWitness × Nat
  | .hyp i => (.hyp i, B)
  | .theoremApp idx args prems =>
    let ds := (args.flatMap (collectDummies B)).eraseDups
    let ρKeep := ρ.filter (fun p => ds.contains p.1)
    let ρNode := allocFresh B ρKeep ds
    let f := applyRen B ρNode
    let args' := args.map (renameVars f)
    let nodeMax := maxSlot B ρNode
    let (prems', premsMax) := compactProofList B ρNode prems
    (.theoremApp idx args' prems', max nodeMax premsMax)
  | .conversion w child =>
    let ds := (collectConvDummies B w).eraseDups
    let ρKeep := ρ.filter (fun p => ds.contains p.1)
    let ρNode := allocFresh B ρKeep ds
    let f := applyRen B ρNode
    let nodeMax := maxSlot B ρNode
    let (child', childMax) := compactProof B ρNode child
    (.conversion (renameConv f w) child', max nodeMax childMax)

def compactProofList (B : Nat) (ρ : List (Nat × Nat)) : List ProofWitness → List ProofWitness × Nat
  | [] => ([], B)
  | p :: ps =>
    let (p', m1) := compactProof B ρ p
    let (ps', m2) := compactProofList B ρ ps
    (p' :: ps', max m1 m2)
end

theorem compactProof_ge (B : Nat) :
    ∀ (pf : ProofWitness) (ρ : List (Nat × Nat)), B ≤ (compactProof B ρ pf).2
  | .hyp _, _ => Nat.le_refl _
  | .theoremApp _ _ _, _ => Nat.le_trans (maxSlot_ge B _) (Nat.le_max_left _ _)
  | .conversion _ _, _ => Nat.le_trans (maxSlot_ge B _) (Nat.le_max_left _ _)

theorem compactProofList_ge (B : Nat) :
    ∀ (ps : List ProofWitness) (ρ : List (Nat × Nat)), B ≤ (compactProofList B ρ ps).2
  | [], _ => Nat.le_refl _
  | p :: _, ρ => Nat.le_trans (compactProof_ge B p ρ) (Nat.le_max_left _ _)

/-- Top-level entry point: compact internal dummy variables (`≥ baseLen`) of `pf`,
returning `(compactedProof, newNumDummies)`. -/
def compactProofWitness (baseLen : Nat) (pf : ProofWitness) : ProofWitness × Nat :=
  let (pf', mx) := compactProof baseLen [] pf
  (pf', mx - baseLen)

private theorem compactProof_checks_aux
    {sig : TermSignature} {env : TheoremSignature}
    {ctx : Context} {s k : Nat} {hyps : List Preterm}
    (hregDeps : ∀ (i : Nat) sr deps, ctx[i]? = some (Binder.regular sr deps) → ∀ d ∈ deps, d < ctx.length)
    (hhyps : ∀ h ∈ hyps, Preterm.VarsBelow ctx.length h)
    {pf : ProofWitness} {c : Preterm}
    (hchk : ProofWitness.Checks sig (fun _ => none) env (extCtxS ctx s k) hyps pf c) :
    ∀ (ρ : List (Nat × Nat)),
      RenWF ctx.length ρ →
      (∀ v, Preterm.Occurs v c → v < ctx.length ∨ v ∈ ρ.map Prod.fst) →
      ProofWitness.Checks sig (fun _ => none) env
        (extCtxS ctx s ((compactProof ctx.length ρ pf).2 - ctx.length)) hyps
        (compactProof ctx.length ρ pf).1 (renameVars (applyRen ctx.length ρ) c) := by
  let B := ctx.length
  induction hchk using ProofWitness.Checks.rec
      (motive_2 := fun ps cs _ =>
        ∀ (ρ : List (Nat × Nat)),
          RenWF B ρ →
          (∀ c ∈ cs, ∀ v, Preterm.Occurs v c → v < B ∨ v ∈ ρ.map Prod.fst) →
          ProofWitness.ChecksList sig (fun _ => none) env
            (extCtxS ctx s ((compactProofList B ρ ps).2 - B)) hyps
            (compactProofList B ρ ps).1 (cs.map (renameVars (applyRen B ρ)))) with
  | @hyp idx e hlk =>
    intro ρ _ _
    dsimp only [compactProof]
    have hvb : Preterm.VarsBelow B e := hhyps e (List.mem_of_getElem? hlk)
    have hId : renameVars (applyRen B ρ) e = e :=
      renameVars_id_of_eq fun v hv => applyRen_of_lt (hvb.occurs_lt hv)
    rw [hId]
    exact .hyp hlk
  | @theoremApp idx decl args prems inst hsig hinst _ ih =>
    intro ρ hwfρ hcovC
    dsimp only [compactProof]
    let ds := (args.flatMap (collectDummies B)).eraseDups
    let ρKeep := ρ.filter (fun p => ds.contains p.1)
    let ρNode := allocFresh B ρKeep ds
    let nodeMax := maxSlot B ρNode
    let pRes := compactProofList B ρNode prems
    let M' := max nodeMax pRes.2
    have hdsGe : ∀ v ∈ ds, B ≤ v := by
      intro v hv
      have hv0 := List.mem_eraseDups.mp hv
      obtain ⟨a, _, hva⟩ := List.mem_flatMap.mp hv0
      exact ((mem_collectDummies_iff B a v).mp hva).1
    have hwfKeep : RenWF B ρKeep := renWF_filter hwfρ _
    obtain ⟨hwfNode, hkeepSub, hdsCov⟩ := allocFresh_spec hwfKeep hdsGe
    have hargsCov : ∀ a ∈ args, ∀ v, Preterm.Occurs v a → v < B ∨ v ∈ ρNode.map Prod.fst := by
      intro a ha v hv
      by_cases hlt : v < B
      · exact .inl hlt
      · right
        have hv0 : v ∈ args.flatMap (collectDummies B) :=
          List.mem_flatMap.mpr ⟨a, ha, (mem_collectDummies_iff B a v).mpr ⟨Nat.le_of_not_lt hlt, hv⟩⟩
        exact hdsCov v (List.mem_eraseDups.mpr hv0)
    have hconclAgree : renameVars (applyRen B ρNode) inst.conclusion =
        renameVars (applyRen B ρ) inst.conclusion := by
      apply renameVars_congr
      intro v hv
      rcases hcovC v hv with hlt | hmem
      · rw [applyRen_of_lt hlt, applyRen_of_lt hlt]
      · obtain ⟨a, ha, hva⟩ := occurs_of_substitutes hinst.conclusion hv
        obtain ⟨⟨v', slot⟩, hpMem, hpEq⟩ := List.mem_map.mp hmem
        dsimp only at hpEq; subst hpEq
        have hvGe : B ≤ v' := hwfρ.keys_ge _ hpMem
        have hvDs : v' ∈ ds :=
          List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨a, ha, (mem_collectDummies_iff B a v').mpr ⟨hvGe, hva⟩⟩)
        have hpKeep : (v', slot) ∈ ρKeep :=
          List.mem_filter.mpr ⟨hpMem, by simpa using hvDs⟩
        rw [applyRen_of_mem hwfNode (hkeepSub _ hpKeep), applyRen_of_mem hwfρ hpMem]
    have hpremsCov : ∀ c ∈ inst.hypotheses, ∀ v, Preterm.Occurs v c → v < B ∨ v ∈ ρNode.map Prod.fst := by
      intro c hc v hv
      have hfa := hinst.hypotheses
      have hsub : ∃ t, Preterm.Substitutes (Substitution.ofList args) t c := by
        clear ih
        generalize decl.hypotheses = dhyps at hfa
        generalize inst.hypotheses = ihyps at hfa hc
        induction hfa with
        | nil => cases hc
        | cons h1 _ ihr =>
          rcases List.mem_cons.mp hc with rfl | htl
          · exact ⟨_, h1⟩
          · exact ihr htl
      obtain ⟨_, hsubC⟩ := hsub
      obtain ⟨a, ha, hva⟩ := occurs_of_substitutes hsubC hv
      exact hargsCov a ha v hva
    have hpremsChk := ih ρNode hwfNode hpremsCov
    have hpremsChkM : ProofWitness.ChecksList sig (fun _ => none) env (extCtxS ctx s (M' - B)) hyps
        pRes.1 (inst.hypotheses.map (renameVars (applyRen B ρNode))) :=
      extCtxS_checksList_mono (Nat.sub_le_sub_right (Nat.le_max_right _ _) B) hpremsChk
    have hadm' : Substitution.Admissible sig decl.arguments (extCtxS ctx s (M' - B))
        (args.map (renameVars (applyRen B ρNode))) :=
      renameVars_admissible hwfNode (Nat.le_max_left _ _) hregDeps hinst.admissible hargsCov
    have hinst' : TheoremDecl.Instantiates sig (extCtxS ctx s (M' - B)) decl
        (args.map (renameVars (applyRen B ρNode)))
        ⟨inst.hypotheses.map (renameVars (applyRen B ρNode)),
         renameVars (applyRen B ρNode) inst.conclusion⟩ :=
      ⟨hadm', renameVars_substitutesList hinst.hypotheses, renameVars_substitutes hinst.conclusion⟩
    rw [← hconclAgree]
    exact .theoremApp hsig hinst' hpremsChkM
  | @conversion w child left right sort hconv _ ih =>
    intro ρ hwfρ hcovR
    dsimp only [compactProof]
    let ds := (collectConvDummies B w).eraseDups
    let ρKeep := ρ.filter (fun p => ds.contains p.1)
    let ρNode := allocFresh B ρKeep ds
    let nodeMax := maxSlot B ρNode
    let cRes := compactProof B ρNode child
    let M' := max nodeMax cRes.2
    have hdsGe : ∀ v ∈ ds, B ≤ v := fun v hv =>
      mem_collectConvDummies_ge B w v (List.mem_eraseDups.mp hv)
    have hwfKeep : RenWF B ρKeep := renWF_filter hwfρ _
    obtain ⟨hwfNode, hkeepSub, hdsCov⟩ := allocFresh_spec hwfKeep hdsGe
    have ⟨hEpL, hEpR⟩ := conv_endpoints_dummies_in B hconv
    have hrightAgree : renameVars (applyRen B ρNode) right = renameVars (applyRen B ρ) right := by
      apply renameVars_congr
      intro v hv
      rcases hcovR v hv with hlt | hmem
      · rw [applyRen_of_lt hlt, applyRen_of_lt hlt]
      · obtain ⟨⟨v', slot⟩, hpMem, hpEq⟩ := List.mem_map.mp hmem
        dsimp only at hpEq; subst hpEq
        have hvGe : B ≤ v' := hwfρ.keys_ge _ hpMem
        have hvDs : v' ∈ ds := List.mem_eraseDups.mpr (hEpR v' hv hvGe)
        have hpKeep : (v', slot) ∈ ρKeep := List.mem_filter.mpr ⟨hpMem, by simpa using hvDs⟩
        rw [applyRen_of_mem hwfNode (hkeepSub _ hpKeep), applyRen_of_mem hwfρ hpMem]
    have hleftCov : ∀ v, Preterm.Occurs v left → v < B ∨ v ∈ ρNode.map Prod.fst := fun v hv =>
      if hlt : v < B then .inl hlt
      else .inr (hdsCov v (List.mem_eraseDups.mpr (hEpL v hv (Nat.le_of_not_lt hlt))))
    have hconv' := renameConv_checks hwfNode (Nat.le_max_left nodeMax cRes.2) hconv
      (fun v hv => hdsCov v (List.mem_eraseDups.mpr hv))
    have hchild' := extCtxS_checks_mono (Nat.sub_le_sub_right (Nat.le_max_right nodeMax cRes.2) B)
      (ih ρNode hwfNode hleftCov)
    rw [← hrightAgree]
    exact .conversion hconv' hchild'
  | nil => exact .nil
  | cons _ _ ih1 ih2 =>
    rename_i ρ hwfρ hcov
    dsimp only [compactProofList]
    have h1 := ih1 ρ hwfρ (hcov _ List.mem_cons_self)
    have h2 := ih2 ρ hwfρ (fun c hc => hcov c (List.mem_cons_of_mem _ hc))
    exact .cons
      (extCtxS_checks_mono (Nat.sub_le_sub_right (Nat.le_max_left _ _) B) h1)
      (extCtxS_checksList_mono (Nat.sub_le_sub_right (Nat.le_max_right _ _) B) h2)

/-- **Main soundness theorem for `compactProofWitness`**:
compacting any checked definition-free MM0 proof witness preserves `Kernel.ProofWitness.Checks`
for the exact same hypotheses and conclusion, using only `res.2` internal dummy bound variables. -/
theorem compactProofWitness_checks
    {sig : TermSignature} {env : TheoremSignature}
    {ctx : Context} {s k : Nat} {hyps : List Preterm} {concl : Preterm} {pf : ProofWitness}
    (hregDeps : ∀ (i : Nat) sr deps, ctx[i]? = some (Binder.regular sr deps) → ∀ d ∈ deps, d < ctx.length)
    (hhyps : ∀ h ∈ hyps, Preterm.VarsBelow ctx.length h)
    (hconcl : Preterm.VarsBelow ctx.length concl)
    (hchk : ProofWitness.Checks sig (fun _ => none) env (extCtxS ctx s k) hyps pf concl) :
    let res := compactProofWitness ctx.length pf
    ProofWitness.Checks sig (fun _ => none) env (extCtxS ctx s res.2) hyps res.1 concl := by
  have h1 := compactProof_checks_aux hregDeps hhyps hchk [] (renWF_nil ctx.length)
    (fun v hv => .inl (hconcl.occurs_lt hv))
  have hId : renameVars (applyRen ctx.length []) concl = concl :=
    renameVars_id_of_eq fun v hv => applyRen_of_lt (hconcl.occurs_lt hv)
  simpa [compactProofWitness, hId] using h1

end Mettapedia.Languages.MM0.LeanLogic.DummyCompaction
