module

public import Mettapedia.OSLF.Syntax.NominalQuotient
public import Mettapedia.OSLF.Syntax.ContextualFamily

/-!
# Capture-avoiding substitution of raw nominal terms

Substitution of raw terms for atoms, and instantiation of metavariables by named abstractions,
compared with the existing native operations: capture-avoiding substitution `bind` of the binding
signature and contextual instantiation `ContextualFamily.instantiate`.

* `Raw.subst θ t` replaces every free atom `a` of `t` by `θ a`, leaving binders where they are. It is
  capture-avoiding exactly when no binder of `t` captures a free atom of a substituted term
  (`Raw.Avoids θ t`). `Raw.substCA θ t` is that operation: it returns the result when nothing is
  captured and refuses (`none`) otherwise (`Raw.substCA_eq_none_iff`).
* **(c) Substitution compatibility** (`Raw.read_subst`): when `θ` sends the atoms of a context `ν` to
  terms reading in `ν'` as a native substitution `σ`, a capture-avoiding substitution reads as
  `bind σ` of the reading. For one atom this is native plugging `inst` (`Raw.read_subst_single`).
* **Second-order instantiation** (`Raw.instantiate`): a metavariable occurrence `X(t₁, …, tₙ)` of the
  signature `ContextualFamily.signature S source` becomes the body assigned to `X` with its parameter
  atoms substituted by the instantiated arguments. When the nominal assignment reads as a native
  assignment `σ`, instantiation reads as `ContextualFamily.instantiate σ` (`Raw.read_instantiate`).
  Every native assignment is the reading of a nominal one (`NominalAssignment.ofAssignment`).
* **Substitution and instantiation respect alpha-equivalence** (`Raw.subst_alphaEq`,
  `Raw.instantiate_alphaEq`): alpha-equivalent inputs give alpha-equivalent results whenever both
  avoid capture.
* Reading is natural in the context (`Raw.read_eq_map_rename`): changing the context along a renaming
  of native variables renames the reading.

## References

* A. M. Pitts (2013), *Nominal Sets*, Cambridge University Press, ch. 8 (capture-avoiding
  substitution on alpha-equivalence classes).
* M. J. Gabbay and A. M. Pitts (2002), *A New Approach to Abstract Syntax with Variable Binding*,
  Formal Aspects of Computing 13, 341–363.
* A. Stoughton (1988), *Substitution Revisited*, Theoretical Computer Science 59, 317–325.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.Nominal

variable {S : Signature} [DecidableEq S.Srt]

/-! ## Reading is natural in the context -/

omit [DecidableEq S.Srt] in
/-- Lifting a renaming fixes the bound prefix. -/
private theorem liftRen_injPrefix {Γ Δ : Ctx S} (ρ : Ren S Γ Δ) (bs : List S.Srt) {s : S.Srt}
    (v : Var bs s) : liftRen ρ bs s (injPrefix (Γ := Γ) bs v) = injPrefix (Γ := Δ) bs v := by
  have h1 := liftSub_var_comp ρ bs s (injPrefix (Γ := Γ) bs v)
  have h2 := liftSub_injPrefix (fun r y => Term.var (S := S) (ρ r y)) bs v
  have := h1.symm.trans h2
  injection this

mutual
/-- **Reading is natural in the context**: if the context `ν₂` finds every free atom of `u` at the
image under `ρ` of where `ν₁` finds it, the reading in `ν₂` is the renamed reading in `ν₁`. -/
theorem Raw.read_eq_map_rename : ∀ {Γ Δ : Ctx S} (ρ : Ren S Γ Δ) (ν₁ : Names Γ) (ν₂ : Names Δ)
    {s : S.Srt} (u : Raw S s), (∀ a ∈ u.free, ν₂.find a = (ν₁.find a).map (ρ a.sort)) →
    u.read ν₂ = (u.read ν₁).map (rename ρ)
  | _, _, ρ, ν₁, ν₂, s, .atom n, h => by
      rw [Raw.read_atom, Raw.read_atom, h ⟨s, n⟩ (by simp), Option.map_map, Option.map_map]
      rfl
  | _, _, ρ, ν₁, ν₂, _, .op o args, h => by
      rw [Raw.read_op, Raw.read_op, RawArgs.read_eq_map_renameArgs ρ ν₁ ν₂ args h,
        Option.map_map, Option.map_map]
      rfl

theorem RawArgs.read_eq_map_renameArgs : ∀ {Γ Δ : Ctx S} (ρ : Ren S Γ Δ) (ν₁ : Names Γ)
    (ν₂ : Names Δ) {as : List (List S.Srt × S.Srt)} (args : RawArgs S as),
    (∀ a ∈ args.free, ν₂.find a = (ν₁.find a).map (ρ a.sort)) →
    args.read ν₂ = (args.read ν₁).map (renameArgs ρ)
  | _, _, _, _, _, _, .nil, _ => rfl
  | _, _, ρ, ν₁, ν₂, _, .cons (bs := bs) xs t tl, h => by
      rw [RawArgs.free_cons] at h
      rw [RawArgs.read_cons, RawArgs.read_cons,
        Raw.read_eq_map_rename (liftRen ρ bs) (xs.append ν₁) (xs.append ν₂) t (fun a ha => ?_),
        RawArgs.read_eq_map_renameArgs ρ ν₁ ν₂ tl (fun a ha => h a (Finset.mem_union_right _ ha))]
      · cases t.read (xs.append ν₁) <;> cases tl.read ν₁ <;> rfl
      · by_cases hx : a ∈ xs.atoms
        · rw [Names.find_append_of_mem _ _ hx, Names.find_append_of_mem _ _ hx, Option.map_map]
          congr 1
          funext v
          exact (liftRen_injPrefix ρ bs v).symm
        · rw [Names.find_append_of_notMem _ _ hx, Names.find_append_of_notMem _ _ hx,
            h a (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, by simpa using hx⟩)),
            Option.map_map, Option.map_map]
          congr 1
          funext v
          exact (liftRen_weakenVar ρ v bs).symm
end

/-- A term with no free atom among the binders `xs` reads under `xs` as its weakened reading. -/
theorem Raw.read_append_of_disjoint {bs : List S.Srt} {Γ : Ctx S} (xs : Names bs) (ν : Names Γ)
    {s : S.Srt} (u : Raw S s) (h : ∀ a ∈ u.free, a ∉ xs.atoms) :
    u.read (xs.append ν) = (u.read ν).map (Binding.rename fun _ v => weakenVar bs v) :=
  Raw.read_eq_map_rename _ ν (xs.append ν) u fun a ha =>
    Names.find_append_of_notMem xs ν (h a ha)

/-! ## Substitution of raw terms for atoms -/

/-- A **substitution** of raw terms for atoms: a term of each atom's sort. -/
abbrev Subst (S : Signature) : Type := (a : Atom S.Srt) → Raw S a.sort

namespace Subst

/-- The identity substitution: every atom is sent to itself. -/
def id : Subst S := fun a => .atom a.name

/-- Binders shadow: the substitution under the binders `xs` sends the atoms of `xs` to
themselves. -/
def hide (θ : Subst S) {bs : List S.Srt} (xs : Names bs) : Subst S :=
  fun a => if a ∈ xs.atoms then .atom a.name else θ a

theorem hide_of_mem (θ : Subst S) {bs : List S.Srt} (xs : Names bs) {a : Atom S.Srt}
    (h : a ∈ xs.atoms) : θ.hide xs a = .atom a.name := by
  simp [hide, h]

theorem hide_of_notMem (θ : Subst S) {bs : List S.Srt} (xs : Names bs) {a : Atom S.Srt}
    (h : a ∉ xs.atoms) : θ.hide xs a = θ a := by
  simp [hide, h]

/-- The substitution of one term for one atom. -/
def single (a : Atom S.Srt) (u : Raw S a.sort) : Subst S :=
  fun b => if h : b = a then h ▸ u else .atom b.name

@[simp] theorem single_self (a : Atom S.Srt) (u : Raw S a.sort) : single a u a = u := by
  simp [single]

theorem single_of_ne {a b : Atom S.Srt} (u : Raw S a.sort) (h : b ≠ a) :
    single a u b = .atom b.name := by
  simp [single, h]

end Subst

mutual
/-- **Literal substitution**: replace every free atom by its image, leaving the binders in place.
Binders shadow: their atoms are not replaced below them. This captures when a binder names a free
atom of a substituted term; `Raw.Avoids` rules that out. -/
def Raw.subst : Subst S → {s : S.Srt} → Raw S s → Raw S s
  | θ, s, .atom n => θ ⟨s, n⟩
  | θ, _, .op o args => .op o (RawArgs.subst θ args)

/-- Literal substitution in an argument list. -/
def RawArgs.subst : Subst S → {as : List (List S.Srt × S.Srt)} → RawArgs S as → RawArgs S as
  | _, _, .nil => .nil
  | θ, _, .cons xs t tl => .cons xs (Raw.subst (θ.hide xs) t) (RawArgs.subst θ tl)
end

@[simp] theorem Raw.subst_atom (θ : Subst S) {s : S.Srt} (n : ℕ) :
    (Raw.atom n : Raw S s).subst θ = θ ⟨s, n⟩ := by
  rw [Raw.subst]

@[simp] theorem Raw.subst_op (θ : Subst S) {s : S.Srt} (o : S.Op s)
    (args : RawArgs S (S.arity o)) : (Raw.op o args).subst θ = .op o (args.subst θ) := by
  rw [Raw.subst]

@[simp] theorem RawArgs.subst_nil (θ : Subst S) : (RawArgs.nil : RawArgs S []).subst θ = .nil := by
  rw [RawArgs.subst]

@[simp] theorem RawArgs.subst_cons (θ : Subst S) {bs : List S.Srt} {s : S.Srt}
    {as : List (List S.Srt × S.Srt)} (xs : Names bs) (t : Raw S s) (tl : RawArgs S as) :
    (RawArgs.cons xs t tl).subst θ = .cons xs (t.subst (θ.hide xs)) (tl.subst θ) := by
  rw [RawArgs.subst]

mutual
/-- **No capture**: at every binding argument, no free atom of the body outside its binders is sent
to a term in which one of the binders is free. -/
inductive Raw.Avoids : Subst S → {s : S.Srt} → Raw S s → Prop
  | atom (θ : Subst S) {s : S.Srt} (n : ℕ) : Raw.Avoids θ (Raw.atom (s := s) n)
  | op (θ : Subst S) {s : S.Srt} (o : S.Op s) {args : RawArgs S (S.arity o)} :
      RawArgs.Avoids θ args → Raw.Avoids θ (.op o args)

/-- No capture in an argument list. -/
inductive RawArgs.Avoids : Subst S → {as : List (List S.Srt × S.Srt)} → RawArgs S as → Prop
  | nil (θ : Subst S) : RawArgs.Avoids θ .nil
  | cons (θ : Subst S) {bs : List S.Srt} {s : S.Srt} {as : List (List S.Srt × S.Srt)}
      {xs : Names bs} {t : Raw S s} {tl : RawArgs S as} :
      (∀ a ∈ t.free, a ∉ xs.atoms → ∀ x ∈ xs.atoms, x ∉ (θ a).free) →
      Raw.Avoids (θ.hide xs) t → RawArgs.Avoids θ tl → RawArgs.Avoids θ (.cons xs t tl)
end

mutual
/-- The capture check, computed. -/
def Raw.avoidsB : Subst S → {s : S.Srt} → Raw S s → Bool
  | _, _, .atom _ => true
  | θ, _, .op _ args => RawArgs.avoidsB θ args

def RawArgs.avoidsB : Subst S → {as : List (List S.Srt × S.Srt)} → RawArgs S as → Bool
  | _, _, .nil => true
  | θ, _, .cons xs t tl =>
      decide (∀ a ∈ t.free, a ∉ xs.atoms → ∀ x ∈ xs.atoms, x ∉ (θ a).free) &&
        Raw.avoidsB (θ.hide xs) t && RawArgs.avoidsB θ tl
end

mutual
theorem Raw.avoidsB_iff : ∀ (θ : Subst S) {s : S.Srt} (t : Raw S s),
    Raw.avoidsB θ t = true ↔ Raw.Avoids θ t
  | θ, _, .atom n => ⟨fun _ => .atom θ n, fun _ => by rw [Raw.avoidsB]⟩
  | θ, _, .op o args => by
      rw [Raw.avoidsB, RawArgs.avoidsB_iff θ args]
      exact ⟨fun h => .op θ o h, fun h => by cases h; assumption⟩

theorem RawArgs.avoidsB_iff : ∀ (θ : Subst S) {as : List (List S.Srt × S.Srt)}
    (args : RawArgs S as), RawArgs.avoidsB θ args = true ↔ RawArgs.Avoids θ args
  | θ, _, .nil => ⟨fun _ => .nil θ, fun _ => by rw [RawArgs.avoidsB]⟩
  | θ, _, .cons xs t tl => by
      rw [RawArgs.avoidsB, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff,
        Raw.avoidsB_iff (θ.hide xs) t, RawArgs.avoidsB_iff θ tl]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => .cons θ h1 h2 h3, fun h => by
        cases h with
        | cons _ h1 h2 h3 => exact ⟨⟨h1, h2⟩, h3⟩⟩
end

/-- **Capture-avoiding substitution**: the literal substitution when no binder captures, and a
refusal (`none`) otherwise. -/
def Raw.substCA (θ : Subst S) {s : S.Srt} (t : Raw S s) : Option (Raw S s) :=
  if Raw.avoidsB θ t then some (t.subst θ) else none

theorem Raw.substCA_eq_some_iff (θ : Subst S) {s : S.Srt} (t u : Raw S s) :
    Raw.substCA θ t = some u ↔ Raw.Avoids θ t ∧ t.subst θ = u := by
  rw [Raw.substCA, ← Raw.avoidsB_iff]
  by_cases h : Raw.avoidsB θ t = true <;> simp [h]

/-- **A capturing substitution is refused.** -/
theorem Raw.substCA_eq_none_iff (θ : Subst S) {s : S.Srt} (t : Raw S s) :
    Raw.substCA θ t = none ↔ ¬ Raw.Avoids θ t := by
  rw [Raw.substCA, ← Raw.avoidsB_iff]
  by_cases h : Raw.avoidsB θ t = true <;> simp [h]

/-! ## (c) Substitution compatibility -/

mutual
/-- **(c) Capture-avoiding substitution reads as native substitution.** If `t` reads in `ν` as `M`,
and `θ` sends every free atom of `t`, found in `ν` at `v`, to a term reading in `ν'` as `σ v`, then
the capture-avoiding substitution of `θ` in `t` reads in `ν'` as `bind σ M`. -/
theorem Raw.read_subst : ∀ (θ : Subst S) {s : S.Srt} (t : Raw S s) {Γ Δ : Ctx S} (ν : Names Γ)
    (ν' : Names Δ) (σ : Sub S Γ Δ), Raw.Avoids θ t →
    (∀ a ∈ t.free, ∀ v : Var Γ a.sort, ν.find a = some v → (θ a).read ν' = some (σ a.sort v)) →
    ∀ M : Term S Γ s, t.read ν = some M → (t.subst θ).read ν' = some (bind σ M)
  | θ, s, .atom n, _, _, ν, ν', σ, _, hθ, M, hM => by
      rw [Raw.read_atom] at hM
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hM
      rw [Raw.subst_atom]
      exact hθ ⟨s, n⟩ (by simp) v hv
  | θ, _, .op o args, _, _, ν, ν', σ, hav, hθ, M, hM => by
      rw [Raw.read_op] at hM
      obtain ⟨Ms, hMs, rfl⟩ := Option.map_eq_some_iff.mp hM
      have hav' : RawArgs.Avoids θ args := by cases hav; assumption
      rw [Raw.subst_op, Raw.read_op, RawArgs.read_subst θ args ν ν' σ hav' hθ Ms hMs]
      rfl

theorem RawArgs.read_subst : ∀ (θ : Subst S) {as : List (List S.Srt × S.Srt)}
    (args : RawArgs S as) {Γ Δ : Ctx S} (ν : Names Γ) (ν' : Names Δ) (σ : Sub S Γ Δ),
    RawArgs.Avoids θ args →
    (∀ a ∈ args.free, ∀ v : Var Γ a.sort, ν.find a = some v →
      (θ a).read ν' = some (σ a.sort v)) →
    ∀ Ms : Args S as Γ, args.read ν = some Ms → (args.subst θ).read ν' = some (bindArgs σ Ms)
  | _, _, .nil, _, _, _, _, _, _, _, Ms, hMs => by
      rw [RawArgs.read_nil] at hMs
      cases hMs
      rfl
  | θ, _, .cons (bs := bs) xs t tl, _, _, ν, ν', σ, hav, hθ, Ms, hMs => by
      obtain ⟨hcap, havt, havtl⟩ : (∀ a ∈ t.free, a ∉ xs.atoms → ∀ x ∈ xs.atoms, x ∉ (θ a).free) ∧
          Raw.Avoids (θ.hide xs) t ∧ RawArgs.Avoids θ tl := by
        cases hav with
        | cons _ h1 h2 h3 => exact ⟨h1, h2, h3⟩
      rw [RawArgs.read_cons] at hMs
      obtain ⟨M, Ns, hM, hNs, rfl⟩ := Option.map₂_eq_some_iff.mp hMs
      rw [Option.mem_def] at hM hNs
      rw [RawArgs.free_cons] at hθ
      have hbody := Raw.read_subst (θ.hide xs) t (xs.append ν) (xs.append ν') (liftSub σ bs) havt
        (fun a ha v hv => ?_) M hM
      · have htail := RawArgs.read_subst θ tl ν ν' σ havtl
          (fun a ha => hθ a (Finset.mem_union_right _ ha)) Ns hNs
        rw [RawArgs.subst_cons, RawArgs.read_cons, hbody, htail]
        rfl
      · by_cases hx : a ∈ xs.atoms
        · rw [Subst.hide_of_mem θ xs hx, Raw.read_atom]
          rw [Names.find_append_of_mem _ _ hx] at hv
          obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv
          change ((xs.append ν').find a).map Term.var = _
          rw [Names.find_append_of_mem _ _ hx, hw, liftSub_injPrefix]
          rfl
        · rw [Subst.hide_of_notMem θ xs hx]
          rw [Names.find_append_of_notMem _ _ hx] at hv
          obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv
          have hfree : a ∈ (t.free \ xs.atoms.toFinset) ∪ tl.free :=
            Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, by simpa using hx⟩)
          rw [Raw.read_append_of_disjoint xs ν' (θ a) fun b hb hbx => hcap a ha hx b hbx hb,
            hθ a hfree w hw, liftSub_weakenVar]
          rfl
end

/-- **Substitution of one term for one atom reads as native plugging.** The atom names the top
variable of the context, and `inst K U` plugs the reading of the term into the hole. -/
theorem Raw.read_subst_single {Γ : Ctx S} (ν : Names Γ) {c s : S.Srt} (x : ℕ) (t : Raw S s)
    (u : Raw S c) {K : Term S (c :: Γ) s} {U : Term S Γ c}
    (hK : t.read (Names.cons (s := c) x ν) = some K) (hU : u.read ν = some U)
    (hav : Raw.Avoids (Subst.single ⟨c, x⟩ u) t) :
    (t.subst (Subst.single ⟨c, x⟩ u)).read ν = some (inst K U) := by
  refine Raw.read_subst _ t (Names.cons (s := c) x ν) ν (extend U) hav (fun a _ v hv => ?_) K hK
  by_cases ha : a = ⟨c, x⟩
  · subst ha
    rw [Names.find_cons_self] at hv
    cases hv
    rw [Subst.single_self]
    exact hU
  · rw [Names.find_cons_of_ne _ ha] at hv
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv
    rw [Subst.single_of_ne u ha, Raw.read_atom]
    change (ν.find a).map Term.var = _
    rw [hw]
    rfl

/-! ## Substitution respects alpha-equivalence -/

/-- **Capture-avoiding substitution respects alpha-equivalence**: alpha-equivalent terms, with
substitutions sending each free atom to alpha-equivalent terms, give alpha-equivalent results. -/
theorem Raw.subst_alphaEq {s : S.Srt} {t t' : Raw S s} (θ θ' : Subst S) (ht : AlphaEq t t')
    (hθ : ∀ a ∈ t.free, AlphaEq (θ a) (θ' a)) (hav : Raw.Avoids θ t) (hav' : Raw.Avoids θ' t') :
    AlphaEq (t.subst θ) (t'.subst θ') := by
  classical
  let L₀ := t.free.toList
  let ν₀ := Names.ofList L₀
  have hfree' : t'.free = t.free := ht.free_eq.symm
  have hmem₀ : ∀ {a : Atom S.Srt}, a ∈ ν₀.atoms ↔ a ∈ t.free := by
    intro a
    simp [ν₀, L₀]
  let F := t.free.biUnion (fun a => (θ a).free)
  let ν := Names.ofList F.toList
  have hmem : ∀ {a b : Atom S.Srt}, a ∈ t.free → b ∈ (θ a).free → b ∈ ν.atoms := by
    intro a b ha hb
    simp only [ν, F, Names.atoms_ofList, Finset.mem_toList, Finset.mem_biUnion]
    exact ⟨a, ha, hb⟩
  have hmem' : ∀ {a b : Atom S.Srt}, a ∈ t.free → b ∈ (θ' a).free → b ∈ ν.atoms := by
    intro a b ha hb
    rw [← (hθ a ha).free_eq] at hb
    exact hmem ha hb
  have hscope : ∀ {r : S.Srt} (v : Var (L₀.map Atom.sort) r), ν₀.atomAt v ∈ t.free :=
    fun v => hmem₀.mp (Names.atomAt_mem_atoms ν₀ v)
  let σ : Sub S (L₀.map Atom.sort) _ := fun r v => (θ (ν₀.atomAt v)).toNative ν
    (fun _ hb => hmem (hscope v) hb)
  obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp ((Raw.read_isSome_iff ν₀ t).mpr
    (fun a ha => hmem₀.mpr ha))
  have hM' : t'.read ν₀ = some M := (Raw.read_eq_of_alphaEq ht ν₀).symm.trans hM
  have h1 := Raw.read_subst θ t ν₀ ν σ hav (fun a ha v hv => by
    obtain ⟨b, n⟩ := a
    have hn : ν₀.nameAt v = n := congrArg Atom.name (Names.atomAt_of_find ν₀ hv)
    change Raw.read ν (θ ⟨b, n⟩) = some (σ b v)
    rw [← hn]
    exact Raw.read_eq_some_toNative ν _ _) M hM
  have h2 := Raw.read_subst θ' t' ν₀ ν σ hav' (fun a ha v hv => by
    obtain ⟨b, n⟩ := a
    have hn : ν₀.nameAt v = n := congrArg Atom.name (Names.atomAt_of_find ν₀ hv)
    have hα := hθ _ (hfree' ▸ ha)
    change Raw.read ν (θ' ⟨b, n⟩) = some (σ b v)
    rw [← Raw.read_eq_of_alphaEq hα ν]
    rw [← hn] at hα ⊢
    exact Raw.read_eq_some_toNative ν _ _) M hM'
  rw [Raw.alphaEq_iff_read_eq ν (by rw [h1]; rfl), h1, h2]

/-! ## Second-order instantiation -/

section Instantiation

open ContextualFamily (Assignment)

variable {V W : Type} {source : V → MetaArity S} {target : W → MetaArity S}

/-- **A nominal assignment** of the metavariables `source` by terms over the signature with the
metavariables `target`: for each metavariable, a named abstraction over its parameters, a list of
parameter names and a body. -/
structure NominalAssignment (source : V → MetaArity S) (target : W → MetaArity S) where
  params : (X : V) → Names (source X).1
  body : (X : V) → Raw (ContextualFamily.signature S target) (source X).2

/-- A nominal assignment **reads as** a native assignment when every body, read in its parameter
names, is the native image of the metavariable. -/
def NominalAssignment.Reads (θ : NominalAssignment source target) (σ : Assignment source target) :
    Prop :=
  ∀ X, Raw.read (S := ContextualFamily.signature S target) (θ.params X) (θ.body X) = some (σ X)

/-- The argument at a position of an argument list that binds nothing. -/
def RawArgs.nth {T : Signature} : {ps : List T.Srt} → RawArgs T (ps.map fun s => ([], s)) →
    {s : T.Srt} → Var ps s → Raw T s
  | _ :: _, .cons _ u _, _, .zero => u
  | _ :: _, .cons _ _ tl, _, .succ v => RawArgs.nth tl v

/-- Substituting parameters by arguments: each parameter atom, first match, goes to the argument at
its position; every other atom to itself. -/
def paramSubst {T : Signature} [DecidableEq T.Srt] {ps : List T.Srt} (names : Names ps)
    (args : RawArgs T (ps.map fun s => ([], s))) : Subst T :=
  fun a => match names.find a with
    | some v => RawArgs.nth args v
    | none => .atom a.name

theorem paramSubst_of_find {T : Signature} [DecidableEq T.Srt] {ps : List T.Srt} (names : Names ps)
    (args : RawArgs T (ps.map fun s => ([], s))) {a : Atom T.Srt} {v : Var ps a.sort}
    (h : names.find a = some v) : paramSubst names args a = RawArgs.nth args v := by
  simp [paramSubst, h]

/-- Reading the argument at a position is the native argument there. -/
theorem RawArgs.read_nth {T : Signature} [DecidableEq T.Srt] : ∀ {ps : List T.Srt}
    (args : RawArgs T (ps.map fun s => ([], s))) {Γ : Ctx T} (ν : Names Γ)
    (Ns : Args T (ps.map fun s => ([], s)) Γ), args.read ν = some Ns →
    ∀ {s : T.Srt} (v : Var ps s), (RawArgs.nth args v).read ν = some (argsToSub Ns s v)
  | _ :: _, .cons xs u tl, _, ν, Ns, h, _, v => by
      cases xs
      rw [RawArgs.read_cons] at h
      obtain ⟨U, Us, hU, hUs, rfl⟩ := Option.map₂_eq_some_iff.mp h
      rw [Option.mem_def] at hU hUs
      cases v with
      | zero => exact hU
      | succ w => exact RawArgs.read_nth tl ν Us hUs w

mutual
/-- **Second-order instantiation**: a metavariable occurrence `X(t₁, …, tₙ)` becomes the body
assigned to `X` with its parameters substituted by the instantiated arguments; operators of the base
signature and binders stay. -/
def Raw.instantiate (θ : NominalAssignment source target) :
    {s : S.Srt} → Raw (ContextualFamily.signature S source) s →
      Raw (ContextualFamily.signature S target) s
  | _, .atom n => .atom n
  | _, .op (.inl o) args => .op (.inl o) (RawArgs.instantiate θ args)
  | _, .op (.inr (.mk X)) args =>
      (θ.body X).subst
        (paramSubst (T := ContextualFamily.signature S target) (θ.params X)
          (RawArgs.instantiate θ args))

/-- Second-order instantiation of an argument list. -/
def RawArgs.instantiate (θ : NominalAssignment source target) :
    {as : List (List S.Srt × S.Srt)} → RawArgs (ContextualFamily.signature S source) as →
      RawArgs (ContextualFamily.signature S target) as
  | _, .nil => .nil
  | _, .cons xs t tl => .cons xs (Raw.instantiate θ t) (RawArgs.instantiate θ tl)
end

mutual
/-- No capture inside the bodies, computed: at every metavariable occurrence, substituting the
instantiated arguments for the parameters of the body avoids capture (`Raw.Avoids`). -/
def Raw.instAvoids (θ : NominalAssignment source target) :
    {s : S.Srt} → Raw (ContextualFamily.signature S source) s → Bool
  | _, .atom _ => true
  | _, .op (.inl _) args => RawArgs.instAvoids θ args
  | _, .op (.inr (.mk X)) args =>
      RawArgs.instAvoids θ args &&
        Raw.avoidsB (paramSubst (T := ContextualFamily.signature S target) (θ.params X)
          (RawArgs.instantiate θ args)) (θ.body X)

/-- No capture inside the bodies, for an argument list. -/
def RawArgs.instAvoids (θ : NominalAssignment source target) :
    {as : List (List S.Srt × S.Srt)} → RawArgs (ContextualFamily.signature S source) as → Bool
  | _, .nil => true
  | _, .cons _ t tl => Raw.instAvoids θ t && RawArgs.instAvoids θ tl
end

mutual
/-- **Second-order instantiation reads as native contextual instantiation**: when every body reads
in its parameters as the native image `σ X`, instantiating a term that reads as `M` reads as
`ContextualFamily.instantiate σ M`. -/
theorem Raw.read_instantiate (θ : NominalAssignment source target) (σ : Assignment source target)
    (hθ : θ.Reads σ) :
    ∀ {s : S.Srt} (t : Raw (ContextualFamily.signature S source) s) {Γ : Ctx S} (ν : Names Γ),
      Raw.instAvoids θ t = true →
      ∀ M, Raw.read (S := ContextualFamily.signature S source) ν t = some M →
      Raw.read (S := ContextualFamily.signature S target) ν (t.instantiate θ) =
        some (ContextualFamily.instantiate σ M)
  | s, .atom n, _, ν, _, M, hM => by
      rw [Raw.read_atom] at hM
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hM
      rw [Raw.instantiate, Raw.read_atom, hv]
      rfl
  | _, .op (.inl o) args, _, ν, hav, M, hM => by
      rw [Raw.read_op] at hM
      obtain ⟨Ms, hMs, rfl⟩ := Option.map_eq_some_iff.mp hM
      rw [Raw.instAvoids] at hav
      rw [Raw.instantiate, Raw.read_op, RawArgs.read_instantiate θ σ hθ args ν hav Ms hMs]
      rfl
  | _, .op (.inr (.mk X)) args, _, ν, hav, M, hM => by
      rw [Raw.read_op] at hM
      obtain ⟨Ms, hMs, rfl⟩ := Option.map_eq_some_iff.mp hM
      rw [Raw.instAvoids, Bool.and_eq_true, Raw.avoidsB_iff] at hav
      have hargs := RawArgs.read_instantiate θ σ hθ args ν hav.1 Ms hMs
      rw [Raw.instantiate]
      refine Raw.read_subst _ (θ.body X) (θ.params X) ν
        (argsToSub (ContextualFamily.instantiateArgs σ Ms)) hav.2 (fun a _ v hv => ?_) (σ X) (hθ X)
      rw [paramSubst_of_find (T := ContextualFamily.signature S target) _ _ hv]
      exact RawArgs.read_nth (T := ContextualFamily.signature S target) _ ν _ hargs v

theorem RawArgs.read_instantiate (θ : NominalAssignment source target)
    (σ : Assignment source target) (hθ : θ.Reads σ) :
    ∀ {as : List (List S.Srt × S.Srt)} (args : RawArgs (ContextualFamily.signature S source) as)
      {Γ : Ctx S} (ν : Names Γ), RawArgs.instAvoids θ args = true →
      ∀ Ms, RawArgs.read (S := ContextualFamily.signature S source) ν args = some Ms →
      RawArgs.read (S := ContextualFamily.signature S target) ν (args.instantiate θ) =
        some (ContextualFamily.instantiateArgs σ Ms)
  | _, .nil, _, _, _, Ms, hMs => by
      rw [RawArgs.read_nil] at hMs
      cases hMs
      rfl
  | _, .cons xs t tl, _, ν, hav, Ms, hMs => by
      rw [RawArgs.instAvoids, Bool.and_eq_true] at hav
      rw [RawArgs.read_cons] at hMs
      obtain ⟨M, Ns, hM, hNs, rfl⟩ := Option.map₂_eq_some_iff.mp hMs
      rw [Option.mem_def] at hM hNs
      rw [RawArgs.instantiate, RawArgs.read_cons,
        Raw.read_instantiate θ σ hθ t (xs.append ν) hav.1 M hM,
        RawArgs.read_instantiate θ σ hθ tl ν hav.2 Ns hNs]
      rfl
end

/-- **Every native assignment is the reading of a nominal one**: name the parameters `0, 1, …` and
the binders of each body from `k` on. -/
def NominalAssignment.ofAssignment (k : ℕ) (σ : Assignment source target) :
    NominalAssignment source target where
  params X := Names.above (source X).1 0
  body X := Raw.ofTerm (S := ContextualFamily.signature S target) k (Names.above (source X).1 0)
    (σ X)

theorem NominalAssignment.reads_ofAssignment (k : ℕ) (σ : Assignment source target)
    (hk : ∀ X, (source X).1.length ≤ k) : (NominalAssignment.ofAssignment k σ).Reads σ :=
  fun X => Raw.read_ofTerm (S := ContextualFamily.signature S target) k _
    (Names.nodup_atoms_above _ 0)
    (fun a ha => Nat.lt_of_lt_of_le (by simpa using (Names.name_mem_atoms_above _ 0 ha).2) (hk X))
    (σ X)

/-- **Instantiation respects alpha-equivalence**: alpha-equivalent terms, instantiated by nominal
assignments reading as the same native assignment, give alpha-equivalent results. -/
theorem Raw.instantiate_alphaEq {θ θ' : NominalAssignment source target}
    (σ : Assignment source target) (hθ : θ.Reads σ) (hθ' : θ'.Reads σ) {s : S.Srt}
    {t t' : Raw (ContextualFamily.signature S source) s} (ht : AlphaEq t t')
    (hav : Raw.instAvoids θ t = true) (hav' : Raw.instAvoids θ' t' = true) :
    AlphaEq (t.instantiate θ) (t'.instantiate θ') := by
  classical
  let ν : Names (t.free.toList.map Atom.sort) := Names.ofList t.free.toList
  obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp
    ((Raw.read_isSome_iff (S := ContextualFamily.signature S source) ν t).mpr
      (fun a ha => by simp [ν, ha]))
  have hM' : Raw.read (S := ContextualFamily.signature S source) ν t' = some M :=
    (Raw.read_eq_of_alphaEq ht ν).symm.trans hM
  have h1 := Raw.read_instantiate θ σ hθ t ν hav M hM
  have h2 := Raw.read_instantiate θ' σ hθ' t' ν hav' M hM'
  rw [Raw.alphaEq_iff_read_eq (S := ContextualFamily.signature S target) ν (by rw [h1]; rfl), h1,
    h2]

end Instantiation

end Mettapedia.OSLF.Binding.Nominal
