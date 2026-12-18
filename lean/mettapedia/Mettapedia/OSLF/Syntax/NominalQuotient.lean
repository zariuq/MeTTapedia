module

public import Mettapedia.OSLF.Syntax.NominalAlpha
public import Mathlib.Data.Option.NAry

/-!
# Native terms are the alpha-classes of raw nominal terms

A named context `ν : Names Γ` names the variables of a native context `Γ`. Reading a raw term in `ν`
(`Raw.read`) looks every free atom up in `ν` (`Names.find`, first match, so inner entries shadow
outer ones) and extends `ν` by the binders of each argument (`Names.append`), giving the intrinsic
de Bruijn term `Term S Γ s` of the binding signature. The reading is `none` exactly when some free
atom is not named by the context (`Raw.read_isSome_iff`). `Raw.toNative` is the reading of a term
whose free atoms the context names.

* **(a) The reading identifies exactly the alpha-equivalent terms**, in any named context, also one
  with repeated names (`Raw.toNative_eq_iff`, `Raw.alphaEq_iff_read_eq`; for argument lists
  `RawArgs.alphaArgs_iff_read_eq`). Contexts read as binders: two argument lists in two named
  contexts have the same reading exactly when they are alpha-equivalent as abstractions over the
  context names (`RawArgs.read_eq_iff_alphaIn`).
* **(b) Every native term is a reading**: in a context with distinct names, `Raw.ofTerm k ν M` names
  the binders of `M` from `k` on and reads back to `M` (`Raw.read_ofTerm`).
* **The bijection.** For a context with distinct names, the reading is a bijection between
  alpha-classes of raw terms whose free atoms the context names and native terms
  (`Raw.alphaQuotientEquiv`).
* Alpha-equivalence is decidable (`Raw.decidableAlphaEq`), through the decidable equality of native
  terms.

## References

* N. G. de Bruijn (1972), *Lambda Calculus Notation with Nameless Dummies*, Indagationes
  Mathematicae 34, 381–392. The nameless form.
* A. M. Pitts (2013), *Nominal Sets*, Cambridge University Press, chapter 8. Alpha-equivalence
  classes of raw terms as the initial algebra of a binding signature.
* C. Urban and C. Tasson (2005), *Nominal Techniques in Isabelle/HOL*, CADE-20. Alpha-equated
  terms related to de Bruijn terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.Nominal

variable {S : Signature} [DecidableEq S.Srt]

/-! ## Lookup in an extended context -/

namespace Names

/-- An atom named by the binders is found among them. -/
theorem find_append_of_mem : ∀ {bs Γ : List S.Srt} (xs : Names bs) (ν : Names Γ) {a : Atom S.Srt},
    a ∈ xs.atoms → (xs.append ν).find a = (xs.find a).map (injPrefix bs)
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons (s := t) m rest, ν, a, h => by
      by_cases ha : a = ⟨t, m⟩
      · subst ha
        rw [cons_append, find_cons_self, find_cons_self]
        rfl
      · have h' : a ∈ rest.atoms := by
          rw [atoms_cons, List.mem_cons] at h
          exact h.resolve_left ha
        rw [cons_append, find_cons_of_ne _ ha, find_cons_of_ne _ ha,
          find_append_of_mem rest ν h', Option.map_map, Option.map_map]
        rfl

/-- An atom not named by the binders is found in the context, under the binders. -/
theorem find_append_of_notMem : ∀ {bs Γ : List S.Srt} (xs : Names bs) (ν : Names Γ)
    {a : Atom S.Srt}, a ∉ xs.atoms → (xs.append ν).find a = (ν.find a).map (weakenVar bs)
  | _, _, .nil, ν, _, _ => by simp [weakenVar]
  | _, _, .cons (s := t) m rest, ν, a, h => by
      rw [atoms_cons, List.mem_cons, not_or] at h
      rw [cons_append, find_cons_of_ne _ h.1, find_append_of_notMem rest ν h.2, Option.map_map]
      rfl

end Names

/-! ## Reading -/

private theorem isSome_map₂ {α β γ : Type*} (f : α → β → γ) (a : Option α) (b : Option β) :
    (Option.map₂ f a b).isSome ↔ a.isSome ∧ b.isSome := by
  cases a <;> cases b <;> simp [Option.map₂]

mutual
/-- **Reading a raw term in a named context**: atoms are looked up (first match), binders extend
the context. The result is `none` when a free atom is not named by the context. -/
def Raw.read : {Γ : Ctx S} → Names Γ → {s : S.Srt} → Raw S s → Option (Term S Γ s)
  | _, ν, s, .atom n => (ν.find ⟨s, n⟩).map Term.var
  | _, ν, _, .op o args => (RawArgs.read ν args).map (Term.op o)

/-- Reading an argument list in a named context: each argument is read in the context extended by
its binders. -/
def RawArgs.read : {Γ : Ctx S} → Names Γ → {as : List (List S.Srt × S.Srt)} → RawArgs S as →
    Option (Args S as Γ)
  | _, _, _, .nil => some .nil
  | _, ν, _, .cons xs t tl => Option.map₂ Args.cons (Raw.read (xs.append ν) t) (RawArgs.read ν tl)
end

@[simp] theorem Raw.read_atom {Γ : Ctx S} (ν : Names Γ) {s : S.Srt} (n : ℕ) :
    (Raw.atom n : Raw S s).read ν = (ν.find ⟨s, n⟩).map Term.var := by
  rw [Raw.read]

@[simp] theorem Raw.read_op {Γ : Ctx S} (ν : Names Γ) {s : S.Srt} (o : S.Op s)
    (args : RawArgs S (S.arity o)) : (Raw.op o args).read ν = (args.read ν).map (Term.op o) := by
  rw [Raw.read]

@[simp] theorem RawArgs.read_nil {Γ : Ctx S} (ν : Names Γ) :
    (RawArgs.nil : RawArgs S []).read ν = some .nil := by
  rw [RawArgs.read]

@[simp] theorem RawArgs.read_cons {Γ : Ctx S} (ν : Names Γ) {bs : List S.Srt} {s : S.Srt}
    {as : List (List S.Srt × S.Srt)} (xs : Names bs) (t : Raw S s) (tl : RawArgs S as) :
    (RawArgs.cons xs t tl).read ν = Option.map₂ Args.cons (t.read (xs.append ν)) (tl.read ν) := by
  rw [RawArgs.read]

mutual
/-- **A raw term can be read exactly when the context names its free atoms.** -/
theorem Raw.read_isSome_iff : ∀ {Γ : Ctx S} (ν : Names Γ) {s : S.Srt} (t : Raw S s),
    (t.read ν).isSome ↔ ∀ a ∈ t.free, a ∈ ν.atoms
  | _, ν, s, .atom n => by
      rw [Raw.read_atom, Option.isSome_map, Names.find_isSome_iff]
      simp
  | _, ν, _, .op o args => by
      rw [Raw.read_op, Option.isSome_map, Raw.free_op]
      exact RawArgs.read_isSome_iff ν args

theorem RawArgs.read_isSome_iff : ∀ {Γ : Ctx S} (ν : Names Γ) {as : List (List S.Srt × S.Srt)}
    (args : RawArgs S as), (args.read ν).isSome ↔ ∀ a ∈ args.free, a ∈ ν.atoms
  | _, ν, _, .nil => by simp
  | _, ν, _, .cons xs t tl => by
      rw [RawArgs.read_cons, isSome_map₂, Raw.read_isSome_iff (xs.append ν) t,
        RawArgs.read_isSome_iff ν tl, RawArgs.free_cons]
      simp only [Names.atoms_append, List.mem_append, Finset.mem_union, Finset.mem_sdiff,
        List.mem_toFinset]
      constructor
      · rintro ⟨ht, htl⟩ a (⟨ha, hax⟩ | ha)
        · exact (ht a ha).resolve_left hax
        · exact htl a ha
      · intro h
        refine ⟨fun a ha => ?_, fun a ha => h a (Or.inr ha)⟩
        by_cases hax : a ∈ xs.atoms
        · exact Or.inl hax
        · exact Or.inr (h a (Or.inl ⟨ha, hax⟩))
end

/-- **The native reading** of a raw term whose free atoms the context names. -/
def Raw.toNative {Γ : Ctx S} (ν : Names Γ) {s : S.Srt} (t : Raw S s)
    (h : ∀ a ∈ t.free, a ∈ ν.atoms) : Term S Γ s :=
  (t.read ν).get ((Raw.read_isSome_iff ν t).mpr h)

/-- The native reading of an argument list whose free atoms the context names. -/
def RawArgs.toNative {Γ : Ctx S} (ν : Names Γ) {as : List (List S.Srt × S.Srt)}
    (args : RawArgs S as) (h : ∀ a ∈ args.free, a ∈ ν.atoms) : Args S as Γ :=
  (args.read ν).get ((RawArgs.read_isSome_iff ν args).mpr h)

theorem Raw.read_eq_some_toNative {Γ : Ctx S} (ν : Names Γ) {s : S.Srt} (t : Raw S s)
    (h : ∀ a ∈ t.free, a ∈ ν.atoms) : t.read ν = some (t.toNative ν h) :=
  (Option.some_get _).symm

theorem RawArgs.read_eq_some_toNative {Γ : Ctx S} (ν : Names Γ) {as : List (List S.Srt × S.Srt)}
    (args : RawArgs S as) (h : ∀ a ∈ args.free, a ∈ ν.atoms) :
    args.read ν = some (args.toNative ν h) :=
  (Option.some_get _).symm

/-! ## Reading under a permutation -/

mutual
/-- **Reading commutes with a permutation whose action on the free atoms matches the two
contexts**: if every free atom of `t` is found in `ν₁` where its image is found in `ν₂`, the permuted
term reads in `ν₂` as `t` reads in `ν₁`. The binders of `t` are permuted too, so the condition is
needed only for the free atoms. -/
theorem Raw.read_smul (π : Perm S.Srt) : ∀ {Γ : Ctx S} (ν₁ ν₂ : Names Γ) {s : S.Srt} (t : Raw S s),
    (∀ (b : S.Srt) (n : ℕ), (⟨b, n⟩ : Atom S.Srt) ∈ t.free →
      ν₂.find ⟨b, π b n⟩ = ν₁.find ⟨b, n⟩) →
    (π • t).read ν₂ = t.read ν₁
  | _, ν₁, ν₂, s, .atom n, h => by
      rw [Raw.smul_atom, Raw.read_atom, Raw.read_atom, h s n (by simp)]
  | _, ν₁, ν₂, _, .op o args, h => by
      rw [Raw.smul_op, Raw.read_op, Raw.read_op, RawArgs.read_smul π ν₁ ν₂ args h]

theorem RawArgs.read_smul (π : Perm S.Srt) : ∀ {Γ : Ctx S} (ν₁ ν₂ : Names Γ)
    {as : List (List S.Srt × S.Srt)} (args : RawArgs S as),
    (∀ (b : S.Srt) (n : ℕ), (⟨b, n⟩ : Atom S.Srt) ∈ args.free →
      ν₂.find ⟨b, π b n⟩ = ν₁.find ⟨b, n⟩) →
    (π • args).read ν₂ = args.read ν₁
  | _, _, _, _, .nil, _ => rfl
  | _, ν₁, ν₂, _, .cons (bs := bs) xs t tl, h => by
      rw [RawArgs.smul_cons, RawArgs.read_cons, RawArgs.read_cons]
      rw [RawArgs.free_cons] at h
      congr 1
      · refine Raw.read_smul π (xs.append ν₁) ((π • xs).append ν₂) t fun b n hn => ?_
        by_cases hx : (⟨b, n⟩ : Atom S.Srt) ∈ xs.atoms
        · have hx' : (⟨b, π b n⟩ : Atom S.Srt) ∈ (π • xs).atoms := by
            rw [Names.atoms_smul]
            exact List.mem_map_of_mem hx
          rw [Names.find_append_of_mem _ _ hx, Names.find_append_of_mem _ _ hx', Names.find_smul]
        · have hx' : (⟨b, π b n⟩ : Atom S.Srt) ∉ (π • xs).atoms := by
            rw [Names.atoms_smul, List.mem_map]
            rintro ⟨d, hd, hde⟩
            apply hx
            have : d = ⟨b, n⟩ := MulAction.injective π (hde.trans rfl)
            rwa [← this]
          rw [Names.find_append_of_notMem _ _ hx, Names.find_append_of_notMem _ _ hx',
            h b n (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hn, by simpa using hx⟩))]
      · exact RawArgs.read_smul π ν₁ ν₂ tl fun b n hn => h b n (Finset.mem_union_right _ hn)
end

/-- **Reading is equivariant**: permuting the term and its context together does not change the
reading. -/
theorem Raw.read_smul_smul (π : Perm S.Srt) {Γ : Ctx S} (ν : Names Γ) {s : S.Srt} (t : Raw S s) :
    (π • t).read (π • ν) = t.read ν :=
  Raw.read_smul π ν (π • ν) t fun b n _ => Names.find_smul π ν b n

theorem RawArgs.read_smul_smul (π : Perm S.Srt) {Γ : Ctx S} (ν : Names Γ)
    {as : List (List S.Srt × S.Srt)} (args : RawArgs S as) :
    (π • args).read (π • ν) = args.read ν :=
  RawArgs.read_smul π ν (π • ν) args fun b n _ => Names.find_smul π ν b n

/-! ## Renaming binders to fresh names does not change the reading -/

/-- The lookup condition for renaming the names `xs` of a context prefix to fresh names `cs`. -/
private theorem find_swaps_append {bs : List S.Srt} {Γ : Ctx S} (xs cs : Names bs) (ν : Names Γ)
    (F : Finset (Atom S.Srt)) (hcs : cs.FreshFor (F ∪ xs.atoms.toFinset)) (b : S.Srt) (n : ℕ)
    (hn : (⟨b, n⟩ : Atom S.Srt) ∈ F) :
    (cs.append ν).find ⟨b, Names.swaps xs cs b n⟩ = (xs.append ν).find ⟨b, n⟩ := by
  have hcx : ∀ c ∈ cs.atoms, c ∉ xs.atoms := fun c hc hcx =>
    hcs.notMem hc (Finset.mem_union_right _ (List.mem_toFinset.mpr hcx))
  by_cases hx : (⟨b, n⟩ : Atom S.Srt) ∈ xs.atoms
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((Names.find_isSome_iff xs _).mpr hx)
    have hname : Names.swaps xs cs b n = cs.nameAt v :=
      congrArg Atom.name (Names.swaps_smul_of_find xs cs hcs.1 hcx hv)
    rw [hname]
    change (cs.append ν).find (cs.atomAt v) = _
    rw [Names.find_append_of_mem _ _ (Names.atomAt_mem_atoms cs v), Names.find_atomAt cs hcs.1 v,
      Names.find_append_of_mem _ _ hx, hv]
    rfl
  · have hc : (⟨b, n⟩ : Atom S.Srt) ∉ cs.atoms := fun e =>
      hcs.notMem e (Finset.mem_union_left _ hn)
    have hname : Names.swaps xs cs b n = n :=
      congrArg Atom.name (Names.swaps_smul_of_notMem xs cs hx hc)
    rw [hname, Names.find_append_of_notMem _ _ hx, Names.find_append_of_notMem _ _ hc]

/-- **Concretion**: renaming the binders `xs` of a body to distinct fresh names `cs` and reading it
under `cs` is reading it under `xs`. -/
theorem Raw.read_swaps {bs : List S.Srt} {Γ : Ctx S} (xs cs : Names bs) (ν : Names Γ) {s : S.Srt}
    (t : Raw S s) (hcs : cs.FreshFor (t.occurs ∪ xs.atoms.toFinset)) :
    (Names.swaps xs cs • t).read (cs.append ν) = t.read (xs.append ν) :=
  Raw.read_smul _ _ _ t fun b n hn =>
    find_swaps_append xs cs ν t.occurs hcs b n (Raw.free_subset_occurs t hn)

/-- The concretion lemma for a whole named context, which binds like a prefix with nothing
outside. -/
theorem RawArgs.read_swaps_context {Γ : Ctx S} (ν cs : Names Γ) {as : List (List S.Srt × S.Srt)}
    (args : RawArgs S as) (hcs : cs.FreshFor (args.occurs ∪ ν.atoms.toFinset)) :
    (Names.swaps ν cs • args).read cs = args.read ν := by
  refine RawArgs.read_smul _ _ _ args fun b n hn => ?_
  have hcx : ∀ c ∈ cs.atoms, c ∉ ν.atoms := fun c hc hcx =>
    hcs.notMem hc (Finset.mem_union_right _ (List.mem_toFinset.mpr hcx))
  by_cases hx : (⟨b, n⟩ : Atom S.Srt) ∈ ν.atoms
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((Names.find_isSome_iff ν _).mpr hx)
    have hname : Names.swaps ν cs b n = cs.nameAt v :=
      congrArg Atom.name (Names.swaps_smul_of_find ν cs hcs.1 hcx hv)
    rw [hname]
    change cs.find (cs.atomAt v) = _
    rw [Names.find_atomAt cs hcs.1 v, hv]
  · have hc : (⟨b, n⟩ : Atom S.Srt) ∉ cs.atoms := fun e =>
      hcs.notMem e (Finset.mem_union_left _ (RawArgs.free_subset_occurs args hn))
    have hname : Names.swaps ν cs b n = n :=
      congrArg Atom.name (Names.swaps_smul_of_notMem ν cs hx hc)
    rw [hname, (Names.find_eq_none_iff ν _).mpr hx, (Names.find_eq_none_iff cs _).mpr hc]

/-! ## (a) Alpha-equivalent terms have the same reading -/

mutual
theorem Raw.read_eq_of_alphaEq : ∀ {s : S.Srt} {t u : Raw S s}, AlphaEq t u →
    ∀ {Γ : Ctx S} (ν : Names Γ), t.read ν = u.read ν
  | _, _, _, .atom _, _, _ => rfl
  | _, _, _, .op _ h, _, ν => by rw [Raw.read_op, Raw.read_op, RawArgs.read_eq_of_alphaArgs h ν]

theorem RawArgs.read_eq_of_alphaArgs : ∀ {as : List (List S.Srt × S.Srt)} {a b : RawArgs S as},
    AlphaArgs a b → ∀ {Γ : Ctx S} (ν : Names Γ), a.read ν = b.read ν
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons (bs := bs) (xs := xs) (ys := ys) (t := t) (u := u) L body tail, _, ν => by
      obtain ⟨cs, hcs⟩ :=
        Names.exists_freshFor bs (L ∪ (t.occurs ∪ u.occurs ∪ xs.atoms.toFinset ∪ ys.atoms.toFinset))
      have ht : cs.FreshFor (t.occurs ∪ xs.atoms.toFinset) :=
        hcs.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
      have hu : cs.FreshFor (u.occurs ∪ ys.atoms.toFinset) :=
        hcs.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
      rw [RawArgs.read_cons, RawArgs.read_cons, ← Raw.read_swaps xs cs ν t ht,
        ← Raw.read_swaps ys cs ν u hu,
        Raw.read_eq_of_alphaEq (body cs (hcs.mono Finset.subset_union_left)) (cs.append ν),
        RawArgs.read_eq_of_alphaArgs tail ν]
end

/-! ## (a) Terms with the same reading are alpha-equivalent -/

omit [DecidableEq S.Srt] in
private theorem term_op_inj {Γ : Ctx S} {s : S.Srt} {o o' : S.Op s} {x : Args S (S.arity o) Γ}
    {y : Args S (S.arity o') Γ} (h : Term.op o x = Term.op o' y) : ∃ e : o = o', e ▸ x = y := by
  cases h
  exact ⟨rfl, rfl⟩

mutual
theorem Raw.alphaEq_of_read_eq : ∀ {s : S.Srt} (t : Raw S s) (π : Perm S.Srt) (u : Raw S s)
    {Γ : Ctx S} (ν : Names Γ), ((π • t).read ν).isSome → (π • t).read ν = u.read ν →
    AlphaEq (π • t) u
  | s, .atom n, π, u, _, ν, hs, h => by
      rw [Raw.smul_atom, Raw.read_atom, Option.isSome_map] at hs
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
      rw [Raw.smul_atom, Raw.read_atom, hv] at h
      rw [Raw.smul_atom]
      cases u with
      | atom m =>
          rw [Raw.read_atom] at h
          obtain ⟨w, hw, hwv⟩ := Option.map_eq_some_iff.mp h.symm
          cases hwv
          rw [Names.eq_of_find_eq ν hv hw]
      | op o args =>
          rw [Raw.read_op] at h
          obtain ⟨M, -, hM⟩ := Option.map_eq_some_iff.mp h.symm
          cases hM
  | s, .op o args, π, u, _, ν, hs, h => by
      have ih := fun args' : RawArgs S (S.arity o) => RawArgs.alphaArgs_of_read_eq args π args' ν
      rw [Raw.smul_op, Raw.read_op, Option.isSome_map] at hs
      obtain ⟨M, hM⟩ := Option.isSome_iff_exists.mp hs
      rw [Raw.smul_op, Raw.read_op, hM] at h
      rw [Raw.smul_op]
      cases u with
      | atom m =>
          rw [Raw.read_atom] at h
          obtain ⟨v, -, hv⟩ := Option.map_eq_some_iff.mp h.symm
          cases hv
      | op o' args' =>
          rw [Raw.read_op] at h
          obtain ⟨M', hM', hMM⟩ := Option.map_eq_some_iff.mp h.symm
          obtain ⟨e, hx⟩ := term_op_inj hMM
          subst e
          have hx' : M' = M := hx
          subst hx'
          exact .op _ (ih args' (by rw [hM]; rfl) (hM.trans hM'.symm))

theorem RawArgs.alphaArgs_of_read_eq : ∀ {as : List (List S.Srt × S.Srt)} (args : RawArgs S as)
    (π : Perm S.Srt) (args' : RawArgs S as) {Γ : Ctx S} (ν : Names Γ),
    ((π • args).read ν).isSome → (π • args).read ν = args'.read ν →
    AlphaArgs (π • args) args'
  | _, .nil, _, args', _, _, _, _ => by
      cases args'
      exact .nil
  | _, .cons (bs := bs) xs t tl, π, args', _, ν, hs, h => by
      have ihT := fun (ρ : Perm S.Srt) (w : Raw S _) {Δ : Ctx S} (μ : Names Δ) =>
        Raw.alphaEq_of_read_eq t ρ w μ
      have ihTl := fun tl'' : RawArgs S _ => RawArgs.alphaArgs_of_read_eq tl π tl'' ν
      cases args' with
      | cons ys u tl' =>
      rw [RawArgs.smul_cons, RawArgs.read_cons] at hs h
      rw [RawArgs.read_cons] at h
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨M, Ms, hM, hMs, rfl⟩ := Option.map₂_eq_some_iff.mp hz
      rw [hz] at h
      obtain ⟨N, Ns, hN, hNs, hcons'⟩ := Option.map₂_eq_some_iff.mp h.symm
      injection hcons' with _ _ _ _ hMN hMNs
      subst hMN hMNs
      rw [Option.mem_def] at hM hMs hN hNs
      rw [RawArgs.smul_cons]
      refine .cons ((π • t).occurs ∪ u.occurs ∪ (π • xs).atoms.toFinset ∪ ys.atoms.toFinset)
        (fun cs hcs => ?_) (ihTl tl' (by rw [hMs]; rfl) (hMs.trans hNs.symm))
      have ht : cs.FreshFor ((π • t).occurs ∪ (π • xs).atoms.toFinset) :=
        hcs.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
      have hu : cs.FreshFor (u.occurs ∪ ys.atoms.toFinset) :=
        hcs.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
      have hread : ((Names.swaps (π • xs) cs * π) • t).read (cs.append ν) =
          (Names.swaps ys cs • u).read (cs.append ν) := by
        rw [mul_smul, Raw.read_swaps _ _ ν _ ht, Raw.read_swaps _ _ ν _ hu, hM, hN]
      have hsome : (((Names.swaps (π • xs) cs * π) • t).read (cs.append ν)).isSome := by
        rw [mul_smul, Raw.read_swaps _ _ ν _ ht, hM]
        rfl
      have := ihT (Names.swaps (π • xs) cs * π) (Names.swaps ys cs • u) (cs.append ν) hsome hread
      rwa [mul_smul] at this
end

/-- **(a) for raw terms**: in any named context, a term that can be read is alpha-equivalent to
another term exactly when the two readings are equal. -/
theorem Raw.alphaEq_iff_read_eq {Γ : Ctx S} (ν : Names Γ) {s : S.Srt} {t u : Raw S s}
    (h : (t.read ν).isSome) : AlphaEq t u ↔ t.read ν = u.read ν := by
  refine ⟨fun hα => Raw.read_eq_of_alphaEq hα ν, fun he => ?_⟩
  have := Raw.alphaEq_of_read_eq t 1 u ν (by rwa [one_smul]) (by rwa [one_smul])
  rwa [one_smul] at this

/-- **(a) for argument lists.** -/
theorem RawArgs.alphaArgs_iff_read_eq {Γ : Ctx S} (ν : Names Γ) {as : List (List S.Srt × S.Srt)}
    {a b : RawArgs S as} (h : (a.read ν).isSome) : AlphaArgs a b ↔ a.read ν = b.read ν := by
  refine ⟨fun hα => RawArgs.read_eq_of_alphaArgs hα ν, fun he => ?_⟩
  have := RawArgs.alphaArgs_of_read_eq a 1 b ν (by rwa [one_smul]) (by rwa [one_smul])
  rwa [one_smul] at this

/-- **(a) Q identifies exactly the alpha-equivalent terms**: for raw terms whose free atoms a named
context names, the native readings are equal exactly when the terms are alpha-equivalent. The
context may repeat names. -/
theorem Raw.toNative_eq_iff {Γ : Ctx S} (ν : Names Γ) {s : S.Srt} {t u : Raw S s}
    (ht : ∀ a ∈ t.free, a ∈ ν.atoms) (hu : ∀ a ∈ u.free, a ∈ ν.atoms) :
    t.toNative ν ht = u.toNative ν hu ↔ AlphaEq t u := by
  rw [Raw.alphaEq_iff_read_eq ν ((Raw.read_isSome_iff ν t).mpr ht),
    Raw.read_eq_some_toNative ν t ht, Raw.read_eq_some_toNative ν u hu, Option.some_inj]

theorem RawArgs.toNative_eq_iff {Γ : Ctx S} (ν : Names Γ) {as : List (List S.Srt × S.Srt)}
    {a b : RawArgs S as} (ha : ∀ x ∈ a.free, x ∈ ν.atoms) (hb : ∀ x ∈ b.free, x ∈ ν.atoms) :
    a.toNative ν ha = b.toNative ν hb ↔ AlphaArgs a b := by
  rw [RawArgs.alphaArgs_iff_read_eq ν ((RawArgs.read_isSome_iff ν a).mpr ha),
    RawArgs.read_eq_some_toNative ν a ha, RawArgs.read_eq_some_toNative ν b hb, Option.some_inj]

/-! ## Contexts read as binders -/

/-- **Alpha-equivalence of argument lists in two named contexts**: as abstractions over the context
names, `[ν]args ≈α [ν']args'` when cofinitely many lists `cs` of distinct fresh names rename both
contexts to alpha-equivalent argument lists. -/
def AlphaArgsIn {Γ : Ctx S} (ν : Names Γ) {as : List (List S.Srt × S.Srt)} (args : RawArgs S as)
    (ν' : Names Γ) (args' : RawArgs S as) : Prop :=
  ∃ L : Finset (Atom S.Srt), ∀ cs : Names Γ, cs.FreshFor L →
    AlphaArgs (Names.swaps ν cs • args) (Names.swaps ν' cs • args')

/-- **Readings in two named contexts agree exactly when the argument lists are alpha-equivalent as
abstractions over the context names.** Native judgments forget the names of their context, and this
is the alpha-equivalence that forgetting induces. -/
theorem RawArgs.read_eq_iff_alphaIn {Γ : Ctx S} (ν ν' : Names Γ) {as : List (List S.Srt × S.Srt)}
    {args args' : RawArgs S as} (h : (args.read ν).isSome) :
    args.read ν = args'.read ν' ↔ AlphaArgsIn ν args ν' args' := by
  constructor
  · intro he
    refine ⟨args.occurs ∪ args'.occurs ∪ ν.atoms.toFinset ∪ ν'.atoms.toFinset,
      fun cs hcs => ?_⟩
    have h1 : cs.FreshFor (args.occurs ∪ ν.atoms.toFinset) :=
      hcs.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
    have h2 : cs.FreshFor (args'.occurs ∪ ν'.atoms.toFinset) :=
      hcs.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
    rw [RawArgs.alphaArgs_iff_read_eq cs (by rw [RawArgs.read_swaps_context ν cs args h1]; exact h),
      RawArgs.read_swaps_context ν cs args h1, RawArgs.read_swaps_context ν' cs args' h2, he]
  · rintro ⟨L, hL⟩
    obtain ⟨cs, hcs⟩ := Names.exists_freshFor Γ
      (L ∪ (args.occurs ∪ args'.occurs ∪ ν.atoms.toFinset ∪ ν'.atoms.toFinset))
    have h1 : cs.FreshFor (args.occurs ∪ ν.atoms.toFinset) :=
      hcs.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
    have h2 : cs.FreshFor (args'.occurs ∪ ν'.atoms.toFinset) :=
      hcs.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
    have := RawArgs.read_eq_of_alphaArgs (hL cs (hcs.mono Finset.subset_union_left)) cs
    rwa [RawArgs.read_swaps_context ν cs args h1, RawArgs.read_swaps_context ν' cs args' h2] at this

/-! ## (b) Every native term is a reading -/

mutual
/-- **Canonical naming**: a raw term for a native term, in a named context, naming the binders of
each argument from `k` on. -/
def Raw.ofTerm : ℕ → {Γ : Ctx S} → Names Γ → {s : S.Srt} → Term S Γ s → Raw S s
  | _, _, ν, _, .var v => .atom (ν.nameAt v)
  | k, _, ν, _, .op o args => .op o (RawArgs.ofArgs k ν args)

/-- Canonical naming of an argument list. -/
def RawArgs.ofArgs : ℕ → {Γ : Ctx S} → Names Γ → {as : List (List S.Srt × S.Srt)} →
    Args S as Γ → RawArgs S as
  | _, _, _, _, .nil => .nil
  | k, _, ν, _, .cons (bs := bs) M Ms =>
      .cons (Names.above bs k) (Raw.ofTerm (k + bs.length) ((Names.above bs k).append ν) M)
        (RawArgs.ofArgs k ν Ms)
end

mutual
/-- **(b) The canonical naming reads back**, in a context with distinct names below `k`. -/
theorem Raw.read_ofTerm : ∀ (k : ℕ) {Γ : Ctx S} (ν : Names Γ), ν.atoms.Nodup →
    (∀ a ∈ ν.atoms, a.name < k) → ∀ {s : S.Srt} (M : Term S Γ s), (Raw.ofTerm k ν M).read ν = some M
  | _, _, ν, hν, _, _, .var v => by
      show ((ν.find (ν.atomAt v)).map Term.var) = some (Term.var v)
      rw [Names.find_atomAt ν hν v]
      rfl
  | k, _, ν, hν, hk, _, .op o args => by
      show Option.map (Term.op o) ((RawArgs.ofArgs k ν args).read ν) = some (Term.op o args)
      rw [RawArgs.read_ofArgs k ν hν hk args]
      rfl

theorem RawArgs.read_ofArgs : ∀ (k : ℕ) {Γ : Ctx S} (ν : Names Γ), ν.atoms.Nodup →
    (∀ a ∈ ν.atoms, a.name < k) → ∀ {as : List (List S.Srt × S.Srt)} (args : Args S as Γ),
    (RawArgs.ofArgs k ν args).read ν = some args
  | _, _, _, _, _, _, .nil => rfl
  | k, _, ν, hν, hk, _, .cons (bs := bs) M Ms => by
      rw [RawArgs.ofArgs, RawArgs.read_cons,
        Raw.read_ofTerm (k + bs.length) _ (Names.nodup_above_append hν hk)
          (Names.name_lt_of_mem_above_append hk) M,
        RawArgs.read_ofArgs k ν hν hk Ms]
      rfl
end

mutual
/-- The canonical naming uses the context's atoms free and names every binder from `k` on. -/
theorem Raw.occurs_ofTerm : ∀ (k : ℕ) {Γ : Ctx S} (ν : Names Γ) {s : S.Srt} (M : Term S Γ s),
    ∀ a ∈ (Raw.ofTerm k ν M).occurs, a ∈ ν.atoms ∨ k ≤ a.name
  | _, _, ν, _, .var v, a, ha => by
      simp only [Raw.ofTerm, Raw.occurs_atom, Finset.mem_singleton] at ha
      subst ha
      exact Or.inl (Names.atomAt_mem_atoms ν v)
  | k, _, ν, _, .op o args, a, ha => by
      simp only [Raw.ofTerm, Raw.occurs_op] at ha
      exact RawArgs.occurs_ofArgs k ν args a ha

theorem RawArgs.occurs_ofArgs : ∀ (k : ℕ) {Γ : Ctx S} (ν : Names Γ)
    {as : List (List S.Srt × S.Srt)} (args : Args S as Γ),
    ∀ a ∈ (RawArgs.ofArgs k ν args).occurs, a ∈ ν.atoms ∨ k ≤ a.name
  | _, _, _, _, .nil, a, ha => by simp [RawArgs.ofArgs] at ha
  | k, _, ν, _, .cons (bs := bs) M Ms, a, ha => by
      simp only [RawArgs.ofArgs, RawArgs.occurs_cons, Finset.mem_union, List.mem_toFinset] at ha
      rcases ha with (ha | ha) | ha
      · exact Or.inr (Names.name_mem_atoms_above bs k ha).1
      · rcases Raw.occurs_ofTerm (k + bs.length) _ M a ha with h | h
        · rw [Names.atoms_append, List.mem_append] at h
          rcases h with h | h
          · exact Or.inr (Names.name_mem_atoms_above bs k h).1
          · exact Or.inl h
        · exact Or.inr (by omega)
      · exact RawArgs.occurs_ofArgs k ν Ms a ha
end

/-- The canonical naming is scoped in its context. -/
theorem Raw.free_ofTerm {Γ : Ctx S} (k : ℕ) (ν : Names Γ) (hν : ν.atoms.Nodup)
    (hk : ∀ a ∈ ν.atoms, a.name < k) {s : S.Srt} (M : Term S Γ s) :
    ∀ a ∈ (Raw.ofTerm k ν M).free, a ∈ ν.atoms :=
  (Raw.read_isSome_iff ν _).mp (by rw [Raw.read_ofTerm k ν hν hk M]; rfl)

theorem RawArgs.free_ofArgs {Γ : Ctx S} (k : ℕ) (ν : Names Γ) (hν : ν.atoms.Nodup)
    (hk : ∀ a ∈ ν.atoms, a.name < k) {as : List (List S.Srt × S.Srt)} (args : Args S as Γ) :
    ∀ a ∈ (RawArgs.ofArgs k ν args).free, a ∈ ν.atoms :=
  (RawArgs.read_isSome_iff ν _).mp (by rw [RawArgs.read_ofArgs k ν hν hk args]; rfl)

/-- **(b) Every native term is the reading of a raw term** in a context with distinct names. -/
theorem Raw.exists_read_eq {Γ : Ctx S} (ν : Names Γ) (hν : ν.atoms.Nodup) {s : S.Srt}
    (M : Term S Γ s) : ∃ t : Raw S s, t.read ν = some M :=
  ⟨_, Raw.read_ofTerm (Atom.freshName ν.atoms.toFinset) ν hν
    (fun _ ha => Atom.name_lt_freshName (List.mem_toFinset.mpr ha)) M⟩

/-- Every native argument list is the reading of a raw argument list. -/
theorem RawArgs.exists_read_eq {Γ : Ctx S} (ν : Names Γ) (hν : ν.atoms.Nodup)
    {as : List (List S.Srt × S.Srt)} (args : Args S as Γ) :
    ∃ a : RawArgs S as, a.read ν = some args :=
  ⟨_, RawArgs.read_ofArgs (Atom.freshName ν.atoms.toFinset) ν hν
    (fun _ ha => Atom.name_lt_freshName (List.mem_toFinset.mpr ha)) args⟩

/-! ## The bijection between alpha-classes and native terms -/

/-- Raw terms whose free atoms a named context names. -/
def Raw.Scoped {Γ : Ctx S} (ν : Names Γ) (s : S.Srt) : Type :=
  {t : Raw S s // ∀ a ∈ t.free, a ∈ ν.atoms}

/-- Alpha-equivalence of scoped raw terms. -/
def Raw.scopedSetoid {Γ : Ctx S} (ν : Names Γ) (s : S.Srt) : Setoid (Raw.Scoped ν s) where
  r t u := AlphaEq t.1 u.1
  iseqv := ⟨fun t => AlphaEq.refl t.1, AlphaEq.symm, AlphaEq.trans⟩

/-- **Q**, the native reading of alpha-classes of scoped raw terms. -/
def Raw.readQ {Γ : Ctx S} (ν : Names Γ) {s : S.Srt} :
    Quotient (Raw.scopedSetoid ν s) → Term S Γ s :=
  Quotient.lift (fun t => t.1.toNative ν t.2) fun t u h => (Raw.toNative_eq_iff ν t.2 u.2).mpr h

@[simp] theorem Raw.readQ_mk {Γ : Ctx S} (ν : Names Γ) {s : S.Srt} (t : Raw.Scoped ν s) :
    Raw.readQ ν (Quotient.mk _ t) = t.1.toNative ν t.2 := rfl

/-- **Q is injective** on alpha-classes, in any named context. -/
theorem Raw.readQ_injective {Γ : Ctx S} (ν : Names Γ) {s : S.Srt} :
    Function.Injective (Raw.readQ ν (s := s)) := by
  rintro ⟨t⟩ ⟨u⟩ h
  exact Quotient.sound ((Raw.toNative_eq_iff ν t.2 u.2).mp h)

/-- **The bijection Q** between alpha-classes of raw terms scoped in a named context with distinct
names and native terms. The inverse is the canonical naming. -/
def Raw.alphaQuotientEquiv {Γ : Ctx S} (ν : Names Γ) (hν : ν.atoms.Nodup) (s : S.Srt) :
    Quotient (Raw.scopedSetoid ν s) ≃ Term S Γ s where
  toFun := Raw.readQ ν
  invFun M := Quotient.mk _
    ⟨Raw.ofTerm (Atom.freshName ν.atoms.toFinset) ν M,
      Raw.free_ofTerm _ ν hν (fun _ ha => Atom.name_lt_freshName (List.mem_toFinset.mpr ha)) M⟩
  left_inv := by
    rintro ⟨t⟩
    apply Quotient.sound
    have hk : ∀ a ∈ ν.atoms, a.name < Atom.freshName ν.atoms.toFinset :=
      fun _ ha => Atom.name_lt_freshName (List.mem_toFinset.mpr ha)
    change AlphaEq (Raw.ofTerm _ ν (t.1.toNative ν t.2)) t.1
    rw [Raw.alphaEq_iff_read_eq ν (by rw [Raw.read_ofTerm _ ν hν hk]; rfl),
      Raw.read_ofTerm _ ν hν hk, Raw.read_eq_some_toNative ν t.1 t.2]
  right_inv M := by
    have hk : ∀ a ∈ ν.atoms, a.name < Atom.freshName ν.atoms.toFinset :=
      fun _ ha => Atom.name_lt_freshName (List.mem_toFinset.mpr ha)
    have := Raw.read_ofTerm _ ν hν hk M
    rw [Raw.read_eq_some_toNative ν _ (Raw.free_ofTerm _ ν hν hk M)] at this
    exact Option.some_inj.mp this

/-! ## Deciding alpha-equivalence -/

/-- **Alpha-equivalence is decidable**: read both terms in a context listing the free atoms of the
first, and compare the native readings. -/
instance Raw.decidableAlphaEq [∀ s, DecidableEq (S.Op s)] {s : S.Srt} (t u : Raw S s) :
    Decidable (AlphaEq t u) :=
  Quot.recOnSubsingleton (motive := fun m : Multiset (Atom S.Srt) =>
      m = t.free.val → Decidable (AlphaEq t u)) t.free.val
    (fun L hL => decidable_of_iff (t.read (Names.ofList L) = u.read (Names.ofList L))
      (Raw.alphaEq_iff_read_eq (Names.ofList L) ((Raw.read_isSome_iff _ t).mpr fun a ha => by
        rw [Names.atoms_ofList]
        have : a ∈ t.free.val := ha
        rw [← hL] at this
        exact this)).symm) rfl

/-- Alpha-equivalence of argument lists is decidable. -/
instance RawArgs.decidableAlphaArgs [∀ s, DecidableEq (S.Op s)] {as : List (List S.Srt × S.Srt)}
    (a b : RawArgs S as) : Decidable (AlphaArgs a b) :=
  Quot.recOnSubsingleton (motive := fun m : Multiset (Atom S.Srt) =>
      m = a.free.val → Decidable (AlphaArgs a b)) a.free.val
    (fun L hL => decidable_of_iff (a.read (Names.ofList L) = b.read (Names.ofList L))
      (RawArgs.alphaArgs_iff_read_eq (Names.ofList L) ((RawArgs.read_isSome_iff _ a).mpr
        fun x hx => by
          rw [Names.atoms_ofList]
          have : x ∈ a.free.val := hx
          rw [← hL] at this
          exact this)).symm) rfl

end Mettapedia.OSLF.Binding.Nominal
