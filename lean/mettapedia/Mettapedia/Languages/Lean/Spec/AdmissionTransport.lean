module

public import Mettapedia.Languages.Lean.Spec.SafeFragment

/-!
# Transporting admissions to another environment

A proof or a safe definition checked in one branch can be admitted in a
second branch that preserves its dependencies. The exact obstruction is
a collision at the destination name. This is a question about adding a
declaration. Using an earlier declaration by lookup has different premises.

The argument starts with an admission step. It recovers the typing derivations
of the value and its type by inspecting which step installed the record.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

variable {ext : Bool} {pg : ProjGuardPolicy} {policy next : AxiomPolicy}
  {E F : Env} {eqs later : Equation → Prop} {ci : ConstInfo}

namespace TypedDeclStep

private theorem new_record {records : List ConstInfo} (ne : records ≠ [])
    (fresh : ∀ c ∈ records, E.lookup c.name = none)
    (distinct : (records.map ConstInfo.name).Nodup) :
    ∃ c : ConstInfo, E.lookup c.name = none ∧ (records.foldl Env.extend E).lookup c.name = some c := by
  obtain ⟨c, mem⟩ := List.exists_mem_of_ne_nil _ ne
  exact ⟨c, fresh c mem, Env.lookup_foldl_extend_of_mem distinct mem⟩

/-- Each admission adds a record, including mutual and inductive blocks. -/
theorem introduces {st st' : Env × (Equation → Prop)}
    (step : TypedDeclStep ext pg policy st st') :
    ∃ c : ConstInfo, st.1.lookup c.name = none ∧ st'.1.lookup c.name = some c := by
  cases step with
  | addAxiom n U t b _ fresh => exact ⟨.axiomInfo n U t b, fresh, Env.lookup_extend_self ..⟩
  | addDef n U t v s _ fresh => exact ⟨.defnInfo n U t v s, fresh, Env.lookup_extend_self ..⟩
  | addThm n U t v _ fresh => exact ⟨.thmInfo n U t v, fresh, Env.lookup_extend_self ..⟩
  | addOpaque n U t v b _ fresh => exact ⟨.opaqueInfo n U t v b, fresh, Env.lookup_extend_self ..⟩
  | addMutual U s defs ne _ _ _ fresh distinct =>
    exact new_record (fun h => ne (List.map_eq_nil_iff.mp h)) fresh distinct
  | addInductive b d _ _ fresh distinct wf =>
    exact new_record (Block.blockInfos_ne_nil d b wf.1) fresh distinct
  | @addQuot E _ _ _ fresh =>
    obtain ⟨c, mem⟩ := List.exists_mem_of_ne_nil quotInfos (by simp [quotInfos])
    exact ⟨c, fresh c mem, E.addQuot_lookup_quot mem⟩

/-- For an extension by a single record the new name is forced. -/
theorem fresh (step : TypedDeclStep ext pg policy (E, eqs) (E.extend ci, later)) :
    E.lookup ci.name = none := by
  obtain ⟨c, before, after⟩ := step.introduces
  change E.lookup c.name = none at before
  change (E.extend ci).lookup c.name = some c at after
  by_cases same : c.name = ci.name
  · exact same ▸ before
  · rw [Env.lookup_extend_ne _ _ same, before] at after
    contradiction

/-- A second admission at an occupied name is impossible, even for an
identical record under the same policy. -/
theorem occupied {prior : ConstInfo} (same : ci.name = prior.name) :
    ¬ TypedDeclStep ext pg policy (E.extend prior, eqs) ((E.extend prior).extend ci, later) := by
  intro step
  have empty := step.fresh
  rw [same, Env.lookup_extend_self] at empty
  contradiction

private theorem transport_value {st st' : Env × (Equation → Prop)}
    (step : TypedDeclStep ext pg policy st st')
    (missing : st.1.lookup ci.name = none) (installed : st'.1.lookup ci.name = some ci)
    (safe : constAllowed .safe ci) (value : ci.deltaValue? ≠ none)
    (typed : ∀ {U e A}, TypedHasType ext pg st.1 st.2 U .safe [] e A →
      TypedHasType ext pg F later U .safe [] e A)
    (free : F.lookup ci.name = none) :
    TypedDeclStep ext pg next (F, later) (F.extend ci, later) := by
  have absent : st.1.lookup ci.name ≠ some ci := by rw [missing]; exact nofun
  cases step with
  | addDef n U t v s u _ reserve _ _ scopeT scopeV ht hv =>
    obtain rfl := (Env.lookup_extend_cases installed).resolve_right absent
    have := constAllowed_defnInfo safe
    subst s
    exact .addDef n U t v .safe u free reserve (by nofun) (by nofun) scopeT scopeV
      (typed ht) (typed hv)
  | addThm n U t v u _ reserve scopeT scopeV ht prop hv =>
    obtain rfl := (Env.lookup_extend_cases installed).resolve_right absent
    exact .addThm n U t v u free reserve scopeT scopeV (typed ht) prop (typed hv)
  | addAxiom | addOpaque =>
    obtain rfl := (Env.lookup_extend_cases installed).resolve_right absent
    exact absurd rfl value
  | addMutual _ _ _ _ unsafeBlock =>
    have mem := ((Env.lookup_foldl_extend installed).resolve_right absent).1
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp mem
    exact absurd (constAllowed_defnInfo safe) unsafeBlock
  | addInductive b d =>
    have mem := ((Env.lookup_foldl_extend installed).resolve_right absent).1
    exact absurd (Block.blockInfos_noDelta d b ci mem) value
  | addQuot =>
    have mem := ((Env.addQuot_lookup_cases installed).resolve_right absent).1
    simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> exact absurd rfl value

/-- A theorem or a safe definition can be admitted in a larger environment
exactly when its name is still free. The destination policy can change.
The old environment supplies the typing derivations, including conversion. -/
theorem transport_iff (step : TypedDeclStep ext pg policy (E, eqs) (E.extend ci, eqs))
    (safe : constAllowed .safe ci) (value : ci.deltaValue? ≠ none)
    (preserve : ∀ {c d}, E.lookup c = some d → F.lookup c = some d)
    (grow : ∀ df, eqs df → later df) :
    TypedDeclStep ext pg next (F, later) (F.extend ci, later) ↔ F.lookup ci.name = none :=
  ⟨fresh, transport_value step step.fresh (E.lookup_extend_self ci) safe value
    (fun h => h.envMono preserve grow)⟩

/-- For a closed safe fragment, only its permitted constants and equations
need survive the change of environment. -/
theorem transport_safe_iff (step : TypedDeclStep ext pg policy (E, eqs) (E.extend ci, eqs))
    (safe : constAllowed .safe ci) (value : ci.deltaValue? ≠ none) (closed : SafeClosed E eqs)
    (preserve : ∀ {c d}, E.lookup c = some d → constAllowed .safe d → F.lookup c = some d)
    (grow : ∀ {df}, eqs df → eqAllowed .safe df → later df) :
    TypedDeclStep ext pg next (F, later) (F.extend ci, later) ↔ F.lookup ci.name = none :=
  ⟨fresh, transport_value step step.fresh (E.lookup_extend_self ci) safe value
    (fun h => h.of_safe_le closed preserve grow (fun _ m => nomatch m))⟩

/-- The environments encountered when inserting the specified records,
including the initial one. Adjacent environments must be related by an
actual admission. -/
def Sequence (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy)
    (F : Env) (later : Equation → Prop) (records : List ConstInfo) : Prop :=
  List.IsChain (fun X Y => TypedDeclStep ext pg policy (X, later) (Y, later))
    (records.scanl Env.extend F)

variable {records : List ConstInfo}

theorem sequence_cons :
    Sequence ext pg next F later (ci :: records) ↔
      TypedDeclStep ext pg next (F, later) (F.extend ci, later) ∧
        Sequence ext pg next (F.extend ci) later records := by
  unfold Sequence
  rw [List.scanl_cons]
  cases records <;> simp only [List.scanl_cons, List.scanl_nil, List.isChain_cons_cons]

/-- Keeping the order of the records also gives an ordinary admission history. -/
theorem Sequence.history (steps : Sequence ext pg next F later records)
    {st : Env × (Equation → Prop)}
    (prior : TypedEnvExt ext pg next st (F, later)) :
    TypedEnvExt ext pg next st (records.foldl Env.extend F, later) := by
  induction records generalizing F with
  | nil => exact prior
  | cons c cs ih =>
    obtain ⟨step, tail⟩ := sequence_cons.mp steps
    exact ih tail (.step prior step)

/-- Independently checked safe values can come from different environments.
Each must embed into the destination, before any of the new values are added.
The only remaining conditions are distinct names and freshness. -/
theorem sequence_iff
    (checked : ∀ c ∈ records, constAllowed .safe c ∧ c.deltaValue? ≠ none ∧
      ∃ (E : Env) (eqs : Equation → Prop) (policy : AxiomPolicy),
        TypedDeclStep ext pg policy (E, eqs) (E.extend c, eqs) ∧
        (∀ {n d}, E.lookup n = some d → F.lookup n = some d) ∧
        (∀ df, eqs df → later df)) :
    Sequence ext pg next F later records ↔
      (records.map ConstInfo.name).Nodup ∧ ∀ c ∈ records, F.lookup c.name = none := by
  induction records generalizing F with
  | nil =>
    rw [Sequence, List.scanl_nil]
    exact ⟨fun _ => ⟨List.nodup_nil, fun _ m => nomatch m⟩, fun _ => .singleton F⟩
  | cons c cs ih =>
    rw [sequence_cons, List.map_cons, List.nodup_cons]
    have tail (first : TypedDeclStep ext pg next (F, later) (F.extend c, later)) :=
      ih (F := F.extend c) (by
        intro d hd
        obtain ⟨safe, value, E, eqs, p, step, keep, grow⟩ := checked d (List.mem_cons_of_mem _ hd)
        exact ⟨safe, value, E, eqs, p, step, fun h => first.le.lookup (keep h), grow⟩)
    constructor
    · rintro ⟨first, more⟩
      obtain ⟨ordered, free⟩ := (tail first).mp more
      have separate : c.name ∉ cs.map ConstInfo.name := by
        intro occurs
        obtain ⟨d, hd, same⟩ := List.mem_map.mp occurs
        have miss := free d hd
        rw [same, Env.lookup_extend_self] at miss
        contradiction
      refine ⟨⟨separate, ordered⟩, ?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | m
      · exact first.fresh
      have other : d.name ≠ c.name := fun h => separate (List.mem_map.mpr ⟨d, m, h⟩)
      exact (Env.lookup_extend_ne _ _ other).symm.trans (free d m)
    · rintro ⟨⟨separate, ordered⟩, free⟩
      obtain ⟨safe, value, E, eqs, p, step, keep, grow⟩ := checked c List.mem_cons_self
      have first := (step.transport_iff (next := next) safe value keep grow).mpr
        (free c List.mem_cons_self)
      refine ⟨first, (tail first).mpr ⟨ordered, ?_⟩⟩
      intro d m
      have other : d.name ≠ c.name := fun h => separate (List.mem_map.mpr ⟨d, m, h⟩)
      exact (Env.lookup_extend_ne _ _ other).trans (free d (List.mem_cons_of_mem _ m))

/-- The same records with distinct names give the same environment in every order. -/
theorem order_irrelevant {others : List ConstInfo} (order : records.Perm others)
    (distinct : (records.map ConstInfo.name).Nodup) :
    records.foldl Env.extend F = others.foldl Env.extend F := by
  have names := order.map ConstInfo.name
  have other := names.nodup_iff.mp distinct
  have lookup : (records.foldl Env.extend F).lookup = (others.foldl Env.extend F).lookup := by
    funext n
    by_cases mem : n ∈ records.map ConstInfo.name
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
      exact (Env.lookup_foldl_extend_of_mem distinct hc).trans
        (Env.lookup_foldl_extend_of_mem other (order.mem_iff.mp hc)).symm
    · exact (Env.lookup_foldl_extend_of_not_mem mem).trans
        (Env.lookup_foldl_extend_of_not_mem (mt names.mem_iff.mpr mem)).symm
  have quotient := (Env.quotInit_foldl_extend F records).trans
    (Env.quotInit_foldl_extend F others).symm
  have same := congr (congrArg Env.mk lookup) quotient
  exact same

/-- The earlier identity proof with a choice of declaration name. -/
def proofIdentity (n : Lean.Name) : ConstInfo :=
  .thmInfo n 0 (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1)))
    (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0)))

private theorem identity_checked {n : Lean.Name} (normal : isQuotFamily n = false) :
    TypedDeclStep false pg policy (Env.empty, fun _ => False)
      (Env.empty.extend (proofIdentity n), fun _ => False) :=
  .addThm n 0 _ _ (.imax (.succ .zero) (.imax .zero .zero)) rfl normal
    (by decide) (by decide)
    (.forallEDF (.sortDF trivial trivial rfl)
      (.forallEDF (.bvar .zeroC) (.bvar (.succ .zeroC))))
    (by decide) (positive_control_prop_id pg)

/-- Two copies of the proof can be admitted under distinct names.
At the same name even a second copy of this exact proof is rejected. -/
theorem identity_twice_iff {a b : Lean.Name}
    (ha : isQuotFamily a = false) (hb : isQuotFamily b = false) :
    Sequence false pg policy Env.empty (fun _ => False) [proofIdentity a, proofIdentity b] ↔
      a ≠ b := by
  refine (sequence_iff ?_).trans ?_
  · intro c mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨constAllowed_safe_iff.mpr ⟨rfl, rfl⟩, by nofun, _, _, policy,
        identity_checked ha, fun p => p, fun _ p => p⟩
    · exact ⟨constAllowed_safe_iff.mpr ⟨rfl, rfl⟩, by nofun, _, _, policy,
        identity_checked hb, fun p => p, fun _ p => p⟩
  · simp [proofIdentity, ConstInfo.name, Env.empty]

#print axioms identity_twice_iff
#print axioms introduces
#print axioms fresh
#print axioms occupied
#print axioms transport_iff
#print axioms transport_safe_iff
#print axioms Sequence.history
#print axioms sequence_iff
#print axioms order_irrelevant

end TypedDeclStep

end Mettapedia.Languages.Lean.Spec
