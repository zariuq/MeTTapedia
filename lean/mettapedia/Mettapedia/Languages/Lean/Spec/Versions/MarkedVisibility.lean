module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionHistory
public import Mettapedia.Languages.Lean.Spec.AdmissionPermission
public import Mettapedia.Languages.Lean.Spec.FamilyAssignment

/-!
# Visibility before and inside a marked block

Every explicit constant occurrence in a submitted body must be
available, even when a type comparison could erase it. The direct
occurrence test separates the block's own definitions from the reads
that have to be supplied by the prior branch. This is a necessary
condition for admission. It does not by itself type the expression.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Marked

open Source.Permission (names lookup lookup_iff rank bound bound_append bound_iff read_bound raw)
open _root_.Lean (Name DefinitionSafety)

variable {t u : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x A : Expr} {n : Name} {ds : List MutualDef} {d : MutualDef} {p : AxiomPolicy}

theorem direct {r : BodyRules} (h : Introduced r U s Γ x A) :
    bound r.env (names x) ≤ rank s := by
  induction h with
  | var | sort | nat | string => exact Nat.zero_le _
  | const found ok =>
    rw [names,bound,Nat.max_le]
    exact ⟨lookup_iff.mpr ⟨_,found,ok⟩,Nat.zero_le _⟩
  | app _ _ a b | lam _ _ a b | pi _ _ a b =>
    rw [names,bound_append,Nat.max_le]
    exact ⟨a,b⟩
  | letE _ _ _ _ a b c =>
    rw [names,bound_append,bound_append,Nat.max_le,Nat.max_le]
    exact ⟨⟨a,b⟩,c⟩
  | cast _ _ a => exact a
  | projection => assumption

theorem Body.access (h : Body t U s Γ x A) : bound t.visible (names x) ≤ rank s := direct h

theorem Body.constant (h : Body t U s Γ x A) (here : n ∈ names x) :
    NameAvailable t.visible s n :=
  lookup_iff.mp (bound_iff.mp h.access _ here)

theorem Body.original {e : _root_.Lean.Expr} {us : List Name} {k : Nat}
    (h : Body t U s Γ x A) (readable : Source.read us k e = some x) :
    raw t.visible e ≤ rank s := by
  rw [read_bound readable]
  exact h.access

theorem allowed (s : DefinitionSafety) (d : MutualDef) (U : Nat) :
    constAllowed s (.defnInfo d.name U d.type d.value s) := by
  cases s <;> simp [constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial]

theorem visible (t : Theory) (U : Nat) (s : DefinitionSafety) (ds : List MutualDef) :
    (t.append (mutualInfos U s ds)).visible =
      (mutualInfos U s ds).foldl Env.extend t.visible := by
  apply FamilyAssignment.same_view
  intro ci m
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  rfl

/-- Distinct, fresh peers all become accessible at the block's mode. -/
theorem inside_iff
    (fresh : ∀ ci ∈ mutualInfos U s ds, t.env.lookup ci.name = none)
    (distinct : ((mutualInfos U s ds).map ConstInfo.name).Nodup) :
    NameAvailable (t.append (mutualInfos U s ds)).visible s n ↔
      n ∈ ds.map MutualDef.name ∨ NameAvailable t.visible s n := by
  constructor
  · rintro ⟨ci,hit,ok⟩
    rw [visible] at hit
    rcases Env.lookup_foldl_extend hit with ⟨mem,rfl⟩|old
    · obtain ⟨a,m,rfl⟩ := List.mem_map.mp mem
      exact .inl (List.mem_map_of_mem m)
    · exact .inr ⟨ci,old,ok⟩
  · rintro (own|old)
    · obtain ⟨a,m,rfl⟩ := List.mem_map.mp own
      rw [visible]
      exact ⟨_,Env.lookup_foldl_extend_of_mem distinct (List.mem_map_of_mem m),allowed s a U⟩
    · exact old.more (Theory.grows_append fresh distinct).visible.lookup

/-- Loss of a required name or permission in the receiving branch
invalidates a prior body even if the types of its peers are identical. -/
theorem outside (ok : Mutual p t U s ds) (mem : d ∈ ds) (here : n ∈ names d.value)
    (external : n ∉ ds.map MutualDef.name) : NameAvailable t.visible s n :=
  ((inside_iff ok.fresh ok.distinct).mp ((ok.bodies d mem).constant here)).resolve_left external

theorem branch_loss (mem : d ∈ ds) (here : n ∈ names d.value)
    (external : n ∉ ds.map MutualDef.name) (lost : rank s < lookup u.visible n) :
    ¬ Mutual p u U s ds := by
  intro ok
  exact Nat.not_le.mpr lost (lookup_iff.mpr (outside ok mem here external))

/-- The prior context for domains is an ordinary closed source of
names. No peer can supply a domain occurrence. -/
theorem header (ok : Mutual p t U s ds) (valid : t.Valid)
    (sources : NameSources (NameAvailable t.visible s) t.visible t.equations s)
    (mem : d ∈ ds) (here : n ∈ names d.type) :
    NameAvailable t.visible s n ∧ n ∉ ds.map MutualDef.name := by
  have explicit := ((ok.domains d mem).forget (fun _ => valid.hidden)).namesIn sources trivial
  have seen : NameAvailable t.visible s n :=
    lookup_iff.mp (bound_iff.mp (Source.Permission.enough explicit.1) _ here)
  refine ⟨seen,?_⟩
  obtain ⟨ci,hit,_⟩ := seen
  intro own
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp own
  have no : t.env.lookup a.name = none := ok.fresh _ (List.mem_map_of_mem m)
  simp only [Theory.visible,valid.revision,Revision.visible,Env.hideProofs,no] at hit
  cases hit

end Mettapedia.Languages.Lean.Spec.Revision.Marked
