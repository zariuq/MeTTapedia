module

public import Mettapedia.GSLT.LanguageDef.CollectionRun
public import Mettapedia.GSLT.LanguageDef.TypedOccurrenceSubstitution

/-!
# When a substitution preserves the answer to a remainder request

A known run transports pointwise. A missing run can become available if a
binder of collection type is filled with a list. Hence the partial readout
commutes with a substitution exactly when the substitution leaves every
collection variable at the requested type symbolic.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.CollectionRun

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.GeneralPremise (contextSubstitute_objects contextSubstitute_canonical)
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute substituteList_eq_map substitute_comp)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (occurrenceAssignment instantiateValue?)
open WellSorted

variable {l : LanguageDef.Source} {f : FreeTypeContext} {Γ Δ Θ : List TypeExpr}
    {k : CollType} {s : TypeExpr}

/-- A sorted assignment of object terms. The metadata and object
conditions apply to the actual images of the bound indices. -/
structure Substitution (l : LanguageDef.Source) (f : FreeTypeContext) (Γ Δ : List TypeExpr)
    extends TypedBoundAssignment l f Γ Δ where
  canonical : ∀ i, (assignment i).hasCanonicalBinderMetadata = true
  objects : ∀ i, isObjectPattern (assignment i) = true

namespace Substitution

variable (σ : Substitution l f Γ Δ)

def act (p : OpenPattern l f Γ s) : OpenPattern l f Δ s :=
  have typed := p.property.1.substituteBound σ.toTypedBoundAssignment
  ⟨substitute σ.assignment p.val, typed, contextSubstitute_canonical p.property.2.1 σ.canonical,
    contextSubstitute_objects p.property.2.2.1 σ.objects, typed.isWellScopedAt⟩

def thenDo (τ : Substitution l f Δ Θ) : Substitution l f Γ Θ where
  assignment i := substitute τ.assignment (σ.assignment i)
  typed h := (σ.typed h).substituteBound τ.toTypedBoundAssignment
  canonical i := contextSubstitute_canonical (σ.canonical i) τ.canonical
  objects i := contextSubstitute_objects (σ.objects i) τ.objects

theorem act_thenDo (τ : Substitution l f Δ Θ) (p : OpenPattern l f Γ s) :
    (σ.thenDo τ).act p = τ.act (σ.act p) :=
  Subtype.ext (substitute_comp _ _ _).symm

theorem act_pack (kind : CollType) (xs : Run l f Γ s) :
    σ.act (pack kind xs) = pack kind (xs.map σ.act) := by
  apply Subtype.ext
  change substitute σ.assignment (.collection kind (raw xs) none) =
    .collection kind (raw (xs.map σ.act)) none
  rw [substitute, substituteList_eq_map]
  simp only [raw, List.map_map]
  rfl

theorem unpack_act_of_some {v : Value l f Γ k s} {xs : Run l f Γ s} (h : unpack v = some xs) :
    unpack (σ.act v) = some (xs.map σ.act) := by
  have eq : v = pack k xs := Subtype.ext (unpack_iff.mp h)
  rw [eq, act_pack, unpack_pack]

def Symbolic (p : Pattern) : Prop :=
  (∃ x, p = .fvar x) ∨ ∃ i, p = .bvar i

theorem none_iff (v : Value l f Γ k s) : unpack v = none ↔ Symbolic v.val := by
  obtain ⟨c, rfl⟩ := (classify l f Γ k s).symm.surjective v
  change unpack (write c) = none ↔ Symbolic (write c).val
  rw [unpack, read_write]
  cases c <;> simp [Symbolic, write, pack]

/-- At every collection value, including ones whose shape is still
unknown, transporting the result agrees with reading after transport. -/
def Commutes (k : CollType) (s : TypeExpr) : Prop :=
  ∀ v : Value l f Γ k s, unpack (σ.act v) = (unpack v).map (List.map σ.act)

theorem commutes_iff :
    σ.Commutes k s ↔ ∀ i, Γ[i]? = some (.collection k s) → Symbolic (σ.assignment i) := by
  constructor
  · intro h i hi
    have eq := h (write (.bound i hi))
    have start : unpack (write (Content.bound (l := l) (f := f) i hi)) = none :=
      (none_iff _).mpr (.inr ⟨i, rfl⟩)
    rw [start, Option.map_none] at eq
    exact (none_iff _).mp eq
  · intro h v
    obtain ⟨c, rfl⟩ := (classify l f Γ k s).symm.surjective v
    change unpack (σ.act (write c)) = (unpack (write c)).map _
    cases c with
    | free x hx =>
      have no : unpack (write (Content.free (l := l) (Γ := Γ) x hx)) = none :=
        (none_iff _).mpr (.inl ⟨x, rfl⟩)
      rw [no, Option.map_none]
      exact (none_iff _).mpr (.inl ⟨x, rfl⟩)
    | bound i hi =>
      have no : unpack (write (Content.bound (l := l) (f := f) i hi)) = none :=
        (none_iff _).mpr (.inr ⟨i, rfl⟩)
      rw [no, Option.map_none]
      exact (none_iff _).mpr (h i hi)
    | members xs =>
      change unpack (σ.act (pack k xs)) = (unpack (pack k xs)).map _
      rw [act_pack, unpack_pack, unpack_pack]
      rfl

theorem Commutes.thenDo {σ : Substitution l f Γ Δ} {τ : Substitution l f Δ Θ}
    (h : σ.Commutes k s) (g : τ.Commutes k s) : (σ.thenDo τ).Commutes k s := by
  intro v
  rw [act_thenDo, g, h]
  cases unpack v with
  | none => rfl
  | some xs =>
    rw [Option.map_some, Option.map_some, Option.map_some, List.map_map]
    exact congrArg some (List.map_congr_left (fun x _ => (act_thenDo σ τ x).symm))

end Substitution

/-- An authored argument tuple with the actual term of each dependency
sort. No distinctness or variable-only restriction is needed here. -/
abbrev Ports (l : LanguageDef.Source) (f : FreeTypeContext) (ds ambient locals : List TypeExpr) :=
  (i : Fin ds.length) → OpenPattern l f (locals ++ ambient) ds[i]

variable {ds ambient locals : List TypeExpr}

def supplied (args : Ports l f ds ambient locals) :
    TypedOccurrenceArguments l f ds ambient locals where
  argument i := (args i).val
  typed i := (args i).property.1

def plug (args : Ports l f ds ambient locals) :
    Substitution l f (ds ++ ambient) (locals ++ ambient) where
  toTypedBoundAssignment := (supplied args).assignment
  canonical := by
    intro i
    change (occurrenceAssignment ds.length locals.length (supplied args).raw i).hasCanonicalBinderMetadata = true
    by_cases h : i < ds.length
    · rw [occurrenceAssignment, ite_eq_left h, TypedOccurrenceArguments.raw_getD _ h]
      exact (args ⟨i,h⟩).property.2.1
    · rw [occurrenceAssignment, ite_eq_right h]
      rfl
  objects := by
    intro i
    change isObjectPattern (occurrenceAssignment ds.length locals.length (supplied args).raw i) = true
    by_cases h : i < ds.length
    · rw [occurrenceAssignment, ite_eq_left h, TypedOccurrenceArguments.raw_getD _ h]
      exact (args ⟨i,h⟩).property.2.2.1
    · rw [occurrenceAssignment, ite_eq_right h]
      rfl

theorem plug_exact (args : Ports l f ds ambient locals) (body : OpenPattern l f (ds ++ ambient) s) :
    instantiateValue? ⟨ds, ambient.length, body.val⟩ ambient.length locals.length
      (supplied args).raw = some ((plug args).act body).val :=
  (supplied args).instantiateValue?_typed body.property.1

theorem plug_commutes_iff (args : Ports l f ds ambient locals) :
    (plug args).Commutes k s ↔ ∀ i : Fin ds.length,
      ds[i] = .collection k s → Substitution.Symbolic (args i).val := by
  rw [Substitution.commutes_iff]
  constructor
  · intro h i hi
    have used := h i.val (by
      rw [List.getElem?_append_left i.isLt, List.getElem?_eq_getElem i.isLt]
      exact congrArg some hi)
    change Substitution.Symbolic (occurrenceAssignment ds.length locals.length (supplied args).raw i.val) at used
    rw [occurrenceAssignment, ite_eq_left i.isLt, TypedOccurrenceArguments.raw_getD _ i.isLt] at used
    exact used
  · intro h i hi
    change Substitution.Symbolic (occurrenceAssignment ds.length locals.length (supplied args).raw i)
    unfold occurrenceAssignment
    split
    · rename_i b
      rw [TypedOccurrenceArguments.raw_getD _ b]
      exact h ⟨i,b⟩ (Option.some.inj (by
        rw [List.getElem?_append_left b, List.getElem?_eq_getElem b] at hi
        exact hi))
    · exact .inr ⟨_, rfl⟩

end Mettapedia.GSLT.LanguageDef.CollectionRun
