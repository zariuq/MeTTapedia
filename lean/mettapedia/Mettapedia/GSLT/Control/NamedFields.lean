module

public import Mettapedia.OSLF.MeTTaIL.Syntax.Surface
public import Mathlib.Data.List.FinRange

/-! # Resolving named fields of a constructor -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Named
open Mettapedia.OSLF.MeTTaIL.Syntax

def positions (ps : List TermParam) (name : String) : List (Fin ps.length) :=
  (List.finRange ps.length).filter (fun i => (ps.get i).bodyName == name)

def field (head : String) (ps : List TermParam) (name : String) : Except String (Fin ps.length) :=
  match positions ps name with
  | [] => .error s!"unknown field {head}.{name}"
  | [i] =>
    match ps.get i with
    | .simple .. => .ok i
    | _ => .error s!"binding field {head}.{name}"
  | _ => .error s!"ambiguous field {head}.{name}"

/-- An accepted selector names a unique ordinary field in this constructor.
The theorem retains its actual index, field type and the lookup of every competitor. -/
theorem field_sound {head name : String} {ps : List TermParam} {i : Fin ps.length}
    (ok : field head ps name = .ok i) :
    (∃ type, ps.get i = .simple name type) ∧ ∀ j : Fin ps.length, (ps.get j).bodyName = name → j = i := by
  unfold field at ok
  split at ok <;> try contradiction
  rename_i j only
  have named : (ps.get j).bodyName = name := by
    have mem : j ∈ positions ps name := only ▸ List.mem_cons_self
    simpa [positions] using mem
  cases shape : ps.get j <;> rw [shape] at ok <;> try contradiction
  cases ok
  simp only [shape,TermParam.bodyName] at named
  subst name
  refine ⟨⟨_,shape⟩,?_⟩
  intro k points
  have mem : k ∈ positions ps _ := List.mem_filter.mpr ⟨List.mem_finRange _,by simpa using points⟩
  rw [only] at mem
  simpa using mem

theorem field_iff {head name : String} {ps : List TermParam} {i : Fin ps.length} :
    field head ps name = .ok i ↔
      (∃ type, ps.get i = .simple name type) ∧ ∀ j : Fin ps.length, (ps.get j).bodyName = name → j = i := by
  refine ⟨field_sound,?_⟩
  rintro ⟨⟨ty,ordinary⟩,unique⟩
  change ps[i.val] = .simple name ty at ordinary
  have inside : i ∈ positions ps name := by simp [positions,ordinary,TermParam.bodyName]
  have only (k : Fin ps.length) (member : k ∈ positions ps name) : k = i :=
    unique k (by simpa [positions] using member)
  have different : (positions ps name).Nodup := (List.nodup_finRange _).filter _
  cases found : positions ps name with
  | nil => rw [found] at inside; contradiction
  | cons j rest =>
    have headEq := only j (found ▸ List.mem_cons_self)
    subst j
    cases rest with
    | nil => simp [field,found,ordinary]
    | cons k ks =>
      have same := only k (found ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      rw [found,same] at different
      simp at different

/-- Under a presentation reorder preserving the named parameters, a strategy
follows the field to its new address in both directions. -/
theorem field_reindex {head name : String} {ps ts : List TermParam} (e : Fin ps.length ≃ Fin ts.length)
    (fields : ∀ j, ts.get (e j) = ps.get j) (i : Fin ps.length) :
    field head ps name = .ok i ↔ field head ts name = .ok (e i) := by
  rw [field_iff,field_iff,fields]
  apply and_congr_right
  intro _
  constructor
  · intro old k selected
    obtain ⟨j,rfl⟩ := e.surjective k
    exact congrArg e (old j (by rwa [fields] at selected))
  · intro new j selected
    exact e.injective (new (e j) (by rwa [fields]))

end Mettapedia.GSLT.Control.AuthoredEvaluation.Named
