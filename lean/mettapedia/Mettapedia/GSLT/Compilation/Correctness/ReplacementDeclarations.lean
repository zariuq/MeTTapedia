module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementOccurrences

/-!
# Realizing a replacement of declarations by its operation interpretation

`Image.compatible` collapses directly onto `elaborateReplacement_meets_spec`
from `InterpretationAgreement`, proving that the operator-template declaration
action reproduces the exact accepted `DerivedSigMor`-elaborated declaration
list, including order and binding-spec retention.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax
open LanguageDef.ModuleSource
open LanguageDef.ModuleSource.SignatureInterpretation
open LanguageDef.ModuleSource.InterpretationAgreement
open LanguageDef.ModuleSource.ReplacementTransport (Signature)

namespace Image

variable {old new : GrammarRule} (r : Image old new)

def declaration : Decl → Decl
  | .term g => .term (renameUnitReferences old.label new.label g)
  | .equation e =>
    let t := r.clause (ReplacementOccurrences.asRule e)
    .equation ⟨t.name,t.typeContext,t.premises,t.left,t.right,t.bindings⟩
  | .rewrite t => .rewrite (r.clause t)
  | other => other

def entry (i : Item) :=
  if i.label = (.term,old.label) then
    {i with label := (.term,new.label)
            body := .term (renameUnitReferences old.label new.label new)}
  else {i with body := r.declaration i.body}

theorem origins (before : List Item) :
    (before.map r.entry).map (·.origin) = before.map (·.origin) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,entry]
  split <;> rfl

theorem entry_eq_spec {declared : List (String × Nat)} (row : Replacement)
    (rowOld : row.old = old.label) (rowNew : row.rule = new)
    (hOld : (old.label, old.params.length) ∈ declared)
    {i j : Item} (wf : ItemArityWF declared row i)
    (hTermNoBind : i.label = (.term, old.label) → i.body.hasBindings = false)
    (hSpec : specItem r row i = some j) :
    r.entry i = j ∧ j.body.hasBindings = i.body.hasBindings := by
  unfold specItem at hSpec
  unfold entry
  by_cases hLbl : i.label = (.term, old.label)
  · simp only [hLbl, rowOld, ↓reduceIte, Option.some.injEq] at hSpec
    subst hSpec; subst rowNew
    exact ⟨by simp [hLbl], by rw [hTermNoBind hLbl]; rfl⟩
  · simp only [hLbl, rowOld, ↓reduceIte] at hSpec
    have hWf := wf (rowOld.symm ▸ hLbl)
    cases hBody : i.body with
    | sort d =>
        rw [hBody] at hSpec; cases hSpec
        exact ⟨by cases i; simp_all [declaration], by rw [hBody]⟩
    | term g =>
        rw [hBody] at hSpec; cases hSpec; subst rowNew
        simp [hLbl, declaration, Decl.hasBindings]
    | equation e =>
        rw [hBody] at hSpec hWf
        simp only [Option.map_eq_some_iff] at hSpec
        rcases hSpec with ⟨t', ht', rfl⟩
        obtain ⟨hEq, hBind⟩ := r.clause_eq (ReplacementOccurrences.asRule e) t' hOld hWf ht'
        simp only [hLbl, ↓reduceIte, declaration, hEq, Decl.hasBindings]
        exact ⟨trivial, by simpa [ReplacementOccurrences.asRule] using hBind⟩
    | rewrite t =>
        rw [hBody] at hSpec hWf
        simp only [Option.map_eq_some_iff] at hSpec
        rcases hSpec with ⟨t', ht', rfl⟩
        obtain ⟨hEq, hBind⟩ := r.clause_eq t t' hOld hWf ht'
        simp [hLbl, declaration, hEq, Decl.hasBindings, hBind]

theorem entries_eq_spec {declared : List (String × Nat)} (row : Replacement)
    (rowOld : row.old = old.label) (rowNew : row.rule = new)
    (hOld : (old.label, old.params.length) ∈ declared) :
    ∀ {xs ys : List Item},
      (∀ i ∈ xs, ItemArityWF declared row i) →
      (∀ i ∈ xs, i.label = (.term, old.label) → i.body.hasBindings = false) →
      xs.mapM (specItem r row) = some ys →
      xs.map r.entry = ys ∧ xs.map (·.body.hasBindings) = ys.map (·.body.hasBindings)
  | [], ys, _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | x :: xs, ys, wf, hNoBind, h => by
      simp only [List.mapM_cons, bind, Option.bind, pure] at h
      cases hx : specItem r row x with
      | none => rw [hx] at h; cases h
      | some y =>
          rw [hx] at h
          cases hxs : xs.mapM (specItem r row) with
          | none => rw [hxs] at h; cases h
          | some ys' =>
              rw [hxs] at h; cases h
              obtain ⟨he, hb⟩ := entry_eq_spec r row rowOld rowNew hOld
                (wf x List.mem_cons_self) (hNoBind x List.mem_cons_self) hx
              obtain ⟨hes, hbs⟩ := entries_eq_spec row rowOld rowNew hOld
                (fun i hi => wf i (List.mem_cons_of_mem _ hi))
                (fun i hi => hNoBind i (List.mem_cons_of_mem _ hi)) hxs
              exact ⟨by simp [he, hes], by simp [hb, hbs]⟩

theorem compatible {value result : Value} {row : Replacement}
    (op : Image old row.rule)
    (accepted : elaborateReplacement value row = .ok result)
    (valid : LanguageDef.ModuleAlgebra.Valid value.entries.toFinset)
    {before after : String} (name : old.label = row.old)
    (sig : Signature (flattenRaw before value) (flattenRaw after result) old row.rule) :
    recheck (value.entries.map op.entry) = .ok result.entries ∧
      value.entries.map (·.body.hasBindings) =
        (value.entries.map op.entry).map (·.body.hasBindings) := by
  obtain ⟨item, p, plan, specItems, found, body, pLabel, _, wf, hSpec, hRecheck, _, _⟩ :=
    elaborateReplacement_meets_spec value row accepted
  have member := List.mem_of_find?_eq_some found
  have key : item.label = (.term, row.old) := by simpa using List.find?_some found
  have same := sig.unique p ((ReplacementTransport.raw_term_member ..).mpr ⟨item, member, body⟩)
    (pLabel.trans name.symm)
  subst p
  have hPlanEq : plan = op := ReplacementPlan.eq plan op
  subst hPlanEq
  have hOld : (old.label, old.params.length) ∈
      replacementSourceArities (termRules value.entries) old row.rule := by
    have hMem : (old.label, old.params.length) ∈ declaredArities (termRules value.entries) :=
      List.mem_map.mpr ⟨old, List.mem_filterMap.mpr ⟨item, member, by simp [body]⟩, rfl⟩
    unfold replacementSourceArities
    split
    · exact hMem
    · exact List.mem_cons_of_mem _ hMem
  have hNoBind : ∀ i ∈ value.entries, i.label = (.term, old.label) → i.body.hasBindings = false := by
    intro i hi hLbl
    have hEq := valid i (List.mem_toFinset.mpr hi) item (List.mem_toFinset.mpr member)
      (.inr (hLbl.trans (by rw [name, key])))
    subst hEq
    simp [body, Decl.hasBindings]
  obtain ⟨hEntries, hBind⟩ := entries_eq_spec plan row name.symm rfl hOld wf hNoBind hSpec
  rw [hEntries]
  exact ⟨hRecheck, hBind⟩

end Image

#print axioms Image.origins
#print axioms Image.compatible

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
