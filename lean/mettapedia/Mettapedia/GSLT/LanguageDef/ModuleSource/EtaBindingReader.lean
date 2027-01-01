module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.EtaBindingInstances
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedBindingRead

/-! # The public reader boundary for an eta-relocated declaration

A declaration explicitly fixing dependencies may be attached to a canonical
eta-long row. To retain a named reading, its independently reconstructed
dependency declaration must agree, and the reader's canonicalization must
be retained. Both conclusions concern the existing public row operation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses
open Mettapedia.OSLF.MeTTaIL
open Syntax CaptureBindingSpec RuleBinding CoreReduction

private theorem update_erased {r : RewriteRule} (canonical : r.eraseBinderMetadata = r) (d : Option RuleBindingSpec) :
    ({r with bindings := d} : RewriteRule).eraseBinderMetadata = {r with bindings := d} :=
  congrArg (fun q : RewriteRule => {q with bindings := d}) canonical

/-- At the eta boundary, an explicit fixed-dependency reading passes the
real public row installer when later spelling/sort passes have left this
canonical row at that boundary. The reader checks the actual declaration. -/
theorem explicit_install (l : LanguageDef.Source) (r : RewriteRule) (d : RuleBindingSpec)
    (source : admittedFor r d = true) (sides : ∀ e ∈ d.occurrences, e.site = .left ∨ e.site = .right)
    (canonical : (etaLongRule l r).eraseBinderMetadata = etaLongRule l r)
    (grammar : LanguageDef.Source) (sorts : dependencySortsDeclared grammar d = true) (sigs : List LogicRelationDecl) :
    ∃ d', relocateSpec? l r d = some d' ∧ List.Forall₂ (Move l r) d.occurrences d'.occurrences ∧
      let row := {etaLongRule l r with bindings := some d'}
      CheckedBindingRead.rewrite sigs grammar row = .ok row := by
  obtain ⟨d',moved,deps,rows,valid⟩ := admitted_transport l r d source sides
  refine ⟨d',moved,rows,?_⟩
  let row := {etaLongRule l r with bindings := some d'}
  have fixed : CheckedBindingRead.alreadySpecified row = true := by
    simp [CheckedBindingRead.alreadySpecified,row,update_erased canonical]
  have ok : CheckedBindingRead.valid grammar row (some d') = true := by
    have dep : dependencySortsDeclared grammar d' = true := by simpa only [dependencySortsDeclared,deps] using sorts
    change (admittedFor row d' && dependencySortsDeclared grammar d') = true
    exact Bool.and_eq_true_iff.mpr ⟨valid,dep⟩
  change CheckedBindingRead.rewrite sigs grammar row = .ok row
  simp [CheckedBindingRead.rewrite,CheckedBindingRead.declaration,fixed,ok,row,bind,Except.bind,pure,Except.pure]

/-- If the relocated declaration equals the binding core reconstructed from
the source names, installing its canonical form returns exactly the same
public row as leaving the inference to the named reader. This includes
canonicalization to the ordinary capture convention. -/
theorem named_agreement (grammar : LanguageDef.Source) (sigs : List LogicRelationDecl) (row core : RewriteRule)
    {d : RuleBindingSpec} (unwritten : row.bindings = none) (requiresNames : CheckedBindingRead.alreadySpecified row = false)
    (read : CheckedBindingRead.namedRow .rewrite sigs grammar row = .ok core) (agrees : core.bindings = some d)
    (coreValid : CheckedBindingRead.valid grammar core core.bindings = true)
    (valid : CheckedBindingRead.valid grammar row (canonicalDeclaration core) = true) :
    CheckedBindingRead.rewrite sigs grammar {row with bindings := canonicalDeclaration core} =
      CheckedBindingRead.rewrite sigs grammar row ∧
    CheckedBindingRead.rewrite sigs grammar row = .ok {row with bindings := canonicalDeclaration core} := by
  have base : CheckedBindingRead.declaration .rewrite sigs grammar row = .ok (canonicalDeclaration core) := by
    simp [CheckedBindingRead.declaration,requiresNames,read,coreValid,unwritten,
      CheckedBindingRead.fromCore_admitted valid (by rw [requiresNames]; decide),valid,bind,
      Except.bind,pure,Except.pure]
  have outcome : CheckedBindingRead.rewrite sigs grammar row = .ok {row with bindings := canonicalDeclaration core} := by
    simp [CheckedBindingRead.rewrite,base,bind,Except.bind,pure,Except.pure]
  refine ⟨?_,outcome⟩
  cases selected : canonicalDeclaration core with
  | none => rw [←unwritten]
  | some chosen =>
    obtain rfl := Option.some.inj (agrees.symm.trans (canonicalDeclaration_bindings selected))
    let annotated := {row with bindings := some d}
    have computed : CheckedBindingRead.namedRow .rewrite sigs grammar annotated = .ok core := read
    have approved : CheckedBindingRead.valid grammar annotated (some d) = true := by
      rw [selected] at valid
      exact valid
    have saved : annotated.bindings = some d := rfl
    change CheckedBindingRead.rewrite sigs grammar annotated = _
    rw [outcome,selected]
    have decl : CheckedBindingRead.declaration .rewrite sigs grammar annotated = .ok (some d) := by
      apply CheckedBindingRead.declaration_iff.mpr
      cases mode : CheckedBindingRead.alreadySpecified annotated with
      | true => exact .canonical mode approved
      | false =>
        have agree : CheckedBindingRead.valid grammar annotated (canonicalDeclaration core) := by
          rwa [selected]
        rw [←selected,←CheckedBindingRead.fromCore_admitted agree (by rw [mode]; decide)]
        exact .named core (by rw [mode]; decide) computed coreValid (by simp [saved,agrees])
          (by rwa [CheckedBindingRead.fromCore_admitted agree (by rw [mode]; decide)])
    simp only [CheckedBindingRead.rewrite,decl,bind,Except.bind,pure,Except.pure]
    rfl

/-- Compare a reindexed annotation to the independent lexical reading of a
fully represented row that has yet to receive a declaration. A successful
comparison returns the canonical declaration actually selected by that reader. -/
def namedTransport? (l : LanguageDef.Source) (r : RewriteRule) (d : RuleBindingSpec)
    (grammar : LanguageDef.Source) (sigs : List LogicRelationDecl) (finalRow : RewriteRule) :
    Option (Option RuleBindingSpec) :=
  match finalRow.bindings,CheckedBindingRead.alreadySpecified finalRow,relocateSpec? l r d,
      CheckedBindingRead.namedRow .rewrite sigs grammar finalRow with
  | none,false,some moved,.ok core =>
    if core.bindings == some moved && CheckedBindingRead.valid grammar core core.bindings &&
      CheckedBindingRead.valid grammar finalRow (canonicalDeclaration core)
    then some (canonicalDeclaration core) else none
  | _,_,_,_ => none

theorem named_transport_exact {l grammar : LanguageDef.Source} {r finalRow : RewriteRule} {d : RuleBindingSpec}
    {sigs : List LogicRelationDecl} {selected : Option RuleBindingSpec}
    (compared : namedTransport? l r d grammar sigs finalRow = some selected) :
    ∃ moved core, relocateSpec? l r d = some moved ∧
      CheckedBindingRead.namedRow .rewrite sigs grammar finalRow = .ok core ∧ core.bindings = some moved ∧
      CheckedBindingRead.rewrite sigs grammar finalRow = .ok {finalRow with bindings := selected} ∧
      CheckedBindingRead.rewrite sigs grammar {finalRow with bindings := selected} =
        .ok {finalRow with bindings := selected} := by
  unfold namedTransport? at compared
  split at compared
  · rename_i moved core missing needs source read
    split at compared
    · rename_i ok
      obtain rfl := Option.some.inj compared
      obtain ⟨⟨agrees,coreOk⟩,valid⟩ := (by simpa only [Bool.and_eq_true,beq_iff_eq] using ok :
        (core.bindings = some moved ∧ _) ∧ _)
      obtain ⟨equal,actual⟩ := named_agreement grammar sigs finalRow core missing needs read agrees coreOk valid
      exact ⟨moved,core,source,read,agrees,actual,equal.trans actual⟩
    · contradiction
  · contradiction

#print axioms named_transport_exact
#print axioms explicit_install
#print axioms named_agreement
end Mettapedia.GSLT.LanguageDef.ModuleSource.EtaOccurrenceAddresses
