module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecordSeparation

/-!
# Relating the source records to nested admission

The release chooses the policy. A successfully expanded spelling book
provides the argument prefixes, even when two of its keys have the
same computational projection. The local sites are checked against
the restored block. The ordinary admission obligations stay explicit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record

open Lean4Lean

variable {input : Input} {E : Env} {src : InductDecl} {fuel replay : Nat} {b : Batch}
    {ext : Bool} {safety : _root_.Lean.DefinitionSafety} {eqL : List Equation} {prior : List InductDecl}
    {pg : ProjGuardPolicy} {p : Expansion} {d : InductDecl} {a : Sites}
    {stored : Nat → List Term} {eqs : Equation → Prop}

theorem supplied (done : Realized input E src fuel ext safety eqL pg p b)
    (localSites : checkSites (restore p) a) (q : Recursors.Policy) :
    (Plan.nested p b.book q a).Supplied :=
  ⟨checkSites_iff.mp localSites,done.prefixes⟩

theorem prepared_row (built : Spelling.expand input E fuel src ext safety eqL pg = .ok p)
    (row : prepare input E src fuel = .ok b) :
    Realized input E src fuel ext safety eqL pg p b := by
  unfold Spelling.expand at built
  split at built
  · rename_i source
    obtain ⟨batch,prep,rows⟩ := bind_ok.mp built
    cases Except.ok.inj (prep.symm.trans row)
    obtain ⟨types,formed,out⟩ := bind_ok.mp rows
    cases pure_ok.mp out
    exact ⟨prepared prep,source,rfl,rfl,rfl,
      (mapM_ok.mp formed).imp fun _ _ r => Reader.rowRead r⟩
  · contradiction

open Recursors

def generate (d : InductDecl) (stored : Nat → List Term) (a : Sites)
    (v : Revision) (settings : Option (List Features)) (risk : Bool) :
    Option (List (Public Term)) := do
  let flags ← Features.select v d settings
  let first :: _ := flags | none
  let q := match v with
    | .v436 => inferred d
    | .v438 => declared first
  return (Plan.mk d q stored a).records risk

theorem project (sites : Aligned d a) (prefixes : Prefixes d stored)
    (v : Revision) (settings : Option (List Features)) (risk : Bool) :
    (generate d stored a v settings risk).map (List.map Public.erase) =
      Recursors.generate d v settings risk := by
  unfold generate Recursors.generate
  cases Features.select v d settings with
  | none => rfl
  | some flags =>
    cases flags with
    | nil => rfl
    | cons first _ =>
      let q := match v with
        | .v436 => inferred d
        | .v438 => declared first
      have ok : (Plan.mk d q stored a).Supplied := ⟨sites,prefixes⟩
      exact congrArg some (ok.records risk)

def readback (expected proposed : List (Public Term)) :=
  decide (expected.map (Public.map Term.alpha) = proposed.map (Public.map Term.alpha))

def layers (r : Public Term) := (r.map Term.alpha).trace

theorem readback_iff {xs ys : List (Public Term)} :
    readback xs ys ↔ xs.map Public.erase = ys.map Public.erase ∧ xs.map layers = ys.map layers := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [readback]
  | cons x xs ih =>
    cases ys with
    | nil => simp [readback]
    | cons y ys =>
      have exactHead : x.map Term.alpha = y.map Term.alpha ↔
          x.erase = y.erase ∧ layers x = layers y := by
        simpa only [check,decide_eq_true_eq,layers] using (check_iff (r := x) (s := y))
      rw [readback,decide_eq_true_eq,List.map_cons,List.map_cons,List.cons.injEq,exactHead]
      have rest := ih (ys := ys)
      rw [readback,decide_eq_true_eq] at rest
      rw [rest]
      simp only [List.map_cons,List.cons.injEq]
      exact and_and_and_comm ..

theorem readback_record {p : Plan} (ok : p.Supplied) (risk : Bool) (ys : List (Public Term)) :
    readback (p.records risk) ys ↔
      (List.range p.block.ntypes).map (p.policy.record p.block risk) = ys.map Public.erase ∧
      ((p.compareAs .v436).records risk).map Public.trace = ys.map layers := by
  rw [readback_iff,ok.records,← p.compare_records]
  rw [List.map_map]
  rfl

theorem restored_signature (done : Realized input E src fuel ext safety eqL pg p b)
    (sites : checkSites (restore p) a) (layout : Layout p) {j : Nat} (inside : j < p.auxiliary.ntypes) :
    ((Plan.nested p b.book (inferred (restore p)) a).signature j).erase =
      restoreForall p (p.auxiliary.recType j) := by
  have within : j < (restore p).ntypes := by rw [ntypes]; exact inside
  rw [(supplied done sites (inferred (restore p))).signature within,layout.recType inside]
  exact signature_eq _ _

theorem restored_equation (done : Realized input E src fuel ext safety eqL pg p b)
    (sites : checkSites (restore p) a) (layout : Layout p) {J JT : Block.Judgment} {old}
    (checked : Block.WF J old JT p.auxiliary)
    {j : Nat} {c : Constructor} (mem : (j,c) ∈ p.auxiliary.ctors) (m : Nat) :
    ((Plan.nested p b.book (inferred (restore p)) a).equation false m j (restoreCtor p j c)).erase =
      restoreEquation p (p.auxiliary.iotaRule m j c) := by
  have inside : (j,restoreCtor p j c) ∈ (restore p).ctors := by
    rw [ctors]
    exact List.mem_map.mpr ⟨(j,c),mem,rfl⟩
  rw [(supplied done sites (inferred (restore p))).equation inside,layout.iota checked mem]
  exact legacy_equation (restore p) m j (restoreCtor p j c)

/-- The check of the underlying declarations is independent of the
comparison of the proposed records. -/
theorem checked_block (licensed : ∀ df ∈ eqL, eqs df)
    (ok : Spelling.check input E eqL prior src fuel replay ext pg = .ok (.ok p))
    (sites : checkSites (restore p) a) :
    Certified E eqs ext pg src p ∧
    ∃ b, Realized input E src fuel ext .safe eqL pg p b ∧
      (∀ v settings risk,
        (generate (restore p) (b.book.arguments p.originals) a v settings risk).map
          (List.map Public.erase) = Recursors.generate (restore p) v settings risk) ∧
      ∀ q risk, ((Plan.nested p b.book q a).equations risk).map Law.erase =
        q.equations (restore p) risk := by
  obtain ⟨certified,book,done,_⟩ := Spelling.sound licensed ok
  exact ⟨certified,book,done,project (checkSites_iff.mp sites) done.prefixes,
    fun q risk => (supplied done sites q).equations risk⟩

end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record
