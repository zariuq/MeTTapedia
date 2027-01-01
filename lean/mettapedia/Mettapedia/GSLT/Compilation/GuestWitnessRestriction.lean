module

public import Mettapedia.GSLT.Compilation.RecursiveGuestLowering

/-! # Restricting a combined rule table to its guest occurrences

Keeping the guest rows as an ordered prefix preserves their ordinal witness
identities. The recursive filter also visits step premises and every member
of a quantified premise. A whole witness belongs to the guest exactly when
it is a valid combined witness and passes this filter. Distinct rule proofs
of the same endpoint remain distinct.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.RecursiveGuestLowering
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep

mutual
def insideRows (n : Nat) : Witness → Bool
  | .base _ => true
  | .premiseStep w .. => insideRows n w
  | .rule i _ ws => decide (i < n) && insideList n ws
  | .forAll ws => insideList n ws

def insideList (n : Nat) : List Witness → Bool
  | [] => true
  | w :: ws => insideRows n w && insideList n ws
end

variable {env : RelationEnv} {guest combined : LanguageDef.Source} {extra : List RewriteRule}

private theorem row_iff (table : combined.rewrites = guest.rewrites ++ extra) {i : Nat} {r : RewriteRule} :
    guest.rewrites[i]? = some r ↔ combined.rewrites[i]? = some r ∧ i < guest.rewrites.length := by
  constructor
  · intro h
    have inside := (List.getElem?_eq_some_iff.mp h).1
    exact ⟨by simpa only [table,List.getElem?_append_left inside] using h,inside⟩
  · rintro ⟨h,inside⟩
    simpa only [table,List.getElem?_append_left inside] using h

variable {input : Inputs}

mutual
theorem guest_witness_iff (table : combined.rewrites = guest.rewrites ++ extra) : ∀ (w : Witness) {x y : Pattern},
    Inputs.StepValid input env guest x w y ↔ Inputs.StepValid input env combined x w y ∧ insideRows guest.rewrites.length w = true
  | .rule i initial children, x, y => by
    constructor
    · intro valid
      cases valid with
      | rule h hit ps red =>
        obtain ⟨h',bound⟩ := (row_iff table).mp h
        obtain ⟨ps',all⟩ := (guest_premises_iff table children).mp ps
        exact ⟨.rule h' hit ps' red,by simp [insideRows,bound,all]⟩
    · rintro ⟨valid,keep⟩
      obtain ⟨bound,all⟩ := Bool.and_eq_true_iff.mp keep
      cases valid with
      | rule h hit ps red =>
        exact .rule ((row_iff table).mpr ⟨h,of_decide_eq_true bound⟩) hit
          ((guest_premises_iff table children).mpr ⟨ps,all⟩) red
  | .base _, _, _ | .premiseStep .., _, _ | .forAll _, _, _ => by
    constructor
    · intro h; cases h
    · rintro ⟨h,_⟩; cases h

theorem guest_premise_iff (table : combined.rewrites = guest.rewrites ++ extra) : ∀ (w : Witness) {sites : Frame} {first last : Bindings} {p : Premise},
    Inputs.PremiseValid input env guest sites first p w last ↔
      Inputs.PremiseValid input env combined sites first p w last ∧ insideRows guest.rewrites.length w = true
  | .base _, _, _, _, p => by
    constructor
    · intro h
      cases h with
      | base kind member =>
        exact ⟨.base kind (Guard.observe_mono (fun _ _ => List.Subset.refl _) kind member),rfl⟩
    · rintro ⟨h,_⟩
      cases h with
      | base kind member =>
        exact .base kind (Guard.observe_mono (fun _ _ => List.Subset.refl _) kind member)
  | .premiseStep w _ _ _, _, _, _, _ => by
    constructor
    · intro h
      cases h with
      | step ends moved nested matched merged =>
        obtain ⟨large,keep⟩ := (guest_witness_iff table w).mp nested
        exact ⟨.step ends moved large matched merged,keep⟩
    · rintro ⟨h,keep⟩
      cases h with
      | step ends moved nested matched merged =>
        exact .step ends moved ((guest_witness_iff table w).mpr ⟨nested,keep⟩) matched merged
  | .forAll ws, _, _, _, _ => by
    constructor
    · intro h
      cases h with
      | forAll read tests =>
        obtain ⟨large,keep⟩ := (guest_forAll_iff table ws).mp tests
        exact ⟨.forAll read large,keep⟩
    · rintro ⟨h,keep⟩
      cases h with
      | forAll read tests => exact .forAll read ((guest_forAll_iff table ws).mpr ⟨tests,keep⟩)
  | .rule .., _, _, _, _ => by
    constructor
    · intro h; cases h
    · rintro ⟨h,_⟩; cases h

theorem guest_premises_iff (table : combined.rewrites = guest.rewrites ++ extra) : ∀ (ws : List Witness) {sites : Frame} {first last : Bindings} {ps : List Premise},
    Inputs.PremisesValid input env guest sites first ps ws last ↔
      Inputs.PremisesValid input env combined sites first ps ws last ∧ insideList guest.rewrites.length ws = true
  | [], _, _, _, _ => by
    constructor
    · intro h; cases h; exact ⟨.nil _,rfl⟩
    · rintro ⟨h,_⟩; cases h; exact .nil _
  | w::ws, _, _, _, _ => by
    constructor
    · intro h
      cases h with
      | cons hd tl =>
        obtain ⟨head,chk⟩ := (guest_premise_iff table w).mp hd
        obtain ⟨tail,rest⟩ := (guest_premises_iff table ws).mp tl
        exact ⟨.cons head tail,Bool.and_eq_true_iff.mpr ⟨chk,rest⟩⟩
    · rintro ⟨h,keep⟩
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp keep
      cases h with
      | cons hd tl => exact .cons ((guest_premise_iff table w).mpr ⟨hd,a⟩) ((guest_premises_iff table ws).mpr ⟨tl,b⟩)

theorem guest_forAll_iff (table : combined.rewrites = guest.rewrites ++ extra) : ∀ (ws : List Witness) {sites : Frame} {bindings : Bindings} {param : String}
    {body : Premise} {elements : List Pattern},
    Inputs.ForAllValid input env guest sites bindings param body elements ws ↔
      Inputs.ForAllValid input env combined sites bindings param body elements ws ∧ insideList guest.rewrites.length ws = true
  | [], _, _, _, _, _ => by
    constructor
    · intro h; cases h; exact ⟨.nil,rfl⟩
    · rintro ⟨h,_⟩; cases h; exact .nil
  | w::ws, _, _, _, _, _ => by
    constructor
    · intro h
      cases h with
      | cons hd tl =>
        obtain ⟨head,chk⟩ := (guest_premise_iff table w).mp hd
        obtain ⟨tail,rest⟩ := (guest_forAll_iff table ws).mp tl
        exact ⟨.cons head tail,Bool.and_eq_true_iff.mpr ⟨chk,rest⟩⟩
    · rintro ⟨h,keep⟩
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp keep
      cases h with
      | cons hd tl => exact .cons ((guest_premise_iff table w).mpr ⟨hd,a⟩) ((guest_forAll_iff table ws).mpr ⟨tl,b⟩)
end

theorem step_iff_guest_occurrence (table : combined.rewrites = guest.rewrites ++ extra) {x y : Pattern} :
    Step env guest x y ↔
      ∃ w, StepValid env combined x w y ∧ insideRows guest.rewrites.length w = true := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨w,(guest_witness_iff table w).mp h⟩
  · rintro ⟨w,h⟩
    exact ⟨w,(guest_witness_iff table w).mpr h⟩

/-- The comparison is run on the executable rules returned by each reader.
It includes the binding specification, premises and their original order. -/
def guestPrefix (original installed : LanguageDef.Source) : Bool :=
  decide (original.eraseBinderMetadata.rewrites <+: installed.eraseBinderMetadata.rewrites)

theorem read_guest_witness_iff (original installed : LanguageDef.Source) (checked : guestPrefix original installed = true)
    (env : RelationEnv) {x y : Pattern} :
    Step env original.eraseBinderMetadata x y ↔
      ∃ w, StepValid env installed.eraseBinderMetadata x w y ∧
        insideRows original.eraseBinderMetadata.rewrites.length w = true := by
  obtain ⟨suffix,equal⟩ := of_decide_eq_true checked
  exact step_iff_guest_occurrence equal.symm

end Mettapedia.GSLT.Compilation.RecursiveGuestLowering
