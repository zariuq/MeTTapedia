module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderContexts
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TelescopePublication
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Universe arguments at the publication boundary

Lean records parameter zero first. Inside the scheme it is the
outermost variable. The declared term and its caller use the same
list after accounting for the directions of their binders.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace BinderOrder

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.GSLT.LanguageDef
open SignatureIndexedABT (Term Fields)
open CodedDerivations
open LogicRange (numbers)
open Files (Names)
open Ordinary (params)
open Articles (scheme)
open HeaderContexts (atTerm)
open Lean4Lean (VLevel)
open LevelTransport (index)
open LocalSyntax (Reads universeAt)
open ParametricSource (ParameterTerms)
open ExportOrder (turn)

variable {N : Type} (M : Places N) {U : Nat} {s : Ty H Empty}
    {D : ConstantTable.Table} {x : T (Names N) (params U) expr} {e : Spec.Expr}

theorem parameter {i : Nat} (small : i < U) :
    ReferenceSupply.assignment 0 (ExportOrder.reverse U) i = .idx (U-1-i) := by
  have within : U-1-i < U := by omega
  have position : (ExportOrder.reverse U)[i]? = some (.param (U-1-i)) := by
    rw [ExportOrder.reverse,List.getElem?_reverse' (j := U-1-i) (by rw [VLevel.params_length]; omega)]
    simp [VLevel.params,within]
  rw [ReferenceSupply.assignment,VLevel.inst,List.getD_eq_getElem?_getD,position]
  change SignatureIndexedABT.Term.idx (0 + (U-1-i)) = _
  rw [Nat.zero_add]

theorem reordered (t : T (Names N) (params U) s) :
    atTerm M (rename (LevelTransport.reverse U) t) =
      (atTerm M t).substituteMany (ReferenceSupply.assignment 0 (ExportOrder.reverse U)) := by
  have bounded : (atTerm M t).supportedAt U = true := by
    have result := SignatureIndexedABT.Term.supported_of_sorted _ _ _
      (sorted_term (B := Names N) numbers noParameters M t)
    simpa only [List.length_map,params,List.append_nil,List.length_replicate] using result
  have rev (r : Ty H Empty) (i : Var (params U) r) :
      CommonABT.index (S := ParameterTerms Terms (Names N)) (LevelTransport.reverse U r i) =
      U - 1 - CommonABT.index (S := ParameterTerms Terms (Names N)) i := by
    rw [LevelTransport.index_same,LevelTransport.index_reverse,LevelTransport.index_same]
  refine Eq.trans (b := (atTerm M t).substituteMany (fun i => .idx (U - 1 - i))) ?_
    (Term.substituteMany_congr_scoped (fun _ h => (parameter h).symm) _ bounded)
  unfold atTerm CommonABT.Coding.tree
  rw [← Mettapedia.OSLF.Binding.bind_var_eq_rename,
    CommonABT.lower_bind _ (fun i => .idx (U-1-i)) (fun r i => congrArg _ (rev r i)) t]
  exact SignatureIndexedABT.mapHeads_substitute _ _ _

theorem read (ok : Reads D U 0 (atTerm M x) e) :
    Reads D U 0 (atTerm M (rename (LevelTransport.reverse U) x)) (turn U e) := by
  rw [reordered]
  exact ReferenceSupply.specialize 0 ok (ExportOrder.well_formed U)

theorem restore (ok : Reads D U 0 (atTerm M (rename (LevelTransport.reverse U) x)) e) :
    Reads D U 0 (atTerm M x) (turn U e) := by
  have result := read M ok
  rwa [TelescopePublication.twice] at result

theorem level_at {Ω : List (Ty H Empty)} (eq : LevelAgreement.context [] U = Ω)
    {u : VLevel} (good : u.WF U) :
    atTerm M (LevelFacts.atScope M U eq u) = universeAt 0 u := by
  subst Ω
  change LevelAgreement.tree noParameters M
    (LevelAgreement.encode (LevelAgreement.parameters (B := Names N) noParameters M [] U) u) = _
  rw [LevelAgreement.tree_encode]
  simpa only [LevelAgreement.code_parameter,List.length_nil] using LocalSyntax.agrees good 0

theorem level_read {u : VLevel} (good : u.WF U) :
    atTerm M (LevelFacts.read M U u) = universeAt 0 u :=
  level_at M (LevelFacts.order U) good


theorem stack (c : N) {us : List VLevel} (good : ∀ l ∈ us, l.WF U) :
    atTerm M (HeadLevels.fromOutside (LevelFacts.read M U) c us) =
      LocalSyntax.head 0 (M.number c) us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp good
    exact congrArg₂ LocalSyntax.applyLevel (ih rest) (level_read M ok)

theorem spine (c : N) {us : List VLevel} (good : ∀ l ∈ us, l.WF U) :
    atTerm M (HeadLevels.spine (LevelFacts.read M U) c us) =
      LocalSyntax.head 0 (M.number c) us.reverse :=
  stack M c (fun _ m => good _ (List.mem_reverse.mp m))

theorem reference {c : N} {entry : ConstantTable.Entry} {us : List VLevel}
    (seen : D (M.number c) = some entry) (good : ∀ l ∈ us, l.WF U) :
    Reads D U 0 (atTerm M (UnseenValues.const (HeadLevels.spine (LevelFacts.read M U) c us)))
      (.const entry.name us) := by
  change Reads D U 0 (constTree (atTerm M (HeadLevels.spine (LevelFacts.read M U) c us))) _
  rw [spine M c good]
  have result := LocalSyntax.Reads.constant (n := 0) (U := U) (ls := us.reverse)
    seen (fun _ m => good _ (List.mem_reverse.mp m))
  rwa [List.reverse_reverse] at result

theorem encoded (b : T (Names N) (params U) scheme) :
    atTerm M (UnseenValues.forAll U b) = ConstantSchemes.wrap U (atTerm M b) := by
  induction U with
  | zero => rfl
  | succ k ih =>
    exact (ih (UnseenValues.forLevels b)).trans (ConstantSchemes.snoc k _)

theorem published (b : T (Names N) (params U) scheme) :
    atTerm M (LevelTransport.publish b) =
      ConstantSchemes.wrap U ((atTerm M b).substituteMany (ReferenceSupply.assignment 0 (ExportOrder.reverse U))) :=
  (encoded M _).trans (congrArg (ConstantSchemes.wrap U) (reordered M _))

end BinderOrder
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
