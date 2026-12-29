module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicReconstruction
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineDeclared

/-!
# Index arguments at local family variables

An application of a type former starts at the corresponding
variable of the displayed header. A telescope of the right length
and agreement of the domains of that variable's partial applications
suffice to type every index. Substitution then checks the concrete
indices in the newly opened reference signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean
open Spec
open Revision (Theory familyJ)
open TypedSpine (Spine DeclaredDomains)
open ProductFormation (signature region)
open FamilyAssignment (headers)
open Lean4Lean (VLevel)

namespace FamilyReading

abbrev Introduced (t : Theory) (U : Nat) (Γ : List Expr) :=
  ReadbackTerms.Entered .introduced U (NameCoverage.Active t) t .safe (Γ.map LocalDecl.cdecl)

def VariableDomains (t : Theory) (U : Nat) :=
  ∀ Γ, Introduced t U Γ → ∀ ⦃i A⦄, LocalTyLookup (Γ.map LocalDecl.cdecl) i A →
    DeclaredDomains t U .safe (Γ.map LocalDecl.cdecl) (.bvar i) A

variable {t : Theory} {U i : Nat} {Γ before xs ds : List Expr}
    {f T : Expr} {d : InductDecl} {u : VLevel}

theorem extend (ctx : Introduced t U Γ) (typed : (familyJ t .safe).TelWF U Γ xs) :
    Introduced t U (xs.reverse ++ Γ) := by
  induction xs generalizing Γ with
  | nil => exact ctx
  | cons _ _ ih =>
    obtain ⟨⟨_,first⟩,rest⟩ := typed
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (.formed ctx first) rest

theorem arguments (spine : Spine t U .safe (Γ.map LocalDecl.cdecl) (f.appN xs))
    (rigid : ∀ A b, f ≠ .lam A b)
    (agree : DeclaredDomains t U .safe (Γ.map LocalDecl.cdecl) f (.forallTel ds (.sort u)))
    (typed : familyJ t .safe U Γ f f (.forallTel ds (.sort u))) (count : xs.length = ds.length) :
    (familyJ t .safe).ArgsWF U Γ xs ds := by
  induction xs generalizing ds f with
  | nil => obtain rfl := List.length_eq_zero_iff.mp count.symm; trivial
  | cons x xs ih =>
    cases ds with
    | nil => cases count
    | cons A ds =>
      rw [Expr.forallTel_cons] at agree typed
      have arg := agree.argument spine rigid typed
      have more := agree.apply x
      rw [Revision.inst_domains] at more
      have applied := Revision.Derives.appDF typed arg
      rw [Revision.inst_domains] at applied
      exact ⟨arg,ih (f := .app f x) spine (by nofun) more applied
        ((Nat.succ.inj count).trans (Expr.length_instTel ..).symm)⟩

theorem variable_type (d : InductDecl) (before : List Expr) (bound : i < d.ntypes) :
    LocalTyLookup ((before ++ (binders d).reverse).map LocalDecl.cdecl)
      (before.length + (d.ntypes - 1 - i))
      (.forallTel (Expr.liftTel (before.length + d.ntypes) 0 (d.indicesOf i))
        (.sort (d.types[i]'bound).level)) := by
  have within : i < d.types.length := bound
  have slot : (ProductFormation.parameters d)[d.ntypes-1-i]? = some (signature d.types[i]) := by
    rw [ProductFormation.parameters,List.getElem?_map,List.getElem?_reverse (by
      simp only [InductDecl.ntypes]; omega)]
    rw [show d.types.length-1-(d.ntypes-1-i) = i by simp only [InductDecl.ntypes]; omega,
      List.getElem?_eq_getElem within,Option.map_some]
  have atVar := (ProductFormation.lookup (base := d.params.reverse) slot).prepend
    (before.map LocalDecl.cdecl)
  have size : (ProductFormation.parameters d).length = d.ntypes := by
    simp [ProductFormation.parameters,InductDecl.ntypes]
  rw [size,List.length_map,Nat.add_comm _ before.length,
    Expr.liftN_liftN_merge _ d.ntypes before.length 0 0 (Nat.le_refl _) (Nat.zero_le _),
    Nat.add_comm d.ntypes before.length,signature,ProductFormation.shift_telescope] at atVar
  rw [binders,FamilyAssignment.order,List.map_append,InductDecl.indicesOf,
    List.getElem?_eq_getElem within]
  exact atVar

theorem local_arguments (head : Heading t d) (known : TypedSpine.Signature t .safe)
    (agree : VariableDomains t d.uvars) (ctx : Introduced t d.uvars (before ++ (binders d).reverse))
    (bound : i < d.ntypes) (size : xs.length = (d.indicesOf i).length)
    (typed : (familyJ t .safe).HasType d.uvars (before ++ (binders d).reverse)
      (localCall d i before.length xs) T) :
    (familyJ (headers t d) .safe).ArgsWF d.uvars (region d before) xs
      (Expr.liftTel before.length 0 (d.indicesOf i)) := by
  have atVar := variable_type d before bound
  have spine := (TypedSpine.recover head.valid.hidden known ctx typed).1
  have original := arguments (Γ := before ++ (binders d).reverse)
    (xs := xs.map (fun x => x.liftN d.ntypes before.length)) spine (by nofun)
    (agree _ ctx atVar) (.bvar atVar) (by rwa [List.length_map,Expr.length_liftTel])
  rw [binders,FamilyAssignment.order,← List.append_assoc] at original
  have result := FamilyAssignment.arguments (before := before) head.valid_headers.hidden
    head.assignment (original.mono (fun _ _ _ _ _ h => Revision.Derives.weakenTheory head.growth h))
  have restore := ProductFormation.fill_indices d before.length 0 (d.indicesOf i)
  rw [Nat.add_zero] at restore
  rw [restore,List.map_map] at result
  have same (x : Expr) : (x.liftN d.ntypes before.length).substAll
      (ProductFormation.values d) 0 before.length = x := by
    rw [← ProductFormation.values_length d,ProductFormation.fillGap]
  simp only [Function.comp_def,same] at result
  exact (List.map_id xs : xs.map id = xs) ▸ result

end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
