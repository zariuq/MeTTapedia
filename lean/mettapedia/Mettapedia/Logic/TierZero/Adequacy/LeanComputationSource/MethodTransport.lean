module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MethodSteps
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Moving paired constructor inputs past earlier methods

The independent declaration lifts each remaining type over all
earlier methods at once. The presentation opens them one at a time.
A gap compares those contexts, including below higher-order fields.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace MethodTransport

open Elimination (under)
open ContainerInstance (shift)
open UnseenValues (head)
open AppliedFamily (field)
open AtMotive (along)
open ScopedConstructors (arguments Width product)
open FieldIndices (Scope)
open ScopeShift (Gap)
open FamilyIndices (R move outside)
open MotiveTable (ArgsIn former later Positions)
open RecursiveArguments (family)
open MethodInput (Pair domain original inputs)
open Mettapedia.Languages.Lean
open Spec.FieldPrefix (returns)
open Spec.Expr (liftTel liftN_liftN_merge liftN_zero)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ Δ : List (Ty H V)} {env before after : Scope B Γ} {params values : ArgsIn B Γ}
  {decl : InductDecl} {block j n m : Nat} {c : Spec.Constructor} {fs : List Spec.Field}
  {f : Spec.Field}

theorem initial (env : Scope B Γ) : Gap env env 0 0 := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  intro i
  simp

/-- Methods have no occurrences in the types of their successors.
Their binders remain in the target context and are skipped by the
source lookup until the equation is requested. -/
theorem enter (gap : Gap before after m 0) : Gap (outside before) after.push (m+1) 0 := by
  constructor
  · intro j
    rw [ite_eq_right (Nat.not_lt_zero _)]
    have at_j := gap.position j
    rw [ite_eq_right (Nat.not_lt_zero _)] at at_j
    change (after.localAt (j+m)).map (fun x => under x) = _
    rw [at_j]
    rfl
  all_goals simp only [outside,move,Scope.push,gap.universes,gap.constants,gap.records,gap.literals]; rfl

theorem positions (slots : Positions before 0 values) : Positions (outside before) 0 (later values) := by
  intro i p hit
  rw [later,List.getElem?_map,Option.map_eq_some_iff] at hit
  obtain ⟨q,known,rfl⟩ := hit
  rw [FamilyIndices.outside_write,later,List.length_map,slots known]
  rfl

theorem exposed (gap : Gap before after m 0) (slots : Positions before 0 values) :
    Positions after m values := by
  intro i p hit
  have raised := gap.write (.bvar (0 + (values.length - 1 - i)))
  rw [Spec.Expr.liftN_bvar,ite_eq_right (Nat.not_lt_zero _),Nat.zero_add,
    Nat.add_comm _ m] at raised
  exact raised.trans (by simpa only [Nat.zero_add] using slots hit)

theorem telescope_zero (n : Nat) (ws : List Spec.Expr) : liftTel 0 n ws = ws := by
  induction ws generalizing n with
  | nil => rfl
  | cons w ws ih => rw [liftTel,liftN_zero,ih]

theorem telescope (gap : Gap before after m n) (ws is : List Spec.Expr) :
    FieldSupply.read after decl (block+m) n n ws is = FieldSupply.read before decl block n n ws is := by
  have eq := TelescopeMove.slot gap (liftTel block n (ws.map decl.toRec))
    (is.map fun z => (decl.toRec z).liftN block (ws.length+n))
  rw [Spec.Expr.length_liftTel,List.length_map,Nat.add_comm n ws.length,FieldPrefix.merge] at eq
  simp only [List.map_map,Function.comp_def,
    liftN_liftN_merge _ block m (ws.length+n) (ws.length+n) (le_refl _) (by omega)] at eq
  simp only [FieldSupply.read,RecursiveApplication.domains,RecursiveApplication.arguments,
    Nat.sub_self,telescope_zero,liftN_zero]
  exact eq

theorem field_gap (gap : Gap before after m n) :
    domain decl (block+m) n after params f = domain decl block n before params f := by
  have lifted := gap.write ((decl.toRec f.type).liftN block n)
  rw [liftN_liftN_merge _ _ _ _ _ (by omega) (by omega)] at lifted
  unfold domain
  simp only [lifted,telescope gap]

theorem return_gap (gap : Gap before after m c.fields.length) :
    arguments after (returns decl c (block+m)) = arguments before (returns decl c block) := by
  have written := TelescopeMove.slot_args gap (returns decl c block)
  simp only [returns,List.map_map,Function.comp_def,
    liftN_liftN_merge _ block m c.fields.length c.fields.length (le_refl _) (by omega)] at written
  exact written

theorem input_gap (gap : Gap before after m n) (size : n + fs.length = c.fields.length) :
    inputs decl (block+m) j c after params n fs = inputs decl block j c before params n fs := by
  induction fs generalizing n Γ with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at size
    subst n
    have lifted := gap.write (original decl block j c)
    unfold original at lifted
    rw [liftN_liftN_merge _ _ _ _ _ (by omega) (by omega)] at lifted
    rw [inputs,inputs,return_gap gap]
    simp only [original,lifted]
  | cons a rest ih =>
    rw [inputs,inputs,field_gap gap]
    have right : (n+1) + rest.length = c.fields.length := by rw [List.length_cons] at size; omega
    simp only [ih gap.push right]

theorem constructor_gap (gap : Gap before after m 0) :
    after.write (FieldPrefix.constructor decl j c (block+m) 0) =
      before.write (FieldPrefix.constructor decl j c block 0) := by
  have result := gap.write (FieldPrefix.constructor decl j c block 0)
  rw [FieldPrefix.lifted_constructor,Nat.add_zero,Nat.add_comm m,
    show Spec.Expr.bvarsFrom m 0 = [] from rfl] at result
  rw [FieldPrefix.constructor,Nat.zero_add,Spec.Expr.bvarsFrom_zero]
  exact result


noncomputable def act (ρ : R B Γ Δ) (pair : Pair B Γ) : Pair B Δ :=
  (rename (liftRen ρ [head]) pair.1, rename ρ pair.2)

theorem former_natural (ρ : R B Γ Δ) (ps : ArgsIn B Γ) (j : Nat) :
    rename (liftRen ρ [head]) (former j ps) = former j (ps.map (rename ρ)) := by
  rw [former,former,TelescopeMove.spine]
  change along (UnseenValues.const (InductiveAdmission.memberAt noSorts (.var .zero)
      (rename (liftRen ρ [head]) (Scope.position j)))) _ = _
  rw [FamilyIndices.position]
  rfl

theorem later_natural (ρ : R B Γ Δ) (ps : ArgsIn B Γ) :
    later (ps.map (rename ρ)) = (later ps).map (rename (liftRen ρ [expr])) := by
  simp only [later,List.map_map,Function.comp_def,under,weaken,rename_comp]
  rfl

theorem domain_natural (ρ : R B Γ Δ) (params : ArgsIn B Γ) (f : Spec.Field) :
    domain decl block n (move ρ env) (params.map (rename ρ)) f =
      (domain decl block n env params f).map (act ρ) := by
  unfold domain
  rw [FamilyIndices.natural]
  cases env.write ((decl.toRec f.type).liftN block n) with
  | none => rfl
  | some w =>
    cases f.kind with
    | nonrecursive =>
      simp only [act,Option.pure_def,Option.map_some,Option.bind_eq_bind,Option.bind_some,shift,weaken,rename_comp]
      rfl
    | recursive ws j is =>
      simp only [FieldSupply.read,TelescopeMove.natural,Option.map_some,Option.bind_eq_bind,Option.bind_some]
      cases product (RecursiveApplication.arguments decl block n n ws.length is) env
          (RecursiveApplication.domains decl block n n ws) with
      | none => rfl
      | some ts =>
        simp only [act,Option.pure_def,Option.map_some,Option.bind_some]
        erw [TelescopeMove.move_family ρ ts (former j params),former_natural]

theorem inputs_natural (ρ : R B Γ Δ) (params : ArgsIn B Γ) (fs : List Spec.Field) :
    inputs decl block j c (move ρ env) (params.map (rename ρ)) n fs =
      (inputs decl block j c env params n fs).map (act ρ) := by
  induction fs generalizing n Γ Δ with
  | nil =>
    rw [inputs,inputs,TelescopeMove.args]
    simp only [FamilyIndices.natural]
    cases arguments env (returns decl c block) with
    | none => rfl
    | some xs =>
      cases env.write (original decl block j c) with
      | none => rfl
      | some w =>
        simp only [act,Option.pure_def,Option.map_some,Option.bind_eq_bind,Option.bind_some]
        erw [TelescopeMove.spine ρ (former j params) xs,former_natural]
  | cons a rest ih =>
    rw [inputs,inputs,domain_natural]
    simp only [← FamilyIndices.push,later_natural,ih]
    cases domain decl block n env params a with
    | none => rfl
    | some x =>
      cases inputs decl block j c env.push (later params) (n+1) rest with
      | none => rfl
      | some z =>
        change (some (field (rename (liftRen ρ [head]) x.1)
          (swapFirst (rename (liftRen (liftRen ρ [expr]) [head]) z.1)),
          field (rename ρ x.2) (rename (liftRen ρ [expr]) z.2))) =
          some (field (rename (liftRen ρ [head]) x.1)
            (rename (liftRen (liftRen ρ [head]) [expr]) (swapFirst z.1)),
            field (rename ρ x.2) (rename (liftRen ρ [expr]) z.2))
        rw [TelescopeMove.exchanged]

theorem further {pair : Pair B Γ}
    (rendered : inputs decl block j c env params n fs = some pair) :
    inputs decl block j c (outside env) (later params) n fs =
      some (reopenUnder expr pair.1,under pair.2) := by
  have moved := inputs_natural (decl := decl) (block := block) (n := n) (j := j) (c := c) (env := env)
    (Δ := expr :: Γ) (fun _ x => .succ x) params fs
  rw [rendered] at moved
  exact moved

end MethodTransport
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
