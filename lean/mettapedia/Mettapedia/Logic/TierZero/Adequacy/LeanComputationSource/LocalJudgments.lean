module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalSyntax
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Local hypotheses of the equality judgment

Variable lookups respect the order of the local declarations.
The syntax and the meaning of a value move under the same binder.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr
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

namespace LocalJudgments

open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open Lean4Lean (VLevel)
open LocalSyntax
open LevelBoundary (Parameters Carries)
open Spec (LocalDecl Expr LocalTyLookup LocalValLookup)

def eqHead : HeadCode := evaluated% (HeadCode.judgment (judgmentNames.idxOf "eq") [])
def lookupHead : HeadCode := evaluated% (HeadCode.judgment (judgmentNames.idxOf "lookup") [])
def valueHead : HeadCode := evaluated% (HeadCode.judgment (judgmentNames.idxOf "vlookup") [])

def memberAt : Nat := evaluated% (judgmentNames.idxOf "among")
def familyVar (i : Nat) : Tree := .node (.judgment memberAt []) (.cons 0 (.idx i) .nil)

def equation (x y t : Tree) : Tree := .node eqHead (.cons 0 x (.cons 0 y (.cons 0 t .nil)))
def known (x t : Tree) : Tree := .node lookupHead (.cons 0 x (.cons 0 t .nil))
def defined (x v t : Tree) : Tree := .node valueHead (.cons 0 x (.cons 0 v (.cons 0 t .nil)))

variable {D : ConstantTable.Table} {U n i : Nat} {s t a b v x y j : Tree} {e f X Y A B : Expr}
    {Γ : List LocalDecl} {hs : List Tree} {Δ : List SortCode}

/-- A local assumption can supply a variable, the value of a let
variable, or the reflexive equation introducing a universe parameter. -/
inductive Assumption (D : ConstantTable.Table) (U : Nat) (Γ : List LocalDecl) : Tree → Prop
  | parameter {i : Nat} : i < U → Assumption D U Γ (equal (.idx (Γ.length+i)) (.idx (Γ.length+i)))
  | family {i : Nat} : i < Γ.length → Assumption D U Γ (familyVar i)
  | variableAt {i : Nat} {t : Tree} {A : Expr} :
      i < Γ.length → LocalTyLookup Γ i A → Reads D U Γ.length t A →
      Assumption D U Γ (known (.idx i) t)
  | valueAt {i : Nat} {t v : Tree} {A X : Expr} :
      i < Γ.length → LocalValLookup Γ i X A →
      Reads D U Γ.length v X → Reads D U Γ.length t A →
      Assumption D U Γ (defined (.idx i) v t)

def Context (D : ConstantTable.Table) (U : Nat) (Γ : List LocalDecl) (hs : List Tree) :=
  ∀ j ∈ hs, Assumption D U Γ j

theorem Assumption.lift (h : Assumption D U Γ j) (d : LocalDecl) :
    Assumption D U (d :: Γ) (j.lift 0 1) := by
  cases h with
  | @parameter i lt =>
    have shifted := Assumption.parameter (D := D) (Γ := d :: Γ) lt
    rw [List.length_cons,Nat.add_right_comm] at shifted
    exact shifted
  | @family i lt => exact .family (i := i+1) (Nat.succ_lt_succ lt)
  | variableAt lt ty repr =>
    exact .variableAt (Nat.succ_lt_succ lt) (.succ ty) (repr.lift (Nat.zero_le _) 1)
  | valueAt lt val left right =>
    exact .valueAt (Nat.succ_lt_succ lt) (.succ val)
      (left.lift (Nat.zero_le _) 1) (right.lift (Nat.zero_le _) 1)

theorem Context.weaken (h : Context D U Γ hs) (d : LocalDecl) :
    Context D U (d :: Γ) (hs.map (·.lift 0 1)) := by
  intro _ mem
  obtain ⟨_,hit,rfl⟩ := List.mem_map.mp mem
  exact (h _ hit).lift d

theorem Context.bind (h : Context D U Γ hs) (ty : Reads D U Γ.length a A) :
    Context D U (.cdecl A :: Γ) (known (.idx 0) (a.lift 0 1) :: hs.map (·.lift 0 1)) := by
  intro j hit
  rcases List.mem_cons.mp hit with rfl | old
  · exact .variableAt (Nat.succ_pos _) .zeroC (ty.lift (Nat.zero_le _) 1)
  · exact h.weaken _ _ old

theorem Context.letE (h : Context D U Γ hs) (ty : Reads D U Γ.length a A) (val : Reads D U Γ.length v X) :
    Context D U (.ldecl A X :: Γ)
      (defined (.idx 0) (v.lift 0 1) (a.lift 0 1) :: known (.idx 0) (a.lift 0 1) ::
        hs.map (·.lift 0 1)) := by
  intro j hit
  simp only [List.mem_cons] at hit
  rcases hit with rfl | rfl | old
  · exact .valueAt (Nat.succ_pos _) .zero (val.lift (Nat.zero_le _) 1) (ty.lift (Nat.zero_le _) 1)
  · exact .variableAt (Nat.succ_pos _) .zeroL (ty.lift (Nat.zero_le _) 1)
  · exact h.weaken _ _ old

theorem Assumption.holds (h : Assumption D U Γ j) (ρ : Nat → Nat) : HoldsAt ρ j := by
  cases h with
  | parameter _ => exact fun _ => rfl
  | variableAt => exact fun no => nomatch no
  | family | valueAt => exact True.intro

theorem Assumption.carries (h : Assumption D U Γ j) :
    Carries (List.replicate (Γ.length + U) levelSort) (Parameters Γ.length U) j := by
  cases h with
  | @parameter i small =>
    have there : LevelBoundary.InScope Γ.length U (Γ.length+i) :=
      LevelBoundary.good.mpr ⟨i,small,rfl⟩
    exact fun _ _ => ⟨there,there,trivial⟩
  | family | variableAt | valueAt => exact fun no => nomatch no


/-- A proof may be reused at another edition or after extending
a library if that environment provides all named observations
required by the table. -/
def Typed (D : ConstantTable.Table) (U : Nat) (Γ : List LocalDecl) (x y A : Expr) :=
  ∀ (base : Spec.Revision.Theory) (s : _root_.Lean.DefinitionSafety),
    ConstantTable.Available D base s → Spec.Revision.Derives base U s Γ x y A

def Comparison (D : ConstantTable.Table) (U : Nat) (Γ : List LocalDecl) (x y a : Tree) :=
  ∃ e f A, Reads D U Γ.length x e ∧ Reads D U Γ.length y f ∧ Reads D U Γ.length a A ∧ Typed D U Γ e f A

theorem Comparison.at_terms (h : Comparison D U Γ x y t) (left : Reads D U Γ.length x e)
    (right : Reads D U Γ.length y f) (type : Reads D U Γ.length t A) : Typed D U Γ e f A := by
  obtain ⟨_,_,_,x,y,a,typed⟩ := h
  rwa [left.unique x,right.unique y,type.unique a]

theorem Comparison.diagonal (h : Comparison D U Γ x x t) :
    ∃ e A, Reads D U Γ.length x e ∧ Reads D U Γ.length t A ∧ Typed D U Γ e e A := by
  obtain ⟨_,_,_,a,b,t,typed⟩ := h
  rw [b.unique a] at typed
  exact ⟨_,_,a,t,typed⟩

theorem Comparison.at_sort (h : Comparison D U Γ x y (LocalSyntax.sort t)) :
    ∃ e f, ∃ l : VLevel, Reads D U Γ.length x e ∧ Reads D U Γ.length y f ∧ l.WF U ∧
      t = universeAt Γ.length l ∧ Typed D U Γ e f (.sort l) := by
  obtain ⟨_,_,_,x,y,t,typed⟩ := h
  cases t with
  | sort good => exact ⟨_,_,_,x,y,good,rfl,typed⟩

inductive Conclusion (D : ConstantTable.Table) (U : Nat) (Γ : List LocalDecl) : Tree → Prop
  | assumed {j : Tree} : Assumption D U Γ j → Conclusion D U Γ j
  | proven {x y t : Tree} : Comparison D U Γ x y t → Conclusion D U Γ (equation x y t)
  | levelEq {t : Tree} : statedBy t = some equalAt → Conclusion D U Γ t
  | other {j : Tree} {i : Nat} : statedBy j = some i → 4 ≤ i → Conclusion D U Γ j

/-- The level premises are kept as equations at every valuation
and as formation under precisely the given universe parameters. -/
structure Sound (D : ConstantTable.Table) (q : SequentCode) : Prop where
  valid : Valid q
  scopedLevels : LevelBoundary.Respects q
  localMeaning : ∀ U Γ, Context D U Γ q.hypotheses → Conclusion D U Γ q.conclusion

theorem hypothesis (mem : j ∈ hs) : Sound D ⟨Δ,hs,j⟩ where
  valid _ all := all _ mem
  scopedLevels _ _ all := all _ mem
  localMeaning _ _ all := .assumed (all _ mem)

theorem result (law : ∀ U Γ, Context D U Γ hs → Comparison D U Γ x y t) :
    Sound D ⟨Δ,hs,equation x y t⟩ where
  valid _ _ := True.intro
  scopedLevels _ _ _ no := nomatch no
  localMeaning U Γ ctx := .proven (law U Γ ctx)

theorem Sound.comparison (law : Sound D ⟨Δ,hs,equation x y t⟩) (ctx : Context D U Γ hs) :
    Comparison D U Γ x y t := by
  have observed : Conclusion D U Γ (equation x y t) := law.localMeaning U Γ ctx
  cases observed with
  | assumed given => cases given
  | proven proof => exact proof
  | levelEq no => cases no
  | other hit high => cases hit; exact False.elim ((by decide +kernel : ¬ 4 ≤ _) high)

theorem Sound.lookup (law : Sound D ⟨Δ,hs,known x t⟩) (ctx : Context D U Γ hs) :
    ∃ i A, x = .idx i ∧ i < Γ.length ∧ LocalTyLookup Γ i A ∧ Reads D U Γ.length t A := by
  have observed : Conclusion D U Γ (known x t) := law.localMeaning U Γ ctx
  cases observed with
  | assumed given =>
    cases given with
    | variableAt bound typed read => exact ⟨_,_,rfl,bound,typed,read⟩
  | levelEq no => cases no
  | other hit high => cases hit; exact False.elim ((by decide +kernel : ¬ 4 ≤ _) high)

theorem Sound.value (law : Sound D ⟨Δ,hs,defined x v t⟩) (ctx : Context D U Γ hs) :
    ∃ i X A, x = .idx i ∧ i < Γ.length ∧ LocalValLookup Γ i X A ∧
      Reads D U Γ.length v X ∧ Reads D U Γ.length t A := by
  have observed : Conclusion D U Γ (defined x v t) := law.localMeaning U Γ ctx
  cases observed with
  | assumed given =>
    cases given with
    | valueAt bound typed read type => exact ⟨_,_,_,rfl,bound,typed,read,type⟩
  | levelEq no => cases no
  | other hit high => cases hit; exact False.elim ((by decide +kernel : ¬ 4 ≤ _) high)


theorem Sound.levels (law : Sound D ⟨Δ,hs,equal a b⟩) (ctx : Context D U Γ hs) :
    ∃ l m : VLevel, l.WF U ∧ m.WF U ∧ a = universeAt Γ.length l ∧
      b = universeAt Γ.length m ∧ l ≈ m := by
  have both : IsLevel (LevelBoundary.InScope Γ.length U) a ∧
      IsLevel (LevelBoundary.InScope Γ.length U) b ∧ True :=
    law.scopedLevels _ _ (fun j mem => (ctx j mem).carries) rfl (by decide +kernel)
  obtain ⟨l,wf,rfl⟩ := LevelBoundary.reify _ both.1
  obtain ⟨m,good,rfl⟩ := LevelBoundary.reify _ both.2.1
  refine ⟨l,m,wf,good,agrees wf _,agrees good _,VLevel.equiv_def.mpr ?_⟩
  intro ρ
  have h := law.valid (fun i => ρ.getD (i - Γ.length) 0)
    (fun j mem => (ctx j mem).holds _)
  exact (LevelAgreement.evaluation _ _ ρ _ wf).symm.trans
    ((h rfl).trans (LevelAgreement.evaluation _ _ ρ _ good))

theorem level_sound (c : InferenceCode) (inside : c ∈ equations) : c.Keeps (Sound D) := by
  intro sorts vs Ω hs asks
  refine ⟨equations_keep _ inside sorts vs Ω hs (fun a h => (asks a h).valid),
    LevelBoundary.maintained _ inside sorts vs Ω hs (fun a h => (asks a h).scopedLevels),?_⟩
  intro U Γ _
  exact .levelEq (statedBy_instanceOf _ _ _ (show judgmentOf c.conclusion = some equalAt from
    (List.forall_mem_map.mp (show ∀ x ∈ equations.map (fun r => judgmentOf r.conclusion),
      x = some equalAt by decide +kernel)) _ inside))


theorem beyond {i : Nat} (tag : statedBy j = some i) (high : 4 ≤ i) :
    Sound D ⟨Δ,hs,j⟩ where
  valid ρ _ := LevelAgreement.other tag
    (by change Nat.beq i 2 = false; exact Bool.eq_false_iff.mpr (fun h => by
      have := Nat.eq_of_beq_eq_true h
      omega)) ρ
  scopedLevels _ _ _ noted := by
    have low : i = 2 := Option.some.inj (tag.symm.trans noted)
    omega
  localMeaning _ _ _ := .other tag high

end LocalJudgments
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
