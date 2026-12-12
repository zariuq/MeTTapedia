module

public import Mettapedia.Languages.Lean.Spec.Invariants

/-!
# Projections: what `projDF` refuses

Two premises of `projDF` decide whether a projection is typed where a weaker rule would type it.
Each comes with an environment that isolates it.

* **The projected field's type must be formed** (`field_unformed_refused`). In `ZControl`'s
  environment (`S : Type`, `S.mk : D`, `D := Z → S`, `Z` undeclared), walking the constructor's
  type reaches `Z` as the domain of the field, and a rule that only converts the walked type to a
  product types `s.1 : Z`. `projDF` asks `Z : Sort l`, which no derivation gives
  (`ZControl.z_not_formed`), and no derivation types `s.1` at `Z` either.
* **The constructor's universe parameters must match the inductive type's**
  (`UnivCount`). `B.{u} : Type` with `B.mk : Prop → B.{u}` declared with `n` universe
  parameters. With `n = 1`, `projDF` types `s.1 : Prop` for `s : B.{0}` (`UnivCount.proj_typed`);
  with any other `n`, as Lean's kernel refuses such a constructor, no derivable judgment in that
  context mentions a projection (`UnivCount.proj_refused`). The two environments differ only in
  `n`.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

namespace ProjectionControls

/-- **The projected field's type must be formed.** With `S.mk : D` and `D := Z → S`, `Z`
undeclared, no derivation types `s.1 : Z` in the context `s : S`. -/
theorem field_unformed_refused (ext : Bool) (pg : ProjGuardPolicy) (U : Nat) :
    ¬ TypedHasType ext pg ZControl.env (fun _ => False) U .safe [.cdecl (.const ZControl.kS [])]
      (.proj ZControl.kS 0 (.bvar 0)) (.const ZControl.kZ []) := by
  intro h
  have := (zOk_of_typedDefEq ZControl.zOkEnv (fun h => h.elim) h
    (by simp [LocalDecl.zOk, Expr.zOk, ZControl.kS, ZControl.kZ])).2.2
  simp [Expr.zOk] at this

namespace UnivCount

def kB : Name := `B
def kBmk : Name := `B.mk

/-- `B.{u} : Type`: one universe parameter, no parameters, no indices, one constructor. -/
def bInfo : ConstInfo :=
  .inductInfo kB 1 (.sort (.succ .zero)) 0 0 0 [kB] [kBmk] false false false

/-- `B.mk : Prop → B.{u}`, declared with `n` universe parameters. -/
def bMkInfo (n : Nat) : ConstInfo :=
  .ctorInfo kBmk n (.forallE (.sort .zero) (.const kB [.param 0])) kB 0 0 1 false

def env (n : Nat) : Env := (Env.empty.extend bInfo).extend (bMkInfo n)

theorem env_B (n : Nat) : (env n).lookup kB = some bInfo := by
  simp [env, Env.extend, Env.empty, bInfo, bMkInfo, ConstInfo.name, kB, kBmk]

theorem env_Bmk (n : Nat) : (env n).lookup kBmk = some (bMkInfo n) := by
  simp [env, Env.extend, Env.empty, bInfo, bMkInfo, ConstInfo.name, kB, kBmk]

theorem env_lookup {n : Nat} {c : Name} {ci : ConstInfo} (h : (env n).lookup c = some ci) :
    ci = bInfo ∨ ci = bMkInfo n := by
  rcases Env.lookup_extend_cases h with rfl | h
  · exact .inr rfl
  rcases Env.lookup_extend_cases h with rfl | h
  · exact .inl rfl
  · cases h

/-- `B.{0} : Type` in every context. -/
theorem b_typed (pg : ProjGuardPolicy) (Γ : List LocalDecl) :
    TypedHasType true pg (env 1) (fun _ => False) 0 .safe Γ (.const kB [.zero])
      (.sort (.succ .zero)) :=
  .constDF (ls := [.zero]) (ls' := [.zero]) (env_B 1)
    ⟨fun h => (by cases h), fun h => (by cases h)⟩ (by decide)
    (fun l h => by simp at h; subst h; trivial) (fun l h => by simp at h; subst h; trivial) rfl
    (.cons (by decide) .nil)

/-- **Positive control:** with matching universe parameters, `projDF` types the field:
`s.1 : Prop` for `s : B.{0}`. -/
theorem proj_typed (pg : ProjGuardPolicy) :
    TypedHasType true pg (env 1) (fun _ => False) 0 .safe [.cdecl (.const kB [.zero])]
      (.proj kB 0 (.bvar 0)) (.sort .zero) := by
  refine TypedDefEq.projDF (ls := [.zero]) (params := []) (indices := [])
    (structLvl := .succ .zero) (fieldLvl := .succ .zero)
    (rTys := [.forallE (.sort .zero) (.const kB [.zero])]) (stepDoms := []) (stepBodies := [])
    (stepLvls := []) (finalLvl := .imax (.succ .zero) (.succ .zero))
    (finalBody := .const kB [.zero])
    rfl (env_B 1) (env_Bmk 1) (by decide) rfl rfl rfl rfl
    (fun l h => by simp at h; subst h; trivial) (by decide) (b_typed pg _) (.bvar .zeroC)
    rfl rfl rfl rfl rfl (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) ?_
    (.sortDF trivial trivial rfl) (Or.inl (ProjControl.succ_zero_allowed pg))
  exact .forallEDF (.sortDF trivial trivial rfl) (b_typed pg _)

/-- With any other number of universe parameters on the constructor, `B` cannot be projected
from. -/
theorem noProjEnv {n : Nat} (hn : n ≠ 1) : NoProjEnv (env n) where
  type := by
    intro c ci h
    rcases env_lookup h with rfl | rfl <;> simp [bInfo, bMkInfo, ConstInfo.type, Expr.noProj]
  value := by
    intro c ci v h hv
    rcases env_lookup h with rfl | rfl <;> simp [bInfo, bMkInfo, ConstInfo.deltaValue?] at hv
  noStruct := by
    intro tn indU indTy nP nI nN allNms ctorNm isRec isRefl uInd ctorU ctorTy nF uCtor h1 h2
    rcases env_lookup h1 with h | h <;> simp only [bInfo, bMkInfo] at h <;> cases h
    rcases env_lookup h2 with h | h <;> simp only [bInfo, bMkInfo] at h <;> cases h
    exact fun e => hn e.symm

/-- **Negative control:** when the constructor's universe parameters do not match the
inductive type's (one too many, as `n = 2`, or too few), no type is derived for `s.1`, at any
policy, safety and universe count. -/
theorem proj_refused {n : Nat} (hn : n ≠ 1) (ext : Bool) (pg : ProjGuardPolicy) (U : Nat)
    (safety : DefinitionSafety) (A : Expr) :
    ¬ TypedHasType ext pg (env n) (fun _ => False) U safety [.cdecl (.const kB [.zero])]
      (.proj kB 0 (.bvar 0)) A := by
  intro h
  have := (noProj_of_typedDefEq (noProjEnv hn) h (by simp [LocalDecl.noProj, Expr.noProj])).1
  simp [Expr.noProj] at this

end UnivCount

end ProjectionControls

end Mettapedia.Languages.Lean.Spec
