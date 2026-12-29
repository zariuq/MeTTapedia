module

public import Mettapedia.Languages.Lean.Spec.Invariants
public import Mettapedia.Languages.Lean.Spec.Check

/-!
# Projections: what `projDF` accepts and refuses

Three premises of `projDF` decide whether a projection is typed where another rule would type
it. Each comes with an environment that isolates it.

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
* **The constructor's declared type must be written as products, the type former's need not be**
  (`Literal`). `T : Type` with `T.mk : Prop → T` projects (`Literal.proj_typed`). Declaring the
  former at a definition (`T : D`, `D := Type`) changes nothing (`Literal.proj_typed_unfolding`):
  the rule asks that its declared type be equal to a telescope over a sort, which Lean's kernel
  computes. Declaring the constructor at one (`T.mk : E`, `E := Prop → T`), which the kernel does
  not admit, leaves every type the same up to unfolding, yet no derivable judgment in that context
  mentions a projection (`Literal.proj_refused`).

  The checker's reader reads both records as they are written. It gives no record for the former
  declared at a definition either (`Literal.structRec_declined`), so its projections answer `.no`
  (`Literal.projAt_declined`), while it types the literal one (`Literal.proj_checked`). For the
  former this is a gap of the checker, which is sound but not complete.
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
  exact TypedDefEq.projLiteral (ls := [.zero]) (params := []) (indices := [])
    (ΓT := []) (lT := .succ .zero) (ΔC := [.sort .zero]) (BC := .const kB [.param 0])
    (fieldLvl := .succ .zero)
    (rTys := [.forallE (.sort .zero) (.const kB [.zero])]) (stepDoms := []) (stepBodies := [])
    (finalBody := .const kB [.zero])
    rfl (env_B 1) (env_Bmk 1) rfl rfl (by decide) rfl rfl rfl rfl
    (fun l h => by simp at h; subst h; trivial) (by decide) (b_typed pg _) (.bvar .zeroC)
    rfl rfl rfl rfl (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) rfl
    (.sortDF trivial trivial rfl) (Or.inl (ProjControl.succ_zero_allowed pg))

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
    intro tn indU T nP nI nN allNms ctorNm isRec isRefl uInd ctorU nF uCtor ΔC BC h1 h2 _
    rcases env_lookup h1 with h | h <;> simp only [bInfo, bMkInfo, reduceCtorEq] at h
    rcases env_lookup h2 with h' | h' <;> simp only [bInfo, bMkInfo, reduceCtorEq] at h'
    rw [(ConstInfo.inductInfo.inj h).2.1, (ConstInfo.ctorInfo.inj h').2.1]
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

/-! ### The records' declared types: written as telescopes, or at definitions -/

namespace Literal

def kT : Name := `T
def kTmk : Name := `T.mk
def kD : Name := `D
def kE : Name := `E

/-- `T : Type`, declared literally (`former := true`) or at the definition `D := Type`. -/
def tInfo (former : Bool) : ConstInfo :=
  .inductInfo kT 0 (if former then .sort (.succ .zero) else .const kD []) 0 0 0 [kT] [kTmk]
    false false false

/-- `T.mk : Prop → T`, declared literally (`ctor := true`) or at the definition
`E := Prop → T`. -/
def tMkInfo (ctor : Bool) : ConstInfo :=
  .ctorInfo kTmk 0 (if ctor then .forallE (.sort .zero) (.const kT []) else .const kE []) kT 0 0
    1 false

def dInfo : ConstInfo := .defnInfo kD 0 (.sort (.succ (.succ .zero))) (.sort (.succ .zero)) .safe

def eInfo : ConstInfo :=
  .defnInfo kE 0 (.sort (.succ .zero)) (.forallE (.sort .zero) (.const kT [])) .safe

def env (former ctor : Bool) : Env :=
  (((Env.empty.extend dInfo).extend eInfo).extend (tInfo former)).extend (tMkInfo ctor)

theorem env_lookup {former ctor : Bool} {c : Name} {ci : ConstInfo}
    (h : (env former ctor).lookup c = some ci) :
    ci = dInfo ∨ ci = eInfo ∨ ci = tInfo former ∨ ci = tMkInfo ctor := by
  rcases Env.lookup_extend_cases h with rfl | h
  · exact .inr (.inr (.inr rfl))
  rcases Env.lookup_extend_cases h with rfl | h
  · exact .inr (.inr (.inl rfl))
  rcases Env.lookup_extend_cases h with rfl | h
  · exact .inr (.inl rfl)
  rcases Env.lookup_extend_cases h with rfl | h
  · exact .inl rfl
  · cases h

theorem env_T (former ctor : Bool) : (env former ctor).lookup kT = some (tInfo former) := by
  simp [env, Env.extend, Env.empty, dInfo, eInfo, tInfo, tMkInfo, ConstInfo.name, kT, kTmk, kD,
    kE]

theorem env_Tmk (former ctor : Bool) : (env former ctor).lookup kTmk = some (tMkInfo ctor) := by
  simp [env, Env.extend, Env.empty, dInfo, eInfo, tInfo, tMkInfo, ConstInfo.name, kT, kTmk, kD,
    kE]

/-- `T : Type` where `T` is declared literally. -/
theorem t_typed (pg : ProjGuardPolicy) (ctor : Bool) (Γ : List LocalDecl) :
    TypedHasType true pg (env true ctor) (fun _ => False) 0 .safe Γ (.const kT [])
      (.sort (.succ .zero)) :=
  .constDF (ls := []) (ls' := []) (env_T true ctor) ⟨fun h => (by cases h), fun h => (by cases h)⟩
    (by decide) (fun _ h => by cases h) (fun _ h => by cases h) rfl .nil

theorem env_D (former ctor : Bool) : (env former ctor).lookup kD = some dInfo := by
  simp [env, Env.extend, Env.empty, dInfo, eInfo, tInfo, tMkInfo, ConstInfo.name, kT, kTmk, kD,
    kE]

/-- `D ≡ Type`, by unfolding. -/
theorem d_unfolds (pg : ProjGuardPolicy) (former ctor : Bool) (Γ : List LocalDecl) :
    TypedDefEq true pg (env former ctor) (fun _ => False) 0 .safe Γ (.const kD [])
      (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) :=
  .delta (ls := []) (env_D former ctor) ⟨fun h => (by cases h), fun h => (by cases h)⟩ rfl
    (by decide) (by decide) (fun _ h => by cases h) rfl

/-- `T : Type` where `T` is declared at `D`. -/
theorem t_typed_unfolding (pg : ProjGuardPolicy) (ctor : Bool) (Γ : List LocalDecl) :
    TypedHasType true pg (env false ctor) (fun _ => False) 0 .safe Γ (.const kT [])
      (.sort (.succ .zero)) :=
  .defeqDF (d_unfolds pg false ctor Γ) (.constDF (ls := []) (ls' := []) (env_T false ctor)
    ⟨fun h => (by cases h), fun h => (by cases h)⟩ (by decide) (fun _ h => by cases h)
    (fun _ h => by cases h) rfl .nil)

/-- **Positive control:** with literal records, `s.1 : Prop` for `s : T`. -/
theorem proj_typed (pg : ProjGuardPolicy) :
    TypedHasType true pg (env true true) (fun _ => False) 0 .safe [.cdecl (.const kT [])]
      (.proj kT 0 (.bvar 0)) (.sort .zero) :=
  TypedDefEq.projLiteral (ls := []) (params := []) (indices := [])
    (ΓT := []) (lT := .succ .zero) (ΔC := [.sort .zero]) (BC := .const kT [])
    (fieldLvl := .succ .zero) (rTys := [.forallE (.sort .zero) (.const kT [])]) (stepDoms := [])
    (stepBodies := []) (finalBody := .const kT [])
    rfl (env_T true true) (env_Tmk true true) rfl rfl (by decide) rfl rfl rfl rfl
    (fun _ h => by cases h) (by decide) (t_typed pg true _) (.bvar .zeroC) rfl rfl rfl rfl
    (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) rfl (.sortDF trivial trivial rfl)
    (Or.inl (ProjControl.succ_zero_allowed pg))

/-- **Positive control:** with the former declared at the definition `D := Type`, `s.1 : Prop` for
`s : T`. The former's type is not written as a sort, and it is equal to `Type`. -/
theorem proj_typed_unfolding (pg : ProjGuardPolicy) :
    TypedHasType true pg (env false true) (fun _ => False) 0 .safe [.cdecl (.const kT [])]
      (.proj kT 0 (.bvar 0)) (.sort .zero) :=
  .projDF (ls := []) (params := []) (indices := [])
    (ΓT := []) (lT := .succ .zero) (vT := .succ (.succ .zero)) (ΔC := [.sort .zero])
    (BC := .const kT []) (fieldLvl := .succ .zero)
    (rTys := [.forallE (.sort .zero) (.const kT [])]) (stepDoms := [])
    (stepBodies := []) (finalBody := .const kT [])
    rfl (env_T false true) (env_Tmk false true) ⟨rfl, .inr ⟨rfl, by decide, by decide⟩⟩
    (fun _ => d_unfolds pg false true _) rfl (by decide) rfl rfl rfl rfl
    (fun _ h => by cases h) (by decide) (t_typed_unfolding pg true _) (.bvar .zeroC) rfl rfl rfl rfl
    (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) rfl (.sortDF trivial trivial rfl)
    (Or.inl (ProjControl.succ_zero_allowed pg))

/-- A constructor declared at a definition is not written as a telescope: nothing can be
projected. -/
theorem noProjEnv (former : Bool) : NoProjEnv (env former false) where
  type := by
    intro c ci hc
    rcases env_lookup hc with rfl | rfl | rfl | rfl <;> cases former <;>
      simp [dInfo, eInfo, tInfo, tMkInfo, ConstInfo.type, Expr.noProj]
  value := by
    intro c ci v hc hv
    rcases env_lookup hc with rfl | rfl | rfl | rfl <;>
      simp [dInfo, eInfo, tInfo, tMkInfo, ConstInfo.deltaValue?] at hv <;> subst hv <;>
      simp [Expr.noProj]
  noStruct := by
    intro tn indU T nP nI nN allNms ctorNm isRec isRefl uInd ctorU nF uCtor ΔC BC _ h2 hΔ
    rcases env_lookup h2 with hc | hc | hc | hc <;>
      simp only [dInfo, eInfo, tInfo, tMkInfo, reduceCtorEq] at hc
    have hcty := (ConstInfo.ctorInfo.inj hc).2.2.1
    have hnF := (ConstInfo.ctorInfo.inj hc).2.2.2.2.2.2.1
    cases ΔC with
    | nil => simp at hΔ; omega
    | cons _ _ => simp [Expr.forallTel] at hcty

/-- **Negative control:** a constructor declared at a definition: no type is derived for `s.1`, at
any policy, safety and universe count, although every type is the literal one's up to
unfolding. -/
theorem proj_refused (former : Bool) (ext : Bool)
    (pg : ProjGuardPolicy) (U : Nat) (safety : DefinitionSafety) (A : Expr) :
    ¬ TypedHasType ext pg (env former false) (fun _ => False) U safety [.cdecl (.const kT [])]
      (.proj kT 0 (.bvar 0)) A := by
  intro hd
  have := (noProj_of_typedDefEq (noProjEnv former) hd (by simp [LocalDecl.noProj, Expr.noProj])).1
  simp [Expr.noProj] at this

theorem env_eq (former ctor : Bool) :
    env former ctor = Env.ofInfos [dInfo, eInfo, tInfo former, tMkInfo ctor] := by
  rw [← Env.foldl_extend_empty]
  rfl

/-- The checker's reader gives the records of `T`, as literal telescopes, when both are
declared literally. -/
theorem structRec_literal :
    Check.structRec? (env true true) kT =
      some ⟨0, 0, 0, false, kTmk, 0, 1, [], .succ .zero, [.sort .zero], .const kT []⟩ := by
  rw [env_eq]; rfl

/-- The checker's reader gives no record when the former or the constructor is declared at a
definition. For the former the specification has the projection (`proj_typed_unfolding`). -/
theorem structRec_declined {former ctor : Bool} (hlit : former = false ∨ ctor = false) :
    Check.structRec? (env former ctor) kT = none := by
  rcases hlit with rfl | rfl
  · cases ctor <;> (rw [env_eq]; rfl)
  · cases former <;> (rw [env_eq]; rfl)

/-- **The decline, at the checker:** with a former or a constructor declared at a definition,
`projAt` answers `.no` for every search, subject and type. -/
theorem projAt_declined {former ctor : Bool} (hlit : former = false ∨ ctor = false)
    (pg : ProjGuardPolicy) (U : Nat) (rec : Check.Task → Check.Res Expr) (Γ : List LocalDecl)
    (i : Nat) (s T : Expr) :
    Check.projAt true pg (env former ctor) U rec Γ kT i s T = .no := by
  simp only [Check.projAt, ↓reduceIte, structRec_declined hlit]

/-- **Positive control, at the checker:** with literal records, the checker types `s.1 : Prop`
for `s : T`. -/
theorem proj_checked (pg : ProjGuardPolicy) :
    Check.check true pg (env true true) [] [] 0 .safe 24 [.cdecl (.const kT [])]
      (.proj kT 0 (.bvar 0)) (.proj kT 0 (.bvar 0)) (.sort .zero) = true := by
  cases pg
  all_goals
    rw [env_eq]; decide +kernel

end Literal

end ProjectionControls

end Mettapedia.Languages.Lean.Spec
