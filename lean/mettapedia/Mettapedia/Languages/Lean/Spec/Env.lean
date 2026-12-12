module

public import Mettapedia.Languages.Lean.Spec.Telescope
public import Lean4Lean.Theory.Typing.Env
import all Lean.Level

/-!
# Lean's environments and local contexts, as the kernel's logic reads them

The declarations of Lean's kernel over `Spec.Expr`, and what the typed judgment
`Spec.TypedDefEq` reads of them.

* **Constants** (`ConstInfo`): axioms, definitions, theorems, opaque constants, the quotient's
  constants, inductive types, constructors and recursors, each with its number of universe
  parameters (universe parameters are positions, as in lean4lean). Safety is Lean's
  `DefinitionSafety`, quotient kinds are Lean's `QuotKind`.
* **Environments** (`Env`): a lookup of constants by name and the quotient's initialization flag;
  closed definitional equations registered beside them (`Equation`, lean4lean's `VDefEq` over
  `Expr`: recursor computation, recursor-based structure eta).
* **Local contexts**: hypotheses and `let` variables, innermost first, with their type and value
  lookups at de Bruijn indices.
* **Policies**: which constants and equations a declaration of a given safety may use
  (`constAllowed`, `eqAllowed`), which axioms a session admits (`axiomAllowed`), and when a
  projection may leave `Prop` (`ProjGuardPolicy`). Lean's kernel lets a projection leave `Prop`
  when the structure's sort is not equivalent to `0` (`semEqZero`: `is_prop` tests that the level
  normalizes to `0`). The stricter policy `strictNeverZero` asks the sort to be nonzero under
  every assignment, which the syntactic test `levelNeverZero` decides exactly
  (`levelNeverZero_iff`).
* **`Eq`, the quotient and the standard axioms**: the canonical types of `Eq`, `Eq.refl`, the four
  quotient constants, `Iff`, `Nonempty`, `propext`, `Classical.choice` and `Quot.sound`; `Eq` as
  the kernel checks it before installing the quotient (`EqInstalled`); the quotient's one
  declaration (`Env.addQuot`), which installs the four constants with the types the kernel builds
  and registers the quotient's computation rule as an equation (`quotEqn`, lean4lean's
  `quotDefEq`); and the standard axioms with their canonical statements (`StdAxiomCanonical`).
* **Reading environments in lean4lean**: an environment is simulated by a lean4lean environment
  when its allowed constants, unfoldings and equations erase into it (`EnvSim`), and read back
  from it when everything of the lean4lean environment comes from it (`EnvReadBack`).
-/

open Lean (DefinitionSafety QuotKind)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

/-! ## 1. Constants and environments -/

/-- A recursor's computation rule for one constructor: the constructor, its number of fields,
and the rule's right side. -/
structure RecRule where
  ctor : Name
  nfields : Nat
  rhs : Expr

/-- A declared constant, with its name, its number of universe parameters and its type. -/
inductive ConstInfo where
  | axiomInfo (name : Name) (uvars : Nat) (type : Expr) (isUnsafe : Bool)
  | defnInfo (name : Name) (uvars : Nat) (type value : Expr) (safety : DefinitionSafety)
  | thmInfo (name : Name) (uvars : Nat) (type value : Expr)
  | opaqueInfo (name : Name) (uvars : Nat) (type value : Expr) (isUnsafe : Bool)
  | quotInfo (name : Name) (uvars : Nat) (type : Expr) (kind : QuotKind)
  | inductInfo (name : Name) (uvars : Nat) (type : Expr)
      (numParams numIndices numNested : Nat) (all ctors : List Name)
      (isRec isReflexive isUnsafe : Bool)
  | ctorInfo (name : Name) (uvars : Nat) (type : Expr)
      (induct : Name) (cidx numParams numFields : Nat) (isUnsafe : Bool)
  | recInfo (name : Name) (uvars : Nat) (type : Expr)
      (all : List Name) (numParams numIndices numMotives numMinors : Nat)
      (rules : List RecRule) (k isUnsafe : Bool)

namespace ConstInfo

def name : ConstInfo → Name
  | .axiomInfo n .. | .defnInfo n .. | .thmInfo n .. | .opaqueInfo n ..
  | .quotInfo n .. | .inductInfo n .. | .ctorInfo n .. | .recInfo n .. => n

def uvars : ConstInfo → Nat
  | .axiomInfo _ u .. | .defnInfo _ u .. | .thmInfo _ u .. | .opaqueInfo _ u ..
  | .quotInfo _ u .. | .inductInfo _ u .. | .ctorInfo _ u .. | .recInfo _ u .. => u

def type : ConstInfo → Expr
  | .axiomInfo _ _ t .. | .defnInfo _ _ t .. | .thmInfo _ _ t .. | .opaqueInfo _ _ t ..
  | .quotInfo _ _ t .. | .inductInfo _ _ t .. | .ctorInfo _ _ t .. | .recInfo _ _ t .. => t

/-- The value `delta` unfolds: a definition's or a theorem's. -/
def deltaValue? : ConstInfo → Option Expr
  | .defnInfo _ _ _ v _ => some v
  | .thmInfo _ _ _ v => some v
  | _ => none

def isUnsafe : ConstInfo → Bool
  | .axiomInfo _ _ _ u => u
  | .defnInfo _ _ _ _ .unsafe => true
  | .defnInfo _ _ _ _ _ => false
  | .thmInfo .. | .quotInfo .. => false
  | .opaqueInfo _ _ _ _ u => u
  | .inductInfo _ _ _ _ _ _ _ _ _ _ u => u
  | .ctorInfo _ _ _ _ _ _ _ u => u
  | .recInfo _ _ _ _ _ _ _ _ _ _ u => u

def isPartial : ConstInfo → Bool
  | .defnInfo _ _ _ _ .partial => true
  | _ => false

end ConstInfo

/-- An environment: its constants by name, and whether the quotient is initialized. -/
structure Env where
  lookup : Name → Option ConstInfo
  quotInit : Bool

def Env.empty : Env := ⟨fun _ => none, false⟩

/-- `E` with the constant `ci` added under its name. -/
def Env.extend (E : Env) (ci : ConstInfo) : Env :=
  { E with lookup := fun n => if n = ci.name then some ci else E.lookup n }

theorem Env.lookup_extend_self (E : Env) (ci : ConstInfo) : (E.extend ci).lookup ci.name = some
    ci :=
  ite_eq_left rfl

theorem Env.lookup_extend_ne (E : Env) (ci : ConstInfo) {n : Name} (h : n ≠ ci.name) :
    (E.extend ci).lookup n = E.lookup n :=
  ite_eq_right h

theorem Env.lookup_extend_cases {E : Env} {a ci : ConstInfo} {n : Name}
    (h : (E.extend a).lookup n = some ci) : ci = a ∨ E.lookup n = some ci := by
  change (if n = a.name then some a else E.lookup n) = some ci at h
  by_cases he : n = a.name
  · rw [ite_eq_left he] at h; exact Or.inl (Option.some.inj h).symm
  · rw [ite_eq_right he] at h; exact Or.inr h

/-- `E'` declares every constant of `E`, identically, and has the quotient initialized when `E`
has. -/
structure Env.LE (E E' : Env) : Prop where
  lookup : ∀ {c : Name} {ci : ConstInfo}, E.lookup c = some ci → E'.lookup c = some ci
  quotInit : E.quotInit = true → E'.quotInit = true

theorem Env.LE.refl (E : Env) : E.LE E := ⟨id, id⟩

theorem Env.LE.trans {E₁ E₂ E₃ : Env} (h₁ : E₁.LE E₂) (h₂ : E₂.LE E₃) : E₁.LE E₃ :=
  ⟨fun h => h₂.lookup (h₁.lookup h), fun h => h₂.quotInit (h₁.quotInit h)⟩

theorem Env.LE.extend {E : Env} {ci : ConstInfo} (hfresh : E.lookup ci.name = none) :
    E.LE (E.extend ci) where
  lookup := by
    intro c ci' h
    by_cases hc : c = ci.name
    · subst hc; rw [hfresh] at h; cases h
    · rw [Env.lookup_extend_ne E ci hc]; exact h
  quotInit := id

theorem Env.lookup_extend (E : Env) (a : ConstInfo) (n : Name) :
    (E.extend a).lookup n = if n = a.name then some a else E.lookup n := rfl

theorem Env.quotInit_foldl_extend : ∀ (E : Env) (added : List ConstInfo),
    (added.foldl Env.extend E).quotInit = E.quotInit
  | _, [] => rfl
  | E, a :: rest => Env.quotInit_foldl_extend (E.extend a) rest

/-- A lookup in an environment after a list of additions: an added constant under its name, or a
constant of the environment before. -/
theorem Env.lookup_foldl_extend : ∀ {E : Env} {added : List ConstInfo} {n : Name} {ci : ConstInfo},
    (added.foldl Env.extend E).lookup n = some ci → (ci ∈ added ∧ ci.name = n) ∨ E.lookup n = some ci
  | _, [], _, _, h => Or.inr h
  | E, a :: rest, n, ci, h => by
    rcases Env.lookup_foldl_extend (E := E.extend a) h with ⟨hm, hn⟩ | h'
    · exact Or.inl ⟨List.mem_cons_of_mem _ hm, hn⟩
    · rw [Env.lookup_extend] at h'
      split at h'
      · next hn => cases h'; exact Or.inl ⟨List.mem_cons_self .., hn.symm⟩
      · exact Or.inr h'

/-- A name none of the additions takes keeps its lookup. -/
theorem Env.lookup_foldl_extend_of_not_mem : ∀ {E : Env} {added : List ConstInfo} {n : Name},
    n ∉ added.map ConstInfo.name → (added.foldl Env.extend E).lookup n = E.lookup n
  | _, [], _, _ => rfl
  | E, a :: rest, n, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, Env.lookup_foldl_extend_of_not_mem h.2, Env.lookup_extend_ne _ _ h.1]

/-- Each addition is found under its name when the names are distinct. -/
theorem Env.lookup_foldl_extend_of_mem : ∀ {E : Env} {added : List ConstInfo} {ci : ConstInfo},
    (added.map ConstInfo.name).Nodup → ci ∈ added →
      (added.foldl Env.extend E).lookup ci.name = some ci
  | _, [], _, _, h => nomatch h
  | E, a :: rest, ci, hd, h => by
    rw [List.map_cons, List.nodup_cons] at hd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · rw [Env.lookup_foldl_extend_of_not_mem hd.1, Env.lookup_extend_self]
    · exact Env.lookup_foldl_extend_of_mem hd.2 hm

/-- Adding constants with fresh, distinct names keeps every constant. -/
theorem Env.LE.foldl_extend : ∀ {E : Env} {added : List ConstInfo},
    (∀ ci ∈ added, E.lookup ci.name = none) → (added.map ConstInfo.name).Nodup →
    E.LE (added.foldl Env.extend E)
  | E, [], _, _ => Env.LE.refl E
  | E, a :: rest, hf, hd => by
    rw [List.map_cons, List.nodup_cons] at hd
    rw [List.foldl_cons]
    refine (Env.LE.extend (hf a (List.mem_cons_self ..))).trans
      (Env.LE.foldl_extend (fun c hc => ?_) hd.2)
    have hne : c.name ≠ a.name := fun e => hd.1 (e ▸ List.mem_map_of_mem hc)
    rw [Env.lookup_extend_ne E a hne]
    exact hf c (List.mem_cons_of_mem _ hc)

/-- A closed definitional equation `lhs ≡ rhs : type` with `uvars` universe parameters, registered
beside the environment (lean4lean's `VDefEq` over `Expr`), marked when an `unsafe` declaration
registered it. -/
structure Equation where
  uvars : Nat
  lhs : Expr
  rhs : Expr
  type : Expr
  isUnsafe : Bool := false

/-! ## 2. Local contexts -/

/-- A local declaration: a hypothesis `x : type`, or a `let` variable `x : type := val`. -/
inductive LocalDecl where
  | cdecl (type : Expr)
  | ldecl (type val : Expr)

def LocalDecl.type : LocalDecl → Expr
  | .cdecl t => t
  | .ldecl t _ => t

/-- The type of the variable `i` in a context listed innermost first, lifted past the
declarations above it. -/
inductive LocalTyLookup : List LocalDecl → Nat → Expr → Prop where
  | zeroC {ty : Expr} {Γ : List LocalDecl} : LocalTyLookup (.cdecl ty :: Γ) 0 ty.lift
  | zeroL {ty val : Expr} {Γ : List LocalDecl} : LocalTyLookup (.ldecl ty val :: Γ) 0 ty.lift
  | succ {d : LocalDecl} {Γ : List LocalDecl} {i : Nat} {ty : Expr} :
      LocalTyLookup Γ i ty → LocalTyLookup (d :: Γ) (i + 1) ty.lift

/-- The value and the type of the `let` variable `i`, lifted past the declarations above it. -/
inductive LocalValLookup : List LocalDecl → Nat → Expr → Expr → Prop where
  | zero {ty val : Expr} {Γ : List LocalDecl} :
      LocalValLookup (.ldecl ty val :: Γ) 0 val.lift ty.lift
  | succ {d : LocalDecl} {Γ : List LocalDecl} {i : Nat} {val ty : Expr} :
      LocalValLookup Γ i val ty → LocalValLookup (d :: Γ) (i + 1) val.lift ty.lift

/-- A lookup stays a lookup below an outer context. -/
theorem LocalTyLookup.append {Δ : List LocalDecl} {i : Nat} {A : Expr} (h : LocalTyLookup Δ i A)
    (Δ₀ : List LocalDecl) : LocalTyLookup (Δ ++ Δ₀) i A := by
  induction h with
  | zeroC => exact .zeroC
  | zeroL => exact .zeroL
  | succ _ ih => exact .succ ih

/-- A context of hypotheses read in lean4lean: the erasure of its types. -/
def ctxToV : List LocalDecl → Option (List VExpr)
  | [] => some []
  | .cdecl ty :: rest => do pure ((← toV ty) :: (← ctxToV rest))
  | .ldecl .. :: _ => none

theorem ctxToV_cons {A : Expr} {vA : VExpr} {Δ : List LocalDecl} {Γ : List VExpr}
    (hA : toV A = some vA) (hΔ : ctxToV Δ = some Γ) : ctxToV (.cdecl A :: Δ) = some (vA :: Γ) := by
  simp [ctxToV, hA, hΔ]

theorem ctxToV_cons_inv {A : Expr} {Δ : List LocalDecl} {Γ' : List VExpr}
    (h : ctxToV (.cdecl A :: Δ) = some Γ') :
    ∃ vA Γ, toV A = some vA ∧ ctxToV Δ = some Γ ∧ Γ' = vA :: Γ := by
  simp only [ctxToV, bind, Option.bind, pure] at h
  cases hA : toV A with
  | none => simp [hA] at h
  | some vA =>
    cases hΔ : ctxToV Δ with
    | none => simp [hA, hΔ] at h
    | some Γ =>
      simp only [hA, hΔ, Option.some.injEq] at h
      exact ⟨vA, Γ, rfl, rfl, h.symm⟩

/-- A lookup in a context of hypotheses is lean4lean's lookup of the erasures. -/
theorem LocalTyLookup.toLean4Lean {Γ : List LocalDecl} {vΓ : List VExpr} {i : Nat} {ty : Expr}
    (hl : LocalTyLookup Γ i ty) (hctx : ctxToV Γ = some vΓ) :
    ∃ vty, toV ty = some vty ∧ Lookup vΓ i vty := by
  induction hl generalizing vΓ with
  | @zeroC t rest =>
    obtain ⟨vt, vr, ht, _, rfl⟩ := ctxToV_cons_inv hctx
    exact ⟨vt.lift, toV_liftN ht 1 0, .zero⟩
  | zeroL => simp [ctxToV] at hctx
  | @succ d rest i t _ ih =>
    cases d with
    | ldecl => simp [ctxToV] at hctx
    | cdecl td =>
      obtain ⟨vtd, vr, _, hr, rfl⟩ := ctxToV_cons_inv hctx
      obtain ⟨vt, hvt, hlk⟩ := ih hr
      exact ⟨vt.lift, toV_liftN hvt 1 0, .succ hlk⟩

/-! ## 3. Policies -/

/-- Whether a declaration checked at safety `safety` may use the constant `ci`: an `unsafe`
constant only in an `unsafe` declaration, a `partial` one in a `partial` or an `unsafe` one. -/
def constAllowed (safety : DefinitionSafety) (ci : ConstInfo) : Prop :=
  (ci.isUnsafe = true → safety = .unsafe) ∧ (ci.isPartial = true → safety ≠ .safe)

/-- Whether a declaration checked at safety `safety` may use the equation `df`: an equation an
`unsafe` declaration registered only in an `unsafe` declaration. -/
def eqAllowed (safety : DefinitionSafety) (df : Equation) : Prop :=
  df.isUnsafe = true → safety = .unsafe

/-- A checking session's policy on `unsafe` and `partial` declarations and on axioms. -/
structure AxiomPolicy where
  allowUnsafe : Bool := false
  allowPartial : Bool := false
  /-- The axioms the session admits; `none` admits every safe axiom. -/
  allowedAxioms : Option (List Name) := none

/-- Whether the axiom `nm` may be admitted under `policy`: not a quotient constant, `unsafe` only
when the policy allows it, and in the whitelist if there is one. -/
def axiomAllowed (policy : AxiomPolicy) (nm : Name) (isUnsafe : Bool) : Prop :=
  isQuotFamily nm = false ∧
  (isUnsafe = true → policy.allowUnsafe = true) ∧
  match policy.allowedAxioms with
  | none => True
  | some wl => nm ∈ wl

/-- When projections may leave `Prop`: a structure whose sort is not equivalent to zero
(`semEqZero`, the test of Lean's kernel: `infer_proj` asks `is_prop`, which tests that the sort's
level normalizes to `0`, that is, equals `0` under every assignment), or, more strictly, one whose
sort is never zero (`strictNeverZero`). -/
inductive ProjGuardPolicy where
  | strictNeverZero
  | semEqZero

/-- The structure's sort level `structLvl` is ruled out of `Prop` under the policy, so its
projections are unrestricted. -/
def projStructNeverProp : ProjGuardPolicy → VLevel → Prop
  | .strictNeverZero, l => l.IsNeverZero
  | .semEqZero, l => ¬ l ≈ .zero

/-- A field of sort `fieldLvl` may be projected from a structure of sort `structLvl`. -/
def projFieldAllowed (pg : ProjGuardPolicy) (structLvl fieldLvl : VLevel) : Prop :=
  projStructNeverProp pg structLvl ∨ fieldLvl ≈ .zero

/-- A syntactic test that a level is never zero, the shape of the kernel's `is_not_zero`, which the
kernel uses for inductive types' result levels; the projection guard does not use it. -/
def levelNeverZero : VLevel → Bool
  | .zero => false
  | .succ _ => true
  | .max a b => levelNeverZero a || levelNeverZero b
  | .imax _ b => levelNeverZero b
  | .param _ => false

theorem eval_nil_of_levelNeverZero_false :
    ∀ {l : VLevel}, levelNeverZero l = false → l.eval [] = 0
  | .zero, _ => rfl
  | .succ _, h => by simp [levelNeverZero] at h
  | .max a b, h => by
    simp only [levelNeverZero, Bool.or_eq_false_iff] at h
    simp [VLevel.eval, eval_nil_of_levelNeverZero_false h.1, eval_nil_of_levelNeverZero_false h.2]
  | .imax a b, h => by
    simp only [levelNeverZero] at h
    simp [VLevel.eval, Lean.Nat.imax, eval_nil_of_levelNeverZero_false h]
  | .param _, _ => by simp [VLevel.eval]

theorem isNeverZero_of_levelNeverZero : ∀ {l : VLevel}, levelNeverZero l = true → l.IsNeverZero
  | .zero, h => by simp [levelNeverZero] at h
  | .succ _, _ => fun ls => by simp [VLevel.eval]
  | .max a b, h => fun ls => by
    simp only [levelNeverZero, Bool.or_eq_true] at h
    simp only [VLevel.eval, ne_eq, Nat.max_eq_zero_iff, not_and]
    rcases h with h | h
    · exact fun h0 => absurd h0 (isNeverZero_of_levelNeverZero h ls)
    · exact fun _ => isNeverZero_of_levelNeverZero h ls
  | .imax a b, h => fun ls => by
    simp only [levelNeverZero] at h
    have hb := isNeverZero_of_levelNeverZero h ls
    simp only [VLevel.eval, Lean.Nat.imax, hb, ite_false, ne_eq, Nat.max_eq_zero_iff, not_and,
      not_false_eq_true, implies_true]

/-- **The syntactic test is exact**: a level is syntactically never zero iff it is nonzero under
every assignment of its universe parameters. -/
theorem levelNeverZero_iff (l : VLevel) : levelNeverZero l = true ↔ l.IsNeverZero := by
  refine ⟨isNeverZero_of_levelNeverZero, fun h => ?_⟩
  cases hl : levelNeverZero l with
  | true => rfl
  | false => exact absurd (eval_nil_of_levelNeverZero_false hl) (h [])

/-! ## 4. `Eq`, the quotient and the standard axioms

The kernel installs the quotient in one declaration (`environment::add_quot`): once, after checking
`Eq` (`check_eq_type`), it adds `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` with types it builds
itself and marks the quotient initialized; a second declaration returns the environment unchanged.
Its reduction of `Quot.lift f h (Quot.mk r a)` to `f a` is part of weak-head normalization once the
quotient is initialized. Here the declaration is `Env.addQuot` with the equation `quotEqn`
(lean4lean's `VEnv.addQuot` and `quotDefEq`), and the reduction is the equation's instance. -/

/-- `Iff`. -/
def iffName : Name := `Iff
/-- `Iff.intro`. -/
def iffIntroName : Name := `Iff.intro
/-- `Nonempty`. -/
def nonemptyName : Name := `Nonempty
/-- `Nonempty.intro`. -/
def nonemptyIntroName : Name := `Nonempty.intro
/-- `propext`. -/
def propextName : Name := `propext
/-- `Classical.choice`. -/
def choiceName : Name := `Classical.choice
/-- `Quot.sound`. -/
def quotSoundName : Name := `Quot.sound

/-- `Eq.{u} : {α : Sort u} → α → α → Prop`. -/
def canonicalEqType : Expr :=
  .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))

/-- `Eq.refl.{u} : {α : Sort u} → (a : α) → Eq.{u} α a a`. -/
def canonicalEqReflType : Expr :=
  .forallE (.sort (.param 0))
    (.forallE (.bvar 0)
      (.app (.app (.app (.const eqName [.param 0]) (.bvar 1)) (.bvar 0)) (.bvar 0)))

/-- `Quot.{u} : {α : Sort u} → (α → α → Prop) → Sort u`. -/
def canonicalQuotType : Expr :=
  .forallE (.sort (.param 0))
    (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) (.sort (.param 0)))

/-- `Quot.mk.{u} : {α : Sort u} → (r : α → α → Prop) → α → Quot.{u} α r`. -/
def canonicalQuotMkType : Expr :=
  .forallE (.sort (.param 0))
    (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
      (.forallE (.bvar 1) (.app (.app (.const quotName [.param 0]) (.bvar 2)) (.bvar 1))))

/-- `Quot.lift.{u, v} : {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) →
(∀ a b : α, r a b → Eq.{v} β (f a) (f b)) → Quot.{u} α r → β`. -/
def canonicalQuotLiftType : Expr :=
  let rTy := Expr.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
  let invTy :=
    Expr.forallE (.bvar 3)
      (.forallE (.bvar 4)
        (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
          (.app (.app (.app (.const eqName [.param 1]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
            (.app (.bvar 3) (.bvar 1)))))
  .forallE (.sort (.param 0))
    (.forallE rTy
      (.forallE (.sort (.param 1))
        (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE invTy
            (.forallE (.app (.app (.const quotName [.param 0]) (.bvar 4)) (.bvar 3)) (.bvar 3))))))

/-- `Quot.ind.{u} : {α : Sort u} → {r : α → α → Prop} → {β : Quot.{u} α r → Prop} →
(∀ a : α, β (Quot.mk.{u} α r a)) → ∀ q : Quot.{u} α r, β q`. -/
def canonicalQuotIndType : Expr :=
  let rTy := Expr.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
  let qTy2 := Expr.app (.app (.const quotName [.param 0]) (.bvar 1)) (.bvar 0)
  let qTy4 := Expr.app (.app (.const quotName [.param 0]) (.bvar 3)) (.bvar 2)
  .forallE (.sort (.param 0))
    (.forallE rTy
      (.forallE (.forallE qTy2 (.sort .zero))
        (.forallE
          (.forallE (.bvar 2)
            (.app (.bvar 1)
              (.app (.app (.app (.const quotMkName [.param 0]) (.bvar 3)) (.bvar 2)) (.bvar 0))))
          (.forallE qTy4 (.app (.bvar 2) (.bvar 0))))))

/-- `Eq` as the kernel checks it before installing the quotient (`check_eq_type`): an inductive type
with one universe parameter, the type `{α : Sort u} → α → α → Prop` and exactly one constructor,
whose type is `{α : Sort u} → (a : α) → Eq.{u} α a a` at its first universe parameter. The kernel
compares both types syntactically and reads nothing else of the declaration. -/
def EqInstalled (E : Env) : Prop :=
  ∃ (nP nI nN : Nat) (all : List Name) (c : Name) (isRec isRefl isUnsafe : Bool),
    E.lookup eqName = some (.inductInfo eqName 1 canonicalEqType nP nI nN all [c] isRec isRefl
      isUnsafe) ∧
    ∃ ci, E.lookup c = some ci ∧ 0 < ci.uvars ∧ ci.type = canonicalEqReflType

/-- The records of the quotient's four constants, with the types the kernel builds. -/
def quotInfos : List ConstInfo :=
  [.quotInfo quotName 1 canonicalQuotType .type,
   .quotInfo quotMkName 1 canonicalQuotMkType .ctor,
   .quotInfo quotLiftName 2 canonicalQuotLiftType .lift,
   .quotInfo quotIndName 1 canonicalQuotIndType .ind]

/-- **The quotient's declaration**: its four constants, and the quotient initialized. -/
def Env.addQuot (E : Env) : Env := { quotInfos.foldl Env.extend E with quotInit := true }

/-- The telescope `{α : Sort u} {r : α → α → Prop} {β : Sort v} (f : α → β)
(h : ∀ a b : α, r a b → Eq.{v} β (f a) (f b)) (a : α)` of the quotient's computation rule, as
binder types, outermost first. -/
def quotTel : List Expr :=
  [.sort (.param 0),
   .forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)),
   .sort (.param 1),
   .forallE (.bvar 2) (.bvar 1),
   .forallE (.bvar 3)
     (.forallE (.bvar 4)
       (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
         (.app (.app (.app (.const eqName [.param 1]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
           (.app (.bvar 3) (.bvar 1))))),
   .bvar 4]

/-- `Quot.lift.{u, v} α r β f h (Quot.mk.{u} α r a)` below the telescope `quotTel`. -/
def quotLiftRedex : Expr :=
  .app (.app (.app (.app (.app (.app (.const quotLiftName [.param 0, .param 1]) (.bvar 5))
    (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))
    (.app (.app (.app (.const quotMkName [.param 0]) (.bvar 5)) (.bvar 4)) (.bvar 0))

/-- **The quotient's computation rule**, as a closed equation with the universe parameters `u` and
`v`: `fun α r β f h a => Quot.lift.{u, v} α r β f h (Quot.mk.{u} α r a) ≡ fun α r β f h a => f a`
at `(α : Sort u) → … → (a : α) → β` (lean4lean's `quotDefEq`). -/
def quotEqn : Equation where
  uvars := 2
  lhs := Expr.lamTel quotTel quotLiftRedex
  rhs := Expr.lamTel quotTel (.app (.bvar 2) (.bvar 0))
  type := Expr.forallTel quotTel (.bvar 3)

/-- The context `α, r, β, f, h, a` of the quotient's computation rule, innermost first. -/
def quotCtx : List LocalDecl := (quotTel.map .cdecl).reverse

/-- The quotient is installed: initialized, after `Eq` as the kernel checks it, with the records of
its four constants. -/
def QuotInstalled (E : Env) : Prop :=
  E.quotInit = true ∧ EqInstalled E ∧ ∀ ci ∈ quotInfos, E.lookup ci.name = some ci

theorem EqInstalled.mono {E E' : Env} (hle : E.LE E') (h : EqInstalled E) : EqInstalled E' :=
  let ⟨nP, nI, nN, all, c, r, f, u, h₁, ci, h₂, h₃⟩ := h
  ⟨nP, nI, nN, all, c, r, f, u, hle.lookup h₁, ci, hle.lookup h₂, h₃⟩

theorem QuotInstalled.mono {E E' : Env} (hle : E.LE E') (h : QuotInstalled E) : QuotInstalled E' :=
  ⟨hle.quotInit h.1, h.2.1.mono hle, fun ci hci => hle.lookup (h.2.2 ci hci)⟩

theorem quotInfos_names :
    quotInfos.map ConstInfo.name = [quotName, quotMkName, quotLiftName, quotIndName] := rfl

theorem quotInfos_nodup : (quotInfos.map ConstInfo.name).Nodup := by
  rw [quotInfos_names]; simp [quotName, quotMkName, quotLiftName, quotIndName]

theorem isQuotFamily_of_mem_quotInfos {ci : ConstInfo} (h : ci ∈ quotInfos) :
    isQuotFamily ci.name = true := by
  simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [isQuotFamily, ConstInfo.name]

theorem not_mem_quotInfos_names {n : Name} (hn : isQuotFamily n = false) :
    n ∉ quotInfos.map ConstInfo.name := fun h => by
  obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp h
  rw [isQuotFamily_of_mem_quotInfos hci] at hn
  cases hn

theorem Env.addQuot_quotInit (E : Env) : E.addQuot.quotInit = true := rfl

/-- The quotient's declaration installs its four records. -/
theorem Env.addQuot_lookup_quot (E : Env) {ci : ConstInfo} (h : ci ∈ quotInfos) :
    E.addQuot.lookup ci.name = some ci :=
  Env.lookup_foldl_extend_of_mem quotInfos_nodup h

/-- The quotient's declaration leaves every other name as it was. -/
theorem Env.addQuot_lookup_of_not_quot (E : Env) {n : Name} (hn : isQuotFamily n = false) :
    E.addQuot.lookup n = E.lookup n :=
  Env.lookup_foldl_extend_of_not_mem (not_mem_quotInfos_names hn)

theorem Env.addQuot_lookup_cases {E : Env} {n : Name} {ci : ConstInfo}
    (h : E.addQuot.lookup n = some ci) : (ci ∈ quotInfos ∧ ci.name = n) ∨ E.lookup n = some ci :=
  Env.lookup_foldl_extend h

/-- The quotient's declaration, at fresh names, keeps every constant. -/
theorem Env.LE.addQuot {E : Env} (hfresh : ∀ ci ∈ quotInfos, E.lookup ci.name = none) :
    E.LE E.addQuot :=
  ⟨(Env.LE.foldl_extend hfresh quotInfos_nodup).lookup, fun _ => rfl⟩

/-- **The quotient's declaration installs the quotient**, after `Eq`. -/
theorem QuotInstalled.addQuot {E : Env} (heq : EqInstalled E)
    (hfresh : ∀ ci ∈ quotInfos, E.lookup ci.name = none) : QuotInstalled E.addQuot :=
  ⟨rfl, heq.mono (Env.LE.addQuot hfresh), fun _ hci => E.addQuot_lookup_quot hci⟩

theorem Env.extend_eq_self {E : Env} {ci : ConstInfo} (h : E.lookup ci.name = some ci) :
    E.extend ci = E := by
  obtain ⟨lookup, quotInit⟩ := E
  simp only [Env.extend, Env.mk.injEq, and_true]
  funext n
  split
  · next hn => subst hn; exact h.symm
  · rfl

theorem Env.foldl_extend_eq_self {E : Env} :
    ∀ {added : List ConstInfo}, (∀ ci ∈ added, E.lookup ci.name = some ci) →
      added.foldl Env.extend E = E
  | [], _ => rfl
  | ci :: rest, h => by
    rw [List.foldl_cons, Env.extend_eq_self (h ci (List.mem_cons_self ..))]
    exact Env.foldl_extend_eq_self (fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- **Declaring the quotient again changes nothing**, as the kernel's `add_quot` returns an
environment whose quotient is initialized unchanged. -/
theorem QuotInstalled.addQuot_eq {E : Env} (h : QuotInstalled E) : E.addQuot = E := by
  unfold Env.addQuot
  rw [Env.foldl_extend_eq_self h.2.2]
  obtain ⟨lookup, quotInit⟩ := E
  have hq : quotInit = true := h.1
  subst hq
  rfl

/-- `Iff : Prop → Prop → Prop`. -/
def canonicalIffType : Expr := .forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))

/-- `Iff.intro : ∀ a b : Prop, (a → b) → (b → a) → Iff a b`. -/
def canonicalIffIntroType : Expr :=
  .forallE (.sort .zero) (.forallE (.sort .zero)
    (.forallE (.forallE (.bvar 1) (.bvar 1)) (.forallE (.forallE (.bvar 1) (.bvar 3))
      (.app (.app (.const iffName []) (.bvar 3)) (.bvar 2)))))

/-- `Nonempty.{u} : Sort u → Prop`. -/
def canonicalNonemptyType : Expr := .forallE (.sort (.param 0)) (.sort .zero)

/-- `Nonempty.intro.{u} : ∀ {α : Sort u}, α → Nonempty.{u} α`. -/
def canonicalNonemptyIntroType : Expr :=
  .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.app (.const nonemptyName [.param 0]) (.bvar 1)))

/-- `propext : ∀ {a b : Prop}, Iff a b → Eq.{1} Prop a b`. -/
def canonicalPropextType : Expr :=
  .forallE (.sort .zero) (.forallE (.sort .zero)
    (.forallE (.app (.app (.const iffName []) (.bvar 1)) (.bvar 0))
      (.app (.app (.app (.const eqName [.succ .zero]) (.sort .zero)) (.bvar 2)) (.bvar 1))))

/-- `Classical.choice.{u} : ∀ {α : Sort u}, Nonempty.{u} α → α`. -/
def canonicalChoiceType : Expr :=
  .forallE (.sort (.param 0)) (.forallE (.app (.const nonemptyName [.param 0]) (.bvar 0)) (.bvar 1))

/-- `Quot.sound.{u} : ∀ {α : Sort u} {r : α → α → Prop} {a b : α}, r a b →
Eq.{u} (Quot.{u} α r) (Quot.mk.{u} α r a) (Quot.mk.{u} α r b)`. -/
def canonicalQuotSoundType : Expr :=
  .forallE (.sort (.param 0))
    (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
      (.forallE (.bvar 1) (.forallE (.bvar 2)
        (.forallE (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
          (.app (.app (.app (.const eqName [.param 0])
              (.app (.app (.const quotName [.param 0]) (.bvar 4)) (.bvar 3)))
            (.app (.app (.app (.const quotMkName [.param 0]) (.bvar 4)) (.bvar 3)) (.bvar 2)))
            (.app (.app (.app (.const quotMkName [.param 0]) (.bvar 4)) (.bvar 3)) (.bvar 1)))))))

/-- `Iff` and `Iff.intro` as Lean's Prelude declares them: no universe parameter, two parameters,
no index, one constructor with two fields. -/
def IffInstalled (E : Env) : Prop :=
  E.lookup iffName = some (.inductInfo iffName 0 canonicalIffType 2 0 0 [iffName] [iffIntroName]
    false false false) ∧
  E.lookup iffIntroName = some (.ctorInfo iffIntroName 0 canonicalIffIntroType iffName 0 2 2 false)

/-- `Nonempty` and `Nonempty.intro` as Lean's Prelude declares them: one universe parameter, one
parameter, no index, one constructor with one field. -/
def NonemptyInstalled (E : Env) : Prop :=
  E.lookup nonemptyName = some (.inductInfo nonemptyName 1 canonicalNonemptyType 1 0 0
    [nonemptyName] [nonemptyIntroName] false false false) ∧
  E.lookup nonemptyIntroName = some (.ctorInfo nonemptyIntroName 1 canonicalNonemptyIntroType
    nonemptyName 0 1 1 false)

/-- **The standard axioms with their canonical statements**: an axiom named `propext`,
`Classical.choice` or `Quot.sound` has Lean's universe parameters and type, stated over the
canonical `Eq` and `Iff`, `Nonempty`, and the installed quotient. Other names are not
constrained. -/
def StdAxiomCanonical (E : Env) (nm : Name) (U : Nat) (ty : Expr) : Prop :=
  (nm = propextName → U = 0 ∧ ty = canonicalPropextType ∧ EqInstalled E ∧ IffInstalled E) ∧
  (nm = choiceName → U = 1 ∧ ty = canonicalChoiceType ∧ NonemptyInstalled E) ∧
  (nm = quotSoundName → U = 1 ∧ ty = canonicalQuotSoundType ∧ QuotInstalled E)

theorem StdAxiomCanonical.mono {E E' : Env} (hle : E.LE E') {nm : Name} {U : Nat} {ty : Expr}
    (h : StdAxiomCanonical E nm U ty) : StdAxiomCanonical E' nm U ty :=
  ⟨fun hn => let ⟨a, b, c, d₁, d₂⟩ := h.1 hn; ⟨a, b, c.mono hle, hle.lookup d₁, hle.lookup d₂⟩,
   fun hn => let ⟨a, b, d₁, d₂⟩ := h.2.1 hn; ⟨a, b, hle.lookup d₁, hle.lookup d₂⟩,
   fun hn => let ⟨a, b, c⟩ := h.2.2 hn; ⟨a, b, c.mono hle⟩⟩

/-- The session admitting exactly Lean's standard axioms, and nothing `unsafe` or `partial`. -/
def AxiomPolicy.standard : AxiomPolicy where
  allowedAxioms := some [propextName, quotSoundName, choiceName]

/-- The constants an inductive declaration adds: inductive types, constructors, recursors. -/
def isInductiveBlockMember : ConstInfo → Prop
  | .inductInfo .. | .ctorInfo .. | .recInfo .. => True
  | _ => False

/-! ## 5. Reading environments in lean4lean -/

/-- `venv` contains the erasure of the part of `E` that a declaration at safety `safety` may use:
every allowed constant, every unfolding of an allowed definition, and every allowed equation. -/
structure EnvSim (E : Env) (eqs : Equation → Prop) (safety : DefinitionSafety) (venv : VEnv) :
    Prop where
  const_sim : ∀ {c : Name} {ci : ConstInfo}, E.lookup c = some ci → constAllowed safety ci →
    ∃ vty, toV ci.type = some vty ∧ venv.constants c = some ⟨ci.uvars, vty⟩
  delta_sim : ∀ {c : Name} {ci : ConstInfo} {val : Expr}, E.lookup c = some ci →
    constAllowed safety ci → ci.deltaValue? = some val →
    ∃ vty vval, toV ci.type = some vty ∧ toV val = some vval ∧
      venv.defeqs ⟨ci.uvars, .const c (VLevel.params ci.uvars), vval, vty⟩
  extra_sim : ∀ {df : Equation}, eqs df → eqAllowed safety df →
    ∃ vlhs vrhs vty, toV df.lhs = some vlhs ∧ toV df.rhs = some vrhs ∧ toV df.type = some vty ∧
      venv.defeqs ⟨df.uvars, vlhs, vrhs, vty⟩

/-- The canonical types of `Eq` and of the quotient's constants are lean4lean's own, read off
Lean's declarations (`eqConst`, `quotConst`, …), and the quotient's equation is lean4lean's
`quotDefEq`. -/
theorem toV_canonicalEqType : toV canonicalEqType = some eqConst.type := rfl
theorem eqConst_eq : eqConst = ⟨1, eqConst.type⟩ := rfl
theorem toV_quotInfos :
    toV canonicalQuotType = some quotConst.type ∧ quotConst.uvars = 1 ∧
    toV canonicalQuotMkType = some quotMkConst.type ∧ quotMkConst.uvars = 1 ∧
    toV canonicalQuotLiftType = some quotLiftConst.type ∧ quotLiftConst.uvars = 2 ∧
    toV canonicalQuotIndType = some quotIndConst.type ∧ quotIndConst.uvars = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem toV_quotEqn :
    quotEqn.uvars = quotDefEq.uvars ∧ toV quotEqn.lhs = some quotDefEq.lhs ∧
    toV quotEqn.rhs = some quotDefEq.rhs ∧ toV quotEqn.type = some quotDefEq.type :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem EnvSim.empty (safety : DefinitionSafety) :
    EnvSim Env.empty (fun _ => False) safety VEnv.empty where
  const_sim h := by cases h
  delta_sim h := by cases h
  extra_sim h := h.elim

/-- Everything of `venv` comes from `E`: each constant is the erasure of an allowed constant of
`E`, and each equation is the unfolding of an allowed definition of `E` or the erasure of an
allowed equation. With `EnvSim`, `venv` is exactly the erasure of the allowed part of `E`. -/
structure EnvReadBack (E : Env) (eqs : Equation → Prop) (safety : DefinitionSafety) (venv : VEnv) :
    Prop where
  const_back : ∀ {n : Name} {vci : VConstant}, venv.constants n = some vci →
    ∃ ci, E.lookup n = some ci ∧ constAllowed safety ci ∧ vci.uvars = ci.uvars ∧
      toV ci.type = some vci.type
  defeq_back : ∀ {vdf : VDefEq}, venv.defeqs vdf →
    (∃ c ci val, E.lookup c = some ci ∧ constAllowed safety ci ∧ ci.deltaValue? = some val ∧
      vdf.uvars = ci.uvars ∧ vdf.lhs = .const c (VLevel.params ci.uvars) ∧
      toV val = some vdf.rhs ∧ toV ci.type = some vdf.type) ∨
    (∃ df, eqs df ∧ eqAllowed safety df ∧ vdf.uvars = df.uvars ∧ toV df.lhs = some vdf.lhs ∧
      toV df.rhs = some vdf.rhs ∧ toV df.type = some vdf.type)

theorem EnvReadBack.empty (E : Env) (eqs : Equation → Prop) (safety : DefinitionSafety) :
    EnvReadBack E eqs safety VEnv.empty where
  const_back h := by cases h
  defeq_back h := h.elim

end Mettapedia.Languages.Lean.Spec
