module

public import Mettapedia.Languages.Lean.Spec.TypedDefEq

/-!
# Type inference, sound for the specification's typing

`infer ext E U safety fuel Γ e` computes a type of `e` in the context `Γ`, or fails. A computed
type is a type of the specification (`infer_sound`): whenever `infer` returns `some A`,
`TypedHasType ext pg E eqs U safety Γ e A` holds, for every projection policy `pg` and every set
of equations `eqs`.

Inference reads the rule of each term former: a variable's declared type (`bvar`), the sort of a
sort (`sortDF`), a constant's declared type at its universe arguments (`constDF`), the codomain of
a function at its argument when the argument's computed type is the domain (`appDF`), a binder's
type over a domain that is a type (`lamDF`, `forallEDF`), and with the extensions a `let` over a
value of its declared type (`letDF`), and with the extensions a literal through its constructor
form (`natLitDF` once the Prelude's `Nat` is declared, `strLitDF` once `String` is). Conversion
is syntactic: an argument must have exactly the domain as its computed type, and a domain must
compute to a sort. Projections are not inferred. Inference is sound and incomplete; completeness
needs a conversion check.

Names and terms are compared by structurally recursive procedures (`nameEqB`, `Expr.eqB`, which
decide equality: `nameEqB_iff`, `Expr.eqB_iff`), and an environment built by extensions reads its
records through `nameEqB` (`Env.ofInfos`, `Env.foldl_extend_empty`), so the kernel computes
inference on concrete environments.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

deriving instance DecidableEq for Lean.DefinitionSafety

/-- Whether a record is the Prelude's `Nat` (`natInductInfo`), names compared through
`nameEqB`. -/
def ConstInfo.isNatInductB : ConstInfo → Bool
  | .inductInfo n 0 ty 0 0 0 [a] [z, s] true false false =>
    nameEqB n natName && ty.eqB (.sort (.succ .zero)) && nameEqB a natName &&
      nameEqB z natZeroName && nameEqB s natSuccName
  | _ => false

theorem ConstInfo.isNatInductB_iff {ci : ConstInfo} : ci.isNatInductB = true ↔ ci = natInductInfo := by
  constructor
  · intro h
    unfold ConstInfo.isNatInductB at h
    split at h
    · next n ty a z s =>
      simp only [Bool.and_eq_true, nameEqB_iff, Expr.eqB_iff] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
      rfl
    · cases h
  · rintro rfl
    simp [ConstInfo.isNatInductB, natInductInfo, nameEqB_iff, Expr.eqB_iff]

/-- The environment of the records `cis`, the later shadowing the earlier, read through
`nameEqB`. -/
def Env.ofInfos (cis : List ConstInfo) : Env :=
  ⟨fun n => cis.reverse.find? fun ci => nameEqB ci.name n, false⟩

theorem Env.lookup_foldl_extend_find (n : Name) : ∀ (cis : List ConstInfo) (E : Env),
    (cis.foldl Env.extend E).lookup n =
      (cis.reverse.find? fun ci => nameEqB ci.name n).or (E.lookup n)
  | [], _ => rfl
  | ci :: cis, E => by
    rw [List.foldl_cons, Env.lookup_foldl_extend_find n cis, List.reverse_cons, List.find?_append,
      Option.or_assoc]
    congr 1
    by_cases h : n = ci.name
    · subst h; simp [Env.extend, List.find?, nameEqB_iff.mpr rfl]
    · have h' : nameEqB ci.name n = false := by
        cases hb : nameEqB ci.name n
        · rfl
        · exact absurd (nameEqB_iff.mp hb).symm h
      simp [Env.extend, List.find?, h, h']

/-- **An environment built by extensions is read through `nameEqB`.** -/
theorem Env.foldl_extend_empty (cis : List ConstInfo) :
    cis.foldl Env.extend Env.empty = Env.ofInfos cis := by
  have h1 : (cis.foldl Env.extend Env.empty).lookup = (Env.ofInfos cis).lookup :=
    funext fun n => by
      rw [Env.lookup_foldl_extend_find]
      show (cis.reverse.find? fun ci => nameEqB ci.name n).or none =
        cis.reverse.find? fun ci => nameEqB ci.name n
      cases cis.reverse.find? fun ci => nameEqB ci.name n <;> rfl
  have h2 : (cis.foldl Env.extend Env.empty).quotInit = false := by
    rw [Env.quotInit_foldl_extend]; rfl
  calc cis.foldl Env.extend Env.empty
      = ⟨(cis.foldl Env.extend Env.empty).lookup,
          (cis.foldl Env.extend Env.empty).quotInit⟩ := rfl
    _ = Env.ofInfos cis := by rw [h1, h2]; rfl

/-- The type of the local variable `i`, lifted past the declarations above it. -/
def localTy? : List LocalDecl → Nat → Option Expr
  | .cdecl ty :: _, 0 => some ty.lift
  | .ldecl ty _ :: _, 0 => some ty.lift
  | _ :: Γ, i + 1 => (localTy? Γ i).map Expr.lift
  | [], _ => none

theorem localTy?_sound : ∀ {Γ : List LocalDecl} {i : Nat} {A : Expr},
    localTy? Γ i = some A → LocalTyLookup Γ i A
  | .cdecl _ :: _, 0, _, h => by cases h; exact .zeroC
  | .ldecl _ _ :: _, 0, _, h => by cases h; exact .zeroL
  | _ :: _, _ + 1, _, h => by
    simp only [localTy?] at h
    obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .succ (localTy?_sound hB)
  | [], _, _, h => by cases h

instance (safety : DefinitionSafety) (ci : ConstInfo) : Decidable (constAllowed safety ci) := by
  unfold constAllowed; exact inferInstance

instance (safety : DefinitionSafety) (df : Equation) : Decidable (eqAllowed safety df) := by
  unfold eqAllowed; exact inferInstance

/-- **Type inference** at `U` universe parameters and the safety `safety`, with the extensions
when `ext`; `fuel` bounds the depth of the term. -/
def infer (ext : Bool) (E : Env) (U : Nat) (safety : DefinitionSafety) :
    Nat → List LocalDecl → Expr → Option Expr
  | 0, _, _ => none
  | _ + 1, Γ, .bvar i => localTy? Γ i
  | _ + 1, _, .sort l => if l.WF U then some (.sort (.succ l)) else none
  | _ + 1, _, .const c ls =>
    match E.lookup c with
    | some ci =>
      if constAllowed safety ci ∧ ci.type.LevelWF ci.uvars ∧ (∀ l ∈ ls, l.WF U) ∧
          ls.length = ci.uvars then some (ci.type.instL ls) else none
    | none => none
  | fuel + 1, Γ, .app f a =>
    match infer ext E U safety fuel Γ f with
    | some (.forallE A B) =>
      if infer ext E U safety fuel Γ a = some A then some (B.inst a) else none
    | _ => none
  | fuel + 1, Γ, .lam A b =>
    match infer ext E U safety fuel Γ A with
    | some (.sort _) => (infer ext E U safety fuel (.cdecl A :: Γ) b).map (.forallE A)
    | _ => none
  | fuel + 1, Γ, .forallE A b =>
    match infer ext E U safety fuel Γ A, infer ext E U safety fuel (.cdecl A :: Γ) b with
    | some (.sort u), some (.sort v) => some (.sort (.imax u v))
    | _, _ => none
  | fuel + 1, Γ, .letE A v b =>
    if ext = true then
      match infer ext E U safety fuel Γ A with
      | some (.sort _) =>
        if infer ext E U safety fuel Γ v = some A then
          (infer ext E U safety fuel (.ldecl A v :: Γ) b).map (·.inst v)
        else none
      | _ => none
    else none
  | fuel + 1, Γ, .lit (.natVal n) =>
    match E.lookup natName with
    | some ci =>
      if ext = true ∧ ci.isNatInductB = true ∧
          infer ext E U safety fuel Γ (natLitToConstructor n) = some (.const natName []) then
        some (.const natName [])
      else none
    | none => none
  | fuel + 1, Γ, .lit (.strVal s) =>
    match E.lookup stringName with
    | some ci =>
      if ext = true ∧ constAllowed safety ci ∧
          infer ext E U safety fuel Γ (strLitToConstructor s) = some (.const stringName []) then
        some (.const stringName [])
      else none
    | none => none
  | _ + 1, _, .proj _ _ _ => none

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
  {safety : DefinitionSafety}

/-- **Inference is sound**: a computed type is a type of the specification, for every projection
policy and every set of equations. -/
theorem infer_sound : ∀ {fuel : Nat} {Γ : List LocalDecl} {e A : Expr},
    infer ext E U safety fuel Γ e = some A → TypedHasType ext pg E eqs U safety Γ e A
  | 0, _, _, _, h => by cases h
  | _ + 1, _, .bvar _, _, h => .bvar (localTy?_sound h)
  | _ + 1, _, .sort l, _, h => by
    simp only [infer] at h
    split at h
    · next hl => cases h; exact .sortDF hl hl rfl
    · cases h
  | _ + 1, _, .const c ls, _, h => by
    simp only [infer] at h
    split at h
    · next ci hci =>
      split at h
      · next hc =>
        cases h
        exact .constDF hci hc.1 hc.2.1 hc.2.2.1 hc.2.2.1 hc.2.2.2
          (forall₂_equiv_refl ls)
      · cases h
    · cases h
  | fuel + 1, Γ, .app f a, _, h => by
    simp only [infer] at h
    split at h
    · next A B hf =>
      split at h
      · next ha => cases h; exact .appDF (infer_sound hf) (infer_sound ha)
      · cases h
    · cases h
  | fuel + 1, Γ, .lam A b, _, h => by
    simp only [infer] at h
    split at h
    · next u hA =>
      obtain ⟨B, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .lamDF (infer_sound hA) (infer_sound hb)
    · cases h
  | fuel + 1, Γ, .forallE A b, _, h => by
    simp only [infer] at h
    split at h
    · next u v hA hb => cases h; exact .forallEDF (infer_sound hA) (infer_sound hb)
    · cases h
  | fuel + 1, Γ, .letE A v b, _, h => by
    simp only [infer] at h
    split at h
    · next hext =>
      split at h
      · next u hA =>
        split at h
        · next hv =>
          obtain ⟨B, hb, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .letDF hext (infer_sound hA) (infer_sound hv) (infer_sound hb)
        · cases h
      · cases h
    · cases h
  | fuel + 1, Γ, .lit (.natVal n), _, h => by
    simp only [infer] at h
    split at h
    · next ci hci =>
      split at h
      · next hc =>
        cases h
        have hl := TypedDefEq.natLitDF (pg := pg) (eqs := eqs) hc.1
          (hci.trans (congrArg some (ConstInfo.isNatInductB_iff.mp hc.2.1))) (infer_sound hc.2.2)
        exact .trans hl (.symm hl)
      · cases h
    · cases h
  | fuel + 1, Γ, .lit (.strVal s), _, h => by
    simp only [infer] at h
    split at h
    · next ci hci =>
      split at h
      · next hc =>
        cases h
        have hl := TypedDefEq.strLitDF (pg := pg) (eqs := eqs) hc.1 ⟨ci, hci, hc.2.1⟩
          (infer_sound hc.2.2)
        exact .trans hl (.symm hl)
      · cases h
    · cases h
  | _ + 1, _, .proj _ _ _, _, h => by cases h

/-- An application whose function inference types at no fuel is typed at no fuel. -/
theorem infer_app_none {Δ : List LocalDecl} {f : Expr}
    (h : ∀ fuel, infer ext E U safety fuel Δ f = none) (a : Expr) :
    ∀ fuel, infer ext E U safety fuel Δ (.app f a) = none
  | 0 => rfl
  | fuel + 1 => by simp only [infer, h fuel]

end Mettapedia.Languages.Lean.Spec
