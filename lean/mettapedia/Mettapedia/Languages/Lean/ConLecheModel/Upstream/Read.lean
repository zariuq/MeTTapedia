module

public import Mettapedia.Languages.Lean.ConLecheModel.Upstream.Rules

/-!
# How con-leche reads the specification's records

con-leche's clauses speak of the records of the translated stream as
`ConLeche.Declaration.constants` reads them (`ConLeche/IsModel.lean`): an axiom named `Quot.sound`
is the quotient package's own record at the axiom's universe parameters (`ConLeche.quotAt`), an
axiom named by con-leche's hole constant (`IsHole`) is read as nothing, a definition whose value
uses the hole is read as an axiom, an opaque is read as an axiom, a quotient record is the
package's record, and a block is its records.

`readCL` is that reading, record by record, and `readCL_mem` says that every record of an
admitted declaration not named by the hole is read so in the translated stream. The package's
records are the specification's own canonical quotient records, up to the names of their
universe parameters, as the kernel decides (`readCL_quot`, `readCL_quotSound`); `Quot.lift`
carries its computation rule there (`quotAt_lift`, `iotaEqOf_quotLift`).

An erasable term uses the hole only if its erasure mentions it (`usesSorry_expr`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel.Upstream

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.ConLecheModel

/-- **con-leche's hole**: the constant whose every use con-leche reads as a hole. A definition
using it is read as an axiom of its type, and an axiom record of it is read as nothing. -/
def IsHole (n : ConLeche.Name) : Prop := ConLeche.usesSorry (.const n []) = true

instance (n : ConLeche.Name) : Decidable (IsHole n) := inferInstanceAs (Decidable (_ = true))

/-- The records of a block that name their universe parameters from its position (`blockShift`):
its type formers and constructors. -/
def IsTypeOrCtor : ConstInfo → Prop
  | .inductInfo .. | .ctorInfo .. => True
  | _ => False

/-- **The record con-leche keeps for a record of the specification**, as it reads the translated
declaration (`ConLeche.Declaration.constants`); a type former or constructor is read at its block's
position instead (`blockConstAt`). -/
def readCL : ConstInfo → ConLeche.ConstantInfo
  | .axiomInfo nm U ty _ =>
    if name nm = ConLeche.quotSoundName then ConLeche.quotAt .sound (constVal nm U ty)
    else .axiomInfo (constVal nm U ty)
  | .defnInfo nm U ty v _ =>
    if ConLeche.usesSorry (expr v) then .axiomInfo (constVal nm U ty)
    else .defnInfo (constVal nm U ty) (expr v) (.regular 0)
  | .thmInfo nm U ty _ => .thmInfo (constVal nm U ty)
  | .opaqueInfo nm U ty _ _ => .axiomInfo (constVal nm U ty)
  | .quotInfo n U ty k => ConLeche.quotAt (quotKind k) (constVal n U ty)
  | ci@(.inductInfo ..) => blockConst ci
  | ci@(.ctorInfo ..) => blockConst ci
  | ci@(.recInfo ..) => blockConst ci

theorem quotSoundName_eq : ConLeche.quotSoundName = name quotSoundName := rfl

/-- An axiom record not named by the hole is read as itself, or as the quotient package's. -/
theorem constants_axiomDecl {cv : ConLeche.ConstantVal} (hh : ¬ IsHole cv.name) :
    ConLeche.Declaration.constants (.axiomDecl cv) =
      [if cv.name = ConLeche.quotSoundName then ConLeche.quotAt .sound cv else .axiomInfo cv] := by
  simp only [ConLeche.Declaration.constants]
  by_cases hq : cv.name = ConLeche.quotSoundName
  · simp [hq]
  · simp only [hq, ite_false]
    split
    · next h' =>
      exact absurd (by simp [IsHole, ConLeche.usesSorry, ConLeche.Expr.mentionsAnyConst, h']) hh
    · rfl

/-- **Every record of a declaration other than a block of mutual definitions is read so** in the
translated stream, unless the hole names it, or it is a type former or constructor. -/
theorem readCL_mem {ds : List Check.Decl} {d : Check.Decl} (hd : d ∈ ds)
    (hmut : ∀ U s defs, d ≠ .mutualDecl U s defs) {ci : ConstInfo} (hci : ci ∈ d.infos)
    (hh : ¬ IsHole (name ci.name)) (hnt : ¬ IsTypeOrCtor ci) :
    readCL ci ∈ ConLeche.constantsOf (ds.flatMap decl) := by
  cases d with
  | axiomDecl nm U ty u =>
    simp only [Check.Decl.infos, List.mem_singleton] at hci
    subst hci
    refine covered_of_decl hd List.mem_cons_self ?_
    rw [constants_axiomDecl hh]
    simp only [readCL, List.mem_singleton]
    by_cases hq : name nm = ConLeche.quotSoundName
    · simp [hq, constVal]
    · simp [hq, constVal]
  | defnDecl nm U ty v s =>
    simp only [Check.Decl.infos, List.mem_singleton] at hci
    subst hci
    refine covered_of_decl hd List.mem_cons_self ?_
    simp only [ConLeche.Declaration.constants, readCL]
    split <;> simp
  | thmDecl nm U ty v =>
    simp only [Check.Decl.infos, List.mem_singleton] at hci
    subst hci
    exact covered_of_decl hd List.mem_cons_self (by simp [ConLeche.Declaration.constants, readCL])
  | opaqueDecl nm U ty v u =>
    simp only [Check.Decl.infos, List.mem_singleton] at hci
    subst hci
    exact covered_of_decl hd List.mem_cons_self (by simp [ConLeche.Declaration.constants, readCL])
  | quotDecl =>
    simp only [Check.Decl.infos] at hci
    have hD : ∀ n U ty k, ConstInfo.quotInfo n U ty k ∈ quotInfos →
        ConLeche.Declaration.quotDecl (quotKind k) (constVal n U ty) ∈ decl .quotDecl := by
      intro n U ty k h
      simp only [decl, List.mem_flatMap]
      exact ⟨_, h, by simp [quotDecl]⟩
    simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at hci
    rcases hci with rfl | rfl | rfl | rfl <;>
      exact covered_of_decl hd (hD _ _ _ _ (by simp [quotInfos])) List.mem_cons_self
  | inductDecl u D =>
    simp only [Check.Decl.infos] at hci
    refine covered_of_decl hd List.mem_cons_self ?_
    simp only [ConLeche.Declaration.constants]
    have hb := Block.blockInfos_member D u ci hci
    refine List.mem_map.2 ⟨ci, hci, ?_⟩
    cases ci <;> first | rfl | exact absurd trivial hnt | exact hb.elim
  | mutualDecl U s defs => exact absurd rfl (hmut U s defs)

/-- **A type former or constructor of a block is read at the block's position.** -/
theorem blockConstAt_mem {ds : List Check.Decl} {u : Bool} {D : InductDecl}
    (hd : .inductDecl u D ∈ ds) {ci : ConstInfo} (hci : ci ∈ Block.blockInfos D u) :
    blockConstAt (blockShift D) ci ∈ ConLeche.constantsOf (ds.flatMap decl) :=
  covered_of_decl hd List.mem_cons_self (List.mem_map.2 ⟨ci, hci, rfl⟩)

theorem blockConstAt_toConstantVal {k : Nat} {ci : ConstInfo} (h : IsTypeOrCtor ci) :
    (blockConstAt k ci).toConstantVal = constValAt k ci.name ci.uvars ci.type := by
  cases ci <;> first | rfl | exact h.elim

/-! ## The records' common data -/

theorem readCL_axiom {nm : Lean.Name} {U : Nat} {ty : Expr} {u : Bool} (h : nm ≠ quotSoundName) :
    readCL (.axiomInfo nm U ty u) = .axiomInfo (constVal nm U ty) := by
  have : name nm ≠ ConLeche.quotSoundName := fun e => h (name_injective (e.trans quotSoundName_eq))
  simp [readCL, this]

theorem readCL_defn {nm : Lean.Name} {U : Nat} {ty v : Expr} {s : Lean.DefinitionSafety}
    (h : ConLeche.usesSorry (expr v) = false) :
    readCL (.defnInfo nm U ty v s) = .defnInfo (constVal nm U ty) (expr v) (.regular 0) := by
  simp [readCL, h]

theorem readCL_quotSound (u : Bool) :
    (readCL (.axiomInfo quotSoundName 1 canonicalQuotSoundType u)).toConstantVal =
      constVal quotSoundName 1 canonicalQuotSoundType := by
  simp only [readCL, quotSoundName_eq, ite_true]
  decide +kernel

/-- **The quotient package's records are the specification's canonical ones.** -/
theorem readCL_quot : ∀ ci ∈ quotInfos,
    (readCL ci).toConstantVal = constVal ci.name ci.uvars ci.type := by
  intro ci hci
  simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at hci
  rcases hci with rfl | rfl | rfl | rfl <;> simp only [readCL, quotKind] <;> decide +kernel

/-- **`Quot.lift` carries its computation rule**, as the package's recursor-shaped record. -/
theorem quotAt_lift : ConLeche.quotAt .lift (constVal quotLiftName 2 canonicalQuotLiftType) =
    .recInfo (constVal quotLiftName 2 canonicalQuotLiftType) 5 5 false
      [⟨name quotMkName, 1, .levels [.param (paramName 0)],
        expr (Expr.lamTel quotTel (.app (.bvar 2) (.bvar 0)))⟩] := by
  decide +kernel

/-- The rule, read off the record's type: under the quotient's binders, `Quot.lift f h (Quot.mk r a)`
and `fun … => f a` applied to them. -/
theorem iotaEqOf_quotLift : ConLeche.iotaEqOf (constVal quotLiftName 2 canonicalQuotLiftType) 5 5 0
      ⟨name quotMkName, 1, .levels [.param (paramName 0)],
        expr (Expr.lamTel quotTel (.app (.bvar 2) (.bvar 0)))⟩ =
    some ⟨quotTel.map expr, expr quotLiftRedex,
      (expr (Expr.lamTel quotTel (.app (.bvar 2) (.bvar 0)))).mkAppN (vars 6)⟩ := by
  rfl

theorem blockConst_toConstantVal {ci : ConstInfo} (h : isInductiveBlockMember ci) :
    (blockConst ci).toConstantVal = constVal ci.name ci.uvars ci.type := by
  cases ci <;> first | rfl | exact h.elim

theorem readCL_block {ci : ConstInfo} (h : isInductiveBlockMember ci) : readCL ci = blockConst ci := by
  cases ci <;> first | rfl | exact h.elim

/-! ## The hole -/

/-- **An erasable term uses the hole only if its erasure mentions it.** -/
theorem usesSorry_expr : ∀ {e : Expr} {ve : VExpr}, toV e = some ve →
    VModel.AllConsts (fun c => ¬ IsHole (name c)) ve → ConLeche.usesSorry (expr e) = false
  | .bvar _, _, _, _ => rfl
  | .sort _, _, _, _ => rfl
  | .const c _, ve, h, hc => by
    simp only [toV, Option.some.injEq] at h
    subst h
    simp only [VModel.AllConsts, IsHole, ConLeche.usesSorry,
      ConLeche.Expr.mentionsAnyConst] at hc ⊢
    simp only [expr, ConLeche.Expr.mentionsAnyConst]
    simpa using hc
  | .app f a, ve, h, hc => by
    obtain ⟨vf, va, hf, ha, rfl⟩ := toV_bind2 h
    have h1 := usesSorry_expr hf hc.1
    have h2 := usesSorry_expr ha hc.2
    simp only [ConLeche.usesSorry] at h1 h2 ⊢
    simp [ConLeche.Expr.mentionsAnyConst, expr, h1, h2]
  | .lam A b, ve, h, hc => by
    obtain ⟨vA, vb, hA, hb, rfl⟩ := toV_bind2 h
    have h1 := usesSorry_expr hA hc.1
    have h2 := usesSorry_expr hb hc.2
    simp only [ConLeche.usesSorry] at h1 h2 ⊢
    simp [ConLeche.Expr.mentionsAnyConst, expr, h1, h2]
  | .forallE A b, ve, h, hc => by
    obtain ⟨vA, vb, hA, hb, rfl⟩ := toV_bind2 h
    have h1 := usesSorry_expr hA hc.1
    have h2 := usesSorry_expr hb hc.2
    simp only [ConLeche.usesSorry] at h1 h2 ⊢
    simp [ConLeche.Expr.mentionsAnyConst, expr, h1, h2]
  | .letE .., _, h, _ | .lit _, _, h, _ | .proj .., _, h, _ => by simp [toV] at h

/-! ## Controls -/

/-- The standard axioms are not the hole. -/
example : ¬ IsHole (name `propext) := by decide
example : ¬ IsHole (name `Classical.choice) := by decide

/-- An ordinary axiom is read as itself; `Quot.sound` is read as the package's record. -/
example : readCL (.axiomInfo `ax 0 (.sort .zero) false) = .axiomInfo (constVal `ax 0 (.sort .zero)) :=
  readCL_axiom (fun h => by cases h)
example : readCL (.axiomInfo quotSoundName 1 canonicalQuotSoundType false) =
    ConLeche.quotAt .sound (constVal quotSoundName 1 canonicalQuotSoundType) := by
  simp [readCL, quotSoundName_eq]

/-- A definition is read with its value; an opaque is read as an axiom. -/
example : readCL (.defnInfo `f 0 (.sort (.succ .zero)) (.sort .zero) .safe) =
    .defnInfo (constVal `f 0 (.sort (.succ .zero))) (expr (.sort .zero)) (.regular 0) :=
  readCL_defn rfl
example : readCL (.opaqueInfo `f 0 (.sort (.succ .zero)) (.sort .zero) false) =
    .axiomInfo (constVal `f 0 (.sort (.succ .zero))) := rfl

end Mettapedia.Languages.Lean.ConLecheModel.Upstream
