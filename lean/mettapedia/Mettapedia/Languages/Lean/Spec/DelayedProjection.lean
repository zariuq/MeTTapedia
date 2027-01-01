module

public import Mettapedia.Languages.Lean.Spec.ProjectionBeta
public import Mettapedia.Languages.Lean.Spec.ExpressionSupport
public import Mettapedia.Languages.Lean.Spec.LevelImages

/-!
# Reading a selected field of a declared function

For a definition whose body is a saturated constructor, the field
occurrence can be selected before instantiating the other fields.
Universes belong to the declaration. The supplied terms live in the
caller's context. The typing rule retains the checks on the receiver,
earlier dependent domains and the constructor's permission to unfold.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.DelayedProjection

open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)
open Expr ProjectionWalk

def specialize (us : List VLevel) (actual : List Expr) (field : Expr) :=
  (field.instL us).substAll actual.reverse 0

def read (r : Check.StructRec) (index : Nat) (us : List VLevel)
    (actual operands : List Expr) : Option Expr :=
  if index < r.nF ∧ operands.length = r.nP + r.nF then
    operands[r.nP + index]?.map (specialize us actual)
  else none

/-- Selection commutes with the eager opening. -/
theorem whole (c : Name) (levels us : List VLevel) (actual operands : List Expr) :
    specialize us actual ((Expr.const c levels).appN operands) =
      (Expr.const c (levels.map (VLevel.inst us))).appN (operands.map (specialize us actual)) := by
  unfold specialize
  rw [instL_appN, appN_hom (fun e => e.substAll actual.reverse 0) (fun _ _ => rfl)]
  simp only [instL, substAll, List.map_map, Function.comp_def]

theorem successful {r : Check.StructRec} {index : Nat} {us : List VLevel}
    {actual operands : List Expr} {v : Expr} (hit : read r index us actual operands = some v) :
    index < r.nF ∧ (operands.map (specialize us actual)).length = r.nP + r.nF ∧
      (operands.map (specialize us actual))[r.nP + index]? = some v := by
  unfold read at hit
  split at hit
  · rename_i h
    exact ⟨h.1, (List.length_map _).trans h.2, by rw [List.getElem?_map]; exact hit⟩
  · contradiction

/-- Changes to unselected fields cannot affect the computed answer.
Typing the new receiver is a separate obligation. -/
theorem ignore_other_fields (r : Check.StructRec) (index : Nat) (us : List VLevel)
    (actual xs ys : List Expr) (len : xs.length = ys.length)
    (selected : xs[r.nP + index]? = ys[r.nP + index]?) :
    read r index us actual xs = read r index us actual ys := by
  simp only [read, len, selected]

theorem demand_iff (us : List VLevel) (field : Expr) {xs ys : List Expr}
    (len : xs.length = ys.length) :
    specialize us xs field = specialize us ys field ↔
      (field.instL us).AgreeOn 0 xs.reverse ys.reverse :=
  Expr.substAll_eq_iff (by simpa) _ _ _

theorem levels {us vs : List VLevel} (field : Expr) (xs : List Expr)
    (agree : ∀ i ∈ LevelImages.slots field, us.getD i .zero = vs.getD i .zero) :
    specialize us xs field = specialize vs xs field := by
  rw [specialize, specialize, (LevelImages.exact_slots us vs field).mpr agree]

section Typed

variable {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl} {rec : Check.Task → Check.Res Expr}
    {owner : Name} {r : Check.StructRec} {i : Nat} {ls : List VLevel}
    {s family result field endType : Expr} {args : List Expr}

local notation "J" => TypedDefEq true pg E eqs U safety

/-- An earlier field of the receiver may occur in the requested type.
Conversion relates this type to the domain at the actual argument. -/
def Aligned (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) (U : Nat)
    (safety : DefinitionSafety) (Γ : List LocalDecl) (ctor : Expr) (prior : List Expr)
    (result : Expr) :=
  ∀ a b, Parameters ctor prior (.forallE a b) →
    a = result ∨ ∃ l, TypedDefEq true pg E eqs U safety Γ a result (.sort l)

theorem from_receiver
    (sound : Check.ResSound true pg E eqs U safety rec)
    (record : Check.structRec? E owner = some r)
    (inst : ls.length = r.ctorU) (within : i < r.nF) (full : args.length = r.nP + r.nF)
    (atField : args[r.nP + i]? = some field)
    (receiver : J Γ s ((Expr.const r.ctorNm ls).appN args) family)
    (permit : Check.projAt true pg E U rec Γ owner i s family = .ok result)
    (steps : Through (fun _ v a _ => J Γ v v a) 0 (r.ctorTy.instL ls) args endType)
    (same : Aligned pg E eqs U safety Γ (r.ctorTy.instL ls) (args.take (r.nP + i)) result) :
    J Γ (.proj owner i s) field result := by
  have move := Check.projAt_sound sound receiver permit
  obtain ⟨a, b, earlier, typed⟩ := ProjectionBeta.argument steps atField
  have atResult : J Γ field field result := by
    rcases same a b earlier with rfl | ⟨_, change⟩
    · exact typed
    · exact .defeqDF change typed
  obtain ⟨_, _, _, _, _, lookup, ctor, _, width⟩ := Check.structRec?_sound record
  obtain ⟨ts, ds, bs, nr, nd, nb, first, head, next, prior, _⟩ := steps.entries
  rw [full] at nr nd nb head next prior
  exact move.trans (.projBeta rfl lookup ctor width inst within full atField nr nd nb first
    (fun k => head k.val k.isLt) (fun k => next k.val k.isLt)
    (fun k => prior k.val k.isLt) (move.symm.trans move) atResult)

variable {ctx dom extended actual operands : List Expr} {fn : Name} {us : List VLevel}
    {R : Expr}

/-- Unfold the authorized definition and contract the full parameter
spine in one step. The function closes over no local argument. -/
theorem receiver_eq
    (closed : EnvClosed E eqs)
    (decl : Check.deltaJ E U safety fn us =
      some ((lamTel dom s).instL us, (forallTel dom R).instL us))
    (domains : Domains true pg E eqs U safety ctx (dom.map (·.instL us)) extended)
    (body : J (extended.map .cdecl) (s.instL us) (s.instL us) (R.instL us))
    (supplied : Arguments true pg E eqs U safety ctx 0 [] (dom.map (·.instL us)) actual) :
    J (ctx.map .cdecl) ((Expr.const fn us).appN actual)
      (specialize us actual s) (specialize us actual R) := by
  have delta : J (ctx.map .cdecl) (.const fn us) ((lamTel dom s).instL us)
      ((forallTel dom R).instL us) := Check.deltaJ_sound decl
  rw [instL_lamTel, instL_forallTel] at delta
  have applied := supplied.congr (T := R.instL us) (by
    rw [substAll_nil, liftN_zero]
    exact delta)
  have reduced := TypedDefEq.betas closed (k := 0) (Γ := ctx) (Nat.zero_le _)
    (by simpa using domains) body supplied
  rw [liftN_zero] at reduced
  rw [List.append_nil] at applied
  exact applied.trans reduced

/-- The selected occurrence is computed from its original syntax and
the arguments of the call. The premises about the installed constructor
supply logical authority even when no other field image is built. -/
theorem read_sound
    (closed : EnvClosed E eqs) (sound : Check.ResSound true pg E eqs U safety rec)
    (record : Check.structRec? E owner = some r)
    (inst : ls.length = r.ctorU)
    (decl : Check.deltaJ E U safety fn us =
      some ((lamTel dom ((Expr.const r.ctorNm ls).appN operands)).instL us,
        (forallTel dom R).instL us))
    (domains : Domains true pg E eqs U safety ctx (dom.map (·.instL us)) extended)
    (body : J (extended.map .cdecl) (((Expr.const r.ctorNm ls).appN operands).instL us)
      (((Expr.const r.ctorNm ls).appN operands).instL us) (R.instL us))
    (supplied : Arguments true pg E eqs U safety ctx 0 [] (dom.map (·.instL us)) actual)
    (permit : Check.projAt true pg E U rec (ctx.map .cdecl) owner i
      ((Expr.const fn us).appN actual) (specialize us actual R) = .ok result)
    (steps : Through (fun _ v a _ => J (ctx.map .cdecl) v v a) 0
      (r.ctorTy.instL (ls.map (VLevel.inst us))) (operands.map (specialize us actual)) endType)
    (same : Aligned pg E eqs U safety (ctx.map .cdecl)
      (r.ctorTy.instL (ls.map (VLevel.inst us)))
      ((operands.map (specialize us actual)).take (r.nP + i)) result)
    (answer : read r i us actual operands = some field) :
    J (ctx.map .cdecl) (.proj owner i ((Expr.const fn us).appN actual)) field result := by
  obtain ⟨within, full, selected⟩ := successful answer
  have move := receiver_eq closed decl domains body supplied
  rw [whole] at move
  exact from_receiver sound record (by rw [List.length_map, inst])
    within full selected move permit steps same

end Typed

end Mettapedia.Languages.Lean.Spec.DelayedProjection
