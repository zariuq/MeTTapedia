module

public import Mettapedia.Languages.Lean.ConLecheModel.SpecSemantics
public import Mettapedia.Languages.Lean.ConLecheModel.InductiveRange
public import Mettapedia.Languages.Lean.Spec.InductDecl

/-!
# The specification's blocks in the set semantics: one no-junk theorem

The argument that every value of a type former is a constructed value is made once, over the
semantic interface of a block in a model (`BlockInModel`, `constructed_of_blockInModel`). This
module instantiates it for the specification's blocks, read with `SModel.evalS`.

A block of the specification may carry literals in its constructors' fields (`BitVec`, the
`UIntN` structures of the Prelude). Literal expansion (`litX`) replaces each literal by its full
constructor form, which denotes the same value (`evalS_litX`). It commutes with lifting,
instantiation and universe instantiation, hence with every construction of a block
(`InductDecl.recType` and the others, `litXBlock`).

A block whose terms have no `let` and no raw projection has, after the expansion, only
lean4lean's terms: it is `InductDecl.ofV` of its erasure (`ofV_eraseV_litXBlock`). There the
specification's reading and lean4lean's agree (`evalS_ofV`), so the block's interface in the
specification gives the interface of the lean4lean block, and the no-junk theorem transfers
(`constructed_of_specBlock`). The condition is decidable; every block of `Init.Prelude` meets it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open ConLeche ConLeche.SetTheory ConLeche.SetModel
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Expr (forallTel lamTel bvarsFrom liftTel indepTel)
open Lean4Lean (VLevel VExpr VInductDecl VConstructor)
open ConLeche.SetTheory.Tower (TeleS FitsS)

universe u

/-! ## 1. Literal expansion -/

/-- `n` as `Nat.succ` applied `n` times to `Nat.zero`. -/
def natUnary : Nat → Expr
  | 0 => .const natZeroName []
  | n + 1 => .app (.const natSuccName []) (natUnary n)

/-- The characters `cs` as `List.cons.{0} Char (Char.ofNat c) … (List.nil.{0} Char)`, each code
in `natUnary` form. -/
def charListUnary (cs : List Char) : Expr :=
  cs.foldr (fun c acc =>
    .app (.app (.app (.const listConsName [.zero]) (.const charName []))
      (.app (.const charOfNatName []) (natUnary c.toNat))) acc)
    (.app (.const listNilName [.zero]) (.const charName []))

/-- **Literal expansion**: every literal replaced by its full constructor form; everything else
kept. -/
def litX : Expr → Expr
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const c ls => .const c ls
  | .app f a => .app (litX f) (litX a)
  | .lam A b => .lam (litX A) (litX b)
  | .forallE A b => .forallE (litX A) (litX b)
  | .letE A v b => .letE (litX A) (litX v) (litX b)
  | .lit (.natVal n) => natUnary n
  | .lit (.strVal s) => .app (.const stringOfListName []) (charListUnary s.toList)
  | .proj t i s => .proj t i (litX s)

theorem natUnary_closed (k : Nat) : ∀ n, (natUnary n).ClosedN k
  | 0 => trivial
  | n + 1 => ⟨trivial, natUnary_closed k n⟩

theorem charListUnary_closed (k : Nat) (cs : List Char) : (charListUnary cs).ClosedN k := by
  induction cs with
  | nil => exact ⟨trivial, trivial⟩
  | cons c cs ih => exact ⟨⟨⟨trivial, trivial⟩, trivial, natUnary_closed k _⟩, ih⟩

theorem natUnary_instL (ls : List VLevel) : ∀ n, (natUnary n).instL ls = natUnary n
  | 0 => rfl
  | n + 1 => by simp only [natUnary, Expr.instL, List.map_nil, natUnary_instL ls n]

theorem charListUnary_instL (ls : List VLevel) (cs : List Char) :
    (charListUnary cs).instL ls = charListUnary cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show Expr.app (Expr.app (Expr.app (Expr.const _ _) (Expr.const _ _))
      (Expr.app (Expr.const _ _) ((natUnary c.toNat).instL ls))) ((charListUnary cs).instL ls) = _
    rw [natUnary_instL, ih]
    rfl

theorem litX_liftN (n : Nat) : ∀ (e : Expr) (k : Nat), litX (e.liftN n k) = (litX e).liftN n k
  | .bvar i, k => by simp only [Expr.liftN, litX]
  | .sort _, _ | .const _ _, _ => rfl
  | .app f a, k => by simp only [Expr.liftN, litX, litX_liftN n f k, litX_liftN n a k]
  | .lam A b, k => by simp only [Expr.liftN, litX, litX_liftN n A k, litX_liftN n b (k + 1)]
  | .forallE A b, k => by simp only [Expr.liftN, litX, litX_liftN n A k, litX_liftN n b (k + 1)]
  | .letE A v b, k => by
    simp only [Expr.liftN, litX, litX_liftN n A k, litX_liftN n v k, litX_liftN n b (k + 1)]
  | .lit (.natVal m), k => by
    simp only [Expr.liftN, litX]; exact ((natUnary_closed 0 m).liftN_eq (Nat.zero_le k)).symm
  | .lit (.strVal s), k => by
    simp only [Expr.liftN, litX]
    exact ((show (Expr.app (.const stringOfListName []) (charListUnary s.toList)).ClosedN 0 from
      ⟨trivial, charListUnary_closed 0 _⟩).liftN_eq (Nat.zero_le k)).symm
  | .proj _ _ s, k => by simp only [Expr.liftN, litX, litX_liftN n s k]

theorem litX_inst (a : Expr) : ∀ (e : Expr) (k : Nat), litX (e.inst a k) = (litX e).inst (litX a) k
  | .bvar i, k => by
    simp only [Expr.inst, Expr.instVar, litX]
    split
    · rfl
    · split
      · exact litX_liftN k a 0
      · rfl
  | .sort _, _ | .const _ _, _ => rfl
  | .app f b, k => by simp only [Expr.inst, litX, litX_inst a f k, litX_inst a b k]
  | .lam A b, k => by simp only [Expr.inst, litX, litX_inst a A k, litX_inst a b (k + 1)]
  | .forallE A b, k => by simp only [Expr.inst, litX, litX_inst a A k, litX_inst a b (k + 1)]
  | .letE A v b, k => by
    simp only [Expr.inst, litX, litX_inst a A k, litX_inst a v k, litX_inst a b (k + 1)]
  | .lit (.natVal m), k => by
    simp only [Expr.inst, litX]; exact ((natUnary_closed 0 m).inst_eq' _ k).symm
  | .lit (.strVal s), k => by
    simp only [Expr.inst, litX]
    exact ((show (Expr.app (.const stringOfListName []) (charListUnary s.toList)).ClosedN 0 from
      ⟨trivial, charListUnary_closed 0 _⟩).inst_eq' _ k).symm
  | .proj _ _ s, k => by simp only [Expr.inst, litX, litX_inst a s k]

theorem litX_instL (ls : List VLevel) : ∀ e : Expr, litX (e.instL ls) = (litX e).instL ls
  | .bvar _ | .sort _ | .const _ _ => rfl
  | .app f a => by simp only [Expr.instL, litX, litX_instL ls f, litX_instL ls a]
  | .lam A b => by simp only [Expr.instL, litX, litX_instL ls A, litX_instL ls b]
  | .forallE A b => by simp only [Expr.instL, litX, litX_instL ls A, litX_instL ls b]
  | .letE A v b => by simp only [Expr.instL, litX, litX_instL ls A, litX_instL ls v, litX_instL ls b]
  | .lit (.natVal m) => by simp only [Expr.instL, litX]; exact (natUnary_instL ls m).symm
  | .lit (.strVal s) => by simp only [Expr.instL, litX, List.map_nil, charListUnary_instL]
  | .proj _ _ s => by simp only [Expr.instL, litX, litX_instL ls s]

theorem litX_appN : ∀ (h : Expr) (args : List Expr), litX (h.appN args) = (litX h).appN (args.map litX)
  | _, [] => rfl
  | h, a :: as => litX_appN (.app h a) as

theorem litX_forallTel : ∀ (Δ : List Expr) (B : Expr),
    litX (forallTel Δ B) = forallTel (Δ.map litX) (litX B)
  | [], _ => rfl
  | A :: Δ, B => by simp only [forallTel, litX, List.map_cons, litX_forallTel Δ B]

theorem litX_lamTel : ∀ (Δ : List Expr) (b : Expr), litX (lamTel Δ b) = lamTel (Δ.map litX) (litX b)
  | [], _ => rfl
  | A :: Δ, b => by simp only [lamTel, litX, List.map_cons, litX_lamTel Δ b]

theorem map_litX_bvarsFrom (k : Nat) : ∀ n, (bvarsFrom k n).map litX = bvarsFrom k n
  | 0 => rfl
  | n + 1 => by simp [bvarsFrom, litX, map_litX_bvarsFrom k n]

theorem map_litX_liftTel (n : Nat) : ∀ (k : Nat) (Δ : List Expr),
    (liftTel n k Δ).map litX = liftTel n k (Δ.map litX)
  | _, [] => rfl
  | k, A :: Δ => by simp [liftTel, litX_liftN, map_litX_liftTel n (k + 1) Δ]

theorem map_litX_indepTel : ∀ (k : Nat) (Ms : List Expr),
    (indepTel k Ms).map litX = indepTel k (Ms.map litX)
  | _, [] => rfl
  | k, M :: Ms => by simp [indepTel, litX_liftN, map_litX_indepTel (k + 1) Ms]

theorem litX_eq_bvar {e : Expr} {i : Nat} : litX e = .bvar i ↔ e = .bvar i := by
  constructor
  · intro h
    match e, h with
    | .bvar _, h => exact h
    | .lit (.natVal 0), h => cases h
    | .lit (.natVal (_ + 1)), h => cases h
  · rintro rfl; rfl

theorem contains_bvar_map_litX (l : List Expr) (i : Nat) :
    (l.map litX).contains (.bvar i) = l.contains (.bvar i) := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨e, he, h⟩; rwa [litX_eq_bvar.mp h] at he
  · intro h; exact ⟨_, h, rfl⟩

/-! ## 2. The expansion denotes what the literal does -/

section Denotation

variable {V : Type u} [SetTheory V] (M : SModel V) (ns : List Nat)

theorem evalS_natUnary (ρ : List V) : ∀ n, M.evalS ns ρ (natUnary n) = M.natVal n
  | 0 => rfl
  | n + 1 => by
    show app _ (M.evalS ns ρ (natUnary n)) = app _ (M.natVal n)
    rw [evalS_natUnary ρ n]
    rfl

theorem evalS_charListUnary (ρ : List V) (cs : List Char) :
    M.evalS ns ρ (charListUnary cs) = M.charListVal cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show app (app (app _ _) (app _ (M.evalS ns ρ (natUnary c.toNat))))
        (M.evalS ns ρ (charListUnary cs)) =
      app (app (app _ _) (app _ (M.natVal c.toNat))) (M.charListVal cs)
    rw [evalS_natUnary, ih]
    rfl

theorem evalS_litX : ∀ (e : Expr) (ρ : List V), M.evalS ns ρ (litX e) = M.evalS ns ρ e
  | .bvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .app f a, ρ => by simp only [litX, SModel.evalS, evalS_litX f ρ, evalS_litX a ρ]
  | .lam A b, ρ => by
    simp only [litX, SModel.evalS, evalS_litX A ρ]
    exact lamV_congr fun x _ => evalS_litX b (x :: ρ)
  | .forallE A B, ρ => by
    simp only [litX, SModel.evalS, evalS_litX A ρ]
    exact piV_congr fun x _ => evalS_litX B (x :: ρ)
  | .letE _ v b, ρ => by
    simp only [litX, SModel.evalS, evalS_litX v ρ]
    exact evalS_litX b _
  | .lit (.natVal n), ρ => evalS_natUnary M ns ρ n
  | .lit (.strVal s), ρ => by
    show app _ (M.evalS ns ρ (charListUnary s.toList)) = app _ (M.charListVal s.toList)
    rw [evalS_charListUnary]
    rfl
  | .proj _ _ s, ρ => by simp only [litX, SModel.evalS, evalS_litX s ρ]

end Denotation

/-! ## 3. Literal expansion of a block -/

def litXKind : FieldKind → FieldKind
  | .nonrecursive => .nonrecursive
  | .recursive xs j is => .recursive (xs.map litX) j (is.map litX)

def litXField (f : Field) : Field := ⟨litX f.dom, litX f.type, f.level, litXKind f.kind⟩

def litXCtor (c : Constructor) : Constructor :=
  ⟨c.name, c.params.map litX, c.fields.map litXField, c.ret.map litX⟩

def litXContainer (C : Container) : Container := ⟨C.name, C.levels, C.args.map litX⟩

def litXType (t : InductiveType) : InductiveType :=
  ⟨t.name, litX t.type, t.indices.map litX, t.level, t.ctors.map litXCtor,
    t.container.map litXContainer⟩

/-- **A block with its literals expanded.** -/
def litXBlock (d : InductDecl) : InductDecl := ⟨d.uvars, d.params.map litX, d.types.map litXType⟩

theorem litXField_dom (f : Field) : (litXField f).dom = litX f.dom := rfl
theorem litXField_type (f : Field) : (litXField f).type = litX f.type := rfl
theorem litXField_level (f : Field) : (litXField f).level = f.level := rfl
theorem litXCtor_name (c : Constructor) : (litXCtor c).name = c.name := rfl
theorem litXCtor_params (c : Constructor) : (litXCtor c).params = c.params.map litX := rfl
theorem litXCtor_fields (c : Constructor) : (litXCtor c).fields = c.fields.map litXField := rfl
theorem litXCtor_ret (c : Constructor) : (litXCtor c).ret = c.ret.map litX := rfl

/-- A recursive field with its literals expanded. -/
def litXRecField : Nat × List Expr × Nat × List Expr → Nat × List Expr × Nat × List Expr
  | (p, xs, j, is) => (p, xs.map litX, j, is.map litX)

namespace LitXBlock

open InductDecl

variable (d : InductDecl)

theorem params : (litXBlock d).params = d.params.map litX := rfl
theorem types : (litXBlock d).types = d.types.map litXType := rfl
theorem uvars : (litXBlock d).uvars = d.uvars := rfl

theorem nparams : (litXBlock d).nparams = d.nparams := by simp [InductDecl.nparams, litXBlock]
theorem ntypes : (litXBlock d).ntypes = d.ntypes := by simp [InductDecl.ntypes, litXBlock]

theorem norig : (litXBlock d).norig = d.norig := by
  simp only [InductDecl.norig, types, List.takeWhile_map, List.length_map]
  congr 2
  funext t
  simp [litXType]

theorem typeNames : (litXBlock d).typeNames = d.typeNames := by
  simp only [InductDecl.typeNames, norig, types, ← List.map_take, List.map_map]
  rfl

theorem ctors : (litXBlock d).ctors = d.ctors.map fun p => (p.1, litXCtor p.2) := by
  simp only [InductDecl.ctors, types, List.zipIdx_map, List.flatMap_map, List.map_flatMap,
    List.map_map]
  congr 1
  funext ⟨t, j⟩
  simp [litXType, Function.comp_def]

theorem nminors : (litXBlock d).nminors = d.nminors := by
  simp [InductDecl.nminors, ctors]

theorem resultLevel : (litXBlock d).resultLevel = d.resultLevel := by
  obtain ⟨_, _, _ | ⟨_, _⟩⟩ := d <;> rfl

theorem typeName (j : Nat) : (litXBlock d).typeName j = d.typeName j := by
  simp only [InductDecl.typeName, types, List.getElem?_map, Option.map_map]
  rfl

theorem containerOf (j : Nat) :
    (litXBlock d).containerOf j = (d.containerOf j).map litXContainer := by
  simp only [InductDecl.containerOf, types, List.getElem?_map]
  cases d.types[j]? <;> simp [litXType]

theorem typeApp (j k : Nat) (is : List Expr) :
    (litXBlock d).typeApp j k (is.map litX) = litX (d.typeApp j k is) := by
  unfold InductDecl.typeApp
  rw [containerOf]
  cases d.containerOf j <;>
    simp [litXContainer, litX_appN, litX, map_litX_bvarsFrom, litX_liftN, typeName, nparams,
      uvars, Function.comp_def]

theorem ctorApp (j : Nat) (c : Constructor) (k : Nat) (fs : List Expr) :
    (litXBlock d).ctorApp j (litXCtor c) k (fs.map litX) = litX (d.ctorApp j c k fs) := by
  unfold InductDecl.ctorApp
  rw [containerOf]
  cases d.containerOf j <;>
    simp [litXContainer, litXCtor_name, litX_appN, litX, map_litX_bvarsFrom, litX_liftN, nparams,
      uvars, Function.comp_def]

theorem recNameOf (j : Nat) : (litXBlock d).recNameOf j = d.recNameOf j := by
  simp [InductDecl.recNameOf, norig, typeName]

theorem indicesOf (j : Nat) : (litXBlock d).indicesOf j = (d.indicesOf j).map litX := by
  simp only [InductDecl.indicesOf, types, List.getElem?_map]
  cases d.types[j]? <;> rfl

theorem recFields (fs : List Field) :
    InductDecl.recFields (fs.map litXField) = (InductDecl.recFields fs).map litXRecField := by
  simp only [InductDecl.recFields, List.zipIdx_map, List.filterMap_map, List.map_filterMap]
  congr 1
  funext ⟨⟨_, _, _, k⟩, _⟩
  cases k <;> rfl

theorem fieldsInRet (c : Constructor) :
    InductDecl.fieldsInRet (litXCtor c) = InductDecl.fieldsInRet c := by
  simp only [InductDecl.fieldsInRet, litXCtor, List.zipIdx_map, List.all_map, List.length_map,
    contains_bvar_map_litX]
  rfl

theorem largeElim : (litXBlock d).largeElim = d.largeElim := by
  unfold InductDecl.largeElim
  rw [resultLevel]
  obtain ⟨_, _, _ | ⟨⟨_, _, _, _, _ | ⟨c, _ | ⟨_, _⟩⟩, _⟩, _ | ⟨_, _⟩⟩⟩ := d <;>
    simp [litXBlock, litXType, fieldsInRet]

theorem recUvars : (litXBlock d).recUvars = d.recUvars := by
  simp [InductDecl.recUvars, largeElim, uvars]

theorem blockLevels : (litXBlock d).blockLevels = d.blockLevels := by
  simp [InductDecl.blockLevels, largeElim, uvars]

theorem toRec (e : Expr) : (litXBlock d).toRec (litX e) = litX (d.toRec e) := by
  simp [InductDecl.toRec, blockLevels, litX_instL]

theorem elimSort : (litXBlock d).elimSort = litX d.elimSort := by
  unfold InductDecl.elimSort
  rw [largeElim]
  split <;> rfl

theorem recConst (j : Nat) : (litXBlock d).recConst j = litX (d.recConst j) := by
  simp [InductDecl.recConst, recNameOf, recUvars, litX]

/-- Push the expansion through the constructions. -/
local macro "push_litX" : tactic => `(tactic| simp only [litX_forallTel, litX_lamTel, litX_appN,
  litX_liftN, litX_instL, map_litX_bvarsFrom, map_litX_liftTel, map_litX_indepTel, List.map_map,
  List.map_append, List.map_cons, List.map_nil, List.length_map, List.length_append,
  Function.comp_def, litX, ← typeApp, ← ctorApp, ← toRec, ntypes, nminors, nparams, params,
  elimSort, recConst, typeName, indicesOf, recFields, uvars, recUvars, litXField_type,
  litXField_dom, litXField_level, litXCtor_fields, litXCtor_ret, litXCtor_params, litXCtor_name])

theorem motiveType (j : Nat) : (litXBlock d).motiveType j = litX (d.motiveType j) := by
  simp only [InductDecl.motiveType]
  push_litX

theorem motives : (litXBlock d).motives = d.motives.map litX := by
  have h : (litXBlock d).motiveType = fun j => litX (d.motiveType j) := funext (motiveType d)
  simp only [InductDecl.motives, h]
  push_litX

theorem ihType (nf : Nat) (r : Nat × List Expr × Nat × List Expr) :
    (litXBlock d).ihType nf (litXRecField r) = litX (d.ihType nf r) := by
  obtain ⟨p, xs, j, is⟩ := r
  simp only [litXRecField, InductDecl.ihType]
  push_litX

theorem minorType (j : Nat) (c : Constructor) :
    (litXBlock d).minorType j (litXCtor c) = litX (d.minorType j c) := by
  simp only [InductDecl.minorType, litXCtor_fields, litXCtor_ret]
  push_litX
  simp only [ihType]

theorem minors : (litXBlock d).minors = d.minors.map litX := by
  simp only [InductDecl.minors, ctors, List.map_map, Function.comp_def, minorType]
  push_litX

theorem recType (j : Nat) : (litXBlock d).recType j = litX (d.recType j) := by
  simp only [InductDecl.recType, motives, minors]
  push_litX

end LitXBlock

/-! ## 4. Blocks without `let` and raw projections are lean4lean's after the expansion -/

/-- No `let` and no projection occurs in the term, decided. -/
def noLetProj : Expr → Bool
  | .letE .. | .proj .. => false
  | .app f a | .lam f a | .forallE f a => noLetProj f && noLetProj a
  | _ => true

def fieldNoLetProj (f : Field) : Bool :=
  noLetProj f.dom && noLetProj f.type &&
    match f.kind with
    | .nonrecursive => true
    | .recursive xs _ is => xs.all noLetProj && is.all noLetProj

def ctorNoLetProj (c : Constructor) : Bool :=
  c.params.all noLetProj && c.fields.all fieldNoLetProj && c.ret.all noLetProj

def typeNoLetProj (t : InductiveType) : Bool :=
  noLetProj t.type && t.indices.all noLetProj && t.ctors.all ctorNoLetProj &&
    match t.container with
    | none => true
    | some C => C.args.all noLetProj

/-- **No `let` and no raw projection in any term of the block**, decided: the condition under
which the expanded block is lean4lean's. -/
def blockNoLetProj (d : InductDecl) : Bool := d.params.all noLetProj && d.types.all typeNoLetProj

theorem ofV_eraseV_natUnary : ∀ n, Spec.ofV (natUnary n).eraseV = natUnary n
  | 0 => rfl
  | n + 1 => by
    show Expr.app _ (Spec.ofV (natUnary n).eraseV) = _
    rw [ofV_eraseV_natUnary n]
    rfl

theorem ofV_eraseV_charListUnary (cs : List Char) :
    Spec.ofV (charListUnary cs).eraseV = charListUnary cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show Expr.app (Expr.app (Expr.app _ _) (Expr.app _ (Spec.ofV (natUnary c.toNat).eraseV)))
      (Spec.ofV (charListUnary cs).eraseV) = _
    rw [ofV_eraseV_natUnary, ih]
    rfl

/-- **The expansion of a term without `let` and projections is lean4lean's.** -/
theorem ofV_eraseV_litX : ∀ e : Expr, noLetProj e = true → Spec.ofV (litX e).eraseV = litX e
  | .bvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .app f a, h => by
    simp only [noLetProj, Bool.and_eq_true] at h
    show Expr.app (Spec.ofV (litX f).eraseV) (Spec.ofV (litX a).eraseV) = _
    rw [ofV_eraseV_litX f h.1, ofV_eraseV_litX a h.2]
    rfl
  | .lam A b, h => by
    simp only [noLetProj, Bool.and_eq_true] at h
    show Expr.lam (Spec.ofV (litX A).eraseV) (Spec.ofV (litX b).eraseV) = _
    rw [ofV_eraseV_litX A h.1, ofV_eraseV_litX b h.2]
    rfl
  | .forallE A b, h => by
    simp only [noLetProj, Bool.and_eq_true] at h
    show Expr.forallE (Spec.ofV (litX A).eraseV) (Spec.ofV (litX b).eraseV) = _
    rw [ofV_eraseV_litX A h.1, ofV_eraseV_litX b h.2]
    rfl
  | .lit (.natVal n), _ => ofV_eraseV_natUnary n
  | .lit (.strVal s), _ => by
    show Expr.app _ (Spec.ofV (charListUnary s.toList).eraseV) = _
    rw [ofV_eraseV_charListUnary]
    rfl

theorem ofV_of_noLetProj {e : Expr} (h : noLetProj e = true) : ∃ v, litX e = Spec.ofV v :=
  ⟨_, (ofV_eraseV_litX e h).symm⟩

theorem ofV_eraseV_litXField {f : Field} (h : fieldNoLetProj f = true) :
    Field.ofV (litXField f).eraseV = litXField f := by
  simp only [fieldNoLetProj, Bool.and_eq_true] at h
  obtain ⟨⟨hd, ht⟩, hk⟩ := h
  refine Field.ofV_eraseV (ofV_of_noLetProj hd) (ofV_of_noLetProj ht) ?_
  intro xs j is hkind
  obtain ⟨dom, type, level, kind⟩ := f
  cases kind with
  | nonrecursive => cases hkind
  | recursive xs' j' is' =>
    simp only [litXField, litXKind, FieldKind.recursive.injEq] at hkind
    obtain ⟨rfl, -, rfl⟩ := hkind
    simp only [List.all_eq_true, Bool.and_eq_true] at hk
    refine ⟨fun x hx => ?_, fun e he => ?_⟩
    · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
      exact ofV_of_noLetProj (hk.1 x₀ hx₀)
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      exact ofV_of_noLetProj (hk.2 e₀ he₀)

theorem ofV_eraseV_litXCtor {c : Constructor} (h : ctorNoLetProj c = true) :
    Constructor.ofV (litXCtor c).eraseV = litXCtor c := by
  simp only [ctorNoLetProj, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hp, hf⟩, hr⟩ := h
  refine Constructor.ofV_eraseV (fun e he => ?_) (fun f hf' => ?_) (fun e he => ?_)
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact ofV_of_noLetProj (hp e₀ he₀)
  · obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf'
    exact ofV_eraseV_litXField (hf f₀ hf₀)
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact ofV_of_noLetProj (hr e₀ he₀)

theorem ofV_eraseV_litXType {t : InductiveType} (h : typeNoLetProj t = true) :
    InductiveType.ofV (litXType t).eraseV = litXType t := by
  simp only [typeNoLetProj, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hty, hi⟩, hc⟩, hC⟩ := h
  refine InductiveType.ofV_eraseV (ofV_of_noLetProj hty) (fun e he => ?_) (fun c hc' => ?_)
    (fun C hCe a ha => ?_)
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact ofV_of_noLetProj (hi e₀ he₀)
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
    exact ofV_eraseV_litXCtor (hc c₀ hc₀)
  · cases hct : t.container with
    | none => simp [litXType, hct] at hCe
    | some C₀ =>
      simp only [litXType, hct, Option.map_some, Option.some.injEq] at hCe
      subst hCe
      simp only [hct, List.all_eq_true] at hC
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact ofV_of_noLetProj (hC a₀ ha₀)

/-- **A block without `let` and raw projections is, expanded, the embedding of its erasure.** -/
theorem ofV_eraseV_litXBlock {d : InductDecl} (h : blockNoLetProj d = true) :
    InductDecl.ofV (litXBlock d).eraseV = litXBlock d := by
  simp only [blockNoLetProj, List.all_eq_true, Bool.and_eq_true] at h
  refine InductDecl.ofV_eraseV (fun e he => ?_) (fun t ht => ?_)
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact ofV_of_noLetProj (h.1 e₀ he₀)
  · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact ofV_eraseV_litXType (h.2 t₀ ht₀)

/-! ## 5. The no-junk theorem for the specification's blocks -/

section Transfer

variable {V : Type u} [SetTheory V]

/-- The specification's model read as a model of lean4lean's constants. -/
def SModel.toV (M : SModel V) : VModel V := ⟨M.const⟩

/-- **lean4lean's terms read alike** in the specification's semantics and in lean4lean's. -/
theorem evalS_ofV (M : SModel V) (ns : List Nat) :
    ∀ (e : VExpr) (ρ : List V), M.evalS ns ρ (Spec.ofV e) = M.toV.eval ns ρ e
  | .bvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .app f a, ρ => by
    simp only [Spec.ofV, SModel.evalS, VModel.eval, evalS_ofV M ns f ρ, evalS_ofV M ns a ρ]
  | .lam A b, ρ => by
    simp only [Spec.ofV, SModel.evalS, VModel.eval, evalS_ofV M ns A ρ]
    exact lamV_congr fun x _ => evalS_ofV M ns b (x :: ρ)
  | .forallE A B, ρ => by
    simp only [Spec.ofV, SModel.evalS, VModel.eval, evalS_ofV M ns A ρ]
    exact piV_congr fun x _ => evalS_ofV M ns B (x :: ρ)

/-- The telescope of the specification's types `Δ` at `ρ`, read by `evalS`. -/
noncomputable def teleS (M : SModel V) (ns : List Nat) :
    (Δ : List Expr) → List V → TeleS V Δ.length
  | [], _ => .nil
  | A :: Δ, ρ => .cons (M.evalS ns ρ A) fun x => teleS M ns Δ (x :: ρ)

theorem fitsS_tele_ofV (M : SModel V) (ns : List Nat) :
    ∀ (Δ : List VExpr) (ρ as : List V),
      FitsS (tele M.toV ns Δ ρ) as ↔ FitsS (teleS M ns (Δ.map Spec.ofV) ρ) as
  | [], _, [] | [], _, _ :: _ | _ :: _, _, [] => Iff.rfl
  | A :: Δ, ρ, a :: as => by
    show (a ∈ˢ M.toV.eval ns ρ A ∧ _) ↔ (a ∈ˢ M.evalS ns ρ (Spec.ofV A) ∧ _)
    rw [evalS_ofV, fitsS_tele_ofV M ns Δ (a :: ρ) as]

theorem fitsS_teleS_litX (M : SModel V) (ns : List Nat) :
    ∀ (Δ : List Expr) (ρ as : List V),
      FitsS (teleS M ns (Δ.map litX) ρ) as ↔ FitsS (teleS M ns Δ ρ) as
  | [], _, [] | [], _, _ :: _ | _ :: _, _, [] => Iff.rfl
  | A :: Δ, ρ, a :: as => by
    show (a ∈ˢ M.evalS ns ρ (litX A) ∧ _) ↔ (a ∈ˢ M.evalS ns ρ A ∧ _)
    rw [evalS_litX, fitsS_teleS_litX M ns Δ (a :: ρ) as]

/-- A lean4lean telescope whose embedding is the expansion of the specification's `Δ` fits
exactly what `Δ` does. -/
theorem fitsS_tele_of_ofV (M : SModel V) (ns : List Nat) {Δv : List VExpr} {Δ : List Expr}
    (h : Δv.map Spec.ofV = Δ.map litX) (ρ as : List V) :
    FitsS (tele M.toV ns Δv ρ) as ↔ FitsS (teleS M ns Δ ρ) as := by
  rw [fitsS_tele_ofV, h, fitsS_teleS_litX]

/-- The recursor's level values with the motives in `Prop`, for a block of the specification. -/
def recLevelsS (d : InductDecl) (ns : List Nat) : List Nat :=
  if d.largeElim then 0 :: ns else ns

/-- **A block of the specification read in a model**, at the universe values `ns`, in the
specification's own terms: the interface `BlockInModel` asks of a lean4lean block, through
`evalS` and the specification's constructions. -/
structure SpecBlockInModel (M : SModel V) (ns : List Nat) (d : InductDecl) : Prop where
  rec_mem : ∀ j < d.ntypes,
    M.const (d.recNameOf j) (recLevelsS d ns) ∈ˢ M.evalS (recLevelsS d ns) [] (d.recType j)
  ctor_fits : ∀ {j : Nat} {c : Constructor}, (j, c) ∈ d.ctors →
    ∀ {ps fs : List V}, FitsS (teleS M ns d.params []) ps →
      FitsS (teleS M ns (c.fields.map (·.type)) ps.reverse) fs →
      FitsS (teleS M ns (d.indicesOf j) ps.reverse)
          (c.ret.map (M.evalS ns (fs.reverse ++ ps.reverse))) ∧
        M.evalS ns (fs.reverse ++ ps.reverse)
            (d.ctorApp j c c.fields.length (bvarsFrom 0 c.fields.length)) ∈ˢ
          M.evalS ns (fs.reverse ++ ps.reverse) (d.typeApp j c.fields.length c.ret)

/-- The lean4lean block a block of the specification stands for: its expansion, erased. -/
def specToV (d : InductDecl) : VInductDecl := (litXBlock d).eraseV

section SpecToV

variable {d : InductDecl} (hP : blockNoLetProj d = true)
include hP

theorem ofV_specToV : InductDecl.ofV (specToV d) = litXBlock d := ofV_eraseV_litXBlock hP

theorem specToV_ntypes : (specToV d).ntypes = d.ntypes := by
  rw [← InductDecl.ntypes_ofV, ofV_specToV hP, LitXBlock.ntypes]

theorem specToV_largeElim : (specToV d).largeElim = d.largeElim := by
  rw [← InductDecl.largeElim_ofV, ofV_specToV hP, LitXBlock.largeElim]

theorem specToV_recLevels (ns : List Nat) : recLevels (specToV d) ns = recLevelsS d ns := by
  simp only [recLevels, recLevelsS, specToV_largeElim hP]

theorem specToV_recNameOf (j : Nat) : (specToV d).recNameOf j = d.recNameOf j := by
  rw [← InductDecl.recNameOf_ofV, ofV_specToV hP, LitXBlock.recNameOf]

theorem specToV_recType (j : Nat) : Spec.ofV ((specToV d).recType j) = litX (d.recType j) := by
  rw [← InductDecl.recType_ofV, ofV_specToV hP, LitXBlock.recType]

theorem specToV_params : (specToV d).params.map Spec.ofV = d.params.map litX := by
  rw [← InductDecl.params_ofV, ofV_specToV hP, LitXBlock.params]

theorem specToV_indicesOf (j : Nat) :
    ((specToV d).indicesOf j).map Spec.ofV = (d.indicesOf j).map litX := by
  rw [← InductDecl.indicesOf_ofV, ofV_specToV hP, LitXBlock.indicesOf]

theorem specToV_ctors :
    (specToV d).ctors.map (fun p => (p.1, Constructor.ofV p.2)) =
      d.ctors.map (fun p => (p.1, litXCtor p.2)) := by
  rw [← InductDecl.ctors_ofV, ofV_specToV hP, LitXBlock.ctors]

/-- A constructor of the lean4lean block is the erasure of one of the block's, expanded. -/
theorem specToV_mem_ctors {j : Nat} {c' : VConstructor} (h : (j, c') ∈ (specToV d).ctors) :
    ∃ c, (j, c) ∈ d.ctors ∧ Constructor.ofV c' = litXCtor c := by
  have hm : (j, Constructor.ofV c') ∈ d.ctors.map (fun p => (p.1, litXCtor p.2)) := by
    rw [← specToV_ctors hP]
    exact List.mem_map.mpr ⟨(j, c'), h, rfl⟩
  obtain ⟨⟨j', c⟩, hc, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  exact ⟨c, hc, he.symm⟩

/-- And conversely. -/
theorem mem_ctors_specToV {j : Nat} {c : Constructor} (h : (j, c) ∈ d.ctors) :
    ∃ c', (j, c') ∈ (specToV d).ctors ∧ Constructor.ofV c' = litXCtor c := by
  have hm : (j, litXCtor c) ∈ (specToV d).ctors.map (fun p => (p.1, Constructor.ofV p.2)) := by
    rw [specToV_ctors hP]
    exact List.mem_map.mpr ⟨(j, c), h, rfl⟩
  obtain ⟨⟨j', c'⟩, hc', he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  exact ⟨c', hc', he⟩

theorem specToV_typeApp (j k : Nat) {is : List VExpr} {is' : List Expr}
    (h : is.map Spec.ofV = is'.map litX) :
    Spec.ofV ((specToV d).typeApp j k is) = litX (d.typeApp j k is') := by
  rw [← InductDecl.typeApp_ofV, ofV_specToV hP, h, LitXBlock.typeApp]

theorem specToV_ctorApp (j : Nat) {c' : VConstructor} {c : Constructor}
    (hc : Constructor.ofV c' = litXCtor c) (k n : Nat) :
    Spec.ofV ((specToV d).ctorApp j c' k (VExpr.bvarsFrom 0 n)) =
      litX (d.ctorApp j c k (bvarsFrom 0 n)) := by
  rw [← InductDecl.ctorApp_ofV, ofV_specToV hP, hc, map_ofV_bvarsFrom]
  have h := LitXBlock.ctorApp d j c k (bvarsFrom 0 n)
  rw [map_litX_bvarsFrom] at h
  exact h

end SpecToV

/-- The fields' types and the result indices of a constructor and its lean4lean counterpart. -/
theorem fields_types_ofV {c' : VConstructor} {c : Constructor}
    (hc : Constructor.ofV c' = litXCtor c) :
    (c'.fields.map (·.type)).map Spec.ofV = (c.fields.map (·.type)).map litX := by
  have := congrArg (fun c => c.fields.map (·.type)) hc
  simpa [litXCtor, litXField, Function.comp_def, List.map_map] using this

theorem ret_ofV {c' : VConstructor} {c : Constructor}
    (hc : Constructor.ofV c' = litXCtor c) : c'.ret.map Spec.ofV = c.ret.map litX := by
  have := congrArg Constructor.ret hc
  simpa [litXCtor] using this

theorem fields_length_ofV {c' : VConstructor} {c : Constructor}
    (hc : Constructor.ofV c' = litXCtor c) : c'.fields.length = c.fields.length := by
  have := congrArg (fun c => c.fields.length) hc
  simpa [litXCtor] using this

theorem map_eval_ret (M : SModel V) (ns : List Nat) {c' : VConstructor}
    {c : Constructor} (hc : Constructor.ofV c' = litXCtor c) (σ : List V) :
    c'.ret.map (M.toV.eval ns σ) = c.ret.map (M.evalS ns σ) := by
  have h := congrArg (List.map (M.evalS ns σ)) (ret_ofV hc)
  simp only [List.map_map, Function.comp_def, evalS_ofV, evalS_litX] at h
  exact h

/-- **The interface of a block of the specification gives the interface of its lean4lean
block.** -/
theorem SpecBlockInModel.toV {M : SModel V} {ns : List Nat} {d : InductDecl}
    (hP : blockNoLetProj d = true) (hB : SpecBlockInModel M ns d) :
    BlockInModel M.toV ns (specToV d) where
  rec_mem j hj := by
    have h := hB.rec_mem j (by rw [← specToV_ntypes hP]; exact hj)
    show M.const _ _ ∈ˢ _
    rw [← evalS_ofV, specToV_recType hP, evalS_litX, specToV_recLevels hP, specToV_recNameOf hP]
    exact h
  ctor_fits {j c'} hdc ps fs hps hfs := by
    obtain ⟨c, hc, hcc⟩ := specToV_mem_ctors hP hdc
    have hps' := (fitsS_tele_of_ofV M ns (specToV_params hP) [] ps).mp hps
    have hfs' := (fitsS_tele_of_ofV M ns (fields_types_ofV hcc) ps.reverse fs).mp hfs
    obtain ⟨hidx, hmem⟩ := hB.ctor_fits hc hps' hfs'
    have hfl := fields_length_ofV hcc
    refine ⟨?_, ?_⟩
    · rw [map_eval_ret M ns hcc]
      exact (fitsS_tele_of_ofV M ns (specToV_indicesOf hP j) ps.reverse _).mpr hidx
    · rw [← evalS_ofV, ← evalS_ofV, specToV_ctorApp hP j hcc, specToV_typeApp hP j _ (ret_ofV hcc),
        evalS_litX, evalS_litX, hfl]
      exact hmem

/-- **And back**: the interface of the lean4lean counterpart gives the interface of the
specification's block. -/
theorem SpecBlockInModel.ofV {M : SModel V} {ns : List Nat} {d : InductDecl}
    (hP : blockNoLetProj d = true) (hB : BlockInModel M.toV ns (specToV d)) :
    SpecBlockInModel M ns d where
  rec_mem j hj := by
    have h := hB.rec_mem j (by rw [specToV_ntypes hP]; exact hj)
    rw [specToV_recLevels hP, specToV_recNameOf hP] at h
    rw [← evalS_litX, ← specToV_recType hP, evalS_ofV]
    exact h
  ctor_fits {j c} hdc ps fs hps hfs := by
    obtain ⟨c', hc', hcc⟩ := mem_ctors_specToV hP hdc
    have hps' := (fitsS_tele_of_ofV M ns (specToV_params hP) [] ps).mpr hps
    have hfs' := (fitsS_tele_of_ofV M ns (fields_types_ofV hcc) ps.reverse fs).mpr hfs
    obtain ⟨hidx, hmem⟩ := hB.ctor_fits hc' hps' hfs'
    have hfl := fields_length_ofV hcc
    refine ⟨?_, ?_⟩
    · rw [← map_eval_ret M ns hcc]
      exact (fitsS_tele_of_ofV M ns (specToV_indicesOf hP j) ps.reverse _).mp hidx
    · rw [← evalS_ofV, ← evalS_ofV, specToV_ctorApp hP j hcc,
        specToV_typeApp hP j _ (ret_ofV hcc), evalS_litX, evalS_litX, hfl] at hmem
      exact hmem

/-- **Every value of a type former of a block of the specification is a constructed value**,
for a block without `let` and raw projections read in a model: the one no-junk theorem
(`constructed_of_blockInModel`) through the block's lean4lean counterpart (`specToV`). -/
theorem constructed_of_specBlock {M : SModel V} {ns : List Nat} {d : InductDecl}
    (hP : blockNoLetProj d = true) (hB : SpecBlockInModel M ns d) (hns : ns.length = d.uvars)
    {j : Nat} (hj : j < d.ntypes) {ps : List V} (hps : FitsS (teleS M ns d.params []) ps)
    {is : List V} (his : FitsS (teleS M ns (d.indicesOf j) ps.reverse) is) {x : V}
    (hx : x ∈ˢ M.evalS ns (is.reverse ++ ps.reverse)
      (d.typeApp j is.length (bvarsFrom 0 is.length))) :
    ∃ c fs, (j, c) ∈ d.ctors ∧ FitsS (teleS M ns (c.fields.map (·.type)) ps.reverse) fs ∧
      is = c.ret.map (M.evalS ns (fs.reverse ++ ps.reverse)) ∧
      x = M.evalS ns (fs.reverse ++ ps.reverse)
        (d.ctorApp j c c.fields.length (bvarsFrom 0 c.fields.length)) := by
  have hBV := hB.toV hP
  have hps' := (fitsS_tele_of_ofV M ns (specToV_params hP) [] ps).mpr hps
  have his' := (fitsS_tele_of_ofV M ns (specToV_indicesOf hP j) ps.reverse is).mpr his
  have hx' : x ∈ˢ M.toV.eval ns (is.reverse ++ ps.reverse)
      ((specToV d).typeApp j is.length (VExpr.bvarsFrom 0 is.length)) := by
    rw [← evalS_ofV, specToV_typeApp hP j _ (is' := bvarsFrom 0 is.length)
      (by rw [map_ofV_bvarsFrom, map_litX_bvarsFrom]), evalS_litX]
    exact hx
  obtain ⟨c', fs, hdc, hfs, hret, hxv⟩ :=
    constructed_of_blockInModel hBV hns (by rw [specToV_ntypes hP]; exact hj) hps' his' hx'
  obtain ⟨c, hc, hcc⟩ := specToV_mem_ctors hP hdc
  refine ⟨c, fs, hc, (fitsS_tele_of_ofV M ns (fields_types_ofV hcc) ps.reverse fs).mp hfs, ?_, ?_⟩
  · rw [hret, map_eval_ret M ns hcc]
  · rw [hxv, ← evalS_ofV, specToV_ctorApp hP j hcc, evalS_litX, fields_length_ofV hcc]

end Transfer

end Mettapedia.Languages.Lean.ConLecheModel
