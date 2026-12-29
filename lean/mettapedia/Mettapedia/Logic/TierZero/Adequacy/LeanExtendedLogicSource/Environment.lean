module

public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Closure
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.ExtendedInferences
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Structures

/-!
# What an environment adds to the extended page

The page fixes no constant. An environment adds the inferences of `Added`: levels, constants, unfoldings and
equations as in the core, literals, and four inferences for each structure `S` that it declares:

* the projection `e.i` of an element of `S` has the declared type of field `i`, with the parameters and the projections
  of `e` put in (`Added.field`). If the elements of `S` may be proofs, the field has to be a proposition, and so have
  the earlier fields that the rest of the telescope mentions (`Added.proofField`). What counts is the sort for which the
  declared type of `S` stands: if this type is a definition, then its value is asked for (`StructureDecl.unfolded`);
* a projection of a constructor application is its argument (`Added.constructed`);
* an element of `S` is the constructor applied to its projections (`Added.eta`).

`environment` is their signature. The inferences are closed under renaming (`Added.move`), since a declaration
contributes closed terms only.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource

open Lean (DefinitionSafety Name)
open Lean4Lean (VLevel)
open Mettapedia.GSLT.Compilation
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open Mettapedia.Languages.Lean.Spec
open Mettapedia.TypeTheory.TelescopeJudgment

/-- `e ≡ e' : A`, as on the page. -/
scoped notation:50 e " ≡ " e' " : " A:51 => eqJ e e' A

/-- `e : A` is `e ≡ e : A`. -/
abbrev typed (e A : Expr) : J := e ≡ e : A

/-- **What is asked of the declared type of a structure**, at the levels `ls`: nothing if it is written as a product
over a sort, else that it is equal to `∀ signature, Sort sort`. -/
def StructureDecl.unfolded (S : StructureDecl) (ls : List VLevel) (v : VLevel) : List J :=
  match S.declared.arity? (S.params + S.indices) with
  | some _ => []
  | none => [S.declared.instL ls ≡ (Expr.forallTel S.signature (.sort S.sort)).instL ls : .sort v]

theorem StructureDecl.mem_unfolded {S : StructureDecl} {ls : List VLevel} {v : VLevel} {p : J} :
    p ∈ S.unfolded ls v ↔ S.declared.arity? (S.params + S.indices) = none ∧
      p = (S.declared.instL ls ≡ (Expr.forallTel S.signature (.sort S.sort)).instL ls : .sort v) := by
  unfold StructureDecl.unfolded
  split
  next hidden => simp [hidden]
  next hidden => simp [hidden]

/-- **What the environment `E` with the equations `eqs` adds to the page**: `Added ps j` is an inference from the
premises `ps` to `j`. Levels have at most `U` parameters, `safety` says which constants may be used, and `pg` when the
elements of a structure count as never being proofs. -/
inductive Added (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) (U : ℕ) (safety : DefinitionSafety) :
    List J → J → Prop
  /-- Levels with the same values are equal. -/
  | level {l m : VLevel} : l.WF U → m.WF U → l ≈ m → Added pg E eqs U safety [] (levelJ l m)
  /-- A constant has its declared type, at equal levels. -/
  | constant {c : Name} {ci : ConstInfo} {ls ms : List VLevel} : E.lookup c = some ci → constAllowed safety ci →
      ci.type.ClosedN 0 → ci.type.LevelWF ci.uvars → ls.length = ci.uvars → ms.length = ci.uvars →
        Added pg E eqs U safety (List.zipWith levelJ ls ms) (.const c ls ≡ .const c ms : ci.type.instL ls)
  /-- A defined constant is its value. -/
  | unfolding {c : Name} {ci : ConstInfo} {v : Expr} {ls : List VLevel} : E.lookup c = some ci →
      constAllowed safety ci → ci.deltaValue? = some v → ci.type.ClosedN 0 → v.ClosedN 0 →
      ci.type.LevelWF ci.uvars → v.LevelWF ci.uvars → ls.length = ci.uvars →
        Added pg E eqs U safety (ls.map fun l => levelJ l l) (.const c ls ≡ v.instL ls : ci.type.instL ls)
  /-- An equation holds at all levels. -/
  | equation {q : Equation} {ls : List VLevel} : eqs q → eqAllowed safety q →
      q.lhs.ClosedN 0 → q.rhs.ClosedN 0 → q.type.ClosedN 0 →
      q.lhs.LevelWF q.uvars → q.rhs.LevelWF q.uvars → q.type.LevelWF q.uvars → ls.length = q.uvars →
        Added pg E eqs U safety (ls.map fun l => levelJ l l) (q.lhs.instL ls ≡ q.rhs.instL ls : q.type.instL ls)
  /-- With `Nat` declared, a numeral is `Nat.zero` or `Nat.succ` of the numeral below it. -/
  | natLiteral {n : ℕ} : E.lookup natName = some natInductInfo →
      Added pg E eqs U safety [typed (natLitToConstructor n) (.const natName [])]
        (.lit (.natVal n) ≡ natLitToConstructor n : .const natName [])
  /-- With `String` declared, a string literal is `String.ofList` of its characters. -/
  | strLiteral {s : String} {ci : ConstInfo} : E.lookup stringName = some ci → constAllowed safety ci →
      Added pg E eqs U safety [typed (strLitToConstructor s) (.const stringName [])]
        (.lit (.strVal s) ≡ strLitToConstructor s : .const stringName [])
  /-- **A field** of an element of a structure that is never a proposition: its declared type, with the parameters and
  the projections of the element put in. -/
  | field {S : StructureDecl} {ls : List VLevel} {params indices : List Expr} {e e' : Expr} {i : ℕ} {l v : VLevel} :
      S.DeclaredIn E → S.Stands → S.ctorType.LevelWF S.ctorLevels → i < S.fields → params.length = S.params →
      indices.length = S.indices → ls.length = S.levels → ls.length = S.ctorLevels → (∀ l ∈ ls, l.WF U) →
      projStructNeverProp pg (S.sort.inst ls) →
        Added pg E eqs U safety
          ([typed (S.app ls (params ++ indices)) (.sort (S.sort.inst ls)),
            e ≡ e' : S.app ls (params ++ indices),
            typed (S.fieldType ls params e i) (.sort l)] ++ S.unfolded ls v)
          (.proj S.name i e ≡ .proj S.name i e' : S.fieldType ls params e i)
  /-- **A field that is a proof**, of an element of any structure. The fields before it that a later field mentions have
  to be propositions, too. -/
  | proofField {S : StructureDecl} {ls : List VLevel} {params indices : List Expr} {e e' : Expr} {i : ℕ}
      {l v : VLevel} :
      S.DeclaredIn E → S.Stands → S.ctorType.LevelWF S.ctorLevels → i < S.fields → params.length = S.params →
      indices.length = S.indices → ls.length = S.levels → ls.length = S.ctorLevels → (∀ l ∈ ls, l.WF U) →
      l ≈ .zero →
        Added pg E eqs U safety
          ([typed (S.app ls (params ++ indices)) (.sort (S.sort.inst ls)),
            e ≡ e' : S.app ls (params ++ indices),
            typed (S.fieldType ls params e i) (.sort l)] ++ S.unfolded ls v ++
            (S.mentionedBefore i).map fun k => typed (S.fieldType ls params e k) (.sort .zero))
          (.proj S.name i e ≡ .proj S.name i e' : S.fieldType ls params e i)
  /-- **A projection of a constructor application** is its argument, at each type that both have. The arguments have the
  declared types, with the arguments before them put in. -/
  | constructed {S : StructureDecl} {ls : List VLevel} {args : List Expr} {a A : Expr} {i : ℕ} :
      S.DeclaredIn E → i < S.fields → args.length = S.params + S.fields → args[S.params + i]? = some a →
      ls.length = S.ctorLevels →
        Added pg E eqs U safety
          ([typed (.proj S.name i (S.make ls args)) A, typed a A] ++
            args.mapIdx fun k arg => typed arg (S.argType ls (args.take k)))
          (.proj S.name i (S.make ls args) ≡ a : A)
  /-- **An element is the constructor of its projections**, if the structure has no indices and is not recursive. -/
  | eta {S : StructureDecl} {ls : List VLevel} {params : List Expr} {e : Expr} :
      S.DeclaredIn E → S.indices = 0 → S.recursive = false → params.length = S.params → ls.length = S.levels →
        Added pg E eqs U safety
          [typed e (S.app ls params), typed (S.make ls (params ++ S.projections e S.fields)) (S.app ls params)]
          (e ≡ S.make ls (params ++ S.projections e S.fields) : S.app ls params)

variable {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : ℕ} {safety : DefinitionSafety}

/-! ## The inferences of the environment as a signature -/

theorem act_typed (f : ℕ → ℕ) (e A : Expr) :
    actJ (model Expr) extendedDecls f (typed e A) = typed (renameExpr f e) (renameExpr f A) := rfl

theorem act_equal (f : ℕ → ℕ) (e e' A : Expr) :
    actJ (model Expr) extendedDecls f (e ≡ e' : A) = (renameExpr f e ≡ renameExpr f e' : renameExpr f A) := rfl

theorem act_level (f : ℕ → ℕ) (l m : VLevel) :
    actJ (model Expr) extendedDecls f (levelJ l m) = levelJ l m := rfl

theorem act_levels (f : ℕ → ℕ) (ls : List VLevel) :
    (ls.map fun l => (levelJ l l : J)).map (actJ (model Expr) extendedDecls f) = ls.map fun l => levelJ l l := by
  rw [List.map_map]
  rfl

theorem act_zip (f : ℕ → ℕ) (ls ms : List VLevel) :
    (List.zipWith levelJ ls ms : List J).map (actJ (model Expr) extendedDecls f) = List.zipWith levelJ ls ms := by
  rw [List.map_zipWith]
  rfl

/-- What is asked of the declared type has no variables. -/
theorem act_unfolded (f : ℕ → ℕ) {S : StructureDecl} (declared : S.DeclaredIn E) (stands : S.Stands) (ls : List VLevel)
    (v : VLevel) : (S.unfolded ls v).map (actJ (model Expr) extendedDecls f) = S.unfolded ls v := by
  refine (List.map_congr_left fun p member => ?_).trans (List.map_id _)
  obtain ⟨hidden, rfl⟩ := StructureDecl.mem_unfolded.mp member
  rcases stands.form with written | ⟨-, closed, -⟩
  · rw [written, Expr.arity?_literal stands.length] at hidden
    cases hidden
  · rw [act_equal, renameExpr_closed f (declared.type_closed.instL _), renameExpr_closed f (closed.instL _)]
    rfl

/-- **Renaming the variables of an inference** gives an inference. -/
theorem Added.move (f : ℕ → ℕ) {ps : List J} {j : J} (h : Added pg E eqs U safety ps j) :
    Added pg E eqs U safety (ps.map (actJ (model Expr) extendedDecls f)) (actJ (model Expr) extendedDecls f j) := by
  cases h with
  | level wf wf' same => exact .level wf wf' same
  | constant found allowed closed wf length length' =>
    rw [act_zip, act_equal, renameExpr_closed f (closed.instL _)]
    exact .constant found allowed closed wf length length'
  | unfolding found allowed value closed closed' wf wf' length =>
    rw [act_levels, act_equal, renameExpr_closed f (closed.instL _), renameExpr_closed f (closed'.instL _)]
    exact .unfolding found allowed value closed closed' wf wf' length
  | equation holds allowed closed₁ closed₂ closed₃ wf₁ wf₂ wf₃ length =>
    rw [act_levels, act_equal, renameExpr_closed f (closed₁.instL _), renameExpr_closed f (closed₂.instL _),
      renameExpr_closed f (closed₃.instL _)]
    exact .equation holds allowed closed₁ closed₂ closed₃ wf₁ wf₂ wf₃ length
  | natLiteral found =>
    simp only [List.map_cons, List.map_nil, act_typed, act_equal, renameExpr_closed f (natLitToConstructor_closed _ 0)]
    exact .natLiteral found
  | strLiteral found allowed =>
    simp only [List.map_cons, List.map_nil, act_typed, act_equal, renameExpr_closed f (strLitToConstructor_closed _ 0)]
    exact .strLiteral found allowed
  | field declared stands wf inside hp hi hl hl' wf' never =>
    rw [List.map_append, act_unfolded f declared stands]
    simp only [List.map_cons, List.map_nil, act_typed, act_equal, StructureDecl.rename_app, List.map_append,
      StructureDecl.rename_fieldType f declared hp inside]
    exact .field declared stands wf inside (by simpa using hp) (by simpa using hi) hl hl' wf' never
  | proofField declared stands wf inside hp hi hl hl' wf' zero =>
    rename_i S ls params indices e e' i l v
    have earlier : ((S.mentionedBefore i).map fun k => typed (S.fieldType ls params e k) (.sort .zero)).map
        (actJ (model Expr) extendedDecls f) = (S.mentionedBefore i).map fun k =>
          typed (S.fieldType ls (params.map (renameExpr f)) (renameExpr f e) k) (.sort .zero) := by
      rw [List.map_map]
      refine List.map_congr_left fun k member => ?_
      show typed (renameExpr f _) _ = _
      rw [StructureDecl.rename_fieldType f declared hp ((StructureDecl.mem_mentionedBefore.mp member).1.trans inside)]
      rfl
    rw [List.map_append, List.map_append, act_unfolded f declared stands, earlier]
    simp only [List.map_cons, List.map_nil, act_typed, act_equal, StructureDecl.rename_app, List.map_append,
      StructureDecl.rename_fieldType f declared hp inside]
    exact .proofField declared stands wf inside (by simpa using hp) (by simpa using hi) hl hl' wf' zero
  | constructed declared inside length here hl =>
    rename_i S ls args a A i
    have along : (args.mapIdx fun k arg => typed arg (S.argType ls (args.take k))).map
        (actJ (model Expr) extendedDecls f) = (args.map (renameExpr f)).mapIdx fun k arg =>
          typed arg (S.argType ls ((args.map (renameExpr f)).take k)) := by
      refine List.ext_getElem (by simp) fun k small _ => ?_
      simp only [List.getElem_map, List.getElem_mapIdx, act_typed]
      rw [StructureDecl.rename_argType f declared.closed, List.map_take]
      rw [declared.telescope_length, List.length_take, ← length]
      simp only [List.length_map, List.length_mapIdx] at small
      omega
    rw [List.map_append, along]
    simp only [List.map_cons, List.map_nil, act_typed, act_equal, StructureDecl.rename_make, renameExpr]
    exact .constructed declared inside (by simpa using length) (by rw [List.getElem?_map, here]; rfl) hl
  | eta declared none same hp hl =>
    simp only [List.map_cons, List.map_nil, act_typed, act_equal, StructureDecl.rename_app, StructureDecl.rename_make,
      List.map_append, StructureDecl.rename_projections]
    exact .eta declared none same (by simpa using hp) hl

/-- **The inferences of the environment**, as a signature over the judgments of the page. -/
def environment (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) (U : ℕ) (safety : DefinitionSafety) :
    TSignature contexts (judgments (model Expr) extendedDecls) :=
  ofRelation (Added pg E eqs U safety) fun f => Added.move f

/-- The premises of the environment's inferences in order, for the translated program. -/
def environmentOrder (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) (U : ℕ) (safety : DefinitionSafety) :
    Correctness.TelescopeCalls.Order (environment pg E eqs U safety) := relationOrder fun f => Added.move f

/-- A set of sequents respects the environment exactly when it is closed under its inferences. -/
theorem respects_environment {D : Sequents (model Expr) extendedDecls} : Respects D (environment pg E eqs U safety) ↔
    ∀ n H ps j, Added pg E eqs U safety ps j → (∀ p ∈ ps, D n H p) → D n H j := respects_ofRelation

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource
