module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# Agreement and refusal characterization for `DerivedSigMor`-backed elaboration

Proves one generic catamorphism theorem (`readback_mapTerm_catamorphism` and
`applyErased_catamorphism`) for any `DerivedSigMor` between `aritySignature`s
that preserves binders and collections, and derives from it:

1. `applyErased_replacement_eq` (`@[cbv_eval]`) and `applyErased_ofReplacement_eq`:
   replacement `DerivedSigMor` execution equals `checkPatternArity` followed by
   `specPattern` (head rename plus parameter permutation or collection packing).
2. `applyErased_importArity_eq` (`@[cbv_eval]`) and `applyErased_ident_eq`:
   sort-renaming, import-inclusion, and identity `DerivedSigMor`s act as the
   identity on well-formed patterns and refuse ill-formed ones at formation.
3. `elaborateReplacement_meets_spec` and `elaborateReplacement_refuses_illFormed`:
   every accepted `elaborateReplacement` meets the explicit `ReplacementSpec`
   predicate and every ill-formed declared constructor call is refused.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationAgreement

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Binding (Signature SigMor Ctx Var Term Args MetaArity DerivedSigMor
  ContextualAssignment withMetas MetaOp mapArity mapArities VarMap mapVar liftVarMap castArgsArity)
open Mettapedia.OSLF.Binding.ContextualFamily (signature)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation

/-! ## Generic pattern catamorphism and replacement specification -/

/-- Generic catamorphism over `Pattern` parameterized by its `.apply` action. -/
def patternCata (opAction : String → List Pattern → Pattern) : Pattern → Pattern
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .apply label args => opAction label (args.map (patternCata opAction))
  | .lambda name body => .lambda name (patternCata opAction body)
  | .multiLambda n names body => .multiLambda n names (patternCata opAction body)
  | .subst body repl => .subst (patternCata opAction body) (patternCata opAction repl)
  | .collection kind elems rest => .collection kind (elems.map (patternCata opAction)) rest
decreasing_by all_goals sizeOf_pattern_dec

theorem patternCata_id (p : Pattern) : patternCata Pattern.apply p = p := by
  induction p using Pattern.inductionOn with
  | hbvar _ | hfvar _ => rw [patternCata]
  | happly c xs ih => rw [patternCata]; exact congrArg (Pattern.apply c) (by simpa using List.map_congr_left ih)
  | hlambda _ _ ih => rw [patternCata, ih]
  | hmultiLambda _ _ _ ih => rw [patternCata, ih]
  | hsubst _ _ ihb ihr => rw [patternCata, ihb, ihr]
  | hcollection _ _ _ ih => rw [patternCata]; exact congrArg (fun ys => Pattern.collection _ ys _) (by simpa using List.map_congr_left ih)

/-- The argument list action specified by a `ReplacementPlan`. -/
def planArgAction {old new : GrammarRule} : ReplacementPlan old new → List Pattern → List Pattern
  | .permute _ _ _ _ _ _ _ positions _ _ _, args =>
      positions.map fun p => args[p.val]?.getD (.bvar p.val)
  | .pack kind _ _ _ _ _ _ _, args =>
      [.collection kind args none]

/-- Explicit specification of the recursive pattern rewrite for a `ReplacementPlan`. -/
def specPattern {old new : GrammarRule} (plan : ReplacementPlan old new) : Pattern → Pattern
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .apply label args =>
      let inner := args.map (specPattern plan)
      if label = old.label then .apply new.label (planArgAction plan inner)
      else .apply label inner
  | .lambda name body => .lambda name (specPattern plan body)
  | .multiLambda n names body => .multiLambda n names (specPattern plan body)
  | .subst body repl => .subst (specPattern plan body) (specPattern plan repl)
  | .collection kind elems rest => .collection kind (elems.map (specPattern plan)) rest
decreasing_by all_goals sizeOf_pattern_dec

theorem specPattern_eq_patternCata {old new : GrammarRule} (plan : ReplacementPlan old new) (p : Pattern) :
    specPattern plan p =
      patternCata (fun label inner =>
        if label = old.label then .apply new.label (planArgAction plan inner) else .apply label inner) p := by
  induction p using Pattern.inductionOn with
  | hbvar _ | hfvar _ => rw [specPattern, patternCata]
  | happly c xs ih =>
      rw [specPattern, patternCata, List.map_congr_left ih]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => rw [specPattern, patternCata, ih]
  | hsubst _ _ ihb ihr => rw [specPattern, patternCata, ihb, ihr]
  | hcollection _ _ _ ih => rw [specPattern, patternCata, List.map_congr_left ih]

/-! ## Generic `DerivedSigMor` readback catamorphism -/

theorem natOfUnitVar_mapVar_id : ∀ {Γ : List Unit} (v : Var Γ ()),
    natOfUnitVar (mapVar id () v) = natOfUnitVar v
  | _ :: _, .zero => rfl
  | _ :: _, .succ v => congrArg Nat.succ (natOfUnitVar_mapVar_id v)

theorem natOfUnitVar_liftVarMap {src tgt : List (String × Nat)}
    {Γ : Ctx (aritySignature src)} {Δ : Ctx (aritySignature tgt)}
    (bs : List (aritySignature src).Srt) (ν : VarMap (id : Unit → Unit) Γ Δ)
    (hν : ∀ v : Var Γ (), natOfUnitVar (ν () v) = natOfUnitVar v) :
    ∀ v : Var (bs ++ Γ) (), natOfUnitVar (liftVarMap id ν bs () v) = natOfUnitVar v := by
  induction bs with
  | nil => exact hν
  | cons _ bs ih =>
      intro v
      cases v with
      | zero => rfl
      | succ v' => exact congrArg Nat.succ (ih v')

theorem fill_castTemplateSlots {U : Signature} {V : Type} {d : V → MetaArity U}
    {M N : List (MetaArity U)} (h : M = N) {Δ : Ctx U} {s : U.Srt}
    (xs : Args (signature U d) N Δ) (tmpl : Term (withMetas U M) [] s) :
    DerivedSigMor.fill (DerivedSigMor.slots xs) (DerivedSigMor.relabel d (castTemplateSlots h tmpl)) =
      DerivedSigMor.fill (DerivedSigMor.slots (castArgsArity (T := signature U d) h.symm xs))
        (DerivedSigMor.relabel d tmpl) := by
  subst h; rfl

theorem readbackArgs_castArgsArity {tgt : List (String × Nat)}
    {d : String → MetaArity (aritySignature tgt)} {Γ : Ctx (aritySignature tgt)}
    {as bs : List (MetaArity (aritySignature tgt))} (h : as = bs)
    (xs : Args (signature (aritySignature tgt) d) as Γ) :
    readbackArgs (castArgsArity (T := signature (aritySignature tgt) d) h xs) = readbackArgs xs := by
  subst h; rfl

theorem readback_fill_strictTemplate {tgt : List (String × Nat)}
    {d : String → MetaArity (aritySignature tgt)} {Δ : Ctx (aritySignature tgt)}
    (op : ArityOp tgt)
    (xs : Args (signature (aritySignature tgt) d)
      (mapArities id ((aritySignature tgt).arity (s := ()) op)) Δ) :
    readbackTerm (DerivedSigMor.fill (DerivedSigMor.slots xs)
      (DerivedSigMor.relabel d (strictTemplate (U := aritySignature tgt) (s := ()) op))) =
      readbackTerm (Term.op (S := signature (aritySignature tgt) d) (s := ()) (.inl op)
        (castArgsArity (T := signature (aritySignature tgt) d) (mapArities_id_eq _) xs)) := by
  unfold strictTemplate
  rw [fill_castTemplateSlots (U := aritySignature tgt) (s := ())]
  change readbackTerm (Term.op (S := signature (aritySignature tgt) d) (s := ()) (.inl op)
    (DerivedSigMor.fillArgs _ (DerivedSigMor.relabelArgs d
      (DerivedSigMor.genericArgs (U := aritySignature tgt) ((aritySignature tgt).arity (s := ()) op))))) = _
  rw [DerivedSigMor.fillArgs_genericArgs]

def opReadback {tgt : List (String × Nat)} : ArityOp tgt → List Pattern → Pattern
  | .apply label _ _, args => .apply label args
  | .lambda name, args => .lambda name (args[0]?.getD (.bvar 0))
  | .multiLambda n names, args => .multiLambda n names (args[0]?.getD (.bvar 0))
  | .subst, args => .subst (args[0]?.getD (.bvar 0)) (args[1]?.getD (.bvar 0))
  | .collection k _ rest, args => .collection k args rest

theorem readback_op_unit {tgt : List (String × Nat)}
    {d : String → MetaArity (aritySignature tgt)} {Δ : Ctx (aritySignature tgt)}
    {as : List (MetaArity (aritySignature tgt))} :
    ∀ (op : ArityOp tgt) (h : as = (aritySignature tgt).arity (s := ()) op)
      (xs : Args (signature (aritySignature tgt) d) as Δ),
      readbackTerm (Term.op (S := signature (aritySignature tgt) d) (s := ()) (.inl op)
        (castArgsArity (T := signature (aritySignature tgt) d) h xs)) =
        opReadback op (readbackArgs xs)
  | .apply _ _ _, h, xs => by subst h; rfl
  | .lambda _, h, xs => by
      subst h
      match xs with
      | .cons _ .nil => rfl
  | .multiLambda _ _, h, xs => by
      subst h
      match xs with
      | .cons _ .nil => rfl
  | .subst, h, xs => by
      subst h
      match xs with
      | .cons _ (.cons _ .nil) => rfl
  | .collection _ _ _, h, xs => by subst h; rfl

theorem readback_fill_strict_op {tgt : List (String × Nat)}
    {d : String → MetaArity (aritySignature tgt)} {Δ : Ctx (aritySignature tgt)}
    (op : ArityOp tgt)
    (xs : Args (signature (aritySignature tgt) d)
      (mapArities id ((aritySignature tgt).arity (s := ()) op)) Δ) :
    readbackTerm (DerivedSigMor.fill (DerivedSigMor.slots xs)
      (DerivedSigMor.relabel d (strictTemplate (U := aritySignature tgt) (s := ()) op))) =
      opReadback op (readbackArgs xs) :=
  (readback_fill_strictTemplate op xs).trans (readback_op_unit op (mapArities_id_eq _) xs)

/-- Core-form preservation condition for an identity-sort `DerivedSigMor` on `aritySignature`s:
preserves `.lambda`, `.multiLambda`, `.subst`, and `.collection` (satisfied by every
`ArityCatamorphism` and every binder-introducing derived morphism preserving core forms). -/
structure PreservesCoreForms {src tgt : List (String × Nat)}
    (F : DerivedSigMor (aritySignature src) (aritySignature tgt)) : Prop where
  sort_id : F.sortMap = id
  on_lambda : ∀ {Δ name}
      (xs : Args (signature (aritySignature tgt) (F.mapDeclaration (fvarDecl src)))
        (mapArities F.sortMap ((aritySignature src).arity (s := ()) (.lambda name))) Δ),
      readbackTerm (DerivedSigMor.fill (DerivedSigMor.slots xs)
        (DerivedSigMor.relabel (F.mapDeclaration (fvarDecl src)) (F.template (sort := ()) (.lambda name)))) =
        .lambda name ((readbackArgs xs)[0]?.getD (.bvar 0))
  on_multiLambda : ∀ {Δ n names}
      (xs : Args (signature (aritySignature tgt) (F.mapDeclaration (fvarDecl src)))
        (mapArities F.sortMap ((aritySignature src).arity (s := ()) (.multiLambda n names))) Δ),
      readbackTerm (DerivedSigMor.fill (DerivedSigMor.slots xs)
        (DerivedSigMor.relabel (F.mapDeclaration (fvarDecl src)) (F.template (sort := ()) (.multiLambda n names)))) =
        .multiLambda n names ((readbackArgs xs)[0]?.getD (.bvar 0))
  on_subst : ∀ {Δ}
      (xs : Args (signature (aritySignature tgt) (F.mapDeclaration (fvarDecl src)))
        (mapArities F.sortMap ((aritySignature src).arity (s := ()) .subst)) Δ),
      readbackTerm (DerivedSigMor.fill (DerivedSigMor.slots xs)
        (DerivedSigMor.relabel (F.mapDeclaration (fvarDecl src)) (F.template (sort := ()) .subst))) =
        .subst ((readbackArgs xs)[0]?.getD (.bvar 0)) ((readbackArgs xs)[1]?.getD (.bvar 0))
  on_collection : ∀ {Δ k count rest}
      (xs : Args (signature (aritySignature tgt) (F.mapDeclaration (fvarDecl src)))
        (mapArities F.sortMap ((aritySignature src).arity (s := ()) (.collection k count rest))) Δ),
      readbackTerm (DerivedSigMor.fill (DerivedSigMor.slots xs)
        (DerivedSigMor.relabel (F.mapDeclaration (fvarDecl src)) (F.template (sort := ()) (.collection k count rest)))) =
        .collection k (readbackArgs xs) rest

/-- Readback condition for any identity-sort `DerivedSigMor` on `aritySignature`s:
extends `PreservesCoreForms` with an `.apply` action `opAction`. -/
structure ArityCatamorphism {src tgt : List (String × Nat)}
    (F : DerivedSigMor (aritySignature src) (aritySignature tgt))
    (opAction : String → List Pattern → Pattern) : Prop extends PreservesCoreForms F where
  on_apply : ∀ {Δ : Ctx (aritySignature tgt)} {label n ok}
      (xs : Args (signature (aritySignature tgt) (F.mapDeclaration (fvarDecl src)))
        (mapArities F.sortMap ((aritySignature src).arity (s := ()) (.apply label n ok))) Δ),
      readbackTerm (DerivedSigMor.fill (DerivedSigMor.slots xs)
        (DerivedSigMor.relabel (F.mapDeclaration (fvarDecl src)) (F.template (sort := ()) (.apply label n ok)))) =
        opAction label (readbackArgs xs)

mutual
/-- **One Generic Catamorphism Theorem**: any `DerivedSigMor` satisfying `ArityCatamorphism F opAction`
acts on formed terms as `patternCata opAction` after readback. Covers replacement, sort renaming,
import inclusion, identity, derived operations, and quotients uniformly. -/
theorem readback_mapTerm_catamorphism {src tgt : List (String × Nat)}
    {F : DerivedSigMor (aritySignature src) (aritySignature tgt)}
    {opAction : String → List Pattern → Pattern}
    (hCata : ArityCatamorphism F opAction) :
    ∀ {Γ : Ctx (aritySignature src)} {Δ : Ctx (aritySignature tgt)}
      (ν : VarMap F.sortMap Γ Δ)
      (_ : ∀ v : Var Γ (), natOfUnitVar (ν () v) = natOfUnitVar v)
      {s : (aritySignature src).Srt}
      (t : Term (signature (aritySignature src) (fvarDecl src)) Γ s),
      readbackTerm (F.mapTerm (fvarDecl src) ν t) = patternCata opAction (readbackTerm t)
  | _, _, ν, hν, (), .var v => by
      simp only [DerivedSigMor.mapTerm, readbackTerm, patternCata]
      exact congrArg Pattern.bvar (hν v)
  | _, _, _, _, (), .op (.inr (.mk _)) args => by
      cases args
      simp only [DerivedSigMor.mapTerm, DerivedSigMor.mapArgs, castArgsArity, readbackTerm]
      rw [patternCata]
  | _, _, ν, hν, (), .op (.inl (.apply label n ok)) args => by
      have ih := readback_mapArgs_catamorphism hCata ν hν args
      change readbackTerm (DerivedSigMor.fill (DerivedSigMor.slots (F.mapArgs (fvarDecl src) ν args))
        (DerivedSigMor.relabel (F.mapDeclaration (fvarDecl src)) (F.template (sort := ()) (.apply label n ok)))) =
        patternCata opAction (.apply label (readbackArgs args))
      rw [hCata.on_apply, ih, patternCata]
  | _, _, ν, hν, (), .op (.inl (.lambda name)) (.cons head .nil) => by
      have ih := readback_mapArgs_catamorphism hCata ν hν (.cons head .nil)
      exact (hCata.on_lambda (F.mapArgs (fvarDecl src) ν (.cons head .nil))).trans
        ((congrArg (fun a => Pattern.lambda name (a[0]?.getD (.bvar 0))) ih).trans
          (by change Pattern.lambda name (patternCata opAction (readbackTerm head)) =
                patternCata opAction (.lambda name (readbackTerm head))
              rw [patternCata]))
  | _, _, ν, hν, (), .op (.inl (.multiLambda n names)) (.cons head .nil) => by
      have ih := readback_mapArgs_catamorphism hCata ν hν (.cons head .nil)
      exact (hCata.on_multiLambda (F.mapArgs (fvarDecl src) ν (.cons head .nil))).trans
        ((congrArg (fun a => Pattern.multiLambda n names (a[0]?.getD (.bvar 0))) ih).trans
          (by change Pattern.multiLambda n names (patternCata opAction (readbackTerm head)) =
                patternCata opAction (.multiLambda n names (readbackTerm head))
              rw [patternCata]))
  | _, _, ν, hν, (), .op (.inl .subst) (.cons body (.cons repl .nil)) => by
      have ih := readback_mapArgs_catamorphism hCata ν hν (.cons body (.cons repl .nil))
      exact (hCata.on_subst (F.mapArgs (fvarDecl src) ν (.cons body (.cons repl .nil)))).trans
        ((congrArg (fun a => Pattern.subst (a[0]?.getD (.bvar 0)) (a[1]?.getD (.bvar 0))) ih).trans
          (by change Pattern.subst (patternCata opAction (readbackTerm body)) (patternCata opAction (readbackTerm repl)) =
                patternCata opAction (.subst (readbackTerm body) (readbackTerm repl))
              rw [patternCata]))
  | _, _, ν, hν, (), .op (.inl (.collection kind count rest)) args => by
      have ih := readback_mapArgs_catamorphism hCata ν hν args
      change readbackTerm (DerivedSigMor.fill (DerivedSigMor.slots (F.mapArgs (fvarDecl src) ν args))
        (DerivedSigMor.relabel (F.mapDeclaration (fvarDecl src)) (F.template (sort := ()) (.collection kind count rest)))) =
        patternCata opAction (.collection kind (readbackArgs args) rest)
      rw [hCata.on_collection, ih, patternCata]

theorem readback_mapArgs_catamorphism {src tgt : List (String × Nat)}
    {F : DerivedSigMor (aritySignature src) (aritySignature tgt)}
    {opAction : String → List Pattern → Pattern}
    (hCata : ArityCatamorphism F opAction) :
    ∀ {as : List (MetaArity (aritySignature src))}
      {Γ : Ctx (aritySignature src)} {Δ : Ctx (aritySignature tgt)}
      (ν : VarMap F.sortMap Γ Δ)
      (_ : ∀ v : Var Γ (), natOfUnitVar (ν () v) = natOfUnitVar v)
      (ts : Args (signature (aritySignature src) (fvarDecl src)) as Γ),
      readbackArgs (F.mapArgs (fvarDecl src) ν ts) = (readbackArgs ts).map (patternCata opAction)
  | [], _, _, _, _, .nil => rfl
  | (bs, _) :: _, _, _, ν, hν, .cons head tail => by
      have hSort : F.sortMap = id := hCata.sort_id
      have hLift : ∀ v : Var (bs ++ _) (), natOfUnitVar (liftVarMap F.sortMap ν bs () v) = natOfUnitVar v := by
        cases hSort; exact natOfUnitVar_liftVarMap bs ν hν
      exact congrArg₂ List.cons
        (readback_mapTerm_catamorphism hCata (liftVarMap F.sortMap ν bs) hLift head)
        (readback_mapArgs_catamorphism hCata ν hν tail)
end

/-- **Unconditional `applyErased` Catamorphism Law**: for any `F` satisfying `ArityCatamorphism F opAction`,
`applyErased F p` equals `checkPatternArity src p` followed by `patternCata opAction p` (covering both
exact formation errors and accepted outputs). -/
theorem applyErased_catamorphism {src tgt : List (String × Nat)}
    {F : DerivedSigMor (aritySignature src) (aritySignature tgt)}
    {opAction : String → List Pattern → Pattern}
    (hCata : ArityCatamorphism F opAction) (p : Pattern) :
    applyErased F p =
      match checkPatternArity src p with
      | .error e => .error e
      | .ok () => .ok (patternCata opAction p) := by
  have hMap := formPattern_exceptUnit src (maxBVarDepth p) p (Nat.le_refl _)
  unfold applyErased
  simp only [bind, Except.bind, pure, Except.pure]
  cases hf : formPattern src (maxBVarDepth p) p (Nat.le_refl _) with
  | error e => rw [hf] at hMap; rw [← hMap]; rfl
  | ok t =>
      rw [hf] at hMap; rw [← hMap]; simp only [exceptUnit]
      have hSort : F.sortMap = id := hCata.sort_id
      have hν : ∀ v : Var (List.replicate (maxBVarDepth p) ()) (),
          natOfUnitVar (mapVar F.sortMap () v) = natOfUnitVar v := by
        cases hSort; exact natOfUnitVar_mapVar_id
      have hRead := readback_formPattern src (maxBVarDepth p) p (Nat.le_refl _) t hf
      have hRun := readback_mapTerm_catamorphism hCata (mapVar F.sortMap) hν t
      exact congrArg Except.ok (hRun.trans (congrArg (patternCata opAction) hRead))

/-! ## Instantiations: replacement, import/rename, and identity -/

private theorem readback_bind_joinSub_empty {tgt : List (String × Nat)}
    {d : String → MetaArity (aritySignature tgt)} {Γ : Ctx (aritySignature tgt)}
    {bs : Ctx (aritySignature tgt)} (hbs : bs = []) {s : (aritySignature tgt).Srt}
    (xs : Args (signature (aritySignature tgt) d) (bs.map fun b => ([], b)) Γ)
    (t : Term (signature (aritySignature tgt) d) (bs ++ Γ) s) :
    readbackTerm (Mettapedia.OSLF.Binding.bind (ContextualAssignment.joinSub
      (Mettapedia.OSLF.Binding.argsToSub xs) (fun _ v => Term.var v)) t) =
      readbackTerm t := by
  subst hbs
  have hSub : ContextualAssignment.joinSub (S := signature (aritySignature tgt) d)
      (Mettapedia.OSLF.Binding.argsToSub xs) (fun _ v => Term.var v) =
      fun _ v => Term.var v := by funext _ v; rfl
  rw [hSub, Mettapedia.OSLF.Binding.bind_id]

private theorem readback_fill_unitSlot {tgt : List (String × Nat)}
    {d : String → MetaArity (aritySignature tgt)} {n : Nat} {Γ : Ctx (aritySignature tgt)}
    (xs : Args (signature (aritySignature tgt) d) (List.replicate n ([], ())) Γ) (i : Fin n) :
    readbackTerm (DerivedSigMor.fill (DerivedSigMor.slots xs)
      (DerivedSigMor.relabel d (unitSlot (declared := tgt) i))) =
      readbackTerm (DerivedSigMor.slots xs ⟨i.val, by simp⟩) := by
  simp only [DerivedSigMor.fill, unitSlot, metaSlotTerm, castTermSort, DerivedSigMor.relabel,
    ContextualAssignment.instantiate, ContextualAssignment.apply]
  have hbs : ((List.replicate n (([], ()) : MetaArity (aritySignature tgt))).get ⟨i.val, by simp⟩).1 = [] := by
    simp [List.get_eq_getElem]
  exact readback_bind_joinSub_empty hbs _ (DerivedSigMor.slots xs ⟨i.val, by simp⟩)

private theorem readbackFlat_slots {tgt : List (String × Nat)}
    {d : String → MetaArity (aritySignature tgt)} {Γ : Ctx (aritySignature tgt)} :
    ∀ {n : Nat} (xs : Args (signature (aritySignature tgt) d) (List.replicate n ([], ())) Γ) (i : Fin n),
      (readbackArgs xs)[i.val]? = some (readbackTerm (DerivedSigMor.slots xs ⟨i.val, by simp⟩))
  | 0, .nil, i => Fin.elim0 i
  | _ + 1, .cons _ _, ⟨0, _⟩ => rfl
  | _ + 1, .cons _ tail, ⟨k + 1, hk⟩ =>
      readbackFlat_slots tail ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem readbackArgs_fill_unitSlotArgs {tgt : List (String × Nat)}
    {d : String → MetaArity (aritySignature tgt)} {Γ : Ctx (aritySignature tgt)}
    {n : Nat} (xs : Args (signature (aritySignature tgt) d) (List.replicate n ([], ())) Γ) :
    ∀ (indices : List (Fin n)),
      readbackArgs (DerivedSigMor.fillArgs (DerivedSigMor.slots xs)
        (DerivedSigMor.relabelArgs d (unitSlotArgs (declared := tgt) indices))) =
        indices.map fun p => (readbackArgs xs)[p.val]?.getD (.bvar p.val)
  | [] => rfl
  | i :: is => by
      change readbackTerm (DerivedSigMor.fill (DerivedSigMor.slots xs)
          (DerivedSigMor.relabel d (unitSlot (declared := tgt) i))) ::
        readbackArgs (DerivedSigMor.fillArgs (DerivedSigMor.slots xs)
          (DerivedSigMor.relabelArgs d (unitSlotArgs (declared := tgt) is))) = _
      rw [readback_fill_unitSlot, readbackArgs_fill_unitSlotArgs xs is]
      simp [readbackFlat_slots xs i]

private theorem readbackArgs_fill_cast_unitSlotArgs {tgt : List (String × Nat)}
    {d : String → MetaArity (aritySignature tgt)} {Γ : Ctx (aritySignature tgt)}
    {n : Nat} {bs : List (MetaArity (aritySignature tgt))}
    (xs : Args (signature (aritySignature tgt) d) (List.replicate n ([], ())) Γ)
    (indices : List (Fin n))
    (hEq : List.replicate indices.length (([], ()) : MetaArity (aritySignature tgt)) = bs) :
    readbackArgs (DerivedSigMor.fillArgs (DerivedSigMor.slots xs)
      (DerivedSigMor.relabelArgs d (castArgsArity
        (T := withMetas (aritySignature tgt) (List.replicate n ([], ()))) hEq (unitSlotArgs indices)))) =
      indices.map fun p => (readbackArgs xs)[p.val]?.getD (.bvar p.val) := by
  subst hEq
  exact readbackArgs_fill_unitSlotArgs xs indices

private theorem arityCatamorphism_replacement (rules : List GrammarRule) (old new : GrammarRule)
    (plan : ReplacementPlan old new)
    (hPresent : (old.label, old.params.length) ∈ declaredArities rules)
    (hFresh : ∀ r ∈ rules, r.label = new.label → r.label = old.label) :
    ArityCatamorphism (replacementErasedMor rules old new plan hPresent hFresh)
      (fun label inner =>
        if label = old.label then .apply new.label (planArgAction plan inner) else .apply label inner) where
  sort_id := rfl
  on_apply := by
    intro Δ label n ok xs
    change readbackTerm (DerivedSigMor.fill (DerivedSigMor.slots xs)
      (DerivedSigMor.relabel _ (replacementErasedOpTemplate rules old new plan hPresent hFresh (.apply label n ok)))) = _
    unfold replacementErasedOpTemplate
    by_cases hLbl : label = old.label
    · simp only [hLbl, ↓reduceDIte, ↓reduceIte]
      refine (congrArg readbackTerm (fill_castTemplateSlots
        (U := aritySignature (declaredArities (replaceRules rules old new)))
        (M := List.replicate old.params.length ([], ())) (s := ()) _ xs _)).trans ?_
      generalize hYs : castArgsArity _ xs = ys
      have hYsRead : readbackArgs ys = readbackArgs xs := by rw [← hYs, readbackArgs_castArgsArity]
      cases plan with
      | permute oldSlots newSlots hOld hNew hCat hNamed hBare positions hLen hPos hSorts =>
          unfold replacementErasedTemplate
          exact congrArg (Pattern.apply new.label)
            ((readbackArgs_fill_cast_unitSlotArgs ys _ _).trans (by rw [hYsRead, List.map_map]; rfl))
      | pack kind elem pName hCat hNotNamed hElem hOld hNew =>
          unfold replacementErasedTemplate
          refine (congrArg readbackTerm (fill_castTemplateSlots
            (U := aritySignature (declaredArities (replaceRules rules old new)))
            (M := List.replicate 2 ([], ())) (s := ()) _ ys _)).trans ?_
          generalize hZs : castArgsArity _ ys = zs
          have hZsRead : readbackArgs zs = readbackArgs xs := by rw [← hZs, readbackArgs_castArgsArity, hYsRead]
          match zs with
          | .cons z0 (.cons z1 .nil) =>
              have h0 := readback_fill_unitSlot (n := 2) (Args.cons z0 (Args.cons z1 .nil)) ⟨0, by decide⟩
              have h1 := readback_fill_unitSlot (n := 2) (Args.cons z0 (Args.cons z1 .nil)) ⟨1, by decide⟩
              change Pattern.apply new.label [.collection kind
                [readbackTerm (DerivedSigMor.fill (DerivedSigMor.slots (Args.cons z0 (Args.cons z1 .nil)))
                   (DerivedSigMor.relabel _ (unitSlot (declared := declaredArities (replaceRules rules old new)) (n := 2) ⟨0, by decide⟩))),
                 readbackTerm (DerivedSigMor.fill (DerivedSigMor.slots (Args.cons z0 (Args.cons z1 .nil)))
                   (DerivedSigMor.relabel _ (unitSlot (declared := declaredArities (replaceRules rules old new)) (n := 2) ⟨1, by decide⟩)))] none] = _
              rw [h0, h1, ← hZsRead]; rfl
    · simp only [hLbl, ↓reduceDIte, ↓reduceIte]
      exact readback_fill_strict_op (.apply label n _) xs
  on_lambda := fun {Δ name} xs => readback_fill_strict_op (.lambda name) xs
  on_multiLambda := fun {Δ n names} xs => readback_fill_strict_op (.multiLambda n names) xs
  on_subst := fun xs => readback_fill_strict_op .subst xs
  on_collection := fun {Δ k count rest} xs => readback_fill_strict_op (.collection k count rest) xs

private theorem readback_op_congr {tgt : List (String × Nat)}
    {d : String → MetaArity (aritySignature tgt)} {Δ : Ctx (aritySignature tgt)}
    {as : List (MetaArity (aritySignature tgt))} {op₁ op₂ : ArityOp tgt}
    (hop : op₁ = op₂) (h₁ : as = (aritySignature tgt).arity (s := ()) op₁)
    (xs : Args (signature (aritySignature tgt) d) as Δ) :
    readbackTerm (Term.op (S := signature (aritySignature tgt) d) (s := ()) (.inl op₁)
      (castArgsArity (T := signature (aritySignature tgt) d) h₁ xs)) =
      readbackTerm (Term.op (S := signature (aritySignature tgt) d) (s := ()) (.inl op₂)
        (castArgsArity (T := signature (aritySignature tgt) d) (hop ▸ h₁) xs)) := by
  subst hop; rfl

private theorem arityCatamorphism_strict {src tgt : List (String × Nat)}
    (G : SigMor (aritySignature src) (aritySignature tgt))
    (hSort : G.sortMap = id)
    (hApply : ∀ label n ok, ∃ ok', G.opMap (s := ()) (.apply label n ok) = .apply label n ok')
    (hLam : ∀ name, G.opMap (s := ()) (.lambda name) = .lambda name)
    (hMLam : ∀ n names, G.opMap (s := ()) (.multiLambda n names) = .multiLambda n names)
    (hSubst : G.opMap (s := ()) .subst = .subst)
    (hColl : ∀ k count rest, G.opMap (s := ()) (.collection k count rest) = .collection k count rest) :
    ArityCatamorphism G.toDerived Pattern.apply := by
  have hStep : ∀ {Δ} (op : ArityOp src)
      (xs : Args (signature (aritySignature tgt) (G.toDerived.mapDeclaration (fvarDecl src)))
        (mapArities G.toDerived.sortMap ((aritySignature src).arity (s := ()) op)) Δ),
      readbackTerm (DerivedSigMor.fill (DerivedSigMor.slots xs)
        (DerivedSigMor.relabel (G.toDerived.mapDeclaration (fvarDecl src)) (G.toDerived.template (sort := ()) op))) =
        readbackTerm (Term.op (S := signature (aritySignature tgt) (G.toDerived.mapDeclaration (fvarDecl src)))
          (s := ()) (.inl (G.opMap (s := ()) op))
          (castArgsArity (T := signature (aritySignature tgt) (G.toDerived.mapDeclaration (fvarDecl src)))
            (G.carriesArity (s := ()) op).symm xs)) := by
    intro Δ op xs
    have hFill : DerivedSigMor.fillArgs (DerivedSigMor.slots xs)
        (DerivedSigMor.relabelArgs (G.toDerived.mapDeclaration (fvarDecl src))
          (castArgsArity (T := withMetas (aritySignature tgt) (mapArities G.sortMap ((aritySignature src).arity (s := ()) op)))
            (G.carriesArity (s := ()) op).symm
            (DerivedSigMor.genericArgs (U := aritySignature tgt) (mapArities G.sortMap ((aritySignature src).arity (s := ()) op))))) =
        castArgsArity (T := signature (aritySignature tgt) (G.toDerived.mapDeclaration (fvarDecl src)))
          (G.carriesArity (s := ()) op).symm xs := by
      rw [DerivedSigMor.relabelArgs_castArgsArity, DerivedSigMor.fillArgs_castArgsArity]
      exact congrArg (castArgsArity (T := signature (aritySignature tgt) (G.toDerived.mapDeclaration (fvarDecl src)))
        (G.carriesArity (s := ()) op).symm) (DerivedSigMor.fillArgs_genericArgs (G.toDerived.mapDeclaration (fvarDecl src)) xs)
    exact congrArg (fun a => readbackTerm (Term.op (S := signature (aritySignature tgt)
      (G.toDerived.mapDeclaration (fvarDecl src))) (s := ()) (.inl (G.opMap (s := ()) op)) a)) hFill
  refine
    { sort_id := hSort
      on_lambda := fun {_ name} xs =>
        (hStep (.lambda name) xs).trans
          ((readback_op_congr (hLam name) _ xs).trans (readback_op_unit (.lambda name) _ xs))
      on_multiLambda := fun {_ n names} xs =>
        (hStep (.multiLambda n names) xs).trans
          ((readback_op_congr (hMLam n names) _ xs).trans (readback_op_unit (.multiLambda n names) _ xs))
      on_subst := fun {_} xs =>
        (hStep .subst xs).trans
          ((readback_op_congr hSubst _ xs).trans (readback_op_unit .subst _ xs))
      on_collection := fun {_ k count rest} xs =>
        (hStep (.collection k count rest) xs).trans
          ((readback_op_congr (hColl k count rest) _ xs).trans (readback_op_unit (.collection k count rest) _ xs))
      on_apply := fun {_ label n ok} xs => by
        obtain ⟨ok', hEq⟩ := hApply label n ok
        exact (hStep (.apply label n ok) xs).trans
          ((readback_op_congr hEq _ xs).trans (readback_op_unit (.apply label n ok') _ xs)) }

attribute [cbv_opaque] replacementErasedMor importArityDerived

/-- **Kernel-verified `cbv` deforestation law for `replacementErasedMor`**:
proves unconditionally (covering both acceptance and exact formation errors)
that `applyErased (replacementErasedMor ...)` equals `checkPatternArity`
followed by `specPattern`. -/
@[cbv_eval] theorem applyErased_replacement_eq (rules : List GrammarRule) (old new : GrammarRule)
    (plan : ReplacementPlan old new)
    (hPresent : (old.label, old.params.length) ∈ declaredArities rules)
    (hFresh : ∀ r ∈ rules, r.label = new.label → r.label = old.label)
    (p : Pattern) :
    applyErased (replacementErasedMor rules old new plan hPresent hFresh) p =
      match checkPatternArity (replacementSourceArities rules old new) p with
      | .error e => .error e
      | .ok () => .ok (specPattern plan p) := by
  rw [applyErased_catamorphism (arityCatamorphism_replacement rules old new plan hPresent hFresh) p,
    specPattern_eq_patternCata]

/-- **Pattern-level Agreement Theorem**: for every arity-well-formed pattern `p`,
applying `replacementErasedMor` through `DerivedSigMor` produces `specPattern plan p`. -/
theorem applyErased_ofReplacement_eq (rules : List GrammarRule) (old new : GrammarRule)
    (plan : ReplacementPlan old new)
    (hPresent : (old.label, old.params.length) ∈ declaredArities rules)
    (hFresh : ∀ r ∈ rules, r.label = new.label → r.label = old.label)
    (p : Pattern) (wf : ArityWellFormed (replacementSourceArities rules old new) p) :
    applyErased (replacementErasedMor rules old new plan hPresent hFresh) p =
      .ok (specPattern plan p) := by
  rw [applyErased_replacement_eq]
  have hOk := (checkPatternArity_isOk_iff _ p).mpr wf
  cases hc : checkPatternArity (replacementSourceArities rules old new) p with
  | error _ => rw [hc] at hOk; simp [Except.isOk, Except.toBool] at hOk
  | ok u => cases u; rfl

theorem applyErased_ofReplacement_refuses_iff (rules : List GrammarRule) (old new : GrammarRule)
    (plan : ReplacementPlan old new)
    (hPresent : (old.label, old.params.length) ∈ declaredArities rules)
    (hFresh : ∀ r ∈ rules, r.label = new.label → r.label = old.label)
    (p : Pattern) :
    (applyErased (replacementErasedMor rules old new plan hPresent hFresh) p).isOk = true ↔
      ArityWellFormed (replacementSourceArities rules old new) p :=
  applyErased_isOk_iff _ p

/-- **Kernel-verified `cbv` deforestation law for `importArityDerived`**
(used by `elaborateExport` sort renaming and import inclusions). -/
@[cbv_eval] theorem applyErased_importArity_eq (src tgt : List (String × Nat))
    (hSub : ∀ p, p ∈ tgt → p ∈ src) (p : Pattern) :
    applyErased (importArityDerived src tgt hSub) p =
      match checkPatternArity src p with
      | .error e => .error e
      | .ok () => .ok p := by
  unfold importArityDerived
  rw [applyErased_catamorphism (arityCatamorphism_strict (importAritySigMor src tgt hSub)
    rfl (fun _ _ ok => ⟨fun k m => ok k (hSub _ m), rfl⟩) (fun _ => rfl) (fun _ _ => rfl) rfl (fun _ _ _ => rfl)) p,
    patternCata_id]

/-- **Identity Agreement Theorem**: `DerivedSigMor.ident` preserves every well-formed pattern verbatim. -/
theorem applyErased_ident_eq (declared : List (String × Nat)) (p : Pattern)
    (wf : ArityWellFormed declared p) :
    applyErased (DerivedSigMor.ident (aritySignature declared)) p = .ok p := by
  rw [applyErased_catamorphism (arityCatamorphism_strict (SigMor.ident (aritySignature declared))
    rfl (fun _ _ ok => ⟨ok, rfl⟩) (fun _ => rfl) (fun _ _ => rfl) rfl (fun _ _ _ => rfl)) p,
    patternCata_id]
  have hOk := (checkPatternArity_isOk_iff declared p).mpr wf
  cases hc : checkPatternArity declared p with
  | error _ => rw [hc] at hOk; simp [Except.isOk, Except.toBool] at hOk
  | ok u => cases u; rfl

/-! ## Explicit Specification Predicate and Agreement / Refusal Theorems -/

/-- Explicit specification of a premise under a `ReplacementPlan`. -/
def specPremise {old new : GrammarRule} (plan : ReplacementPlan old new) : Premise → Premise
  | .freshness c => .freshness { c with term := specPattern plan c.term }
  | .congruence a b => .congruence (specPattern plan a) (specPattern plan b)
  | .scopedStep s => .scopedStep { s with source := specPattern plan s.source, target := specPattern plan s.target }
  | .relationQuery rel args => .relationQuery rel (args.map (specPattern plan))
  | .forAll idx elem body => .forAll idx elem (specPremise plan body)

/-- Explicit specification of relocating a `RuleBindingSpec` under a `ReplacementPlan`. -/
def specBindingSpec {old new : GrammarRule} (plan : ReplacementPlan old new)
    (before after : RewriteRule) (b : RuleBindingSpec) : Option RuleBindingSpec :=
  let childPath (op : String) (i : Nat) : Option (List Nat) :=
    if op = old.label then plan.childPath i else some [i]
  (b.occurrences.mapM fun (o : MetavariableOccurrence) => do
    let x ← Mettapedia.OSLF.MeTTaIL.RuleBinding.sitePattern? before o.site
    guard (Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? x o.path = some o.name)
    let y ← Mettapedia.OSLF.MeTTaIL.RuleBinding.sitePattern? after o.site
    let path ← SourceInterpretation.movePathWith childPath x o.path
    guard (Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? y path = some o.name)
    let level ← Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceDepthAtSite? before o.site o.path
    guard (Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceDepthAtSite? after o.site path = some level)
    return { o with path, arguments := o.arguments.map (specPattern plan) }).map fun os =>
    { b with occurrences := os }

/-- Explicit specification of a rewrite rule under a `ReplacementPlan`. -/
def specRewriteRule {old new : GrammarRule} (plan : ReplacementPlan old new)
    (r : RewriteRule) : Option RewriteRule :=
  let next : RewriteRule := { r with
    premises := r.premises.map (specPremise plan)
    left := specPattern plan r.left
    right := specPattern plan r.right }
  match r.bindings with
  | none => some next
  | some b => (specBindingSpec plan r next b).map fun b' => { next with bindings := some b' }

/-- Explicit specification of a single item's declaration body under a `ReplacementPlan`. -/
def specItem {old new : GrammarRule} (plan : ReplacementPlan old new)
    (row : Replacement) (item : Item) : Option Item :=
  if item.label = (.term, row.old) then
    some { item with
      label := (.term, row.rule.label)
      body := .term (renameUnitInAlgebra row.old row.rule.label row.rule) }
  else
    match item.body with
    | .sort _ => some item
    | .term rule =>
        some { item with body := .term (renameUnitInAlgebra row.old row.rule.label rule) }
    | .equation e =>
        (specRewriteRule plan ⟨e.name, e.typeContext, e.premises, e.left, e.right, e.bindings⟩).map fun r =>
          { item with body := .equation ⟨r.name, r.typeContext, r.premises, r.left, r.right, r.bindings⟩ }
    | .rewrite r =>
        (specRewriteRule plan r).map fun r' => { item with body := .rewrite r' }

/-- Whole-signature arity well-formedness for a premise, rule, item, and value. -/
def PremiseArityWF (declared : List (String × Nat)) : Premise → Prop
  | .freshness c => ArityWellFormed declared c.term
  | .congruence a b => ArityWellFormed declared a ∧ ArityWellFormed declared b
  | .scopedStep s => ArityWellFormed declared s.source ∧ ArityWellFormed declared s.target
  | .relationQuery _ args => ∀ a ∈ args, ArityWellFormed declared a
  | .forAll _ _ body => PremiseArityWF declared body

def RuleArityWF (declared : List (String × Nat)) (r : RewriteRule) : Prop :=
  (∀ p ∈ r.premises, PremiseArityWF declared p) ∧
    ArityWellFormed declared r.left ∧
    ArityWellFormed declared r.right ∧
    ∀ b, r.bindings = some b → ∀ o ∈ b.occurrences, ∀ a ∈ o.arguments, ArityWellFormed declared a

def ItemArityWF (declared : List (String × Nat)) (row : Replacement) (item : Item) : Prop :=
  item.label ≠ (.term, row.old) →
    match item.body with
    | .sort _ | .term _ => True
    | .equation e => RuleArityWF declared ⟨e.name, e.typeContext, e.premises, e.left, e.right, e.bindings⟩
    | .rewrite r => RuleArityWF declared r

/-- **Explicit Specification Predicate** (`ReplacementSpec`):
characterizes the exact meaning of a replacement step — head rename plus
parameter permutation or homogeneous collection packing, preserving origins,
exports, `binaryCollections`, and relocated binding specs, on whole-signature
arity-well-formed entries. -/
def ReplacementSpec (value : Value) (row : Replacement) (result : Value) : Prop :=
  ∃ (found : Item) (oldRule : GrammarRule) (plan : ReplacementPlan oldRule row.rule) (specItems : List Item),
    value.entries.find? (·.label == (.term, row.old)) = some found ∧
    found.body = .term oldRule ∧
    oldRule.label = row.old ∧
    checkFaithful value oldRule row.rule = .ok () ∧
    (∀ item ∈ value.entries,
      ItemArityWF (replacementSourceArities (termRules value.entries) oldRule row.rule) row item) ∧
    value.entries.mapM (specItem plan row) = some specItems ∧
    recheck specItems = .ok result.entries ∧
    specItems.map (·.origin) = value.entries.map (·.origin) ∧
    result = { value with
      entries := result.entries
      binaryCollections :=
        match plan with
        | .pack _ _ _ _ _ _ _ _ => found.origin :: value.binaryCollections
        | .permute _ _ _ _ _ _ _ _ _ _ _ => value.binaryCollections }

/-! ## Generic `Except` list combinator and agreement proofs -/

private theorem list_mapM_except_ok {α β ε : Type} {f : α → Except ε β} {P : α → Prop} {g : α → β}
    (step : ∀ x y, f x = .ok y → P x ∧ y = g x) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → (∀ x ∈ xs, P x) ∧ ys = xs.map g
  | [], _, h => by simp only [List.mapM_nil, pure, Except.pure] at h; cases h; exact ⟨(fun _ hm => nomatch hm), rfl⟩
  | x :: xs, _, h => by
      simp only [List.mapM_cons] at h
      obtain ⟨y, hy, h⟩ := except_bind_eq_ok h
      obtain ⟨ys', hys, h⟩ := except_bind_eq_ok h
      cases h
      obtain ⟨px, rfl⟩ := step x y hy
      obtain ⟨pxs, rfl⟩ := list_mapM_except_ok step hys
      exact ⟨fun z hz => (List.mem_cons.mp hz).elim (· ▸ px) (pxs z), rfl⟩

private theorem applyPattern_ofReplacement_wf {rules : List GrammarRule} {old new : GrammarRule}
    {plan : ReplacementPlan old new} {hMatch hPresent hFresh} {p q : Pattern}
    (hok : (SourceInterpretation.ofReplacement rules old new plan hMatch hPresent hFresh).applyPattern p = .ok q) :
    ArityWellFormed (replacementSourceArities rules old new) p ∧ q = specPattern plan p := by
  have wf := (applyErased_isOk_iff _ p).mp (by rw [SourceInterpretation.applyPattern] at hok; rw [hok]; rfl)
  exact ⟨wf, Except.ok.inj (hok.symm.trans (applyErased_ofReplacement_eq rules old new plan hPresent hFresh p wf))⟩

private theorem applyPremise_ofReplacement_wf {rules : List GrammarRule} {old new : GrammarRule}
    {plan : ReplacementPlan old new} {hMatch hPresent hFresh} :
    ∀ {p q : Premise},
      (SourceInterpretation.ofReplacement rules old new plan hMatch hPresent hFresh).applyPremise p = .ok q →
        PremiseArityWF (replacementSourceArities rules old new) p ∧ q = specPremise plan p
  | .freshness c, _, hok => by
      simp only [SourceInterpretation.applyPremise] at hok
      obtain ⟨t', ht, hok⟩ := except_bind_eq_ok hok
      cases hok; obtain ⟨wf, rfl⟩ := applyPattern_ofReplacement_wf ht; exact ⟨wf, rfl⟩
  | .congruence a b, _, hok => by
      simp only [SourceInterpretation.applyPremise] at hok
      obtain ⟨a', ha, hok⟩ := except_bind_eq_ok hok
      obtain ⟨b', hb, hok⟩ := except_bind_eq_ok hok
      cases hok
      obtain ⟨wfa, rfl⟩ := applyPattern_ofReplacement_wf ha
      obtain ⟨wfb, rfl⟩ := applyPattern_ofReplacement_wf hb
      exact ⟨⟨wfa, wfb⟩, rfl⟩
  | .scopedStep s, _, hok => by
      simp only [SourceInterpretation.applyPremise] at hok
      obtain ⟨a', ha, hok⟩ := except_bind_eq_ok hok
      obtain ⟨b', hb, hok⟩ := except_bind_eq_ok hok
      cases hok
      obtain ⟨wfa, rfl⟩ := applyPattern_ofReplacement_wf ha
      obtain ⟨wfb, rfl⟩ := applyPattern_ofReplacement_wf hb
      exact ⟨⟨wfa, wfb⟩, by simp [SourceInterpretation.ofReplacement, specPremise]⟩
  | .relationQuery rel args, _, hok => by
      simp only [SourceInterpretation.applyPremise] at hok
      obtain ⟨args', hargs, hok⟩ := except_bind_eq_ok hok
      cases hok
      obtain ⟨wf, rfl⟩ := list_mapM_except_ok (fun _ _ => applyPattern_ofReplacement_wf) hargs
      exact ⟨wf, rfl⟩
  | .forAll idx elem body, _, hok => by
      simp only [SourceInterpretation.applyPremise] at hok
      obtain ⟨b', hb, hok⟩ := except_bind_eq_ok hok
      cases hok
      obtain ⟨wf, rfl⟩ := applyPremise_ofReplacement_wf hb
      exact ⟨wf, rfl⟩

private theorem relocateOccurrences_ofReplacement_wf {rules : List GrammarRule} {old new : GrammarRule}
    {plan : ReplacementPlan old new} {hMatch hPresent hFresh} {r next : RewriteRule} :
    ∀ {xs : List MetavariableOccurrence} {ms : List (Option MetavariableOccurrence)} {ys : List MetavariableOccurrence},
      xs.mapM ((SourceInterpretation.ofReplacement rules old new plan hMatch hPresent hFresh).relocateOccurrence r next) = .ok ms →
      ms.mapM id = some ys →
      (∀ o ∈ xs, ∀ a ∈ o.arguments, ArityWellFormed (replacementSourceArities rules old new) a) ∧
      (xs.mapM fun o => do
        let x ← Mettapedia.OSLF.MeTTaIL.RuleBinding.sitePattern? r o.site
        guard (Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? x o.path = some o.name)
        let y ← Mettapedia.OSLF.MeTTaIL.RuleBinding.sitePattern? next o.site
        let path ← SourceInterpretation.movePathWith
          (fun op i => if op = old.label then plan.childPath i else some [i]) x o.path
        guard (Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? y path = some o.name)
        let level ← Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceDepthAtSite? r o.site o.path
        guard (Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceDepthAtSite? next o.site path = some level)
        return { o with path, arguments := o.arguments.map (specPattern plan) }) = some ys
  | [], _, _, h1, h2 => by
      simp only [List.mapM_nil, pure, Except.pure] at h1; cases h1
      simp only [List.mapM_nil, pure] at h2; cases h2
      exact ⟨(fun _ hm => nomatch hm), rfl⟩
  | o :: os, _, _, h1, h2 => by
      simp only [List.mapM_cons] at h1
      obtain ⟨mo, ho, h1⟩ := except_bind_eq_ok h1
      obtain ⟨msRest, hrest, h1⟩ := except_bind_eq_ok h1
      cases h1
      simp only [List.mapM_cons, id_eq] at h2
      cases mo with
      | none => simp at h2
      | some o' =>
          cases hseq : msRest.mapM id with
          | none => simp [hseq] at h2
          | some ysRest =>
              simp only [hseq, bind, Option.bind, pure, Option.some.injEq] at h2
              subst h2
              obtain ⟨wfRest, eqRest⟩ := relocateOccurrences_ofReplacement_wf hrest hseq
              simp only [SourceInterpretation.relocateOccurrence] at ho
              obtain ⟨args', hargs, ho⟩ := except_bind_eq_ok ho
              obtain ⟨wfA, rfl⟩ := list_mapM_except_ok (fun _ _ => applyPattern_ofReplacement_wf) hargs
              have ho' : _ = some o' := Except.ok.inj ho
              refine ⟨fun z hz => (List.mem_cons.mp hz).elim (· ▸ wfA) (wfRest z), ?_⟩
              rw [List.mapM_cons, show (do
                  let x ← Mettapedia.OSLF.MeTTaIL.RuleBinding.sitePattern? r o.site
                  guard (Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? x o.path = some o.name)
                  let y ← Mettapedia.OSLF.MeTTaIL.RuleBinding.sitePattern? next o.site
                  let path ← SourceInterpretation.movePathWith
                    (fun op i => if op = old.label then plan.childPath i else some [i]) x o.path
                  guard (Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? y path = some o.name)
                  let level ← Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceDepthAtSite? r o.site o.path
                  guard (Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceDepthAtSite? next o.site path = some level)
                  return { o with path, arguments := o.arguments.map (specPattern plan) }) = some o' from ho',
                eqRest]
              rfl

private theorem applyRewriteRule_ofReplacement_wf {rules : List GrammarRule} {old new : GrammarRule}
    {plan : ReplacementPlan old new} {hMatch hPresent hFresh} {r r' : RewriteRule}
    (hok : (SourceInterpretation.ofReplacement rules old new plan hMatch hPresent hFresh).applyRewriteRule r = .ok (r', true)) :
    RuleArityWF (replacementSourceArities rules old new) r ∧ specRewriteRule plan r = some r' := by
  let I := SourceInterpretation.ofReplacement rules old new plan hMatch hPresent hFresh
  change I.applyRewriteRule r = .ok (r', true) at hok
  simp only [SourceInterpretation.applyRewriteRule] at hok
  obtain ⟨ps', hp, hok⟩ := except_bind_eq_ok hok
  obtain ⟨l', hl, hok⟩ := except_bind_eq_ok hok
  obtain ⟨rt', hr, hok⟩ := except_bind_eq_ok hok
  obtain ⟨wfP, rfl⟩ := list_mapM_except_ok (fun _ _ => applyPremise_ofReplacement_wf) hp
  obtain ⟨wfL, rfl⟩ := applyPattern_ofReplacement_wf hl
  obtain ⟨wfR, rfl⟩ := applyPattern_ofReplacement_wf hr
  have hCtx : r.typeContext.map (fun x => (x.1, I.sortMap x.2)) = r.typeContext := by
    simp [I, SourceInterpretation.ofReplacement]
  cases hb : r.bindings with
  | none =>
      rw [hb] at hok; cases hok
      refine ⟨⟨wfP, wfL, wfR, fun _ h => by rw [hb] at h; cases h⟩, ?_⟩
      simp [specRewriteRule, hb, hCtx]
  | some b =>
      rw [hb] at hok
      dsimp only at hok
      obtain ⟨mspec, hs, hok⟩ := except_bind_eq_ok hok
      cases mspec with
      | none => cases hok
      | some b' =>
          cases hok
          simp only [SourceInterpretation.relocateSpec] at hs
          obtain ⟨moved, hm, hs⟩ := except_bind_eq_ok hs
          cases hseq : moved.mapM id with
          | none => rw [hseq] at hs; cases hs
          | some os =>
              rw [hseq] at hs
              have hb' : b' = { b with occurrences := os } := by
                have := Option.some.inj (Except.ok.inj hs).symm
                simpa [I, SourceInterpretation.ofReplacement] using this
              let next' : RewriteRule :=
                { r with
                  typeContext := r.typeContext.map (fun x => (x.1, I.sortMap x.2))
                  premises := r.premises.map (specPremise plan)
                  left := specPattern plan r.left
                  right := specPattern plan r.right
                  bindings := some b }
              have hNext : next' =
                  { r with
                    premises := r.premises.map (specPremise plan)
                    left := specPattern plan r.left
                    right := specPattern plan r.right } := by
                simp [next', hCtx, hb]
              change b.occurrences.mapM (I.relocateOccurrence r next') = .ok moved at hm
              rw [hNext] at hm
              obtain ⟨wfO, eqO⟩ := relocateOccurrences_ofReplacement_wf hm hseq
              refine ⟨⟨wfP, wfL, wfR, fun _ h => by rw [hb] at h; cases h; exact wfO⟩, ?_⟩
              simp only [specRewriteRule, specBindingSpec, hb]
              simp only [hb] at eqO
              rw [eqO]; simp [hb', hCtx]

private theorem applyReplacementItem_wf {rules : List GrammarRule} {old new : GrammarRule}
    {plan : ReplacementPlan old new} {hMatch hPresent hFresh} {row : Replacement} {it it' : Item}
    (h : applyReplacementItem (SourceInterpretation.ofReplacement rules old new plan hMatch hPresent hFresh) row it =
      .ok (it', true)) :
    ItemArityWF (replacementSourceArities rules old new) row it ∧
      specItem plan row it = some it' ∧ it'.origin = it.origin := by
  unfold applyReplacementItem at h
  by_cases hIsOld : it.label = (.term, row.old)
  · simp only [hIsOld, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq, and_true] at h
    subst h; exact ⟨fun hn => absurd hIsOld hn, by simp [specItem, hIsOld], rfl⟩
  · simp only [hIsOld, ↓reduceIte] at h
    cases hBody : it.body with
    | sort _ | term _ =>
        rw [hBody] at h; cases h
        exact ⟨fun _ => by simp [hBody], by simp [specItem, hIsOld, hBody], rfl⟩
    | equation e =>
        rw [hBody] at h; dsimp only at h
        cases he : (SourceInterpretation.ofReplacement rules old new plan hMatch hPresent hFresh).applyEquation e with
        | error _ => rw [he] at h; cases h
        | ok er =>
            rcases er with ⟨e', ret⟩; rw [he] at h; cases h
            simp only [SourceInterpretation.applyEquation] at he
            obtain ⟨⟨r1, ret1⟩, hrw, heq⟩ := except_bind_eq_ok he
            cases heq
            obtain ⟨wfr, eqr⟩ := applyRewriteRule_ofReplacement_wf hrw
            exact ⟨fun _ => by simpa [hBody] using wfr, by simp [specItem, hIsOld, hBody, eqr], rfl⟩
    | rewrite r =>
        rw [hBody] at h; dsimp only at h
        cases hrw : (SourceInterpretation.ofReplacement rules old new plan hMatch hPresent hFresh).applyRewriteRule r with
        | error _ => rw [hrw] at h; cases h
        | ok rr =>
            rcases rr with ⟨r1, ret1⟩; rw [hrw] at h; cases h
            obtain ⟨wfr, eqr⟩ := applyRewriteRule_ofReplacement_wf hrw
            exact ⟨fun _ => by simpa [hBody] using wfr, by simp [specItem, hIsOld, hBody, eqr], rfl⟩

private theorem applyReplacementItems_wf {rules : List GrammarRule} {old new : GrammarRule}
    {plan : ReplacementPlan old new} {hMatch hPresent hFresh} {row : Replacement} :
    ∀ {xs : List Item} {ys : List (Item × Bool)},
      xs.mapM (applyReplacementItem (SourceInterpretation.ofReplacement rules old new plan hMatch hPresent hFresh) row) = .ok ys →
      ys.all Prod.snd = true →
      (∀ item ∈ xs, ItemArityWF (replacementSourceArities rules old new) row item) ∧
      xs.mapM (specItem plan row) = some (ys.map Prod.fst) ∧
      (ys.map Prod.fst).map (·.origin) = xs.map (·.origin)
  | [], _, hm, _ => by
      simp only [List.mapM_nil, pure, Except.pure] at hm; cases hm
      exact ⟨(fun _ h => nomatch h), rfl, rfl⟩
  | it :: rest, _, hm, hall => by
      simp only [List.mapM_cons] at hm
      obtain ⟨⟨it', ret⟩, h1, hm⟩ := except_bind_eq_ok hm
      obtain ⟨ps, h2, hm⟩ := except_bind_eq_ok hm
      cases hm
      simp only [List.all_cons, Bool.and_eq_true] at hall
      obtain ⟨rfl, hRetRest⟩ := hall
      obtain ⟨wf1, eq1, orig1⟩ := applyReplacementItem_wf h1
      obtain ⟨wfR, eqR, origR⟩ := applyReplacementItems_wf h2 hRetRest
      exact ⟨fun z hz => (List.mem_cons.mp hz).elim (· ▸ wf1) (wfR z),
        by simp only [List.mapM_cons, eq1, eqR]; rfl, by simp [orig1, origR]⟩

/-- **Main Agreement Theorem**: Every accepted `elaborateReplacement` meets the explicit
`ReplacementSpec` predicate (including whole-signature arity well-formedness, preserved
origins, exports, `binaryCollections`, and relocated binding specs). -/
theorem elaborateReplacement_meets_spec (value : Value) (row : Replacement) {result : Value}
    (ok : elaborateReplacement value row = .ok result) :
    ReplacementSpec value row result := by
  unfold elaborateReplacement at ok
  split at ok; · cases ok
  rename_i found hFind
  split at ok; swap; · cases ok
  rename_i oldRule hBody
  dsimp only at ok
  split at ok; swap; · cases ok
  rename_i hLbl
  split at ok; swap; · cases ok
  rename_i hMatch
  split at ok; swap; · cases ok
  rename_i hFresh
  split at ok; swap; · cases ok
  rename_i hPresent
  split at ok
  · split at ok <;> split at ok <;> cases ok
  rename_i plan hPlan
  split at ok; · cases ok
  rename_i hFaith
  split at ok; · cases ok
  rename_i mapped hMap
  split at ok; swap; · cases ok
  rename_i hAllRet
  split at ok; · cases ok
  rename_i entries hRecheck
  cases ok
  obtain ⟨wfAll, specAll, origAll⟩ := applyReplacementItems_wf hMap hAllRet
  exact ⟨found, oldRule, plan, mapped.map Prod.fst, hFind, hBody, hLbl, hFaith,
    wfAll, specAll, hRecheck, origAll, rfl⟩

/-- **Exact Formation Refusal Corollary**: if any entry in `value` contains an ill-formed
application of ANY declared constructor (e.g. `Pair(x)` against binary `Pair`),
`elaborateReplacement` refuses it. -/
theorem elaborateReplacement_refuses_illFormed (value : Value) (row : Replacement)
    (bad : ∀ (found : Item) (oldRule : GrammarRule),
      value.entries.find? (·.label == (.term, row.old)) = some found →
      found.body = .term oldRule →
      ∃ item ∈ value.entries,
        ¬ ItemArityWF (replacementSourceArities (termRules value.entries) oldRule row.rule) row item) :
    (elaborateReplacement value row).isOk = false := by
  cases h : elaborateReplacement value row with
  | error _ => rfl
  | ok result =>
      obtain ⟨found, oldRule, _, _, hFind, hBody, _, _, wfAll, _, _, _, _⟩ :=
        elaborateReplacement_meets_spec value row h
      obtain ⟨item, hMem, hNotWF⟩ := bad found oldRule hFind hBody
      exact absurd (wfAll item hMem) hNotWF

/-! ## Composed occurrence-path equations (`comp_childPath_eq_movePath` and `comp_movePath`) -/

/-- A substitution that maps every bound variable to a bound variable (pure renaming). -/
def IsVarSub {declared : List (String × Nat)} {d : String → MetaArity (aritySignature declared)}
    {Γ Δ : Ctx (aritySignature declared)}
    (σ : Mettapedia.OSLF.Binding.Sub (signature (aritySignature declared) d) Γ Δ) : Prop :=
  ∀ (v : Var Γ ()), ∃ w : Var Δ (), σ () v = .var w

private theorem isVarSub_id {declared : List (String × Nat)}
    {d : String → MetaArity (aritySignature declared)} {Γ : Ctx (aritySignature declared)} :
    IsVarSub (d := d) (Γ := Γ) (Δ := Γ) (fun _ v => .var v) :=
  fun v => ⟨v, rfl⟩

private theorem isVarSub_weakenSub {declared : List (String × Nat)}
    {d : String → MetaArity (aritySignature declared)}
    {Γ Δ : Ctx (aritySignature declared)} (bs : Ctx (aritySignature declared))
    {σ : Mettapedia.OSLF.Binding.Sub (signature (aritySignature declared) d) Γ Δ}
    (hσ : IsVarSub σ) :
    IsVarSub (Mettapedia.OSLF.Binding.ContextualAssignment.weakenSub
      (S := signature (aritySignature declared) d) bs σ) := by
  intro v; obtain ⟨w, hw⟩ := hσ v
  refine ⟨Mettapedia.OSLF.Binding.weakenVar (S := signature (aritySignature declared) d) bs w, ?_⟩
  unfold Mettapedia.OSLF.Binding.ContextualAssignment.weakenSub; rw [hw]; rfl

private theorem isVarSub_liftSub {declared : List (String × Nat)}
    {d : String → MetaArity (aritySignature declared)}
    {Γ Δ : Ctx (aritySignature declared)} (bs : List (aritySignature declared).Srt)
    {σ : Mettapedia.OSLF.Binding.Sub (signature (aritySignature declared) d) Γ Δ}
    (hσ : IsVarSub σ) :
    IsVarSub (Mettapedia.OSLF.Binding.liftSub (S := signature (aritySignature declared) d) σ bs) := by
  induction bs with
  | nil => exact hσ
  | cons b bs ih =>
      intro v
      cases v with
      | zero => exact ⟨.zero, rfl⟩
      | succ v' =>
          obtain ⟨w, hw⟩ := ih v'
          refine ⟨Mettapedia.OSLF.Binding.weakenVar [b] w, ?_⟩
          change Mettapedia.OSLF.Binding.rename (S := signature (aritySignature declared) d)
            (fun _ u => Mettapedia.OSLF.Binding.weakenVar [b] u)
            (Mettapedia.OSLF.Binding.liftSub (S := signature (aritySignature declared) d) σ bs () v') = .var _
          rw [hw]; rfl

private theorem readbackArgs_length {declared : List (String × Nat)}
    {d : String → MetaArity (aritySignature declared)} :
    ∀ {as : List (MetaArity (aritySignature declared))} {Γ : Ctx (aritySignature declared)}
      (ts : Args (signature (aritySignature declared) d) as Γ),
      (readbackArgs ts).length = as.length
  | [], _, .nil => rfl
  | _ :: _, _, .cons _ tail => congrArg Nat.succ (readbackArgs_length tail)

private theorem movePathWith_apply_eq (gChildPath : String → Nat → Option (List Nat))
    (label : String) (xs : List Pattern) (i : Nat) (rest : List Nat) :
    movePathWith gChildPath (.apply label xs) (i :: rest) =
      (gChildPath label i).bind fun first =>
        (xs[i]?.bind (movePathWith gChildPath · rest)).map (first ++ ·) := by
  simp only [movePathWith]
  cases h : xs[i]? with
  | none => simp only [Option.bind_none, Option.map_none]; cases gChildPath label i <;> rfl
  | some x =>
      simp only [Option.bind_some]
      cases gChildPath label i with
      | none => rfl
      | some first => cases movePathWith gChildPath x rest <;> rfl

private theorem movePathWith_lambda_eq (gChildPath : String → Nat → Option (List Nat))
    (nm : Option String) (body : Pattern) (rest : List Nat) :
    movePathWith gChildPath (.lambda nm body) (0 :: rest) =
      (movePathWith gChildPath body rest).map (0 :: ·) := by
  simp only [movePathWith]; cases movePathWith gChildPath body rest <;> rfl

private theorem movePathWith_multiLambda_eq (gChildPath : String → Nat → Option (List Nat))
    (n : Nat) (nms : List String) (body : Pattern) (rest : List Nat) :
    movePathWith gChildPath (.multiLambda n nms body) (0 :: rest) =
      (movePathWith gChildPath body rest).map (0 :: ·) := by
  simp only [movePathWith]; cases movePathWith gChildPath body rest <;> rfl

private theorem movePathWith_subst_zero_eq (gChildPath : String → Nat → Option (List Nat))
    (body repl : Pattern) (rest : List Nat) :
    movePathWith gChildPath (.subst body repl) (0 :: rest) =
      (movePathWith gChildPath body rest).map (0 :: ·) := by
  simp only [movePathWith]; cases movePathWith gChildPath body rest <;> rfl

private theorem movePathWith_subst_one_eq (gChildPath : String → Nat → Option (List Nat))
    (body repl : Pattern) (rest : List Nat) :
    movePathWith gChildPath (.subst body repl) (1 :: rest) =
      (movePathWith gChildPath repl rest).map (1 :: ·) := by
  simp only [movePathWith]; cases movePathWith gChildPath repl rest <;> rfl

private theorem movePathWith_collection_eq (gChildPath : String → Nat → Option (List Nat))
    (k : CollType) (xs : List Pattern) (tail : Option String) (i : Nat) (rest : List Nat) :
    movePathWith gChildPath (.collection k xs tail) (i :: rest) =
      if i < xs.length then
        (xs[i]?.bind (movePathWith gChildPath · rest)).map (i :: ·)
      else if tail.isSome && i == xs.length && rest.isEmpty then some [i] else none := by
  simp only [movePathWith]
  cases h : xs[i]? with
  | some x =>
      have hlt : i < xs.length := (List.getElem?_eq_some_iff.mp h).1
      simp only [hlt, ↓reduceIte, Option.bind_some]
      cases movePathWith gChildPath x rest <;> rfl
  | none =>
      have hge : ¬ i < xs.length := Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp h)
      simp only [hge, ↓reduceIte]

private theorem option_bind_map_cons {α : Type} (a b : Option (List α)) (c : α) :
    (a.bind fun x => b.map (x ++ ·)).map (c :: ·) =
      (a.map (c :: ·)).bind fun x => b.map (x ++ ·) := by
  cases a <;> cases b <;> simp [Option.bind, Option.map]

private theorem option_map_bind_step {α : Type} (c : α) (o : Option (List α))
    (g₁ g₂ : List α → Option (List α))
    (h : ∀ rest, g₁ (c :: rest) = (g₂ rest).map (c :: ·)) :
    (o.bind g₂).map (c :: ·) = (o.map (c :: ·)).bind g₁ := by
  cases o with
  | none => rfl
  | some r => simp [h]

private theorem movePathWith_wrap_append (c : Nat) {p₁ p₂ q₁ q₂ : Pattern} {rest path₂ : List Nat}
    {gChildPath : String → Nat → Option (List Nat)} {leaf : Option (List Nat)}
    (hL : movePathWith gChildPath p₁ (c :: (rest ++ path₂)) = (movePathWith gChildPath q₁ (rest ++ path₂)).map (c :: ·))
    (hR : movePathWith gChildPath p₂ (c :: rest) = (movePathWith gChildPath q₂ rest).map (c :: ·))
    (hIH : movePathWith gChildPath q₁ (rest ++ path₂) =
      (movePathWith gChildPath q₂ rest).bind fun m => leaf.map (m ++ ·)) :
    movePathWith gChildPath p₁ (c :: (rest ++ path₂)) =
      (movePathWith gChildPath p₂ (c :: rest)).bind fun m => leaf.map (m ++ ·) := by
  rw [hL, hR]; exact (congrArg (Option.map (c :: ·)) hIH).trans (option_bind_map_cons _ _ c)

mutual
private theorem movePathWith_readbackTerm_bind_var {declared : List (String × Nat)}
    {d : String → MetaArity (aritySignature declared)}
    (gChildPath : String → Nat → Option (List Nat)) :
    ∀ {Γ Δ : Ctx (aritySignature declared)}
      (σ : Mettapedia.OSLF.Binding.Sub (signature (aritySignature declared) d) Γ Δ)
      (_ : IsVarSub σ) {s : (aritySignature declared).Srt}
      (t : Term (signature (aritySignature declared) d) Γ s) (path : List Nat),
      movePathWith gChildPath
        (readbackTerm (Mettapedia.OSLF.Binding.bind (S := signature (aritySignature declared) d) σ t)) path =
        movePathWith gChildPath (readbackTerm t) path
  | _, _, σ, hσ, (), .var v, path => by
      obtain ⟨w, hw⟩ := hσ v
      simp [Mettapedia.OSLF.Binding.bind, hw, readbackTerm, movePathWith]
  | _, _, _, _, (), .op (.inr (.mk _)) _, _ => rfl
  | _, _, σ, hσ, (), .op (.inl (.apply label _ _)) args, path => by
      cases path with
      | nil => simp only [Mettapedia.OSLF.Binding.bind, readbackTerm, movePathWith]
      | cons i rest =>
          simp only [Mettapedia.OSLF.Binding.bind, readbackTerm, movePathWith_apply_eq]
          rw [movePathWith_readbackArgs_bind_var gChildPath σ hσ args i rest]
  | _, _, σ, hσ, (), .op (.inl (.lambda name)) (.cons body .nil), path => by
      change movePathWith gChildPath
          (.lambda name (readbackTerm (Mettapedia.OSLF.Binding.bind (S := signature (aritySignature declared) d)
            (Mettapedia.OSLF.Binding.liftSub σ [()]) body))) path =
        movePathWith gChildPath (.lambda name (readbackTerm body)) path
      cases path with
      | nil => simp [movePathWith]
      | cons i rest =>
          cases i with
          | succ _ => simp [movePathWith]
          | zero =>
              rw [movePathWith_lambda_eq, movePathWith_lambda_eq]
              exact congrArg (Option.map (0 :: ·))
                (movePathWith_readbackTerm_bind_var gChildPath _ (isVarSub_liftSub [()] hσ) body rest)
  | _, _, σ, hσ, (), .op (.inl (.multiLambda n names)) (.cons body .nil), path => by
      change movePathWith gChildPath
          (.multiLambda n names (readbackTerm (Mettapedia.OSLF.Binding.bind (S := signature (aritySignature declared) d)
            (Mettapedia.OSLF.Binding.liftSub σ (List.replicate n ())) body))) path =
        movePathWith gChildPath (.multiLambda n names (readbackTerm body)) path
      cases path with
      | nil => simp [movePathWith]
      | cons i rest =>
          cases i with
          | succ _ => simp [movePathWith]
          | zero =>
              rw [movePathWith_multiLambda_eq, movePathWith_multiLambda_eq]
              exact congrArg (Option.map (0 :: ·))
                (movePathWith_readbackTerm_bind_var gChildPath _ (isVarSub_liftSub (List.replicate n ()) hσ) body rest)
  | _, _, σ, hσ, (), .op (.inl .subst) (.cons body (.cons repl .nil)), path => by
      change movePathWith gChildPath
          (.subst (readbackTerm (Mettapedia.OSLF.Binding.bind (S := signature (aritySignature declared) d)
              (Mettapedia.OSLF.Binding.liftSub σ [()]) body))
            (readbackTerm (Mettapedia.OSLF.Binding.bind (S := signature (aritySignature declared) d)
              (Mettapedia.OSLF.Binding.liftSub σ []) repl))) path =
        movePathWith gChildPath (.subst (readbackTerm body) (readbackTerm repl)) path
      cases path with
      | nil => simp [movePathWith]
      | cons i rest =>
          cases i with
          | zero =>
              rw [movePathWith_subst_zero_eq, movePathWith_subst_zero_eq]
              exact congrArg (Option.map (0 :: ·))
                (movePathWith_readbackTerm_bind_var gChildPath _ (isVarSub_liftSub [()] hσ) body rest)
          | succ j =>
              cases j with
              | zero =>
                  rw [movePathWith_subst_one_eq, movePathWith_subst_one_eq]
                  exact congrArg (Option.map (1 :: ·))
                    (movePathWith_readbackTerm_bind_var gChildPath _ (isVarSub_liftSub [] hσ) repl rest)
              | succ _ => simp [movePathWith]
  | _, _, σ, hσ, (), .op (.inl (.collection kind count restTag)) args, path => by
      cases path with
      | nil => simp only [Mettapedia.OSLF.Binding.bind, readbackTerm, movePathWith]
      | cons i rest =>
          simp only [Mettapedia.OSLF.Binding.bind, readbackTerm, movePathWith_collection_eq]
          rw [readbackArgs_length, readbackArgs_length,
            movePathWith_readbackArgs_bind_var gChildPath σ hσ args i rest]

private theorem movePathWith_readbackArgs_bind_var {declared : List (String × Nat)}
    {d : String → MetaArity (aritySignature declared)}
    (gChildPath : String → Nat → Option (List Nat)) :
    ∀ {as : List (MetaArity (aritySignature declared))}
      {Γ Δ : Ctx (aritySignature declared)}
      (σ : Mettapedia.OSLF.Binding.Sub (signature (aritySignature declared) d) Γ Δ)
      (_ : IsVarSub σ)
      (ts : Args (signature (aritySignature declared) d) as Γ) (i : Nat) (rest : List Nat),
      ((readbackArgs (Mettapedia.OSLF.Binding.bindArgs (S := signature (aritySignature declared) d) σ ts))[i]?.bind
          (movePathWith gChildPath · rest)) =
        ((readbackArgs ts)[i]?.bind (movePathWith gChildPath · rest))
  | [], _, _, _, _, .nil, _, _ => rfl
  | (bs, ()) :: _, _, _, σ, hσ, .cons head _, 0, rest => by
      simp only [Mettapedia.OSLF.Binding.bindArgs]
      exact movePathWith_readbackTerm_bind_var gChildPath _ (isVarSub_liftSub bs hσ) head rest
  | _ :: _, _, _, σ, hσ, .cons _ tail, i + 1, rest => by
      simp only [Mettapedia.OSLF.Binding.bindArgs, readbackArgs, List.getElem?_cons_succ]
      exact movePathWith_readbackArgs_bind_var gChildPath σ hσ tail i rest
end

private theorem movePathWith_readback_apply_flat {declared : List (String × Nat)}
    {d : String → MetaArity (aritySignature declared)}
    {M : List (MetaArity (aritySignature declared))}
    {Γ Δ : Ctx (aritySignature declared)}
    (gChildPath : String → Nat → Option (List Nat))
    (values : ContextualAssignment (signature (aritySignature declared) d) M Γ)
    (idx : Fin M.length) (hFlat : (M.get idx).1 = [])
    (args : Mettapedia.OSLF.Binding.Sub (signature (aritySignature declared) d) (M.get idx).1 Δ)
    (ambient : Mettapedia.OSLF.Binding.Sub (signature (aritySignature declared) d) Γ Δ)
    (hAmb : IsVarSub ambient) (path : List Nat) :
    movePathWith gChildPath
      (readbackTerm (ContextualAssignment.apply values idx args ambient)) path =
      movePathWith gChildPath (readbackTerm (values idx)) path := by
  unfold ContextualAssignment.apply
  have hJoinVar : IsVarSub (Mettapedia.OSLF.Binding.ContextualAssignment.joinSub args ambient) := by
    intro v
    generalize (M.get idx).1 = deps at args v hFlat
    subst hFlat; exact hAmb v
  exact movePathWith_readbackTerm_bind_var gChildPath _ hJoinVar (values idx) path

private def probeAssign {declared : List (String × Nat)}
    {M : List (MetaArity (aritySignature declared))} (probe : Nat → String) :
    ContextualAssignment (signature (aritySignature declared) (fvarDecl declared)) M [] :=
  fun idx => Term.op (S := signature (aritySignature declared) (fvarDecl declared)) (s := ())
    (.inr (.mk (probe idx.val))) .nil

private def probeArgs {declared : List (String × Nat)} :
    (probe : Nat → String) → (n : Nat) →
      Args (signature (aritySignature declared) (fvarDecl declared)) (List.replicate n ([], ())) []
  | _, 0 => .nil
  | probe, n + 1 =>
      .cons (Term.op (S := signature (aritySignature declared) (fvarDecl declared)) (s := ())
        (.inr (.mk (probe 0))) .nil)
        (probeArgs (fun k => probe (k + 1)) n)

private theorem readbackArgs_probeArgs {declared : List (String × Nat)} :
    ∀ (probe : Nat → String) (n : Nat),
      readbackArgs (probeArgs (declared := declared) probe n) =
        List.ofFn fun idx : Fin n => Pattern.fvar (probe idx.val)
  | _, 0 => rfl
  | probe, n + 1 => by
      simp only [probeArgs, List.ofFn_succ]
      exact congrArg (List.cons _) (readbackArgs_probeArgs (fun k => probe (k + 1)) n)

private theorem slots_probeArgs {declared : List (String × Nat)} :
    ∀ (probe : Nat → String) (n : Nat) (idx : Fin (List.replicate n ([], ())).length),
      DerivedSigMor.slots (probeArgs (declared := declared) probe n) idx =
        probeAssign (declared := declared) (M := List.replicate n ([], ())) probe idx
  | _, 0, idx => Fin.elim0 (by simpa using idx)
  | probe, n + 1, ⟨0, _⟩ => rfl
  | probe, n + 1, ⟨k + 1, hk⟩ =>
      slots_probeArgs (fun j => probe (j + 1)) n ⟨k, by simp at hk ⊢; omega⟩

/-- **Strict-Template Readback Law (reusing `readback_fill_strictTemplate`)**: reading back any
strict/generic operator template with `probe` gives `.apply op [fvar (probe 0), ..., fvar (probe (n-1))]`. -/
theorem templatePattern_strictTemplate {declared : List (String × Nat)}
    (probe : Nat → String) (op : String) (n : Nat) (ok : ∀ k, (op, k) ∈ declared → n = k) :
    templatePattern probe (strictTemplate (U := aritySignature declared) (s := ()) (.apply op n ok)) =
      .apply op (List.ofFn fun idx : Fin n => Pattern.fvar (probe idx.val)) := by
  let xs : Args (signature (aritySignature declared) (fvarDecl declared))
      (mapArities id ((aritySignature declared).arity (s := ()) (.apply op n ok))) [] :=
    castArgsArity (T := signature (aritySignature declared) (fvarDecl declared))
      (mapArities_id_eq _).symm (probeArgs (declared := declared) probe n)
  have hSlots : (probeAssign (declared := declared)
      (M := mapArities id ((aritySignature declared).arity (s := ()) (.apply op n ok))) probe) =
      DerivedSigMor.slots xs := by
    funext idx
    have hEq : mapArities (id : (aritySignature declared).Srt → (aritySignature declared).Srt)
        ((aritySignature declared).arity (s := ()) (.apply op n ok)) = List.replicate n ([], ()) :=
      mapArities_id_eq _
    dsimp only [xs]
    cases idx with
    | mk k hk =>
        have hCast : DerivedSigMor.slots
            (castArgsArity (T := signature (aritySignature declared) (fvarDecl declared)) hEq.symm
              (probeArgs (declared := declared) probe n)) ⟨k, hk⟩ =
            probeAssign (declared := declared) probe ⟨k, hk⟩ := by
          generalize hE : mapArities (id : (aritySignature declared).Srt → (aritySignature declared).Srt)
            ((aritySignature declared).arity (s := ()) (.apply op n ok)) = M at hEq hk ⊢
          subst hEq
          exact slots_probeArgs probe n ⟨k, hk⟩
        exact hCast.symm
  unfold templatePattern
  change readbackTerm (DerivedSigMor.fill (probeAssign probe)
    (DerivedSigMor.relabel (fvarDecl declared)
      (strictTemplate (U := aritySignature declared) (s := ()) (.apply op n ok)))) = _
  rw [hSlots, readback_fill_strict_op (.apply op n ok) xs]
  exact congrArg (Pattern.apply op)
    ((readbackArgs_castArgsArity (mapArities_id_eq _).symm (probeArgs (declared := declared) probe n)).trans
      (readbackArgs_probeArgs probe n))

theorem templatePattern_castTemplateSlots {declared : List (String × Nat)}
    {M₁ M₂ : List (MetaArity (aritySignature declared))}
    (h : M₁ = M₂) (probe : Nat → String)
    (tm : Term (withMetas (aritySignature declared) M₁) [] ()) :
    templatePattern probe (castTemplateSlots (S := aritySignature declared) (s := ()) h tm) =
      templatePattern probe tm := by
  cases h; rfl

private theorem checkArity_eq_ok {declared : List (String × Nat)} {op : String} {m : Nat}
    (ok : ∀ k, (op, k) ∈ declared → m = k) :
    checkArity declared op m = .ok ⟨ok⟩ := by
  have hMis : firstArityMismatch declared op m = none := by
    by_contra hNe
    obtain ⟨k, hk, hne⟩ := firstArityMismatch_ne_none hNe
    exact hne (ok k hk)
  unfold checkArity; simp [hMis]

private theorem lookup_mem_pair {declared : List (String × Nat)} {op : String} {k : Nat}
    (h : declared.lookup op = some k) : (op, k) ∈ declared := by
  induction declared with
  | nil => cases h
  | cons p rest ih =>
      rcases p with ⟨c, v⟩
      unfold List.lookup at h
      cases hEq : (op == c) <;> simp only [hEq] at h
      · exact List.mem_cons_of_mem _ (ih h)
      · cases h; exact (beq_iff_eq.mp hEq) ▸ List.mem_cons_self

private theorem lookup_none_not_mem {declared : List (String × Nat)} {op : String}
    (h : declared.lookup op = none) : ∀ k, (op, k) ∉ declared := by
  induction declared with
  | nil => intro _ hm; cases hm
  | cons p rest ih =>
      rcases p with ⟨c, v⟩
      unfold List.lookup at h
      cases hEq : (op == c) <;> simp only [hEq] at h
      · intro k hm
        rcases List.mem_cons.mp hm with h1 | h2
        · cases h1; exact Bool.false_ne_true (hEq.symm.trans (beq_self_eq_true _))
        · exact ih h k h2
      · cases h

private theorem compChildPath_of_probe {a₁ a₂ : List (String × Nat)}
    (fErased : DerivedSigMor (aritySignature a₁) (aritySignature a₂))
    (fChildPath gChildPath : String → Nat → Option (List Nat))
    (op : String) (i : Nat) (first : List Nat) (m : Nat)
    (hfc : fChildPath op i = some first) (hProbe : probeArity a₁ op i = m)
    (ok : ∀ k, (op, k) ∈ a₁ → m = k) :
    compChildPath fErased fChildPath gChildPath op i =
      let tm := fErased.template (sort := ()) (.apply op m ok)
      let tmplL := templatePattern slotProbeL tm
      if Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? tmplL first == some (slotProbeL i) &&
         Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? (templatePattern slotProbeR tm) first == some (slotProbeR i) then
        movePathWith gChildPath tmplL first
      else none := by
  cases hProbe
  unfold compChildPath
  rw [hfc, checkArity_eq_ok ok]

/-- For any declared operator `op`, `probeArity` recovers `n` directly, so parametric `reaches`
automatically discharges `ChildPathOnTemplate.probe_agrees`. -/
theorem compChildPath_eq_of_declared {r₁ r₂ : List GrammarRule} {a₁ a₂ : List (String × Nat)}
    (f : SourceInterpretation r₁ r₂ a₁ a₂) (gChildPath : String → Nat → Option (List Nat))
    (op : String) (n : Nat) (ok : ∀ k, (op, k) ∈ a₁ → n = k) (i : Nat) (first : List Nat)
    (hfc : f.childPath op i = some first) (hDecl : (a₁.lookup op).isSome = true)
    (hReach : ∀ probe : Nat → String,
      Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt?
        (templatePattern probe (f.erased.template (sort := ()) (.apply op n ok))) first = some (probe i)) :
    compChildPath f.erased f.childPath gChildPath op i =
      movePathWith gChildPath
        (templatePattern slotProbeL (f.erased.template (sort := ()) (.apply op n ok))) first := by
  cases hL : a₁.lookup op with
  | none => simp [hL] at hDecl
  | some k =>
      have hProbe : probeArity a₁ op i = n := by simp [probeArity, hL, ok k (lookup_mem_pair hL)]
      rw [compChildPath_of_probe f.erased f.childPath gChildPath op i first n hfc hProbe ok]
      simp [hReach slotProbeL, hReach slotProbeR]

/-- For any pass-through/strict operator (`childPath op i = some [i]` and `templatePattern`
readback equals `.apply op (List.ofFn (fvar ∘ probe))`), `ChildPathOnTemplate.probe_agrees`
holds uniformly whether `op` is declared in `a₁` or not. -/
theorem compChildPath_eq_of_strict {r₁ r₂ : List GrammarRule} {a₁ a₂ : List (String × Nat)}
    (f : SourceInterpretation r₁ r₂ a₁ a₂) (gChildPath : String → Nat → Option (List Nat))
    (op : String) (n : Nat) (ok : ∀ k, (op, k) ∈ a₁ → n = k) (i : Nat) (hi : i < n)
    (first : List Nat) (hfc : f.childPath op i = some first) (hId : f.childPath op i = some [i])
    (hStrict : ∀ (probe : Nat → String) (m : Nat) (ok' : ∀ k, (op, k) ∈ a₁ → m = k),
      templatePattern probe (f.erased.template (sort := ()) (.apply op m ok')) =
        .apply op (List.ofFn fun idx : Fin m => .fvar (probe idx.val))) :
    compChildPath f.erased f.childPath gChildPath op i =
      movePathWith gChildPath
        (templatePattern slotProbeL (f.erased.template (sort := ()) (.apply op n ok))) first := by
  have hFirst : first = [i] := Option.some.inj (hfc.symm.trans hId)
  subst hFirst
  cases hL : a₁.lookup op with
  | some k =>
      have hProbe : probeArity a₁ op i = n := by simp [probeArity, hL, ok k (lookup_mem_pair hL)]
      rw [compChildPath_of_probe f.erased f.childPath gChildPath op i [i] n hfc hProbe ok]
      simp only [hStrict slotProbeL n ok, hStrict slotProbeR n ok]
      simp [Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt?, hi, movePathWith]
  | none =>
      have hProbe : probeArity a₁ op i = i + 1 := by simp [probeArity, hL]
      have ok' : ∀ k, (op, k) ∈ a₁ → i + 1 = k := fun k hk => absurd hk (lookup_none_not_mem hL k)
      rw [compChildPath_of_probe f.erased f.childPath gChildPath op i [i] (i + 1) hfc hProbe ok']
      dsimp only
      rw [hStrict slotProbeL (i + 1) ok', hStrict slotProbeR (i + 1) ok', hStrict slotProbeL n ok]
      have hL1 : (List.ofFn fun idx : Fin (i + 1) => Pattern.fvar (slotProbeL idx.val))[i]? =
          some (.fvar (slotProbeL i)) := by rw [List.getElem?_ofFn]; simp
      have hR1 : (List.ofFn fun idx : Fin (i + 1) => Pattern.fvar (slotProbeR idx.val))[i]? =
          some (.fvar (slotProbeR i)) := by rw [List.getElem?_ofFn]; simp
      have hLn : (List.ofFn fun idx : Fin n => Pattern.fvar (slotProbeL idx.val))[i]? =
          some (.fvar (slotProbeL i)) := by rw [List.getElem?_ofFn]; simp [hi]
      simp only [Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt?, movePathWith_apply_eq,
        hL1, hR1, hLn, Option.bind_some, beq_self_eq_true, Bool.and_self, ↓reduceIte]

mutual
private theorem movePathWith_readback_instantiate_append {declared : List (String × Nat)}
    {d : String → MetaArity (aritySignature declared)}
    {M : List (MetaArity (aritySignature declared))}
    (hFlat : ∀ idx : Fin M.length, (M.get idx).1 = [])
    (gChildPath : String → Nat → Option (List Nat))
    {Γ : Ctx (aritySignature declared)}
    (values : ContextualAssignment (signature (aritySignature declared) d) M Γ)
    (targetSlot : Nat) (hSlot : targetSlot < M.length) (path₂ : List Nat) :
    ∀ {Ξ Δ Δp : Ctx (aritySignature declared)}
      (ambient : Mettapedia.OSLF.Binding.Sub (signature (aritySignature declared) d) Γ Δ)
      (_ : IsVarSub ambient)
      (valuation : Mettapedia.OSLF.Binding.Sub (signature (aritySignature declared) d) Ξ Δ)
      (ambP : Mettapedia.OSLF.Binding.Sub (signature (aritySignature declared) (fvarDecl declared)) [] Δp)
      (valP : Mettapedia.OSLF.Binding.Sub (signature (aritySignature declared) (fvarDecl declared)) Ξ Δp)
      {s : (aritySignature declared).Srt}
      (tm : Term (withMetas (aritySignature declared) M) Ξ s) (path₁ : List Nat),
      (∀ probe : Nat → String,
        Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt?
          (readbackTerm (ContextualAssignment.instantiate (probeAssign probe) ambP valP
            (DerivedSigMor.relabel (fvarDecl declared) tm))) path₁ = some (probe targetSlot)) →
      movePathWith gChildPath
        (readbackTerm (ContextualAssignment.instantiate values ambient valuation
          (DerivedSigMor.relabel d tm))) (path₁ ++ path₂) =
        (movePathWith gChildPath
          (readbackTerm (ContextualAssignment.instantiate (probeAssign slotProbeL) ambP valP
            (DerivedSigMor.relabel (fvarDecl declared) tm))) path₁).bind fun moved₁ =>
          (movePathWith gChildPath
            (readbackTerm (values ⟨targetSlot, hSlot⟩)) path₂).map (moved₁ ++ ·)
  | _, _, _, _, _, _, _, valP, (), .var v, path₁, hReach => by
      have h1 := hReach (fun _ => "A")
      have h2 := hReach (fun _ => "B")
      change Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? (readbackTerm (valP () v)) path₁ = some "A" at h1
      change Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? (readbackTerm (valP () v)) path₁ = some "B" at h2
      rw [h1] at h2; exact absurd (Option.some.inj h2) (by decide)
  | _, _, _, ambient, hAmb, valuation, ambP, valP, (), .op (.inr (.mk idx)) args, path₁, hReach => by
      cases path₁ with
      | cons _ _ =>
          have h := hReach slotProbeL
          change Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? (.fvar (slotProbeL idx.val)) (_ :: _) = _ at h
          cases h
      | nil =>
          have hAB := hReach (fun k => if k = targetSlot then "A" else "B")
          change some (if idx.val = targetSlot then "A" else "B") = some (if targetSlot = targetSlot then "A" else "B") at hAB
          have hEqVal : idx.val = targetSlot := by
            by_contra hNe
            simp [hNe] at hAB
          have hIdx : idx = ⟨targetSlot, hSlot⟩ := Fin.ext hEqVal
          subst hIdx
          change movePathWith gChildPath
            (readbackTerm (ContextualAssignment.apply values ⟨targetSlot, hSlot⟩ _ ambient)) path₂ =
            (movePathWith gChildPath (.fvar (slotProbeL targetSlot)) []).bind fun moved₁ =>
              (movePathWith gChildPath (readbackTerm (values ⟨targetSlot, hSlot⟩)) path₂).map (moved₁ ++ ·)
          simp only [movePathWith, Option.bind_some]
          have hId : Option.map (fun x : List Nat => [] ++ x)
              (movePathWith gChildPath (readbackTerm (values ⟨targetSlot, hSlot⟩)) path₂) =
              movePathWith gChildPath (readbackTerm (values ⟨targetSlot, hSlot⟩)) path₂ := by
            cases movePathWith gChildPath (readbackTerm (values ⟨targetSlot, hSlot⟩)) path₂ <;> rfl
          rw [hId]
          exact movePathWith_readback_apply_flat gChildPath values ⟨targetSlot, hSlot⟩
            (hFlat ⟨targetSlot, hSlot⟩) _ ambient hAmb path₂
  | _, _, _, ambient, hAmb, valuation, ambP, valP, (), .op (.inl (.apply label _ _)) args, path₁, hReach => by
      cases path₁ with
      | nil =>
          have h := hReach slotProbeL
          change Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? (.apply label _) [] = _ at h
          cases h
      | cons i rest =>
          simp only [List.cons_append, DerivedSigMor.relabel, ContextualAssignment.instantiate,
            readbackTerm, movePathWith_apply_eq]
          rw [movePathWith_readback_instantiateArgs_append hFlat gChildPath values targetSlot hSlot
            path₂ ambient hAmb valuation ambP valP args i rest hReach]
          cases gChildPath label i with
          | none => rfl
          | some first =>
              simp only [Option.bind_some]
              cases (readbackArgs (ContextualAssignment.instantiateArgs (probeAssign slotProbeL) ambP valP
                (DerivedSigMor.relabelArgs (fvarDecl declared) args)))[i]?.bind
                  (movePathWith gChildPath · rest) <;>
                cases movePathWith gChildPath (readbackTerm (values ⟨targetSlot, hSlot⟩)) path₂ <;>
                simp [Option.bind, Option.map, List.append_assoc]
  | _, _, _, ambient, hAmb, valuation, ambP, valP, (), .op (.inl (.lambda name)) (.cons body .nil), path₁, hReach => by
      cases path₁ with
      | nil => have h := hReach slotProbeL; cases h
      | cons i rest =>
          cases i with
          | succ _ => have h := hReach slotProbeL; cases h
          | zero =>
              exact movePathWith_wrap_append 0 (movePathWith_lambda_eq gChildPath name _ _)
                (movePathWith_lambda_eq gChildPath name _ _)
                (movePathWith_readback_instantiate_append hFlat gChildPath values targetSlot hSlot
                  path₂ _ (isVarSub_weakenSub [()] hAmb) _ _ _ body rest hReach)
  | _, _, _, ambient, hAmb, valuation, ambP, valP, (), .op (.inl (.multiLambda n names)) (.cons body .nil), path₁, hReach => by
      cases path₁ with
      | nil => have h := hReach slotProbeL; cases h
      | cons i rest =>
          cases i with
          | succ _ => have h := hReach slotProbeL; cases h
          | zero =>
              exact movePathWith_wrap_append 0 (movePathWith_multiLambda_eq gChildPath n names _ _)
                (movePathWith_multiLambda_eq gChildPath n names _ _)
                (movePathWith_readback_instantiate_append hFlat gChildPath values targetSlot hSlot
                  path₂ _ (isVarSub_weakenSub (List.replicate n ()) hAmb) _ _ _ body rest hReach)
  | _, _, _, ambient, hAmb, valuation, ambP, valP, (), .op (.inl .subst) (.cons body (.cons repl .nil)), path₁, hReach => by
      cases path₁ with
      | nil => have h := hReach slotProbeL; cases h
      | cons i rest =>
          cases i with
          | zero =>
              exact movePathWith_wrap_append 0 (movePathWith_subst_zero_eq gChildPath _ _ _)
                (movePathWith_subst_zero_eq gChildPath _ _ _)
                (movePathWith_readback_instantiate_append hFlat gChildPath values targetSlot hSlot
                  path₂ _ (isVarSub_weakenSub [()] hAmb) _ _ _ body rest hReach)
          | succ j =>
              cases j with
              | zero =>
                  exact movePathWith_wrap_append 1 (movePathWith_subst_one_eq gChildPath _ _ _)
                    (movePathWith_subst_one_eq gChildPath _ _ _)
                    (movePathWith_readback_instantiate_append hFlat gChildPath values targetSlot hSlot
                      path₂ _ (isVarSub_weakenSub [] hAmb) _ _ _ repl rest hReach)
              | succ _ => have h := hReach slotProbeL; cases h
  | _, _, _, ambient, hAmb, valuation, ambP, valP, (), .op (.inl (.collection kind count restTag)) args, path₁, hReach => by
      cases path₁ with
      | nil => have h := hReach slotProbeL; cases h
      | cons i rest =>
          have hlt : i < ((aritySignature declared).arity (s := ()) (.collection kind count restTag)).length := by
            by_contra hge
            have hA := hReach (fun _ => "A")
            have hB := hReach (fun _ => "B")
            simp only [DerivedSigMor.relabel, ContextualAssignment.instantiate, readbackTerm,
              Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt?, readbackArgs_length,
              ite_eq_right_iff.mpr (fun h => absurd h hge)] at hA hB
            rw [hA] at hB; exact absurd (Option.some.inj hB) (by decide)
          have hArgsReach : ∀ probe : Nat → String,
              ((readbackArgs (ContextualAssignment.instantiateArgs (probeAssign probe) ambP valP
                (DerivedSigMor.relabelArgs (fvarDecl declared) args)))[i]?.bind
                  (Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? · rest)) = some (probe targetSlot) := by
            intro probe
            have h := hReach probe
            simp only [DerivedSigMor.relabel, ContextualAssignment.instantiate, readbackTerm,
              Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt?, readbackArgs_length,
              ite_eq_left_iff.mpr (fun h' => absurd hlt h')] at h
            exact h
          simp only [List.cons_append, DerivedSigMor.relabel, ContextualAssignment.instantiate,
            readbackTerm, movePathWith_collection_eq, readbackArgs_length,
            ite_eq_left_iff.mpr (fun h' => absurd hlt h')]
          rw [movePathWith_readback_instantiateArgs_append hFlat gChildPath values targetSlot hSlot
            path₂ ambient hAmb valuation ambP valP args i rest hArgsReach]
          exact option_bind_map_cons _ _ i

private theorem movePathWith_readback_instantiateArgs_append {declared : List (String × Nat)}
    {d : String → MetaArity (aritySignature declared)}
    {M : List (MetaArity (aritySignature declared))}
    (hFlat : ∀ idx : Fin M.length, (M.get idx).1 = [])
    (gChildPath : String → Nat → Option (List Nat))
    {Γ : Ctx (aritySignature declared)}
    (values : ContextualAssignment (signature (aritySignature declared) d) M Γ)
    (targetSlot : Nat) (hSlot : targetSlot < M.length) (path₂ : List Nat) :
    ∀ {as : List (MetaArity (aritySignature declared))}
      {Ξ Δ Δp : Ctx (aritySignature declared)}
      (ambient : Mettapedia.OSLF.Binding.Sub (signature (aritySignature declared) d) Γ Δ)
      (_ : IsVarSub ambient)
      (valuation : Mettapedia.OSLF.Binding.Sub (signature (aritySignature declared) d) Ξ Δ)
      (ambP : Mettapedia.OSLF.Binding.Sub (signature (aritySignature declared) (fvarDecl declared)) [] Δp)
      (valP : Mettapedia.OSLF.Binding.Sub (signature (aritySignature declared) (fvarDecl declared)) Ξ Δp)
      (ts : Args (withMetas (aritySignature declared) M) as Ξ) (i : Nat) (rest : List Nat),
      (∀ probe : Nat → String,
        ((readbackArgs (ContextualAssignment.instantiateArgs (probeAssign probe) ambP valP
          (DerivedSigMor.relabelArgs (fvarDecl declared) ts)))[i]?.bind
            (Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt? · rest)) = some (probe targetSlot)) →
      ((readbackArgs (ContextualAssignment.instantiateArgs values ambient valuation
          (DerivedSigMor.relabelArgs d ts)))[i]?.bind
          (movePathWith gChildPath · (rest ++ path₂))) =
        ((readbackArgs (ContextualAssignment.instantiateArgs (probeAssign slotProbeL) ambP valP
          (DerivedSigMor.relabelArgs (fvarDecl declared) ts)))[i]?.bind
          (movePathWith gChildPath · rest)).bind fun moved₁ =>
          (movePathWith gChildPath
            (readbackTerm (values ⟨targetSlot, hSlot⟩)) path₂).map (moved₁ ++ ·)
  | [], _, _, _, _, _, _, _, _, .nil, _, _, hReach => by have h := hReach slotProbeL; cases h
  | (bs, ()) :: _, _, _, _, ambient, hAmb, valuation, ambP, valP, .cons head _, 0, rest, hReach => by
      simp only [DerivedSigMor.relabelArgs, ContextualAssignment.instantiateArgs]
      exact movePathWith_readback_instantiate_append hFlat gChildPath values targetSlot hSlot
        path₂ _ (isVarSub_weakenSub bs hAmb) _
        (Mettapedia.OSLF.Binding.ContextualAssignment.weakenSub
          (S := signature (aritySignature declared) (fvarDecl declared)) bs ambP)
        (Mettapedia.OSLF.Binding.liftSub
          (S := signature (aritySignature declared) (fvarDecl declared)) valP bs) head rest hReach
  | _ :: _, _, _, _, ambient, hAmb, valuation, ambP, valP, .cons _ tail, i + 1, rest, hReach => by
      simp only [DerivedSigMor.relabelArgs, ContextualAssignment.instantiateArgs,
        readbackArgs, List.getElem?_cons_succ]
      exact movePathWith_readback_instantiateArgs_append hFlat gChildPath values targetSlot hSlot
        path₂ ambient hAmb valuation ambP valP tail i rest hReach
end

private theorem flat_mapArities_replicate {a₁ a₂ : List (String × Nat)}
    (sortMap : (aritySignature a₁).Srt → (aritySignature a₂).Srt) (n : Nat) :
    ∀ idx : Fin (mapArities sortMap (List.replicate n ([], ()))).length,
      ((mapArities sortMap (List.replicate n ([], ()))).get idx).1 = [] := by
  intro idx; rw [List.get_eq_getElem]; simp [mapArities, mapArity]

private theorem readbackTerm_slots_mapArgs {a₁ a₂ : List (String × Nat)}
    (F : DerivedSigMor (aritySignature a₁) (aritySignature a₂)) :
    ∀ {as : List (MetaArity (aritySignature a₁))} {Γ : Ctx (aritySignature a₁)} {Δ : Ctx (aritySignature a₂)}
      (ν : VarMap F.sortMap Γ Δ)
      (ts : Args (signature (aritySignature a₁) (fvarDecl a₁)) as Γ)
      (i : Nat) (h : i < (mapArities F.sortMap as).length),
      ∃ (_ : i < as.length),
        (readbackArgs (F.mapArgs (fvarDecl a₁) ν ts))[i]? =
          some (readbackTerm (DerivedSigMor.slots (F.mapArgs (fvarDecl a₁) ν ts) ⟨i, h⟩))
  | [], _, _, _, .nil, _, h => absurd h (by simp [mapArities])
  | _ :: _, _, _, _, .cons _ _, 0, _ => ⟨Nat.zero_lt_succ _, rfl⟩
  | _ :: rest, _, _, ν, .cons _ tail, i + 1, h => by
      have h' : i < (mapArities F.sortMap rest).length := by
        simpa [mapArities] using Nat.lt_of_succ_lt_succ h
      obtain ⟨hi, eq⟩ := readbackTerm_slots_mapArgs F ν tail i h'
      exact ⟨Nat.succ_lt_succ hi, eq⟩

private theorem readback_slots_fvar_of_formPatternList {a₁ a₂ : List (String × Nat)}
    (F : DerivedSigMor (aritySignature a₁) (aritySignature a₂)) :
    ∀ (d : Nat) (xs : List Pattern) (h : maxBVarDepthList xs ≤ d)
      (ts : Args (signature (aritySignature a₁) (fvarDecl a₁))
        (List.replicate xs.length ([], ())) (List.replicate d ()))
      (_ : formPatternList a₁ d xs h = .ok ts)
      {Δ : Ctx (aritySignature a₂)}
      (ν : VarMap F.sortMap (List.replicate d ()) Δ)
      (i : Nat) (hLen : i < (mapArities F.sortMap (List.replicate xs.length ([], ()))).length)
      (name : String) (_ : xs[i]? = some (.fvar name)),
      readbackTerm (DerivedSigMor.slots (F.mapArgs (fvarDecl a₁) ν ts) ⟨i, hLen⟩) = .fvar name
  | _, [], _, _, _, _, _, _, hLen, _, _ => absurd hLen (by simp [mapArities])
  | d, p :: ps, h, ts, ht, _, ν, 0, _, name, hFvar => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hFvar
      subst hFvar
      simp only [formPatternList, formPattern, bind, Except.bind, pure, Except.pure] at ht
      obtain ⟨_, _, hEq⟩ := except_bind_eq_ok ht; cases hEq; rfl
  | d, p :: ps, h, ts, ht, _, ν, i + 1, hLen, name, hFvar => by
      simp only [List.getElem?_cons_succ] at hFvar
      simp only [formPatternList, bind, Except.bind, pure, Except.pure] at ht
      obtain ⟨_, _, ht⟩ := except_bind_eq_ok ht
      obtain ⟨fps, hfps, hEq⟩ := except_bind_eq_ok ht; cases hEq
      exact readback_slots_fvar_of_formPatternList F d ps _ fps hfps ν i
        (by simpa [mapArities] using Nat.lt_of_succ_lt_succ hLen) name hFvar

/-- **Pattern-Level Equational Characterization of `(f.comp g).childPath`**:
for any `f` satisfying `ChildPathOnTemplate`, any `g`, and any list of placeholder free
variables `xs` with `f.applyPattern (.apply op xs) = .ok tmpl`, the composite's
`childPath op i` equals `g.movePath tmpl` applied to `f.childPath op i` — as an exact
equation (covering both `some` and `none`). -/
theorem SourceInterpretation.comp_childPath_eq_movePath
    {r₁ r₂ r₃ : List GrammarRule} {a₁ a₂ a₃ : List (String × Nat)}
    (f : SourceInterpretation r₁ r₂ a₁ a₂) (g : SourceInterpretation r₂ r₃ a₂ a₃)
    (hAcc : f.ChildPathOnTemplate)
    (op : String) (xs : List Pattern) (i : Nat) (name : String)
    (hFvar : xs[i]? = some (.fvar name))
    {tmpl : Pattern} (hf : f.applyPattern (.apply op xs) = .ok tmpl) :
    (f.comp g).childPath op i = (f.childPath op i).bind (g.movePath tmpl) := by
  have hi : i < xs.length := (List.getElem?_eq_some_iff.mp hFvar).1
  cases hfc : f.childPath op i with
  | none => rw [SourceInterpretation.comp_childPath, hfc]; rfl
  | some first =>
      unfold SourceInterpretation.applyPattern applyErased at hf
      simp only [bind, Except.bind, pure, Except.pure] at hf
      obtain ⟨t, ht, hEq⟩ := except_bind_eq_ok hf; cases hEq
      simp only [formPattern, bind, Except.bind, pure, Except.pure] at ht
      obtain ⟨ok, _, ht⟩ := except_bind_eq_ok ht
      obtain ⟨formedArgs, hArgs, ht⟩ := except_bind_eq_ok ht; cases ht
      have hReach := hAcc.reaches op xs.length ok.down i hi first hfc
      have hProbe := hAcc.probe_agrees g.childPath op xs.length ok.down i hi first hfc
      change compChildPath f.erased f.childPath g.childPath op i = movePathWith g.childPath _ first
      rw [hProbe]
      have hLen : i < (mapArities f.erased.sortMap (List.replicate xs.length ([], ()))).length := by
        simpa [mapArities] using hi
      have hFill := movePathWith_readback_instantiate_append
        (flat_mapArities_replicate f.erased.sortMap xs.length) g.childPath
        (DerivedSigMor.slots (f.erased.mapArgs (fvarDecl a₁) (mapVar f.erased.sortMap) formedArgs))
        i hLen [] (fun _ v => .var v) isVarSub_id DerivedSigMor.emptySub
        (fun _ v => .var v) DerivedSigMor.emptySub
        (f.erased.template (sort := ()) (.apply op xs.length ok.down)) first hReach
      have hRead : readbackTerm (DerivedSigMor.slots
          (f.erased.mapArgs (fvarDecl a₁) (mapVar f.erased.sortMap) formedArgs) ⟨i, hLen⟩) = .fvar name :=
        readback_slots_fvar_of_formPatternList f.erased (maxBVarDepth (.apply op xs)) xs _
          formedArgs hArgs (mapVar f.erased.sortMap) i hLen name hFvar
      simp only [List.append_nil, hRead, movePathWith, Option.map_some, List.append_nil] at hFill
      change movePathWith g.childPath (templatePattern slotProbeL
          (f.erased.template (sort := ()) (.apply op xs.length ok.down))) first =
        movePathWith g.childPath
          (readbackTerm (DerivedSigMor.fill
            (DerivedSigMor.slots (f.erased.mapArgs (fvarDecl a₁) (mapVar f.erased.sortMap) formedArgs))
            (DerivedSigMor.relabel (f.erased.mapDeclaration (fvarDecl a₁))
              (f.erased.template (sort := ()) (.apply op xs.length ok.down))))) first
      unfold DerivedSigMor.fill templatePattern
      rw [hFill]
      exact (Option.bind_fun_some _).symm

mutual
private theorem comp_movePath_term {r₁ r₂ r₃ : List GrammarRule} {a₁ a₂ a₃ : List (String × Nat)}
    (f : SourceInterpretation r₁ r₂ a₁ a₂) (g : SourceInterpretation r₂ r₃ a₂ a₃)
    (hAcc : f.ChildPathOnTemplate) (hCore : PreservesCoreForms f.erased) :
    ∀ {Γ : Ctx (aritySignature a₁)} {Δ : Ctx (aritySignature a₂)} (ν : VarMap f.erased.sortMap Γ Δ)
      {s : (aritySignature a₁).Srt}
      (t : Term (signature (aritySignature a₁) (fvarDecl a₁)) Γ s) (path : List Nat),
      (f.comp g).movePath (readbackTerm t) path =
        (f.movePath (readbackTerm t) path).bind
          (g.movePath (readbackTerm (f.erased.mapTerm (fvarDecl a₁) ν t)))
  | _, _, _, (), .var _, path => by
      simp [SourceInterpretation.movePath, readbackTerm, movePathWith]
  | _, _, _, (), .op (.inr (.mk _)) args, path => by
      cases args; cases path <;>
        simp [SourceInterpretation.movePath, readbackTerm, DerivedSigMor.mapTerm, movePathWith]
  | _, _, ν, (), .op (.inl (.apply op n ok)) args, path => by
      cases path with
      | nil => simp [SourceInterpretation.movePath, readbackTerm, movePathWith]
      | cons i rest =>
          simp only [SourceInterpretation.movePath, readbackTerm, movePathWith_apply_eq]
          cases hfc : f.childPath op i with
          | none => rw [SourceInterpretation.comp_childPath, hfc]; rfl
          | some first =>
              by_cases hi : i < n
              · have hLen : i < (mapArities f.erased.sortMap (List.replicate n ([], ()))).length := by
                  simpa [mapArities] using hi
                have hiAr : i < ((signature (aritySignature a₁) (fvarDecl a₁)).arity (s := ())
                    (Sum.inl (ArityOp.apply op n ok))).length := by
                  simpa [signature, aritySignature, arityOpArity] using hi
                have hReach := hAcc.reaches op n ok i hi first hfc
                have hProbe := hAcc.probe_agrees g.childPath op n ok i hi first hfc
                have hArgsIH := comp_movePath_args f g hAcc hCore ν args i hiAr hLen rest
                change (compChildPath f.erased f.childPath g.childPath op i).bind _ = _
                rw [hProbe]; simp only [Option.bind_some]
                have hFill := fun (p₂ : List Nat) =>
                  movePathWith_readback_instantiate_append
                    (flat_mapArities_replicate f.erased.sortMap n) g.childPath
                    (DerivedSigMor.slots (f.erased.mapArgs (fvarDecl a₁) ν args))
                    i hLen p₂ (fun _ v => .var v) isVarSub_id DerivedSigMor.emptySub
                    (fun _ v => .var v) DerivedSigMor.emptySub
                    (f.erased.template (sort := ()) (.apply op n ok)) first hReach
                cases hm : (readbackArgs args)[i]?.bind (movePathWith f.childPath · rest) with
                | none =>
                    rw [hArgsIH, hm]
                    cases movePathWith g.childPath
                      (templatePattern slotProbeL (f.erased.template (sort := ()) (.apply op n ok))) first <;> rfl
                | some rest₁ =>
                    rw [hArgsIH, hm, Option.bind_some]
                    simp only [Option.map_some, Option.bind_some]
                    change (movePathWith g.childPath
                        (templatePattern slotProbeL (f.erased.template (sort := ()) (.apply op n ok))) first).bind
                        (fun x => (movePathWith g.childPath
                          (readbackTerm (DerivedSigMor.slots (f.erased.mapArgs (fvarDecl a₁) ν args) ⟨i, hLen⟩)) rest₁).map (x ++ ·)) =
                      movePathWith g.childPath
                        (readbackTerm (DerivedSigMor.fill
                          (DerivedSigMor.slots (f.erased.mapArgs (fvarDecl a₁) ν args))
                          (DerivedSigMor.relabel (f.erased.mapDeclaration (fvarDecl a₁))
                            (f.erased.template (sort := ()) (.apply op n ok))))) (first ++ rest₁)
                    unfold DerivedSigMor.fill templatePattern
                    exact (hFill rest₁).symm
              · have hNone : (readbackArgs args)[i]? = none := by
                  rw [List.getElem?_eq_none_iff, readbackArgs_length]
                  have hArLen : ((signature (aritySignature a₁) (fvarDecl a₁)).arity (s := ())
                      (Sum.inl (ArityOp.apply op n ok))).length = n := by
                    simp [signature, aritySignature, arityOpArity]
                  rw [hArLen]; exact Nat.not_lt.mp hi
                simp only [hNone, Option.bind_none, Option.map_none]
                cases (f.comp g).childPath op i <;> rfl
  | _, _, ν, (), .op (.inl (.lambda name)) (.cons body .nil), path => by
      have hMap : readbackTerm (f.erased.mapTerm (fvarDecl a₁) ν
          (Term.op (S := signature (aritySignature a₁) (fvarDecl a₁)) (s := ())
            (.inl (.lambda name)) (.cons body .nil))) =
          .lambda name (readbackTerm (f.erased.mapTerm (fvarDecl a₁) (liftVarMap f.erased.sortMap ν [()]) body)) :=
        hCore.on_lambda (name := name) (f.erased.mapArgs (fvarDecl a₁) ν (.cons body .nil))
      rw [hMap]
      change movePathWith (f.comp g).childPath (.lambda name (readbackTerm body)) path =
        (movePathWith f.childPath (.lambda name (readbackTerm body)) path).bind
          (movePathWith g.childPath (.lambda name (readbackTerm (f.erased.mapTerm (fvarDecl a₁) (liftVarMap f.erased.sortMap ν [()]) body))))
      cases path with
      | nil => simp [movePathWith]
      | cons i rest =>
          cases i with
          | succ _ => simp [movePathWith]
          | zero =>
              rw [movePathWith_lambda_eq, movePathWith_lambda_eq]
              exact (congrArg (Option.map (0 :: ·))
                (comp_movePath_term f g hAcc hCore (liftVarMap f.erased.sortMap ν [()]) body rest)).trans
                (option_map_bind_step 0 _ _ _ (movePathWith_lambda_eq g.childPath name _))
  | _, _, ν, (), .op (.inl (.multiLambda n names)) (.cons body .nil), path => by
      have hMap : readbackTerm (f.erased.mapTerm (fvarDecl a₁) ν
          (Term.op (S := signature (aritySignature a₁) (fvarDecl a₁)) (s := ())
            (.inl (.multiLambda n names)) (.cons body .nil))) =
          .multiLambda n names (readbackTerm (f.erased.mapTerm (fvarDecl a₁) (liftVarMap f.erased.sortMap ν (List.replicate n ())) body)) :=
        hCore.on_multiLambda (n := n) (names := names) (f.erased.mapArgs (fvarDecl a₁) ν (.cons body .nil))
      rw [hMap]
      change movePathWith (f.comp g).childPath (.multiLambda n names (readbackTerm body)) path =
        (movePathWith f.childPath (.multiLambda n names (readbackTerm body)) path).bind
          (movePathWith g.childPath (.multiLambda n names (readbackTerm (f.erased.mapTerm (fvarDecl a₁) (liftVarMap f.erased.sortMap ν (List.replicate n ())) body))))
      cases path with
      | nil => simp [movePathWith]
      | cons i rest =>
          cases i with
          | succ _ => simp [movePathWith]
          | zero =>
              rw [movePathWith_multiLambda_eq, movePathWith_multiLambda_eq]
              exact (congrArg (Option.map (0 :: ·))
                (comp_movePath_term f g hAcc hCore (liftVarMap f.erased.sortMap ν (List.replicate n ())) body rest)).trans
                (option_map_bind_step 0 _ _ _ (movePathWith_multiLambda_eq g.childPath n names _))
  | _, _, ν, (), .op (.inl .subst) (.cons body (.cons repl .nil)), path => by
      have hMap : readbackTerm (f.erased.mapTerm (fvarDecl a₁) ν
          (Term.op (S := signature (aritySignature a₁) (fvarDecl a₁)) (s := ())
            (.inl .subst) (.cons body (.cons repl .nil)))) =
          .subst (readbackTerm (f.erased.mapTerm (fvarDecl a₁) (liftVarMap f.erased.sortMap ν [()]) body))
            (readbackTerm (f.erased.mapTerm (fvarDecl a₁) (liftVarMap f.erased.sortMap ν []) repl)) :=
        hCore.on_subst (f.erased.mapArgs (fvarDecl a₁) ν (.cons body (.cons repl .nil)))
      rw [hMap]
      change movePathWith (f.comp g).childPath (.subst (readbackTerm body) (readbackTerm repl)) path =
        (movePathWith f.childPath (.subst (readbackTerm body) (readbackTerm repl)) path).bind
          (movePathWith g.childPath (.subst
            (readbackTerm (f.erased.mapTerm (fvarDecl a₁) (liftVarMap f.erased.sortMap ν [()]) body))
            (readbackTerm (f.erased.mapTerm (fvarDecl a₁) (liftVarMap f.erased.sortMap ν []) repl))))
      cases path with
      | nil => simp [movePathWith]
      | cons i rest =>
          cases i with
          | zero =>
              rw [movePathWith_subst_zero_eq, movePathWith_subst_zero_eq]
              exact (congrArg (Option.map (0 :: ·))
                (comp_movePath_term f g hAcc hCore (liftVarMap f.erased.sortMap ν [()]) body rest)).trans
                (option_map_bind_step 0 _ _ _ (movePathWith_subst_zero_eq g.childPath _ _))
          | succ j =>
              cases j with
              | zero =>
                  rw [movePathWith_subst_one_eq, movePathWith_subst_one_eq]
                  exact (congrArg (Option.map (1 :: ·))
                    (comp_movePath_term f g hAcc hCore (liftVarMap f.erased.sortMap ν []) repl rest)).trans
                    (option_map_bind_step 1 _ _ _ (movePathWith_subst_one_eq g.childPath _ _))
              | succ _ => simp [movePathWith]
  | _, _, ν, (), .op (.inl (.collection kind count restTag)) args, path => by
      have hMap : readbackTerm (f.erased.mapTerm (fvarDecl a₁) ν
          (Term.op (S := signature (aritySignature a₁) (fvarDecl a₁)) (s := ())
            (.inl (.collection kind count restTag)) args)) =
          .collection kind (readbackArgs (f.erased.mapArgs (fvarDecl a₁) ν args)) restTag :=
        hCore.on_collection (k := kind) (count := count) (rest := restTag)
          (f.erased.mapArgs (fvarDecl a₁) ν args)
      rw [hMap]
      change movePathWith (f.comp g).childPath (.collection kind (readbackArgs args) restTag) path =
        (movePathWith f.childPath (.collection kind (readbackArgs args) restTag) path).bind
          (movePathWith g.childPath (.collection kind (readbackArgs (f.erased.mapArgs (fvarDecl a₁) ν args)) restTag))
      cases path with
      | nil => simp [movePathWith]
      | cons i rest =>
          simp only [movePathWith_collection_eq]
          have hSrcLen : (readbackArgs args).length = count := by
            rw [readbackArgs_length]; simp [aritySignature, arityOpArity]
          have hMapLen : (readbackArgs (f.erased.mapArgs (fvarDecl a₁) ν args)).length = count :=
            (readbackArgs_length (d := f.erased.mapDeclaration (fvarDecl a₁))
              (f.erased.mapArgs (fvarDecl a₁) ν args)).trans (by simp [mapArities, aritySignature, arityOpArity])
          rw [hSrcLen]
          by_cases hi : i < count
          · have hLen : i < (mapArities f.erased.sortMap (List.replicate count ([], ()))).length := by
              simpa [mapArities] using hi
            have hiAr : i < ((signature (aritySignature a₁) (fvarDecl a₁)).arity (s := ())
                (Sum.inl (ArityOp.collection kind count restTag))).length := by
              simpa [signature, aritySignature, arityOpArity] using hi
            have hArgsIH := comp_movePath_args f g hAcc hCore ν args i hiAr hLen rest
            have ⟨_, hSlotEq⟩ := readbackTerm_slots_mapArgs f.erased ν args i hLen
            simp only [ite_eq_left_iff.mpr (fun h => absurd hi h), hArgsIH]
            cases (readbackArgs args)[i]?.bind (movePathWith f.childPath · rest) with
            | none => rfl
            | some rest₁ =>
                simp only [Option.map_some, Option.bind_some, movePathWith_collection_eq,
                  hMapLen, ite_eq_left_iff.mpr (fun h => absurd hi h), hSlotEq]
          · simp only [ite_eq_right_iff.mpr (fun h => absurd h hi)]
            by_cases hTail : (restTag.isSome && i == count && rest.isEmpty) = true
            · simp only [hTail, ↓reduceIte, Option.bind_some]
              have hParts : restTag.isSome = true ∧ (i == count) = true ∧ rest = [] := by
                simp only [Bool.and_eq_true, List.isEmpty_iff] at hTail
                exact ⟨hTail.1.1, hTail.1.2, hTail.2⟩
              rcases hParts with ⟨h1, h2, h3⟩; subst h3
              rw [movePathWith_collection_eq, hMapLen, ite_eq_right_iff.mpr (fun h => absurd h hi)]
              simp only [h1, h2, List.isEmpty_nil, Bool.and_self, ↓reduceIte]
            · simp only [Bool.not_eq_true] at hTail
              simp only [hTail, Bool.false_eq_true, ↓reduceIte, Option.bind_none]

private theorem comp_movePath_args {r₁ r₂ r₃ : List GrammarRule} {a₁ a₂ a₃ : List (String × Nat)}
    (f : SourceInterpretation r₁ r₂ a₁ a₂) (g : SourceInterpretation r₂ r₃ a₂ a₃)
    (hAcc : f.ChildPathOnTemplate) (hCore : PreservesCoreForms f.erased) :
    ∀ {as : List (MetaArity (aritySignature a₁))} {Γ : Ctx (aritySignature a₁)} {Δ : Ctx (aritySignature a₂)}
      (ν : VarMap f.erased.sortMap Γ Δ)
      (ts : Args (signature (aritySignature a₁) (fvarDecl a₁)) as Γ)
      (i : Nat) (_ : i < as.length) (hLen : i < (mapArities f.erased.sortMap as).length) (rest : List Nat),
      ((readbackArgs ts)[i]?.bind (movePathWith (f.comp g).childPath · rest)) =
        ((readbackArgs ts)[i]?.bind (movePathWith f.childPath · rest)).bind
          (movePathWith g.childPath
            (readbackTerm (DerivedSigMor.slots (f.erased.mapArgs (fvarDecl a₁) ν ts) ⟨i, hLen⟩)))
  | [], _, _, _, .nil, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | (bs, ()) :: _, _, _, ν, .cons head _, 0, _, _, rest =>
      comp_movePath_term f g hAcc hCore (liftVarMap f.erased.sortMap ν bs) head rest
  | _ :: _, _, _, ν, .cons _ tail, i + 1, hi, hLen, rest => by
      simp only [readbackArgs, List.getElem?_cons_succ, DerivedSigMor.mapArgs]
      exact comp_movePath_args f g hAcc hCore ν tail i (Nat.lt_of_succ_lt_succ hi)
        (by simpa [mapArities] using Nat.lt_of_succ_lt_succ hLen) rest
end

/-- **General Composition Law for `SourceInterpretation.movePath`**:
direct path relocation under `f.comp g` equals successive path relocation under `f` then `g`
on EVERY pattern `p` (with distinct variables, repeated variables beneath binders, nested
derived templates, collections, or substitutions) whenever `f.applyPattern p = .ok q`. -/
theorem SourceInterpretation.comp_movePath
    {r₁ r₂ r₃ : List GrammarRule} {a₁ a₂ a₃ : List (String × Nat)}
    (f : SourceInterpretation r₁ r₂ a₁ a₂) (g : SourceInterpretation r₂ r₃ a₂ a₃)
    (hAcc : f.ChildPathOnTemplate) (hCore : PreservesCoreForms f.erased)
    {p q : Pattern} (hf : f.applyPattern p = .ok q) (path : List Nat) :
    (f.comp g).movePath p path = (f.movePath p path).bind (g.movePath q) := by
  unfold SourceInterpretation.applyPattern applyErased at hf
  simp only [bind, Except.bind, pure, Except.pure] at hf
  obtain ⟨t, ht, hq⟩ := except_bind_eq_ok hf; cases hq
  have hRead := readback_formPattern a₁ (maxBVarDepth p) p (Nat.le_refl _) t ht
  have hRes := comp_movePath_term f g hAcc hCore (mapVar f.erased.sortMap) t path
  rw [hRead] at hRes; exact hRes

end Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationAgreement
