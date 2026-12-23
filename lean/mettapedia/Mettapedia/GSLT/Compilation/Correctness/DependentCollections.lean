module

public import Mettapedia.GSLT.Compilation.Correctness.DependentDerivations
public import Mettapedia.GSLT.Compilation.Correctness.DependentSeparation
public import Mettapedia.GSLT.Compilation.Correctness.MemberClasses
public import Mettapedia.TypeTheory.IndexedContainer

/-!
# Dependent collection fields in a single typed endpoint (Option 2 prototype)

Internalizes collection type formers (`List`/`Vec`, `Bag`, `Set`), literal constructors, and
splice constructors as reserved declared `Profile`s inside `ParameterizedPiSigmaId`'s `Tower.rules`,
without modifying `Presentation.Tm`, `DependentSeparation`, or `DependentMovementTyping`.

Because `Coll k A`, `collLit k A xs`, and `collSplice k A xs rest` are ordinary `Profile`
applications:
1. `A ≡ B → Coll k A ≡ Coll k B` holds immediately via `Conv` congruence on `.app`;
2. every element `xᵢ` of a literal or splice is checked at `Γ ⊢ xᵢ : A` by `recoverTelescope`;
3. `Coll k (El a)` remains `rigid`, so the unchanged `DependentFormation.mismatchAt_refutes`
   directly refutes index mismatches and heterogeneous element mixtures;
4. `CollCondition.each` iterates over `PremiseValues.Classes.visits` (preserving order/multiplicity
   for vectors/bags, and deduplicating sets strictly through the declared equality) while keeping
   the entire enclosing dependent telescope in scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentCollections

open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.GSLT.LanguageDef.DependentSignatures (Profile)
open Mettapedia.TypeTheory (IndexedContainer)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ConversionCoherence
open Mettapedia.GSLT.Compilation.Correctness.DependentFormation
  (Registration Program Query Answers)
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
  (Term Context Assignment Declaration Signature Call Request Family Check slots)
open Mettapedia.GSLT.Compilation.Correctness.PremiseValues (Classes)
open Mettapedia.GSLT.Compilation.Hosting.Premises
open Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn (Body withoutFresh)

/-! ## Part 1: Reserved collection profiles and rigid syntax -/

/-- Canonical universe `Type` at tower level zero. -/
abbrev type0 {n : Nat} : Tower.Tm n := .head (.sort Tower.zero)

abbrev collKindTag : CollType → String
  | .vec => "vec"
  | .hashBag => "bag"
  | .hashSet => "set"

theorem collKindTag_injective : Function.Injective collKindTag := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [collKindTag] at h)

/-- Reserved type-former constant name for collection kind `k`. -/
abbrev collTyName (k : CollType) : DeclName :=
  Lean.Name.mkStr2 "__coll_ty" (collKindTag k)

/-- Reserved `m`-ary collection literal constant name for kind `k`. -/
abbrev collLitName (k : CollType) (m : Nat) : DeclName :=
  Lean.Name.mkStr3 "__coll_lit" (collKindTag k) (toString m)

/-- Reserved `m`-prefix splice constant name for kind `k`. -/
abbrev collSpliceName (k : CollType) (m : Nat) : DeclName :=
  Lean.Name.mkStr3 "__coll_splice" (collKindTag k) (toString m)

/-- Telescope `[A : Type, x_0 : A, ..., x_{m-1} : A]`.
In `elemArgCtx m`, `A` always sits at de Bruijn index `Fin.last m`. -/
def elemArgCtx : (m : Nat) → Tower.Ctx (m + 1)
  | 0 => .snoc .nil type0
  | m + 1 => .snoc (elemArgCtx m) (.var (Fin.last m))

theorem lookup_elemArgCtx_last (m : Nat) :
    (elemArgCtx m).lookup (Fin.last m) = type0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change rename wk ((elemArgCtx m).lookup (Fin.last m)) = type0
      rw [ih]; rfl

theorem lookup_elemArgCtx_castSucc (m : Nat) (j : Fin m) :
    (elemArgCtx m).lookup j.castSucc = .var (Fin.last m) := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro i
        change rename wk ((elemArgCtx m).lookup i.castSucc) = .var (Fin.last (m + 1))
        rw [ih i]; rfl

/-- Left-associated application spine `(((f a_0) a_1) ... a_{k-1})`. -/
def appSpine {n : Nat} (head : Tower.Tm n) : List (Tower.Tm n) → Tower.Tm n
  | [] => head
  | a :: as => appSpine (.app head a) as

/-- Reserved collection type former `Coll k A`. -/
def collTy {n : Nat} (k : CollType) (A : Tower.Tm n) : Tower.Tm n :=
  .app (.const (collTyName k)) A

/-- Reserved collection literal `collLit k A [x_0, ..., x_{m-1}]`. -/
def collLit {n : Nat} (k : CollType) (A : Tower.Tm n) (xs : List (Tower.Tm n)) : Tower.Tm n :=
  appSpine (.app (.const (collLitName k xs.length)) A) xs

/-- Reserved collection splice `collSplice k A [x_0, ..., x_{m-1}] rest`. -/
def collSplice {n : Nat} (k : CollType) (A : Tower.Tm n) (xs : List (Tower.Tm n))
    (rest : Tower.Tm n) : Tower.Tm n :=
  .app (appSpine (.app (.const (collSpliceName k xs.length)) A) xs) rest

/-- Profile `Coll k : (A : Type) → Type`. -/
def collTyProfile : Profile Tower.Head where
  arity := 1
  arguments := .snoc .nil type0
  result := type0

/-- Profile `collLit k m : (A : Type) → A → ... → A → Coll k A`. -/
def collLitProfile (k : CollType) (m : Nat) : Profile Tower.Head where
  arity := m + 1
  arguments := elemArgCtx m
  result := collTy k (.var (Fin.last m))

/-- Profile `collSplice k m : (A : Type) → A → ... → A → Coll k A → Coll k A`. -/
def collSpliceProfile (k : CollType) (m : Nat) : Profile Tower.Head where
  arity := m + 2
  arguments := .snoc (elemArgCtx m) (collTy k (.var (Fin.last m)))
  result := collTy k (.var (Fin.last (m + 1)))

/-- Substitution matching `elemArgCtx xs.length` for element type `A` and elements `xs`. -/
def elemSub {n : Nat} (A : Tower.Tm n) (xs : List (Tower.Tm n)) :
    Sub Tower.Head (xs.length + 1) n :=
  DependentFormation.assignment (A :: xs) (by simp)

/-- Substitution matching `collSpliceProfile k xs.length` for `A`, `xs`, and `rest`. -/
def spliceSub {n : Nat} (A : Tower.Tm n) (xs : List (Tower.Tm n)) (rest : Tower.Tm n) :
    Sub Tower.Head (xs.length + 2) n :=
  DependentFormation.assignment (A :: xs ++ [rest]) (by simp)

theorem appSpine_snoc {n : Nat} (f : Tower.Tm n) (xs : List (Tower.Tm n)) (a : Tower.Tm n) :
    appSpine f (xs ++ [a]) = .app (appSpine f xs) a := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

theorem applyClosed_assignment {n : Nat} {k : Nat} (Δ : Tower.Ctx k)
    (xs : List (Tower.Tm n)) (hLen : xs.length = k) (f : Tower.Tm n) :
    TelescopeAbstraction.applyClosed Δ (DependentFormation.assignment xs hLen) f =
      appSpine f xs := by
  induction Δ generalizing xs with
  | nil =>
      cases xs with
      | nil => rfl
      | cons _ _ => cases hLen
  | @snoc m Δ' _ ih =>
      induction xs using List.reverseRecOn with
      | nil => cases hLen
      | append_singleton init last _ =>
          have hInit : init.length = m := by simp at hLen; omega
          rw [TelescopeAbstraction.applyClosed, appSpine_snoc]
          congr 1
          · have hSub : (fun i : Fin m => DependentFormation.assignment (init ++ [last]) hLen i.succ) =
                DependentFormation.assignment init hInit := by
              funext i
              simp only [DependentFormation.assignment, List.get_eq_getElem]
              have hRev : (i.succ.rev : Nat) = i.rev.val := by
                simp only [Fin.val_rev, Fin.val_succ]; omega
              have hLt : i.rev.val < init.length := by rw [hInit]; exact i.rev.isLt
              simp only [hRev, List.getElem_append_left hLt]
            rw [hSub, ih init hInit]
          · simp only [DependentFormation.assignment, List.get_eq_getElem, Fin.val_rev, Fin.val_zero]
            have hIdx : m + 1 - (0 + 1) = init.length := by omega
            simp [hIdx]

theorem collLit_eq_apply {n : Nat} (k : CollType) (A : Tower.Tm n) (xs : List (Tower.Tm n)) :
    (collLitProfile k xs.length).apply (.const (collLitName k xs.length)) (elemSub A xs) =
      collLit k A xs := by
  unfold Profile.apply collLitProfile elemSub collLit
  rw [applyClosed_assignment]
  rfl

theorem collSplice_eq_apply {n : Nat} (k : CollType) (A : Tower.Tm n) (xs : List (Tower.Tm n))
    (rest : Tower.Tm n) :
    (collSpliceProfile k xs.length).apply (.const (collSpliceName k xs.length)) (spliceSub A xs rest) =
      collSplice k A xs rest := by
  unfold Profile.apply collSpliceProfile spliceSub collSplice
  rw [applyClosed_assignment]
  change appSpine (.app (.const (collSpliceName k xs.length)) A) (xs ++ [rest]) = _
  rw [appSpine_snoc]

theorem elemSub_last {n : Nat} (A : Tower.Tm n) (xs : List (Tower.Tm n)) :
    elemSub A xs (Fin.last xs.length) = A := by
  simp [elemSub, DependentFormation.assignment]

theorem elemSub_castSucc {n : Nat} (A : Tower.Tm n) (xs : List (Tower.Tm n))
    (j : Fin xs.length) :
    elemSub A xs j.castSucc = xs[xs.length - 1 - j.val]'(by omega) := by
  simp only [elemSub, DependentFormation.assignment, List.get_eq_getElem, Fin.val_rev,
    Fin.val_castSucc]
  have hPos : xs.length + 1 - (j.val + 1) = (xs.length - 1 - j.val) + 1 := by omega
  simp [hPos]

theorem collTy_rigid {n : Nat} (k : CollType) (A : Tower.Tm n) :
    DependentFormation.rigid (collTy k A) = DependentFormation.rigid A := by
  simp [collTy, DependentFormation.rigid]

theorem subst_collTy {n m : Nat} (σ : Sub Tower.Head n m) (k : CollType) (A : Tower.Tm n) :
    subst σ (collTy k A) = collTy k (subst σ A) := rfl

theorem subst_appSpine {n m : Nat} (σ : Sub Tower.Head n m) (f : Tower.Tm n)
    (xs : List (Tower.Tm n)) :
    subst σ (appSpine f xs) = appSpine (subst σ f) (xs.map (subst σ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

theorem subst_collLit {n m : Nat} (σ : Sub Tower.Head n m) (k : CollType)
    (A : Tower.Tm n) (xs : List (Tower.Tm n)) :
    subst σ (collLit k A xs) = collLit k (subst σ A) (xs.map (subst σ)) := by
  unfold collLit
  rw [subst_appSpine]
  simp [subst]

/-- **Conversion congruence for collection types:** `A ≡ B → Coll k A ≡ Coll k B`. -/
theorem conv_collTy {R : Rules Tower.Head} {n : Nat} (k : CollType) {A B : Tower.Tm n}
    (h : Conv R.headEq A B R.computation) :
    Conv R.headEq (collTy k A) (collTy k B) R.computation := by
  induction h with
  | refl t => exact .refl (collTy k t)
  | rel _ _ s => exact .rel _ _ (.congAppArg s)
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-! ## Part 2: Member extraction, splice homomorphism, indexed containers, and declared equalities -/

theorem arguments_appSpine {n : Nat} (c : DeclName) (xs acc : List (Tower.Tm n)) :
    DependentFormation.arguments (appSpine (.const c) xs) acc = some (c, xs ++ acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
      -- appSpine (.const c) (x :: xs) = appSpine (.app (.const c) x) xs
      -- Prove via general head helper below
      have hGen : ∀ (h : Tower.Tm n) (ys bs : List (Tower.Tm n)),
          DependentFormation.arguments (appSpine h ys) bs =
            DependentFormation.arguments h (ys ++ bs) := by
        intro h ys
        induction ys generalizing h with
        | nil => intro bs; rfl
        | cons y ys' ihy =>
            intro bs
            exact (ihy (.app h y) bs).trans (by simp [DependentFormation.arguments])
      exact (hGen (.const c) (x :: xs) acc).trans rfl

/-- Structurally recursive member extractor handling arbitrary nested splices cleanly. -/
def entriesRec (k : CollType) : {n : Nat} → Tower.Tm n → Option (List (Tower.Tm n))
  | _, t =>
      match t with
      | .app _ tail =>
          match DependentFormation.arguments t [] with
          | some (head, _ :: rest) =>
              if head == collLitName k rest.length then
                some rest
              else if 0 < rest.length then
                if head == collSpliceName k (rest.length - 1) then
                  (entriesRec k tail).map (rest.dropLast ++ ·)
                else none
              else none
          | _ => none
      | _ => none

theorem entriesRec_collLit {n : Nat} (k : CollType) (A : Tower.Tm n) (xs : List (Tower.Tm n)) :
    entriesRec k (collLit k A xs) = some xs := by
  have hArg : DependentFormation.arguments (collLit k A xs) [] =
      some (collLitName k xs.length, A :: xs) := by
    unfold collLit
    have h := arguments_appSpine (collLitName k xs.length) (A :: xs) []
    simpa [appSpine] using h
  cases xs with
  | nil =>
      change entriesRec k (.app (.const (collLitName k 0)) A) = some []
      simp [entriesRec, DependentFormation.arguments]
  | cons x xs' =>
      have hShape : ∃ l r, collLit k A (x :: xs') = .app l r := by
        rcases List.eq_nil_or_concat (x :: xs') with hNil | ⟨init, last, hEq⟩
        · cases hNil
        · rw [List.concat_eq_append] at hEq
          refine ⟨appSpine (.app (.const (collLitName k (x :: xs').length)) A) init, last, ?_⟩
          unfold collLit
          rw [hEq, appSpine_snoc]
      obtain ⟨l, r, hEq⟩ := hShape
      rw [hEq]
      simp only [entriesRec]
      rw [← hEq, hArg]
      simp

theorem entriesRec_collSplice {n : Nat} (k : CollType) (A : Tower.Tm n) (xs : List (Tower.Tm n))
    (tail : Tower.Tm n) :
    entriesRec k (collSplice k A xs tail) = (entriesRec k tail).map (xs ++ ·) := by
  have hArg : DependentFormation.arguments (collSplice k A xs tail) [] =
      some (collSpliceName k xs.length, A :: (xs ++ [tail])) := by
    unfold collSplice
    have h := arguments_appSpine (collSpliceName k xs.length) ((A :: xs) ++ [tail]) []
    simpa [appSpine, appSpine_snoc, List.cons_append] using h
  unfold collSplice
  simp only [entriesRec]
  change (match DependentFormation.arguments (collSplice k A xs tail) [] with
    | some (head, _ :: rest) =>
        if head == collLitName k rest.length then some rest
        else if 0 < rest.length then
          if head == collSpliceName k (rest.length - 1) then
            (entriesRec k tail).map (rest.dropLast ++ ·)
          else none
        else none
    | _ => none) = (entriesRec k tail).map (xs ++ ·)
  rw [hArg]
  simp

theorem entriesRec_var {n : Nat} (k : CollType) (i : Fin n) :
    entriesRec k (.var i) = none := rfl

/-- Semantic normal form as an `IndexedContainer.Examples.list` extension. -/
def entriesContainer {n : Nat} (k : CollType) (t : Tower.Tm n) :
    Option (IndexedContainer.Examples.list.Extension (Tower.Tm n) ()) :=
  (entriesRec k t).map (IndexedContainer.Examples.listExtensionEquiv (Tower.Tm n))

theorem entriesContainer_collLit {n : Nat} (k : CollType) (A : Tower.Tm n)
    (xs : List (Tower.Tm n)) :
    entriesContainer k (collLit k A xs) =
      some (IndexedContainer.Examples.listExtensionEquiv (Tower.Tm n) xs) := by
  simp [entriesContainer, entriesRec_collLit]

/-- Universal container-lift law: quantifying over `entriesRec` members is equivalent to
quantifying over every position of the `IndexedContainer` extension. -/
theorem container_all_iff {n : Nat} (k : CollType) (t : Tower.Tm n) (P : Tower.Tm n → Prop) :
    (∃ xs, entriesRec k t = some xs ∧ ∀ x ∈ xs, P x) ↔
    (∃ ext, entriesContainer k t = some ext ∧
      ∀ p : IndexedContainer.Examples.list.Position ext.1, P (ext.2 p)) := by
  unfold entriesContainer
  cases h : entriesRec k t with
  | none => simp
  | some xs =>
      simp only [Option.map_some, Option.some.injEq, exists_eq_left']
      constructor
      · intro hAll p
        exact hAll _ (List.get_mem xs p)
      · intro hPos x hx
        obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hx
        exact hPos p

/-- Context- and type-indexed declared equalities for `Set` duplicate collapse,
reusing `PremiseValues.Classes`. -/
abbrev DependentClasses :=
  ∀ (n : Nat), Tower.Ctx n → Tower.Tm n → Classes (Tower.Tm n)

/-- Canonical structural equality on dependent terms (`Tm.decEq`). -/
def structuralClasses : DependentClasses :=
  fun _ _ _ => Classes.equality

/-- Observed collection members after applying `Classes.visits` (exact occurrences for
vectors/bags, deduplicated representatives for sets under the declared equality). -/
def members (C : DependentClasses) {n : Nat} (Γ : Tower.Ctx n) (k : CollType)
    (elemTy carrier : Tower.Tm n) : Option (List (Tower.Tm n)) :=
  (entriesRec k carrier).map ((C n Γ elemTy).visits k)

theorem members_collLit (C : DependentClasses) {n : Nat} (Γ : Tower.Ctx n)
    (k : CollType) (elemTy A : Tower.Tm n) (xs : List (Tower.Tm n)) :
    members C Γ k elemTy (collLit k A xs) = some ((C n Γ elemTy).visits k xs) := by
  simp [members, entriesRec_collLit]

theorem members_collSplice (C : DependentClasses) {n : Nat} (Γ : Tower.Ctx n)
    (k : CollType) (elemTy A : Tower.Tm n) (xs ys : List (Tower.Tm n)) :
    members C Γ k elemTy (collSplice k A xs (collLit k A ys)) =
      some ((C n Γ elemTy).visits k (xs ++ ys)) := by
  simp [members, entriesRec_collSplice, entriesRec_collLit]

/-- **Bag permutation invariance:** universal quantification over observed `.hashBag` members
is invariant under arbitrary element permutations. -/
theorem members_bag_perm_iff (C : DependentClasses) {n : Nat} (Γ : Tower.Ctx n)
    (elemTy A : Tower.Tm n) {xs ys : List (Tower.Tm n)} (hPerm : xs.Perm ys)
    (P : Tower.Tm n → Prop) :
    (∃ ms, members C Γ .hashBag elemTy (collLit .hashBag A xs) = some ms ∧ ∀ x ∈ ms, P x) ↔
    (∃ ms, members C Γ .hashBag elemTy (collLit .hashBag A ys) = some ms ∧ ∀ y ∈ ms, P y) := by
  simp only [members_collLit, Classes.bag, Option.some.injEq, exists_eq_left']
  exact ⟨fun h y hy => h y (hPerm.symm.subset hy), fun h x hx => h x (hPerm.subset hx)⟩

/-- **Set duplicate collapse iff declared equality:** for `.hashSet`, a two-element literal
`[x, y]` collapses to `[y]` *if and only if* `x ~ y` in the declared equality `C n Γ elemTy`. -/
theorem members_set_collapse_iff (C : DependentClasses) {n : Nat} (Γ : Tower.Ctx n)
    (elemTy A x y : Tower.Tm n) :
    (members C Γ .hashSet elemTy (collLit .hashSet A [x, y]) = some [y] ↔
      (C n Γ elemTy).relation.r x y) ∧
    (¬ (C n Γ elemTy).relation.r x y →
      members C Γ .hashSet elemTy (collLit .hashSet A [x, y]) = some [x, y]) := by
  rw [members_collLit]
  have hDist : (C n Γ elemTy).visits .hashSet [x, y] =
      if (C n Γ elemTy).same x y then [y] else [x, y] := by
    simp [Classes.visits, Classes.distinct]
  rw [hDist]
  constructor
  · constructor
    · intro h
      split at h
      · rename_i hSame; exact ((C n Γ elemTy).compares x y).mp hSame
      · cases h
    · intro hRel
      have hSame : (C n Γ elemTy).same x y = true := ((C n Γ elemTy).compares x y).mpr hRel
      simp [hSame]
  · intro hNot
    have hDiff : (C n Γ elemTy).same x y = false := by
      cases hs : (C n Γ elemTy).same x y with
      | false => rfl
      | true => exact False.elim (hNot (((C n Γ elemTy).compares x y).mp hs))
    simp [hDiff]

/-! ## Part 3: Fiber-exact member extraction via unchanged `recoverTelescope` & `mismatchAt_refutes` -/

/-- **Fiber-exact member typing for `collLit`:** if `collLit k A xs` is well-typed in `reg`,
then `A : Type`, every member `x ∈ xs` has type `A` in `Γ`, and `Coll k A` adjusts to the
observed type `ty`. -/
theorem collLit_members_typed {reg : Registration Tower.rules}
    {k : CollType} {n : Nat} {Γ : Tower.Ctx n} {A ty : Tower.Tm n} {xs : List (Tower.Tm n)}
    (hReg : (collLitName k xs.length, collLitProfile k xs.length) ∈ reg.profiles)
    (hTyped : FormationSensitive.Judgment reg.program.rules Γ (collLit k A xs) ty) :
    FormationSensitive.Judgment reg.program.rules Γ A type0 ∧
    (∀ x ∈ xs, FormationSensitive.Judgment reg.program.rules Γ x A) ∧
    TypeAdjustment reg.program.rules (collTy k A) ty := by
  obtain ⟨idx, hIdx⟩ := List.mem_iff_get.mp hReg
  have hLookup : reg.program.rules.constantType (reg.profiles.get idx).1 =
      some (reg.profiles.get idx).2.type := reg.program.registered idx
  rw [hIdx] at hLookup
  dsimp only at hLookup
  have hBoundary := EmptyRootConversion.piConversionBoundary reg.program.rules rfl
    LevelTower.headEq_symmetric
  have hRegular := DependentFormation.regular reg
  have hApply : (collLitProfile k xs.length).apply (.const (collLitName k xs.length))
      (elemSub A xs) = collLit k A xs := collLit_eq_apply k A xs
  rw [← hApply] at hTyped
  have hHead := FormationSensitive.DeclarationSpine.ofObservedTelescope
    (collLitProfile k xs.length).arguments (collLitProfile k xs.length).result
    (elemSub A xs) hLookup hTyped.typing
  have hRec := FormationSensitive.DeclarationSpine.recoverTelescope
    hRegular hBoundary hTyped.context
    (collLitProfile k xs.length).arguments (collLitProfile k xs.length).result
    (elemSub A xs) hHead hTyped.typing
  have hCtxMor := hRec.1
  have hAdj := hRec.2.2.1
  have hA : FormationSensitive.Judgment reg.program.rules Γ A type0 := by
    have hLast := hCtxMor (Fin.last xs.length)
    dsimp only [collLitProfile] at hLast
    rw [lookup_elemArgCtx_last, elemSub_last] at hLast
    exact ⟨hTyped.context, hLast⟩
  refine ⟨hA, ?_, ?_⟩
  · intro x hx
    obtain ⟨pos, hPosLt, rfl⟩ := List.getElem_of_mem hx
    let j : Fin xs.length := ⟨xs.length - 1 - pos, by omega⟩
    have hSlot := hCtxMor j.castSucc
    dsimp only [collLitProfile] at hSlot
    rw [lookup_elemArgCtx_castSucc, elemSub_castSucc] at hSlot
    simp only [subst, elemSub_last] at hSlot
    have hIdxEq : xs.length - 1 - j.val = pos := by dsimp [j]; omega
    simp only [hIdxEq] at hSlot
    exact ⟨hTyped.context, hSlot⟩
  · simpa only [collLitProfile, subst_collTy, subst, elemSub_last] using hAdj

/-- **Direct refusal via unchanged `DependentFormation.mismatchAt_refutes`:** if any member `x ∈ xs`
has a rigid index mismatch against the declared element type `A`, the entire `collLit k A xs`
cannot be typed at any `ty`. -/
theorem collLit_refuted_by_member_mismatch {reg : Registration Tower.rules}
    {k : CollType} {n : Nat} {Γ : Tower.Ctx n} {A ty : Tower.Tm n} {xs : List (Tower.Tm n)}
    (hReg : (collLitName k xs.length, collLitProfile k xs.length) ∈ reg.profiles)
    {x : Tower.Tm n} (hx : x ∈ xs) (hMis : DependentFormation.mismatchAt reg x A) :
    ¬ FormationSensitive.Judgment reg.program.rules Γ (collLit k A xs) ty := by
  intro hTyped
  have hMem := (collLit_members_typed hReg hTyped).2.1 x hx
  exact DependentFormation.mismatchAt_refutes hMis Γ hMem

/-! ## Part 4: Unified dependent judgment evaluator with native `CollCondition.each` -/

/-- Dependent judgment premises with native `each` iteration over dependent collection fields. -/
inductive CollCondition (ds : Signature) : Nat → Type where
  | claim {n : Nat} (q : Call ds n) : CollCondition ds n
  | fresh {n : Nat} (hint : String) (domain : Term n) (count : Nat)
      (body : Fin count → CollCondition ds (n + 1)) : CollCondition ds n
  | assuming {n : Nat} (q : Call ds n) (count : Nat)
      (body : Fin count → CollCondition ds n) : CollCondition ds n
  | each {n : Nat} (k : CollType) (elemTy : Term n) (carrier : Term n) (count : Nat)
      (body : Fin count → CollCondition ds (n + 1)) : CollCondition ds n

/-- Dependent inference rule with collection-aware premises. -/
structure CollInference (ds : Signature) where
  label : String
  size : Nat
  telescope : Context size
  premises : List (CollCondition ds size)
  conclusion : Call ds size

/-- Bind one extracted member `y` at de Bruijn index 0 while preserving every outer telescope
assignment `σ` (including the index type `A`!). -/
def consSub {m n : Nat} (y : Term n) (σ : Assignment m n) : Assignment (m + 1) n :=
  Fin.cases y σ

/-- Validity of a `Check` list relative to an arbitrary `Registration Tower.rules`. -/
def ValidReg (reg : Registration Tower.rules) (qs : List Check) : Prop :=
  ∀ q ∈ qs, Answers reg.program q.answer

/-- Open a `CollCondition` under substitution `σ` in ambient context `Γ`.
An `.each` premise checks that `carrier` has type `Coll k elemTy` in `Γ`, extracts its members
under `C`, checks each extracted member `y` at type `elemTy` in `Γ`, and opens `body` with
`consSub y σ` (keeping the entire dependent telescope live!). -/
def openCollCondition (C : DependentClasses) {ds : Signature} :
    {n m : Nat} → (p : CollCondition ds m) →
    Assignment m n → Context n → List (Call ds n) → Option (Family ds)
  | _, _, .claim q, σ, Γ, hs =>
      let child : Request ds := ⟨_, Γ, hs, q.atSub σ⟩
      some ⟨child.guards, [child]⟩
  | _, _, .fresh _ a k body, σ, Γ, hs => do
      let next := Ctx.snoc Γ (subst σ a)
      let parts ← (List.finRange k).mapM fun i =>
        openCollCondition C (body i) (liftSub σ) next (hs.map Call.weaken)
      let rest := Family.all parts
      return ⟨.scope next :: rest.checks, rest.children⟩
  | _, _, .assuming q k body, σ, Γ, hs => do
      let localFact := q.atSub σ
      let parts ← (List.finRange k).mapM fun i =>
        openCollCondition C (body i) σ Γ (localFact :: hs)
      let rest := Family.all parts
      return ⟨localFact.requirements Γ ++ rest.checks, rest.children⟩
  | _, _, .each k elemTy carrier count body, σ, Γ, hs => do
      let elemTy' := subst σ elemTy
      let carrier' := subst σ carrier
      let ys ← members C Γ k elemTy' carrier'
      let perMember ← ys.mapM fun y => do
        let parts ← (List.finRange count).mapM fun i =>
          openCollCondition C (body i) (consSub y σ) Γ hs
        let rest := Family.all parts
        return ⟨Check.field Γ y elemTy' :: rest.checks, rest.children⟩
      let allMembers := Family.all perMember
      return ⟨Check.field Γ carrier' (collTy k elemTy') :: allMembers.checks, allMembers.children⟩

structure CollInstance (ds : Signature) where
  result : Request ds
  obligations : Family ds

def instantiateColl (C : DependentClasses) {ds : Signature} (r : CollInference ds)
    {n : Nat} (Γ : Context n) (hs : List (Call ds n))
    (σ : Assignment r.size n) : Option (CollInstance ds) := do
  let q : Request ds := ⟨n, Γ, hs, r.conclusion.atSub σ⟩
  let parts ← r.premises.mapM fun p => openCollCondition C p σ Γ hs
  let ps := Family.all parts
  return ⟨q, ⟨slots r.telescope Γ σ ++ q.guards ++ ps.checks, ps.children⟩⟩

/-- Unified dependent theory with native dependent collections (`CollCondition.each`). -/
structure CollTheory where
  reg : Registration Tower.rules
  judgments : Signature
  eqs : DependentClasses
  instructions : List (CollInference judgments)

namespace CollTheory

variable (T : CollTheory)

abbrev RuleIdx := Fin T.instructions.length
abbrev ruleAt (i : T.RuleIdx) := T.instructions.get i

inductive Citation where
  | hypothesis {depth : Nat} (Γ : Context depth) (hs : List (Call T.judgments depth))
      (position : Fin hs.length)
  | rule (i : T.RuleIdx) {depth : Nat} (Γ : Context depth) (hs : List (Call T.judgments depth))
      (σ : Assignment (T.ruleAt i).size depth)
  | conv {depth : Nat} (Γ : Context depth) (hs : List (Call T.judgments depth))
      (idx : Fin T.judgments.length)
      (src dst : Assignment (T.judgments.get idx).count depth)

/-- Guard packet checked by the unified machine: formation checks plus optional pointwise
definitional conversion pairs. -/
structure Guard where
  checks : List Check
  convs : List (Σ n : Nat, Term n × Term n) := []

def guardHolds (g : Guard) : Prop :=
  ValidReg T.reg g.checks ∧
    ∀ p ∈ g.convs, Conv T.reg.program.rules.headEq p.2.1 p.2.2 T.reg.program.rules.computation

def activate : T.Citation → Option (Request T.judgments × Guard × List (Request T.judgments))
  | .hypothesis Γ hs i =>
      let q : Request T.judgments := ⟨_, Γ, hs, hs.get i⟩
      some (q, ⟨q.guards, []⟩, [])
  | .rule i Γ hs σ =>
      (instantiateColl T.eqs (T.ruleAt i) Γ hs σ).map fun inst =>
        (inst.result, ⟨inst.obligations.checks, []⟩, inst.obligations.children)
  | .conv Γ hs idx src dst =>
      let qSrc : Request T.judgments := ⟨_, Γ, hs, ⟨idx, src⟩⟩
      let qDst : Request T.judgments := ⟨_, Γ, hs, ⟨idx, dst⟩⟩
      let pairs : List (Σ n : Nat, Term n × Term n) :=
        List.ofFn fun j => ⟨_, src j, dst j⟩
      some (qDst, ⟨qDst.guards, pairs⟩, [qSrc])

def childrenBody : List (Request T.judgments) → Body (Request T.judgments) Unit Guard
  | [] => .yield ()
  | q :: qs => .invoke q fun _ => childrenBody qs

/-- Unified `CallReturn.Program` evaluator: one evaluator for both dependent and collection
judgments (no `Side` split), including ambient definitional conversion. -/
def machine : CallReturn.Program (Request T.judgments) Unit Guard T.Citation where
  entry q id b :=
    ∃ g children, T.activate id = some (q, g, children) ∧
      b = .check g (T.childrenBody children)
  holds g := T.guardHolds g

/-- Source derivation relation for a unified dependent-collection theory. -/
inductive Derives : Request T.judgments → Prop where
  | hypothesis {n : Nat} (Γ : Context n) (hs : List (Call T.judgments n))
      (j : Call T.judgments n) (member : j ∈ hs)
      (checked : ValidReg T.reg (Request.guards ⟨n, Γ, hs, j⟩)) :
      Derives ⟨n, Γ, hs, j⟩
  | rule (i : T.RuleIdx) {n : Nat} (Γ : Context n) (hs : List (Call T.judgments n))
      (σ : Assignment (T.ruleAt i).size n) (inst : CollInstance T.judgments)
      (opened : instantiateColl T.eqs (T.ruleAt i) Γ hs σ = some inst)
      (checked : ValidReg T.reg inst.obligations.checks)
      (premises : ∀ q ∈ inst.obligations.children, Derives q) :
      Derives inst.result
  | conv {n : Nat} (Γ : Context n) (hs : List (Call T.judgments n))
      (idx : Fin T.judgments.length)
      (src dst : Assignment (T.judgments.get idx).count n)
      (converts : ∀ j, Conv T.reg.program.rules.headEq (src j) (dst j) T.reg.program.rules.computation)
      (checked : ValidReg T.reg (Request.guards ⟨n, Γ, hs, ⟨idx, dst⟩⟩))
      (premise : Derives ⟨n, Γ, hs, ⟨idx, src⟩⟩) :
      Derives ⟨n, Γ, hs, ⟨idx, dst⟩⟩

theorem read_childrenBody (qs : List (Request T.judgments))
    (D : Request T.judgments → Unit → Prop) :
    (withoutFresh (T.childrenBody qs)).holdsIn (fun g => T.guardHolds g) D () ↔ ∀ q ∈ qs, D q () := by
  induction qs with
  | nil => simp [childrenBody, withoutFresh, Body.holdsIn]
  | cons q qs ih =>
      simp [childrenBody, withoutFresh, Body.holdsIn, ih]
      intro _
      exact ⟨fun ⟨⟨⟩, h⟩ => h, fun h => ⟨(), h⟩⟩

/-- **Exact two-sided adequacy:** the least model of the unified `CallReturn.Program` matches
source derivations bidirectionally. -/
theorem answer_iff (q : Request T.judgments) :
    T.machine.leastModel q () ↔ T.Derives q := by
  constructor
  · intro h
    refine T.machine.leastModel_le (answers := fun goal _ => T.Derives goal) ?_ q () h
    rintro goal ⟨⟩ ⟨id, b, ⟨g, cs, hAct, rfl⟩, ok⟩
    change T.guardHolds g ∧ (withoutFresh (T.childrenBody cs)).holdsIn (fun g => T.guardHolds g)
      (fun goal _ => T.Derives goal) () at ok
    rw [T.read_childrenBody] at ok
    cases id with
    | hypothesis Γ hs i =>
        cases hAct
        exact .hypothesis Γ hs _ (List.get_mem hs i) ok.1.1
    | rule i Γ hs σ =>
        obtain ⟨inst, hOpen, hEq⟩ := Option.map_eq_some_iff.mp hAct
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hEq
        exact .rule i Γ hs σ inst hOpen ok.1.1 ok.2
    | conv Γ hs idx src dst =>
        cases hAct
        refine .conv Γ hs idx src dst ?_ ok.1.1 (ok.2 _ List.mem_cons_self)
        intro j
        exact ok.1.2 ⟨_, src j, dst j⟩ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  · intro h
    induction h with
    | hypothesis Γ hs j mem valid =>
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
        rw [← CallReturn.Program.consequence_leastModel]
        refine ⟨.hypothesis Γ hs i, _, ⟨_, _, rfl, rfl⟩, ?_⟩
        change T.guardHolds _ ∧ (withoutFresh (T.childrenBody [])).holdsIn
          (fun g => T.guardHolds g) T.machine.leastModel ()
        rw [T.read_childrenBody]
        exact ⟨⟨valid, fun _ hm => by cases hm⟩, fun _ hm => by cases hm⟩
    | rule i Γ hs σ inst opened valid _ ih =>
        rw [← CallReturn.Program.consequence_leastModel]
        refine ⟨.rule i Γ hs σ,
          .check ⟨inst.obligations.checks, []⟩ (T.childrenBody inst.obligations.children),
          ⟨⟨inst.obligations.checks, []⟩, inst.obligations.children, ?_, rfl⟩, ?_⟩
        · rw [activate, opened]; rfl
        · change T.guardHolds _ ∧ (withoutFresh (T.childrenBody _)).holdsIn
            (fun g => T.guardHolds g) T.machine.leastModel ()
          rw [T.read_childrenBody]
          exact ⟨⟨valid, fun _ hm => by cases hm⟩, ih⟩
    | conv Γ hs idx src dst converts valid _ ih =>
        rw [← CallReturn.Program.consequence_leastModel]
        refine ⟨.conv Γ hs idx src dst, _, ⟨_, _, rfl, rfl⟩, ?_⟩
        change T.guardHolds _ ∧ (withoutFresh (T.childrenBody _)).holdsIn
          (fun g => T.guardHolds g) T.machine.leastModel ()
        rw [T.read_childrenBody]
        refine ⟨⟨valid, ?_⟩, ?_⟩
        · intro p hp
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
          exact converts j
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          subst hr
          exact ih

/-- Every derivable request has valid guards (`Request.guards`), matching `AtPoint` formation. -/
theorem derives_guards {q : Request T.judgments} (h : T.Derives q) :
    ValidReg T.reg q.guards := by
  cases h with
  | hypothesis _ _ _ _ checked => exact checked
  | conv _ _ _ _ _ _ checked _ => exact checked
  | rule i Γ hs σ inst opened checked _ =>
      unfold instantiateColl at opened
      obtain ⟨parts, _, hEq⟩ := Option.bind_eq_some_iff.mp opened
      obtain rfl := Option.some.inj hEq
      intro c hc
      exact checked c (List.mem_append_left _ (List.mem_append_right _ hc))

/-! ### Part 4b: Extensional set judgment separated from representative-sensitive traversal -/

/-- **Quotient equivalence modulo both the declared set relation and definitional conversion:**
in a dependent type theory with conversion `Conv`, a set equivalence cannot be finer than `Conv`
(otherwise wrapping a representative in a β-redex would evade respect checks). Taking the
equivalence closure `EqvGen` of `C.relation.r ∪ Conv` yields a genuine equivalence relation
coarsening both `C` and `Conv`. -/
def EquivMod (R : Rules Tower.Head) {n : Nat} (C : Classes (Tower.Tm n)) :
    Tower.Tm n → Tower.Tm n → Prop :=
  Relation.EqvGen fun a b => C.relation.r a b ∨ Conv R.headEq a b R.computation

theorem equivMod_of_rel {R : Rules Tower.Head} {n : Nat} {C : Classes (Tower.Tm n)} {a b : Tower.Tm n}
    (h : C.relation.r a b) : EquivMod R C a b :=
  .rel a b (.inl h)

theorem equivMod_of_conv {R : Rules Tower.Head} {n : Nat} {C : Classes (Tower.Tm n)} {a b : Tower.Tm n}
    (h : Conv R.headEq a b R.computation) : EquivMod R C a b :=
  .rel a b (.inr h)

theorem equivMod_structural_iff_conv (R : Rules Tower.Head) {n : Nat} (a b : Tower.Tm n) :
    EquivMod R (Classes.equality (α := Tower.Tm n)) a b ↔ Conv R.headEq a b R.computation := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
        rcases hxy with rfl | hConv
        · exact .refl _
        · exact hConv
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  · exact equivMod_of_conv

/-- A dependent equality family respects definitional conversion of element types when convertible
element types induce the same declared equivalence on elements. -/
def DependentClasses.RespectsConv (R : Rules Tower.Head) (C : DependentClasses) : Prop :=
  ∀ (n : Nat) (Γ : Tower.Ctx n) (A B : Tower.Tm n),
    Conv R.headEq A B R.computation →
    ∀ x y, (C n Γ A).relation.r x y ↔ (C n Γ B).relation.r x y

theorem equivMod_respectsConv {R : Rules Tower.Head} {C : DependentClasses}
    (hRC : DependentClasses.RespectsConv R C) {n : Nat} (Γ : Tower.Ctx n) {A B : Tower.Tm n}
    (hConv : Conv R.headEq A B R.computation) (x y : Tower.Tm n) :
    EquivMod R (C n Γ A) x y ↔ EquivMod R (C n Γ B) x y := by
  have hSame := hRC n Γ A B hConv
  constructor
  · intro h
    induction h with
    | rel u v huv => exact .rel u v (huv.imp (fun h => (hSame u v).mp h) id)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  · intro h
    induction h with
    | rel u v huv => exact .rel u v (huv.imp (fun h => (hSame u v).mpr h) id)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem structuralClasses_respectsConv (R : Rules Tower.Head) :
    DependentClasses.RespectsConv R structuralClasses :=
  fun _ _ _ _ _ _ _ => Iff.rfl

/-- Whole-body extensional obligation for a `CollCondition` under a request predicate `D`.
- Bags and vectors check every observed occurrence with no respect restriction.
- Sets require the WHOLE substituted body (including typing tests, nested assumptions, fresh
  binders, and nested iterations) to hold on every well-typed representative equivalent modulo
  both the declared set equality and definitional conversion (`EquivMod`), separating extensional
  set truth from representative-sensitive traversal and closing β-redex evasion. -/
def CollCondition.HoldsExt (T : CollTheory) (D : Request T.judgments → Prop) :
    {n m : Nat} → (p : CollCondition T.judgments m) →
    Assignment m n → Context n → List (Call T.judgments n) → Prop
  | _, _, .claim q, σ, Γ, hs =>
      let child : Request T.judgments := ⟨_, Γ, hs, q.atSub σ⟩
      ValidReg T.reg child.guards ∧ D child
  | _, _, .fresh _ a count body, σ, Γ, hs =>
      let next := Ctx.snoc Γ (subst σ a)
      ValidReg T.reg [.scope next] ∧
        ∀ i : Fin count, HoldsExt T D (body i) (liftSub σ) next (hs.map Call.weaken)
  | _, _, .assuming q count body, σ, Γ, hs =>
      let localFact := q.atSub σ
      ValidReg T.reg (localFact.requirements Γ) ∧
        ∀ i : Fin count, HoldsExt T D (body i) σ Γ (localFact :: hs)
  | n, _, .each k elemTy carrier count body, σ, Γ, hs =>
      let elemTy' := subst σ elemTy
      let carrier' := subst σ carrier
      let bodyHolds (y : Term n) : Prop :=
        ValidReg T.reg [Check.field Γ y elemTy'] ∧
        ∀ i : Fin count, HoldsExt T D (body i) (consSub y σ) Γ hs
      ValidReg T.reg [Check.field Γ carrier' (collTy k elemTy')] ∧
      ∃ ys, members T.eqs Γ k elemTy' carrier' = some ys ∧
        (∀ y ∈ ys, bodyHolds y) ∧
        (k = .hashSet →
          ∀ y ∈ ys, ∀ x, EquivMod T.reg.program.rules (T.eqs n Γ elemTy') x y →
            ValidReg T.reg [Check.field Γ x elemTy'] → bodyHolds x)

theorem CollCondition.holdsExt_mono {D₁ D₂ : Request T.judgments → Prop}
    (hSub : ∀ q, D₁ q → D₂ q) :
    ∀ {n m : Nat} (p : CollCondition T.judgments m) (σ : Assignment m n)
      (Γ : Context n) (hs : List (Call T.judgments n)),
      CollCondition.HoldsExt T D₁ p σ Γ hs → CollCondition.HoldsExt T D₂ p σ Γ hs
  | _, _, .claim _, _, _, _, h => ⟨h.1, hSub _ h.2⟩
  | _, _, .fresh _ _ _ body, σ, Γ, hs, h =>
      ⟨h.1, fun i => holdsExt_mono hSub (body i) (liftSub σ) _ _ (h.2 i)⟩
  | _, _, .assuming _ _ body, σ, Γ, hs, h =>
      ⟨h.1, fun i => holdsExt_mono hSub (body i) σ Γ _ (h.2 i)⟩
  | _, _, .each _ _ _ _ body, σ, Γ, hs, h => by
      obtain ⟨hC, ys, hMem, hAll, hSet⟩ := h
      exact ⟨hC, ys, hMem,
       fun y hy => ⟨(hAll y hy).1, fun i => holdsExt_mono hSub (body i) (consSub y σ) Γ hs ((hAll y hy).2 i)⟩,
       fun hk y hy x hRel hWT =>
         ⟨(hSet hk y hy x hRel hWT).1,
          fun i => holdsExt_mono hSub (body i) (consSub x σ) Γ hs ((hSet hk y hy x hRel hWT).2 i)⟩⟩

/-- Every extensional condition witness produces an accepted `openCollCondition` traversal family. -/
theorem CollCondition.holdsExt_implies_open {D : Request T.judgments → Prop} :
    ∀ {n m : Nat} (p : CollCondition T.judgments m) (σ : Assignment m n)
      (Γ : Context n) (hs : List (Call T.judgments n)),
      CollCondition.HoldsExt T D p σ Γ hs →
      ∃ f, openCollCondition T.eqs p σ Γ hs = some f ∧
        ValidReg T.reg f.checks ∧ ∀ q ∈ f.children, D q
  | _, _, .claim q, σ, Γ, hs, h =>
      ⟨⟨Request.guards ⟨_, Γ, hs, q.atSub σ⟩, [⟨_, Γ, hs, q.atSub σ⟩]⟩, rfl, h.1,
       by intro r hr; simp only [List.mem_singleton] at hr; exact hr ▸ h.2⟩
  | _, _, .fresh _ a count body, σ, Γ, hs, h => by
      obtain ⟨hS, hBody⟩ := h
      have hEach : ∀ i : Fin count, ∃ f,
          openCollCondition T.eqs (body i) (liftSub σ) (Ctx.snoc Γ (subst σ a))
            (hs.map Call.weaken) = some f ∧
          ValidReg T.reg f.checks ∧ ∀ q ∈ f.children, D q :=
        fun i => holdsExt_implies_open (body i) (liftSub σ) _ _ (hBody i)
      choose f hf hfC hfD using hEach
      refine ⟨⟨.scope (Ctx.snoc Γ (subst σ a)) :: (Family.all ((List.finRange count).map f)).checks,
        (Family.all ((List.finRange count).map f)).children⟩, ?_, ?_, ?_⟩
      · simp only [openCollCondition, bind, pure, Option.bind_eq_some_iff]
        refine ⟨(List.finRange count).map f, ?_, rfl⟩
        rw [List.mapM_eq_some_iff_forall₂]
        exact List.forall₂_iff_get.mpr ⟨by simp, fun j hj _ => by simp [hf]⟩
      · intro c hc
        simp only [List.mem_cons, Family.all, List.mem_flatMap, List.mem_map, List.mem_finRange,
          true_and] at hc
        rcases hc with rfl | ⟨_, ⟨i, rfl⟩, hc⟩
        · exact hS _ List.mem_cons_self
        · exact hfC i _ hc
      · intro q hq
        simp only [Family.all, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hq
        obtain ⟨_, ⟨i, rfl⟩, hq⟩ := hq
        exact hfD i _ hq
  | _, _, .assuming q count body, σ, Γ, hs, h => by
      obtain ⟨hF, hBody⟩ := h
      have hEach : ∀ i : Fin count, ∃ f,
          openCollCondition T.eqs (body i) σ Γ (q.atSub σ :: hs) = some f ∧
          ValidReg T.reg f.checks ∧ ∀ q ∈ f.children, D q :=
        fun i => holdsExt_implies_open (body i) σ Γ _ (hBody i)
      choose f hf hfC hfD using hEach
      refine ⟨⟨(q.atSub σ).requirements Γ ++ (Family.all ((List.finRange count).map f)).checks,
        (Family.all ((List.finRange count).map f)).children⟩, ?_, ?_, ?_⟩
      · simp only [openCollCondition, bind, pure, Option.bind_eq_some_iff]
        refine ⟨(List.finRange count).map f, ?_, rfl⟩
        rw [List.mapM_eq_some_iff_forall₂]
        exact List.forall₂_iff_get.mpr ⟨by simp, fun j hj _ => by simp [hf]⟩
      · intro c hc
        simp only [List.mem_append, Family.all, List.mem_flatMap, List.mem_map, List.mem_finRange,
          true_and] at hc
        rcases hc with hc | ⟨_, ⟨i, rfl⟩, hc⟩
        · exact hF _ hc
        · exact hfC i _ hc
      · intro q hq
        simp only [Family.all, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hq
        obtain ⟨_, ⟨i, rfl⟩, hq⟩ := hq
        exact hfD i _ hq
  | _, _, .each k elemTy carrier count body, σ, Γ, hs, h => by
      obtain ⟨hC, ys, hMem, hAll, _⟩ := h
      have hPer : ∀ y ∈ ys, ∃ fy : Family T.judgments,
          (do
            let parts ← (List.finRange count).mapM fun i =>
              openCollCondition T.eqs (body i) (consSub y σ) Γ hs
            let rest := Family.all parts
            return ⟨Check.field Γ y (subst σ elemTy) :: rest.checks, rest.children⟩) = some fy ∧
          ValidReg T.reg fy.checks ∧ ∀ q ∈ fy.children, D q := by
        intro y hy
        have hEach : ∀ i : Fin count, ∃ f,
            openCollCondition T.eqs (body i) (consSub y σ) Γ hs = some f ∧
            ValidReg T.reg f.checks ∧ ∀ q ∈ f.children, D q :=
          fun i => holdsExt_implies_open (body i) (consSub y σ) Γ hs ((hAll y hy).2 i)
        choose f hf hfC hfD using hEach
        refine ⟨⟨Check.field Γ y (subst σ elemTy) :: (Family.all ((List.finRange count).map f)).checks,
          (Family.all ((List.finRange count).map f)).children⟩, ?_, ?_, ?_⟩
        · simp only [bind, pure, Option.bind_eq_some_iff]
          refine ⟨(List.finRange count).map f, ?_, rfl⟩
          rw [List.mapM_eq_some_iff_forall₂]
          exact List.forall₂_iff_get.mpr ⟨by simp, fun j hj _ => by simp [hf]⟩
        · intro c hc
          simp only [List.mem_cons, Family.all, List.mem_flatMap, List.mem_map, List.mem_finRange,
            true_and] at hc
          rcases hc with rfl | ⟨_, ⟨i, rfl⟩, hc⟩
          · exact (hAll y hy).1 _ List.mem_cons_self
          · exact hfC i _ hc
        · intro q hq
          simp only [Family.all, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hq
          obtain ⟨_, ⟨i, rfl⟩, hq⟩ := hq
          exact hfD i _ hq
      have hMapM : ∀ (zs : List (Term _)),
          (∀ y ∈ zs, ∃ fy : Family T.judgments,
            (do
              let parts ← (List.finRange count).mapM fun i =>
                openCollCondition T.eqs (body i) (consSub y σ) Γ hs
              let rest := Family.all parts
              return ⟨Check.field Γ y (subst σ elemTy) :: rest.checks, rest.children⟩) = some fy ∧
            ValidReg T.reg fy.checks ∧ ∀ q ∈ fy.children, D q) →
          ∃ fys : List (Family T.judgments),
            (zs.mapM fun y => do
              let parts ← (List.finRange count).mapM fun i =>
                openCollCondition T.eqs (body i) (consSub y σ) Γ hs
              let rest := Family.all parts
              return ⟨Check.field Γ y (subst σ elemTy) :: rest.checks, rest.children⟩) = some fys ∧
            ValidReg T.reg (Family.all fys).checks ∧ ∀ q ∈ (Family.all fys).children, D q := by
        intro zs hZs
        induction zs with
        | nil => exact ⟨[], rfl, (fun _ hc => by cases hc), (fun _ hq => by cases hq)⟩
        | cons z zs ih =>
            obtain ⟨fz, hfz, hfzC, hfzD⟩ := hZs z List.mem_cons_self
            obtain ⟨fys, hfys, hfysC, hfysD⟩ := ih (fun y hy => hZs y (List.mem_cons_of_mem _ hy))
            refine ⟨fz :: fys, ?_, ?_, ?_⟩
            · rw [List.mapM_cons]
              change Option.bind _ (fun a => Option.bind _ (fun b => some (a :: b))) = some (fz :: fys)
              rw [hfz, Option.bind_some, hfys, Option.bind_some]
            · intro c hc
              simp only [Family.all, List.flatMap_cons, List.mem_append] at hc
              exact hc.elim (hfzC c) (hfysC c)
            · intro q hq
              simp only [Family.all, List.flatMap_cons, List.mem_append] at hq
              exact hq.elim (hfzD q) (hfysD q)
      obtain ⟨fys, hfys, hfysC, hfysD⟩ := hMapM ys hPer
      refine ⟨⟨Check.field Γ (subst σ carrier) (collTy k (subst σ elemTy)) :: (Family.all fys).checks,
        (Family.all fys).children⟩, ?_, ?_, hfysD⟩
      · unfold openCollCondition
        change Option.bind (members T.eqs Γ k (subst σ elemTy) (subst σ carrier))
          (fun ys' => Option.bind (ys'.mapM _) _) = _
        rw [hMem, Option.bind_some, hfys, Option.bind_some]
        rfl
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact hC _ List.mem_cons_self
        · exact hfysC _ hc

/-- Closure of a request predicate under the extensional judgment rules. -/
structure ExtClosed (D : Request T.judgments → Prop) : Prop where
  hypothesis : ∀ {n : Nat} (Γ : Context n) (hs : List (Call T.judgments n))
    (j : Call T.judgments n), j ∈ hs →
    ValidReg T.reg (Request.guards ⟨n, Γ, hs, j⟩) → D ⟨n, Γ, hs, j⟩
  rule : ∀ (i : T.RuleIdx) {n : Nat} (Γ : Context n) (hs : List (Call T.judgments n))
    (σ : Assignment (T.ruleAt i).size n),
    ValidReg T.reg (slots (T.ruleAt i).telescope Γ σ ++
      Request.guards ⟨n, Γ, hs, (T.ruleAt i).conclusion.atSub σ⟩) →
    (∀ p ∈ (T.ruleAt i).premises, CollCondition.HoldsExt T D p σ Γ hs) →
    D ⟨n, Γ, hs, (T.ruleAt i).conclusion.atSub σ⟩
  conv : ∀ {n : Nat} (Γ : Context n) (hs : List (Call T.judgments n))
    (idx : Fin T.judgments.length)
    (src dst : Assignment (T.judgments.get idx).count n),
    (∀ j, Conv T.reg.program.rules.headEq (src j) (dst j) T.reg.program.rules.computation) →
    ValidReg T.reg (Request.guards ⟨n, Γ, hs, ⟨idx, dst⟩⟩) →
    D ⟨n, Γ, hs, ⟨idx, src⟩⟩ → D ⟨n, Γ, hs, ⟨idx, dst⟩⟩

/-- **Extensional derivation relation** (least fixed point of `ExtClosed`): separates extensional
set judgments (requiring respect of the declared equality on the whole substituted body) from
representative-sensitive traversal (`CollTheory.Derives`). -/
def ExtDerives (q : Request T.judgments) : Prop :=
  ∀ D, T.ExtClosed D → D q

theorem extClosed_extDerives : T.ExtClosed T.ExtDerives where
  hypothesis Γ hs j mem hG _ hC := hC.hypothesis Γ hs j mem hG
  rule i {_n} Γ hs σ hG hP D hC :=
    hC.rule i Γ hs σ hG (fun p hp =>
      CollCondition.holdsExt_mono (T := T) (fun _ hq => hq D hC) p σ Γ hs (hP p hp))
  conv Γ hs idx src dst hConv hG hSrc D hC :=
    hC.conv Γ hs idx src dst hConv hG (hSrc D hC)

/-- Every extensionally derivable request is also derivable by representative traversal. -/
theorem extDerives_to_derives {q : Request T.judgments} (h : T.ExtDerives q) : T.Derives q := by
  apply h T.Derives
  refine ⟨fun Γ hs j mem hG => .hypothesis Γ hs j mem hG, ?_,
    fun Γ hs idx src dst hConv hG hSrc => .conv Γ hs idx src dst hConv hG hSrc⟩
  intro i n Γ hs σ hG hP
  have hMap : ∀ (ps : List (CollCondition T.judgments (T.ruleAt i).size)),
      (∀ p ∈ ps, CollCondition.HoldsExt T T.Derives p σ Γ hs) →
      ∃ fs, ps.mapM (fun p => openCollCondition T.eqs p σ Γ hs) = some fs ∧
        ValidReg T.reg (Family.all fs).checks ∧ ∀ q ∈ (Family.all fs).children, T.Derives q := by
    intro ps hPs
    induction ps with
    | nil => exact ⟨[], rfl, (fun _ hc => by cases hc), (fun _ hq => by cases hq)⟩
    | cons p ps ih =>
        obtain ⟨f, hf, hfC, hfD⟩ :=
          CollCondition.holdsExt_implies_open (T := T) p σ Γ hs (hPs p List.mem_cons_self)
        obtain ⟨fs, hfs, hfsC, hfsD⟩ := ih (fun r hr => hPs r (List.mem_cons_of_mem _ hr))
        refine ⟨f :: fs, ?_, ?_, ?_⟩
        · simp only [List.mapM_cons, bind, pure, hf, Option.bind_some, hfs]
        · intro c hc
          simp only [Family.all, List.flatMap_cons, List.mem_append] at hc
          exact hc.elim (hfC c) (hfsC c)
        · intro r hr
          simp only [Family.all, List.flatMap_cons, List.mem_append] at hr
          exact hr.elim (hfD r) (hfsD r)
  obtain ⟨fs, hfs, hfsC, hfsD⟩ := hMap (T.ruleAt i).premises hP
  refine .rule i Γ hs σ ⟨⟨n, Γ, hs, (T.ruleAt i).conclusion.atSub σ⟩,
    ⟨slots (T.ruleAt i).telescope Γ σ ++ Request.guards ⟨n, Γ, hs, (T.ruleAt i).conclusion.atSub σ⟩ ++
      (Family.all fs).checks, (Family.all fs).children⟩⟩ ?_ ?_ hfsD
  · simp only [instantiateColl, bind, pure, hfs, Option.bind_some]
  · intro c hc
    simp only [List.mem_append] at hc
    rcases hc with (h1 | h2) | h3
    · exact hG c (List.mem_append_left _ h1)
    · exact hG c (List.mem_append_right _ h2)
    · exact hfsC c h3

/-- Under structural equality (`structuralClasses`), whenever a body predicate is stable under
definitional conversion (`Conv`), the respect condition on sets is discharged automatically via
`equivMod_structural_iff_conv`. For claim-only `.each` bodies, `ExtDerives.conv` supplies this
stability from congruence directly. -/
theorem holdsExt_claim_conv_respects {n m : Nat} (q : Call T.judgments (m + 1))
    (σ : Assignment m n) (Γ : Context n) (hs : List (Call T.judgments n))
    (elemTy : Term n) (x y : Term n)
    (hConv : Conv T.reg.program.rules.headEq x y T.reg.program.rules.computation)
    (hWTx : ValidReg T.reg [Check.field Γ x elemTy])
    (hGuardsX : ValidReg T.reg (Request.guards ⟨n, Γ, hs, q.atSub (consSub x σ)⟩))
    (hBodyY : ValidReg T.reg [Check.field Γ y elemTy] ∧
      CollCondition.HoldsExt T T.ExtDerives (.claim q) (consSub y σ) Γ hs) :
    ValidReg T.reg [Check.field Γ x elemTy] ∧
      CollCondition.HoldsExt T T.ExtDerives (.claim q) (consSub x σ) Γ hs := by
  refine ⟨hWTx, hGuardsX, ?_⟩
  have hSubConv : ∀ j : Fin (m + 1),
      Conv T.reg.program.rules.headEq (consSub y σ j) (consSub x σ j) T.reg.program.rules.computation := by
    intro j
    refine Fin.cases ?_ (fun _ => .refl _) j
    exact .symm _ _ hConv
  refine (extClosed_extDerives T).conv Γ hs q.index
    (fun j => subst (consSub y σ) (q.values j))
    (fun j => subst (consSub x σ) (q.values j))
    (fun j => Conv.substitutePointwise hSubConv (q.values j))
    hGuardsX hBodyY.2.2

/-- **Set extensionality characterization for `HoldsExt`:** on any well-typed element list `xs`,
the extensional set obligation holds iff every well-typed element in any `EquivMod`-class
represented by `xs` satisfies the whole body. -/
theorem holdsExt_set_iff_class_mem {n : Nat} (Γ : Context n) (elemTy : Term n)
    (bodyHolds : Term n → Prop) (xs : List (Term n))
    (hWT : ∀ x ∈ xs, ValidReg T.reg [Check.field Γ x elemTy]) :
    let C := T.eqs n Γ elemTy
    ((∀ y ∈ C.visits .hashSet xs, bodyHolds y) ∧
      (∀ y ∈ C.visits .hashSet xs, ∀ x, EquivMod T.reg.program.rules C x y →
        ValidReg T.reg [Check.field Γ x elemTy] → bodyHolds x)) ↔
    (∀ x, (∃ z ∈ xs, EquivMod T.reg.program.rules C x z) →
      ValidReg T.reg [Check.field Γ x elemTy] → bodyHolds x) := by
  intro C
  constructor
  · rintro ⟨_, hRep⟩ x ⟨z, hz, hxz⟩ hWTx
    obtain ⟨y, hy, hzy⟩ := C.classes xs z hz
    exact hRep y (by simpa [Classes.visits] using hy) x
      (.trans _ _ _ hxz (equivMod_of_rel hzy)) hWTx
  · intro hAll
    refine ⟨fun y hy => ?_, fun y hy x hxy hWTx => ?_⟩
    · have hyIn : y ∈ xs := (C.sublist xs).subset (by simpa [Classes.visits] using hy)
      exact hAll y ⟨y, hyIn, .refl y⟩ (hWT y hyIn)
    · have hyIn : y ∈ xs := (C.sublist xs).subset (by simpa [Classes.visits] using hy)
      exact hAll x ⟨y, hyIn, hxy⟩ hWTx

/-- **Unconditional extensional invariance under same-class replacement and element-type conversion:**
whenever `A` and `B` are formed definitionally convertible types, `T.eqs` respects conversion, and
`xs`, `ys` are well-typed element lists representing the exact same set of `EquivMod` classes
(covering permutations, duplicate collapse, AND singleton representative swaps such as `{zero}` vs
`{two}`), the extensional set obligation holds for `xs` at `A` iff it holds for `ys` at `B`. -/
theorem holdsExt_each_set_conv_equiv {n : Nat} (Γ : Context n) (A B : Term n)
    (hConv : Conv T.reg.program.rules.headEq A B T.reg.program.rules.computation)
    (hAForm : ValidReg T.reg [Check.field Γ A type0])
    (hBForm : ValidReg T.reg [Check.field Γ B type0])
    (hRC : DependentClasses.RespectsConv T.reg.program.rules T.eqs)
    (bodyHolds : Term n → Prop) (xs ys : List (Term n))
    (hWTx : ∀ x ∈ xs, ValidReg T.reg [Check.field Γ x A])
    (hWTy : ∀ y ∈ ys, ValidReg T.reg [Check.field Γ y B])
    (hSameClasses : ∀ a,
      (∃ x ∈ xs, EquivMod T.reg.program.rules (T.eqs n Γ A) a x) ↔
      (∃ y ∈ ys, EquivMod T.reg.program.rules (T.eqs n Γ A) a y)) :
    let CA := T.eqs n Γ A
    let CB := T.eqs n Γ B
    ((∀ y ∈ CA.visits .hashSet xs, bodyHolds y) ∧
      (∀ y ∈ CA.visits .hashSet xs, ∀ x, EquivMod T.reg.program.rules CA x y →
        ValidReg T.reg [Check.field Γ x A] → bodyHolds x)) ↔
    ((∀ y ∈ CB.visits .hashSet ys, bodyHolds y) ∧
      (∀ y ∈ CB.visits .hashSet ys, ∀ x, EquivMod T.reg.program.rules CB x y →
        ValidReg T.reg [Check.field Γ x B] → bodyHolds x)) := by
  have hWTiff : ∀ x, ValidReg T.reg [Check.field Γ x A] ↔ ValidReg T.reg [Check.field Γ x B] := by
    intro x
    have hAF := (DependentFormation.answers_iff (P := T.reg.program) (.check ⟨n, Γ, A, type0⟩)).mp
      (hAForm _ List.mem_cons_self)
    have hBF := (DependentFormation.answers_iff (P := T.reg.program) (.check ⟨n, Γ, B, type0⟩)).mp
      (hBForm _ List.mem_cons_self)
    constructor
    · intro h c hc
      simp only [List.mem_singleton] at hc; subst hc
      have hJ := (DependentFormation.answers_iff (P := T.reg.program) (.check ⟨n, Γ, x, A⟩)).mp
        (h _ List.mem_cons_self)
      exact (DependentFormation.answers_iff (P := T.reg.program) (.check ⟨n, Γ, x, B⟩)).mpr
        ⟨hJ.context, .conv hJ.typing hBF.typing (.sort Tower.zero) hConv⟩
    · intro h c hc
      simp only [List.mem_singleton] at hc; subst hc
      have hJ := (DependentFormation.answers_iff (P := T.reg.program) (.check ⟨n, Γ, x, B⟩)).mp
        (h _ List.mem_cons_self)
      exact (DependentFormation.answers_iff (P := T.reg.program) (.check ⟨n, Γ, x, A⟩)).mpr
        ⟨hJ.context, .conv hJ.typing hAF.typing (.sort Tower.zero) (.symm _ _ hConv)⟩
  have hL := holdsExt_set_iff_class_mem T Γ A bodyHolds xs hWTx
  have hR := holdsExt_set_iff_class_mem T Γ B bodyHolds ys hWTy
  dsimp only at hL hR ⊢
  rw [hL, hR]
  have hRelIff := equivMod_respectsConv hRC Γ hConv
  constructor
  · intro h x ⟨y, hy, hxy⟩ hWTB
    have hxyA := (hRelIff x y).mpr hxy
    exact h x ((hSameClasses x).mpr ⟨y, hy, hxyA⟩) ((hWTiff x).mpr hWTB)
  · intro h x ⟨y, hy, hxy⟩ hWTA
    obtain ⟨z, hz, hxzA⟩ := (hSameClasses x).mp ⟨y, hy, hxy⟩
    exact h x ⟨z, hz, (hRelIff x z).mp hxzA⟩ ((hWTiff x).mp hWTA)

/-- When the whole substituted body respects `EquivMod` on well-typed terms, the extensional set
obligation coincides with `Classes.visits .hashSet` traversal (and by `Classes.universal` and
`Classes.extensional_iff_respects`, with universal quantification over all occurrences). -/
theorem holdsExt_each_set_of_respects {n : Nat} (Γ : Context n) (elemTy : Term n)
    (bodyHolds : Term n → Prop) (xs : List (Term n))
    (hRespects : ∀ x y, EquivMod T.reg.program.rules (T.eqs n Γ elemTy) x y →
      ValidReg T.reg [Check.field Γ x elemTy] → bodyHolds y → bodyHolds x) :
    let C := T.eqs n Γ elemTy
    ((∀ y ∈ C.visits .hashSet xs, bodyHolds y) ∧
      (∀ y ∈ C.visits .hashSet xs, ∀ x, EquivMod T.reg.program.rules C x y →
        ValidReg T.reg [Check.field Γ x elemTy] → bodyHolds x)) ↔
    (∀ y ∈ C.visits .hashSet xs, bodyHolds y) := by
  intro C
  exact ⟨fun h => h.1, fun h => ⟨h, fun y hy x hxy hWTx => hRespects x y hxy hWTx (h y hy)⟩⟩

/-- **Bag permutation invariance (no respect restriction):** for `.hashBag`, permuting occurrences
preserves `HoldsExt` directly while retaining full multiplicity. -/
theorem holdsExt_each_bag_perm {n m : Nat} (D : Request T.judgments → Prop)
    (elemTy carrier₁ carrier₂ : Term m) (count : Nat) (body : Fin count → CollCondition T.judgments (m + 1))
    (σ : Assignment m n) (Γ : Context n) (hs : List (Call T.judgments n))
    (xs ys : List (Term n)) (hPerm : xs.Perm ys)
    (hE₁ : entriesRec .hashBag (subst σ carrier₁) = some xs)
    (hE₂ : entriesRec .hashBag (subst σ carrier₂) = some ys)
    (hC₁ : ValidReg T.reg [Check.field Γ (subst σ carrier₁) (collTy .hashBag (subst σ elemTy))])
    (hC₂ : ValidReg T.reg [Check.field Γ (subst σ carrier₂) (collTy .hashBag (subst σ elemTy))]) :
    CollCondition.HoldsExt T D (.each .hashBag elemTy carrier₁ count body) σ Γ hs ↔
    CollCondition.HoldsExt T D (.each .hashBag elemTy carrier₂ count body) σ Γ hs := by
  unfold CollCondition.HoldsExt
  simp only [members, hE₁, hE₂, Option.map_some, Classes.bag, Option.some.injEq, exists_eq_left',
    hC₁, hC₂, true_and]
  constructor
  · rintro ⟨hAll, _⟩
    exact ⟨fun y hy => hAll y (hPerm.symm.subset hy), fun h => by cases h⟩
  · rintro ⟨hAll, _⟩
    exact ⟨fun x hx => hAll x (hPerm.subset hx), fun h => by cases h⟩

end CollTheory

/-! ## Part 5: Falsifiable prototype — `AllClosed(A : Type, xs : Bag(El(A)))` & all 5 acceptance controls -/

namespace Prototype

abbrev natName : DeclName := `Nat
abbrev boolName : DeclName := `Bool
abbrev elName : DeclName := `El
abbrev zeroName : DeclName := `zero
abbrev oneName : DeclName := `one
abbrev twoName : DeclName := `two
abbrev ttName : DeclName := `tt

abbrev tNat {n : Nat} : Tower.Tm n := .const natName
abbrev tBool {n : Nat} : Tower.Tm n := .const boolName
abbrev tEl {n : Nat} (A : Tower.Tm n) : Tower.Tm n := .app (.const elName) A
abbrev tZero {n : Nat} : Tower.Tm n := .const zeroName
abbrev tOne {n : Nat} : Tower.Tm n := .const oneName
abbrev tTwo {n : Nat} : Tower.Tm n := .const twoName
abbrev tTt {n : Nat} : Tower.Tm n := .const ttName

/-- Constant type family `F := λ (_ : El Nat). Nat`, so `F(zero) ↦_β Nat` in `Tower.rules`. -/
abbrev tF {n : Nat} : Tower.Tm n := .lam tNat
abbrev tF0 {n : Nat} : Tower.Tm n := .app tF tZero

def protoProfiles : List (DeclName × Profile Tower.Head) :=
  [ (collTyName .hashBag, collTyProfile),
    (collTyName .hashSet, collTyProfile),
    (collLitName .hashBag 0, collLitProfile .hashBag 0),
    (collLitName .hashBag 1, collLitProfile .hashBag 1),
    (collLitName .hashBag 2, collLitProfile .hashBag 2),
    (collSpliceName .hashBag 1, collSpliceProfile .hashBag 1),
    (collLitName .hashSet 0, collLitProfile .hashSet 0),
    (collLitName .hashSet 1, collLitProfile .hashSet 1),
    (collLitName .hashSet 2, collLitProfile .hashSet 2),
    (natName, ⟨0, .nil, type0⟩),
    (boolName, ⟨0, .nil, type0⟩),
    (elName, ⟨1, .snoc .nil type0, type0⟩),
    (zeroName, ⟨0, .nil, tEl tNat⟩),
    (oneName, ⟨0, .nil, tEl tNat⟩),
    (twoName, ⟨0, .nil, tEl tNat⟩),
    (ttName, ⟨0, .nil, tEl tBool⟩) ]

def protoReg : Registration Tower.rules where
  profiles := protoProfiles
  unique := by simp [protoProfiles, collKindTag]
  fresh := by
    intro entry hMem
    simp only [protoProfiles, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

abbrev protoR : Rules Tower.Head := protoReg.program.rules

/-! ### Typing derivations inside `protoReg.program.rules` (using `FormationSensitive.Typing`) -/

private theorem head0_typed {n : Nat} {Γ : Tower.Ctx n} :
    FormationSensitive.Typing protoR Γ type0 (.head (.sort (.succ Tower.zero))) :=
  .headType (.sort Tower.zero)

private theorem isUniv (u : Mettapedia.TypeTheory.UniverseLevel.LevelExpr Nat) :
    protoR.isUniverse (.sort u) := .sort u

private theorem proto_const_lookup (idx : Fin protoProfiles.length) :
    protoR.constantType (protoProfiles.get idx).1 = some (protoProfiles.get idx).2.type :=
  protoReg.program.registered idx

private theorem piType0_typed {n : Nat} {Γ : Tower.Ctx n} :
    FormationSensitive.Typing protoR Γ (.pi type0 type0)
      (.head (.sort (.max (.succ Tower.zero) (.succ Tower.zero)))) :=
  .piForm head0_typed (isUniv _) head0_typed (isUniv _) (LevelTower.Join.sorts _ _)

private theorem nat_typed {n : Nat} {Γ : Tower.Ctx n} :
    FormationSensitive.Typing protoR Γ tNat type0 :=
  .const (proto_const_lookup ⟨9, by decide⟩) head0_typed (isUniv _)

private theorem bool_typed {n : Nat} {Γ : Tower.Ctx n} :
    FormationSensitive.Typing protoR Γ tBool type0 :=
  .const (proto_const_lookup ⟨10, by decide⟩) head0_typed (isUniv _)

private theorem elConst_typed {n : Nat} {Γ : Tower.Ctx n} :
    FormationSensitive.Typing protoR Γ (.const elName) (.pi type0 type0) :=
  .const (proto_const_lookup ⟨11, by decide⟩) piType0_typed (isUniv _)

private theorem el_typed {n : Nat} {Γ : Tower.Ctx n} {A : Tower.Tm n}
    (hA : FormationSensitive.Typing protoR Γ A type0) :
    FormationSensitive.Typing protoR Γ (tEl A) type0 :=
  .appElim elConst_typed hA

private theorem collTyConst_typed {n : Nat} {Γ : Tower.Ctx n} {k : CollType}
    (hk : k = .hashBag ∨ k = .hashSet) :
    FormationSensitive.Typing protoR Γ (.const (collTyName k)) (.pi type0 type0) := by
  rcases hk with rfl | rfl
  · exact .const (proto_const_lookup ⟨0, by decide⟩) piType0_typed (isUniv _)
  · exact .const (proto_const_lookup ⟨1, by decide⟩) piType0_typed (isUniv _)

private theorem collTy_typed {n : Nat} {Γ : Tower.Ctx n} {k : CollType}
    (hk : k = .hashBag ∨ k = .hashSet) {A : Tower.Tm n}
    (hA : FormationSensitive.Typing protoR Γ A type0) :
    FormationSensitive.Typing protoR Γ (collTy k A) type0 :=
  .appElim (collTyConst_typed hk) hA

private theorem zero_typed {n : Nat} {Γ : Tower.Ctx n} :
    FormationSensitive.Typing protoR Γ tZero (tEl tNat) :=
  .const (proto_const_lookup ⟨12, by decide⟩) (el_typed nat_typed) (isUniv _)

private theorem one_typed {n : Nat} {Γ : Tower.Ctx n} :
    FormationSensitive.Typing protoR Γ tOne (tEl tNat) :=
  .const (proto_const_lookup ⟨13, by decide⟩) (el_typed nat_typed) (isUniv _)

private theorem two_typed {n : Nat} {Γ : Tower.Ctx n} :
    FormationSensitive.Typing protoR Γ tTwo (tEl tNat) :=
  .const (proto_const_lookup ⟨14, by decide⟩) (el_typed nat_typed) (isUniv _)

private theorem tt_typed {n : Nat} {Γ : Tower.Ctx n} :
    FormationSensitive.Typing protoR Γ tTt (tEl tBool) :=
  .const (proto_const_lookup ⟨15, by decide⟩) (el_typed bool_typed) (isUniv _)

private theorem collLit1_type_formed {k : CollType} (hk : k = .hashBag ∨ k = .hashSet) :
    ∃ u, protoR.isUniverse u ∧
      FormationSensitive.Typing protoR .nil (collLitProfile k 1).type (.head u) := by
  refine ⟨.sort (.max (.succ Tower.zero) (.max Tower.zero Tower.zero)), isUniv _, ?_⟩
  change FormationSensitive.Typing protoR .nil
    (.pi type0 (.pi (.var 0) (collTy k (.var 1)))) _
  refine .piForm head0_typed (isUniv _) ?_ (isUniv _) (LevelTower.Join.sorts _ _)
  exact .piForm (.var 0) (isUniv _) (collTy_typed hk (.var 1)) (isUniv _) (LevelTower.Join.sorts _ _)

private theorem collLit2_type_formed {k : CollType} (hk : k = .hashBag ∨ k = .hashSet) :
    ∃ u, protoR.isUniverse u ∧
      FormationSensitive.Typing protoR .nil (collLitProfile k 2).type (.head u) := by
  refine ⟨.sort (.max (.succ Tower.zero) (.max Tower.zero (.max Tower.zero Tower.zero))), isUniv _, ?_⟩
  change FormationSensitive.Typing protoR .nil
    (.pi type0 (.pi (.var 0) (.pi (.var 1) (collTy k (.var 2))))) _
  refine .piForm head0_typed (isUniv _) ?_ (isUniv _) (LevelTower.Join.sorts _ _)
  refine .piForm (.var 0) (isUniv _) ?_ (isUniv _) (LevelTower.Join.sorts _ _)
  exact .piForm (.var 1) (isUniv _) (collTy_typed hk (.var 2)) (isUniv _) (LevelTower.Join.sorts _ _)

private theorem collSplice1_bag_type_formed :
    ∃ u, protoR.isUniverse u ∧
      FormationSensitive.Typing protoR .nil (collSpliceProfile .hashBag 1).type (.head u) := by
  refine ⟨.sort (.max (.succ Tower.zero) (.max Tower.zero (.max Tower.zero Tower.zero))), isUniv _, ?_⟩
  change FormationSensitive.Typing protoR .nil
    (.pi type0 (.pi (.var 0) (.pi (collTy .hashBag (.var 1)) (collTy .hashBag (.var 2))))) _
  refine .piForm head0_typed (isUniv _) ?_ (isUniv _) (LevelTower.Join.sorts _ _)
  refine .piForm (.var 0) (isUniv _) ?_ (isUniv _) (LevelTower.Join.sorts _ _)
  exact .piForm (collTy_typed (Or.inl rfl) (.var 1)) (isUniv _)
    (collTy_typed (Or.inl rfl) (.var 2)) (isUniv _) (LevelTower.Join.sorts _ _)

private theorem collLit1_typed {n : Nat} {Γ : Tower.Ctx n} {k : CollType}
    (hk : k = .hashBag ∨ k = .hashSet) {A x : Tower.Tm n}
    (hA : FormationSensitive.Typing protoR Γ A type0)
    (hx : FormationSensitive.Typing protoR Γ x A) :
    FormationSensitive.Typing protoR Γ (collLit k A [x]) (collTy k A) := by
  obtain ⟨u, hu, hForm⟩ := collLit1_type_formed hk
  have hSpine : FormationSensitive.DeclarationSpine protoR Γ (.const (collLitName k 1))
      (liftClosed (collLitProfile k 1).type) := by
    rcases hk with rfl | rfl
    · exact .constant (proto_const_lookup ⟨3, by decide⟩) hForm hu
    · exact .constant (proto_const_lookup ⟨7, by decide⟩) hForm hu
  have hMor : FormationSensitive.CtxMor protoR (collLitProfile k 1).arguments Γ (elemSub A [x]) := by
    intro i
    fin_cases i
    · change FormationSensitive.Typing protoR Γ x
        (subst (elemSub A [x]) ((elemArgCtx 1).lookup (Fin.castSucc ⟨0, by simp⟩)))
      rw [lookup_elemArgCtx_castSucc]
      exact hx
    · change FormationSensitive.Typing protoR Γ A
        (subst (elemSub A [x]) ((elemArgCtx 1).lookup (Fin.last 1)))
      rw [lookup_elemArgCtx_last]
      exact hA
  have hApp := (collLitProfile k 1).application (elemSub A [x]) hSpine hMor
  have hApply : (collLitProfile k 1).apply (.const (collLitName k 1)) (elemSub A [x]) =
      collLit k A [x] := collLit_eq_apply k A [x]
  rw [hApply] at hApp
  simpa [collLitProfile, subst_collTy, subst, elemSub, DependentFormation.assignment] using
    hApp.typing

private theorem collLit2_typed {n : Nat} {Γ : Tower.Ctx n} {k : CollType}
    (hk : k = .hashBag ∨ k = .hashSet) {A x y : Tower.Tm n}
    (hA : FormationSensitive.Typing protoR Γ A type0)
    (hx : FormationSensitive.Typing protoR Γ x A)
    (hy : FormationSensitive.Typing protoR Γ y A) :
    FormationSensitive.Typing protoR Γ (collLit k A [x, y]) (collTy k A) := by
  obtain ⟨u, hu, hForm⟩ := collLit2_type_formed hk
  have hSpine : FormationSensitive.DeclarationSpine protoR Γ (.const (collLitName k 2))
      (liftClosed (collLitProfile k 2).type) := by
    rcases hk with rfl | rfl
    · exact .constant (proto_const_lookup ⟨4, by decide⟩) hForm hu
    · exact .constant (proto_const_lookup ⟨8, by decide⟩) hForm hu
  have hMor : FormationSensitive.CtxMor protoR (collLitProfile k 2).arguments Γ (elemSub A [x, y]) := by
    intro i
    fin_cases i
    · change FormationSensitive.Typing protoR Γ y
        (subst (elemSub A [x, y]) ((elemArgCtx 2).lookup (Fin.castSucc ⟨0, by simp⟩)))
      rw [lookup_elemArgCtx_castSucc]
      exact hy
    · change FormationSensitive.Typing protoR Γ x
        (subst (elemSub A [x, y]) ((elemArgCtx 2).lookup (Fin.castSucc ⟨1, by simp⟩)))
      rw [lookup_elemArgCtx_castSucc]
      exact hx
    · change FormationSensitive.Typing protoR Γ A
        (subst (elemSub A [x, y]) ((elemArgCtx 2).lookup (Fin.last 2)))
      rw [lookup_elemArgCtx_last]
      exact hA
  have hApp := (collLitProfile k 2).application (elemSub A [x, y]) hSpine hMor
  have hApply : (collLitProfile k 2).apply (.const (collLitName k 2)) (elemSub A [x, y]) =
      collLit k A [x, y] := collLit_eq_apply k A [x, y]
  rw [hApply] at hApp
  simpa [collLitProfile, subst_collTy, subst, elemSub, DependentFormation.assignment] using
    hApp.typing

private theorem collSplice1_bag_typed {n : Nat} {Γ : Tower.Ctx n} {A x tail : Tower.Tm n}
    (hA : FormationSensitive.Typing protoR Γ A type0)
    (hx : FormationSensitive.Typing protoR Γ x A)
    (ht : FormationSensitive.Typing protoR Γ tail (collTy .hashBag A)) :
    FormationSensitive.Typing protoR Γ (collSplice .hashBag A [x] tail) (collTy .hashBag A) := by
  obtain ⟨u, hu, hForm⟩ := collSplice1_bag_type_formed
  have hSpine : FormationSensitive.DeclarationSpine protoR Γ (.const (collSpliceName .hashBag 1))
      (liftClosed (collSpliceProfile .hashBag 1).type) :=
    .constant (proto_const_lookup ⟨5, by decide⟩) hForm hu
  have hMor : FormationSensitive.CtxMor protoR (collSpliceProfile .hashBag 1).arguments Γ
      (spliceSub A [x] tail) := by
    intro i
    fin_cases i
    · change FormationSensitive.Typing protoR Γ tail
        (subst (spliceSub A [x] tail) (rename wk (collTy .hashBag (.var (Fin.last 1)))))
      exact ht
    · change FormationSensitive.Typing protoR Γ x
        (subst (spliceSub A [x] tail) (rename wk ((elemArgCtx 1).lookup (Fin.castSucc ⟨0, by decide⟩))))
      rw [lookup_elemArgCtx_castSucc]
      exact hx
    · change FormationSensitive.Typing protoR Γ A
        (subst (spliceSub A [x] tail) (rename wk ((elemArgCtx 1).lookup (Fin.last 1))))
      rw [lookup_elemArgCtx_last]
      exact hA
  have hApp := (collSpliceProfile .hashBag 1).application (spliceSub A [x] tail) hSpine hMor
  have hApply : (collSpliceProfile .hashBag 1).apply (.const (collSpliceName .hashBag 1))
      (spliceSub A [x] tail) = collSplice .hashBag A [x] tail :=
    collSplice_eq_apply .hashBag A [x] tail
  rw [hApply] at hApp
  simpa [collSpliceProfile, subst_collTy, subst, spliceSub, DependentFormation.assignment] using
    hApp.typing

/-! ### Beta conversion `F(0) ≡ Nat`, `El(F(0)) ≡ El(Nat)`, `Bag(El(F(0))) ≡ Bag(El(Nat))` -/

theorem f0_beta_step :
    StepCore protoR.computation protoR.headEq (tF0 (n := 0)) tNat := by
  change StepCore protoR.computation protoR.headEq (.app (.lam tNat) tZero) (inst0 tZero tNat)
  exact .betaPi tNat tZero

theorem f0_conv_nat :
    Conv protoR.headEq (tF0 (n := 0)) tNat protoR.computation :=
  .rel _ _ f0_beta_step

theorem el_f0_conv_el_nat :
    Conv protoR.headEq (tEl (tF0 (n := 0))) (tEl tNat) protoR.computation :=
  .rel _ _ (.congAppArg f0_beta_step)

theorem bag_el_f0_conv_bag_el_nat :
    Conv protoR.headEq (collTy .hashBag (tEl (tF0 (n := 0))))
      (collTy .hashBag (tEl tNat)) protoR.computation :=
  conv_collTy .hashBag el_f0_conv_el_nat

theorem f0_typed :
    FormationSensitive.Typing protoR .nil (tF0 (n := 0)) type0 := by
  have hPi : FormationSensitive.Typing protoR .nil (.pi (tEl tNat) type0)
      (.head (.sort (.max Tower.zero (.succ Tower.zero)))) :=
    .piForm (el_typed nat_typed) (isUniv _) head0_typed (isUniv _) (LevelTower.Join.sorts _ _)
  have hLam : FormationSensitive.Typing protoR .nil tF (.pi (tEl tNat) type0) :=
    .lamIntro hPi (isUniv _) nat_typed
  simpa [inst0, subst, subst0] using FormationSensitive.Typing.appElim hLam zero_typed

theorem zero_typed_el_f0 :
    FormationSensitive.Typing protoR .nil tZero (tEl (tF0 (n := 0))) :=
  .conv zero_typed (el_typed f0_typed) (isUniv _) (.symm _ _ el_f0_conv_el_nat)

theorem bag_zero_typed_f0 :
    FormationSensitive.Typing protoR .nil (collLit .hashBag (tEl tNat) [tZero])
      (collTy .hashBag (tEl (tF0 (n := 0)))) :=
  .conv (collLit1_typed (Or.inl rfl) (el_typed nat_typed) zero_typed)
    (collTy_typed (Or.inl rfl) (el_typed f0_typed)) (isUniv _)
    (.symm _ _ bag_el_f0_conv_bag_el_nat)

/-! ### Judgment signature & rules for `Closed`, `AllClosed`, and `AllClosedSet` -/

def dummyHeader (name : String) :
    Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentTelescopes.Header :=
  ⟨name, [], [], .ordinary, none, false⟩

/-- `Closed(A : Type, x : El A)` (index 0),
`AllClosed(A : Type, xs : Bag(El A))` (index 1),
`AllClosedSet(A : Type, xs : Set(El A))` (index 2). -/
def protoSig : Signature :=
  [ ⟨dummyHeader "Closed", 2, .snoc (.snoc .nil type0) (tEl (.var 0))⟩,
    ⟨dummyHeader "AllClosed", 2, .snoc (.snoc .nil type0) (collTy .hashBag (tEl (.var 0)))⟩,
    ⟨dummyHeader "AllClosedSet", 2, .snoc (.snoc .nil type0) (collTy .hashSet (tEl (.var 0)))⟩ ]

def mkClosed {n : Nat} (A x : Tower.Tm n) : Call protoSig n :=
  ⟨⟨0, by decide⟩, Fin.cases x (Fin.cases A Fin.elim0)⟩

def mkAllClosed {n : Nat} (A xs : Tower.Tm n) : Call protoSig n :=
  ⟨⟨1, by decide⟩, Fin.cases xs (Fin.cases A Fin.elim0)⟩

def mkAllClosedSet {n : Nat} (A xs : Tower.Tm n) : Call protoSig n :=
  ⟨⟨2, by decide⟩, Fin.cases xs (Fin.cases A Fin.elim0)⟩

def reqAllClosed (A xs : Tower.Tm 0) : Request protoSig :=
  ⟨0, .nil, [], mkAllClosed A xs⟩

def reqAllClosedSet (A xs : Tower.Tm 0) : Request protoSig :=
  ⟨0, .nil, [], mkAllClosedSet A xs⟩

def ruleClosedConst (label : String) (c : Tower.Tm 0) : CollInference protoSig where
  label := label
  size := 0
  telescope := .nil
  premises := []
  conclusion := mkClosed tNat c

/-- Single-endpoint dependent-collection rule:
```
rule all_closed(A : Type, xs : Bag(El A)):
  each x in xs: Closed(A, x)
  --------------------------
  AllClosed(A, xs)
```
Note that inside `each`, `x` is bound at `var 0` while `A` stays live at `var 2`! -/
def ruleAllClosed : CollInference protoSig where
  label := "all_closed"
  size := 2
  telescope := .snoc (.snoc .nil type0) (collTy .hashBag (tEl (.var 0)))
  premises :=
    [ .each .hashBag (tEl (.var 1)) (.var 0) 1
        (fun _ => .claim (mkClosed (.var 2) (.var 0))) ]
  conclusion := mkAllClosed (.var 1) (.var 0)

def ruleAllClosedSet : CollInference protoSig where
  label := "all_closed_set"
  size := 2
  telescope := .snoc (.snoc .nil type0) (collTy .hashSet (tEl (.var 0)))
  premises :=
    [ .each .hashSet (tEl (.var 1)) (.var 0) 1
        (fun _ => .claim (mkClosed (.var 2) (.var 0))) ]
  conclusion := mkAllClosedSet (.var 1) (.var 0)

def protoRules : List (CollInference protoSig) :=
  [ ruleClosedConst "closed_zero" tZero,
    ruleClosedConst "closed_one" tOne,
    ruleClosedConst "closed_two" tTwo,
    ruleAllClosed,
    ruleAllClosedSet ]

/-- Theory with structural equality on `Set`s. -/
def protoTheory (C : DependentClasses := structuralClasses) : CollTheory where
  reg := protoReg
  judgments := protoSig
  eqs := C
  instructions := protoRules

/-- Declared coarsened equality equating `zero ~ two` (and keeping `zero ≁ one`, `two ≁ one`). -/
def zeroTwoRel {n : Nat} (a b : Tower.Tm n) : Prop :=
  a = b ∨ (a = tZero ∧ b = tTwo) ∨ (a = tTwo ∧ b = tZero)

def zeroTwoClasses {n : Nat} : Classes (Tower.Tm n) where
  relation :=
    { r := zeroTwoRel
      iseqv :=
        { refl := fun _ => Or.inl rfl
          symm := by
            rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          trans := by
            rintro a b c (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨h1, h2⟩)
            · exact Or.inr (Or.inr ⟨h1, h2⟩)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · simp [tZero, tTwo] at h1
            · subst h2; exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · subst h2; exact Or.inl rfl
            · simp [tZero, tTwo] at h1 } }
  same a b := decide (a = b) || (decide (a = tZero) && decide (b = tTwo)) ||
    (decide (a = tTwo) && decide (b = tZero))
  compares a b := by
    simp [zeroTwoRel, or_assoc]

def modZeroTwoClasses : DependentClasses :=
  fun _ _ _ => zeroTwoClasses

/-! ### Helper: `Answers` from `FormationSensitive.Typing` in `.nil` -/

private theorem answers_nil_scope :
    Answers protoReg.program (.context (.nil : Tower.Ctx 0)) :=
  (DependentFormation.answers_iff (P := protoReg.program) (.context .nil)).mpr .nil

private theorem answers_nil_field {x ty : Tower.Tm 0}
    (hx : FormationSensitive.Typing protoR .nil x ty) :
    Answers protoReg.program (.check ⟨0, .nil, x, ty⟩) :=
  (DependentFormation.answers_iff (P := protoReg.program) (.check ⟨0, .nil, x, ty⟩)).mpr
    ⟨.nil, hx⟩

private theorem valid_nil_checks {qs : List Check}
    (h : ∀ q ∈ qs, Answers protoReg.program q.answer) :
    ValidReg protoReg qs := h

private theorem mkClosed_atSub_elim0 (c : Tower.Tm 0) (hc : subst Fin.elim0 c = c) :
    (mkClosed tNat c).atSub Fin.elim0 = mkClosed tNat c := by
  unfold Call.atSub mkClosed
  congr 1
  funext i
  fin_cases i
  · exact hc
  · rfl

private theorem instantiate_closed_const (C : DependentClasses) (label : String) (c : Tower.Tm 0)
    (hc : subst Fin.elim0 c = c) :
    instantiateColl C (ruleClosedConst label c) .nil [] Fin.elim0 =
      some ⟨⟨0, .nil, [], mkClosed tNat c⟩,
        ⟨slots .nil .nil Fin.elim0 ++ (Request.mk 0 .nil [] (mkClosed tNat c)).guards, []⟩⟩ := by
  simp [instantiateColl, ruleClosedConst, mkClosed_atSub_elim0 c hc, Family.all]

private theorem derives_closed_const (C : DependentClasses) (idx : Fin 3) :
    let c : Tower.Tm 0 := match idx with | ⟨0, _⟩ => tZero | ⟨1, _⟩ => tOne | ⟨2, _⟩ => tTwo
    (protoTheory C).Derives ⟨0, .nil, [], mkClosed tNat c⟩ := by
  fin_cases idx
  · refine CollTheory.Derives.rule (T := protoTheory C) ⟨0, by simp [protoTheory, protoRules]⟩
      .nil [] Fin.elim0 _ (instantiate_closed_const C "closed_zero" tZero rfl) ?_
      (fun _ hm => by cases hm)
    intro q hq
    simp only [slots, Request.guards, Call.requirements, List.ofFn_zero, List.cons_append,
      List.nil_append, List.flatMap_nil, List.mem_cons, List.mem_ofFn] at hq
    rcases hq with rfl | rfl | ⟨i, rfl⟩
    · exact answers_nil_scope
    · exact answers_nil_scope
    · fin_cases i
      · exact answers_nil_field nat_typed
      · exact answers_nil_field zero_typed
  · refine CollTheory.Derives.rule (T := protoTheory C) ⟨1, by simp [protoTheory, protoRules]⟩
      .nil [] Fin.elim0 _ (instantiate_closed_const C "closed_one" tOne rfl) ?_
      (fun _ hm => by cases hm)
    intro q hq
    simp only [slots, Request.guards, Call.requirements, List.ofFn_zero, List.cons_append,
      List.nil_append, List.flatMap_nil, List.mem_cons, List.mem_ofFn] at hq
    rcases hq with rfl | rfl | ⟨i, rfl⟩
    · exact answers_nil_scope
    · exact answers_nil_scope
    · fin_cases i
      · exact answers_nil_field nat_typed
      · exact answers_nil_field one_typed
  · refine CollTheory.Derives.rule (T := protoTheory C) ⟨2, by simp [protoTheory, protoRules]⟩
      .nil [] Fin.elim0 _ (instantiate_closed_const C "closed_two" tTwo rfl) ?_
      (fun _ hm => by cases hm)
    intro q hq
    simp only [slots, Request.guards, Call.requirements, List.ofFn_zero, List.cons_append,
      List.nil_append, List.flatMap_nil, List.mem_cons, List.mem_ofFn] at hq
    rcases hq with rfl | rfl | ⟨i, rfl⟩
    · exact answers_nil_scope
    · exact answers_nil_scope
    · fin_cases i
      · exact answers_nil_field nat_typed
      · exact answers_nil_field two_typed

private def sub2 (A xs : Tower.Tm 0) : Assignment 2 0 :=
  Fin.cases xs (Fin.cases A Fin.elim0)

private theorem list_mapM_eq_some {α β : Type} (f : α → Option β) (g : α → β) (xs : List α)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.mapM_cons, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), bind, Option.bind, pure, List.map_cons]

private theorem flatMap_singleton_eq_map {α β : Type} (f : α → β) (xs : List α) :
    xs.flatMap (fun a => [f a]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem instantiate_allClosed (C : DependentClasses) (A xs : Tower.Tm 0)
    (ys : List (Tower.Tm 0)) (hMem : members C .nil .hashBag (tEl A) xs = some ys) :
    instantiateColl C ruleAllClosed .nil [] (sub2 A xs) =
      some ⟨reqAllClosed A xs,
        ⟨slots ruleAllClosed.telescope .nil (sub2 A xs) ++ (reqAllClosed A xs).guards ++
          (Check.field .nil xs (collTy .hashBag (tEl A)) ::
            (ys.flatMap fun y => Check.field .nil y (tEl A) :: (mkClosed A y).requirements .nil)),
          ys.map fun y => ⟨0, .nil, [], mkClosed A y⟩⟩⟩ := by
  have hSub0 : subst (sub2 A xs) (.var 0) = xs := rfl
  have hSubEl : subst (sub2 A xs) (tEl (.var 1)) = tEl A := rfl
  have hMap : ∀ y : Tower.Tm 0,
      openCollCondition C (.claim (mkClosed (.var 2) (.var 0))) (consSub y (sub2 A xs)) .nil [] =
        some ⟨(mkClosed A y).requirements .nil, [⟨0, .nil, [], mkClosed A y⟩]⟩ := by
    intro y
    have hAt : (mkClosed (.var 2) (.var 0)).atSub (consSub y (sub2 A xs)) = mkClosed A y := by
      unfold Call.atSub mkClosed
      congr 1
      funext i
      fin_cases i <;> rfl
    simp [openCollCondition, hAt, Request.guards]
  have hOpenEach :
      openCollCondition C
        (.each .hashBag (tEl (.var 1)) (.var 0) 1
          (fun _ => .claim (mkClosed (.var 2) (.var 0))))
        (sub2 A xs) .nil [] =
      some ⟨Check.field .nil xs (collTy .hashBag (tEl A)) ::
          (ys.flatMap fun y => Check.field .nil y (tEl A) :: (mkClosed A y).requirements .nil),
        ys.map fun y => ⟨0, .nil, [], mkClosed A y⟩⟩ := by
    unfold openCollCondition
    simp only [hSub0, hSubEl, hMem, bind, Option.bind, pure]
    rw [list_mapM_eq_some _ (fun y =>
      (⟨Check.field .nil y (tEl A) :: (mkClosed A y).requirements .nil,
        [⟨0, .nil, [], mkClosed A y⟩]⟩ : Family protoSig))]
    · simp only [Family.all, List.flatMap_map, flatMap_singleton_eq_map]
    · intro y _
      simp [List.finRange_succ, List.finRange_zero, List.mapM_cons, List.mapM_nil, hMap,
        Family.all]
  have hConcl : ruleAllClosed.conclusion.atSub (sub2 A xs) = mkAllClosed A xs := by
    unfold Call.atSub ruleAllClosed mkAllClosed
    congr 1
    funext i
    fin_cases i <;> rfl
  unfold instantiateColl
  simp only [ruleAllClosed, List.mapM_cons, List.mapM_nil, hOpenEach, bind, Option.bind, pure,
    Family.all, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  congr 1
  have hReq : (Request.mk 0 .nil [] (ruleAllClosed.conclusion.atSub (sub2 A xs))) =
      reqAllClosed A xs := by
    unfold reqAllClosed; rw [hConcl]
  change CollInstance.mk ⟨0, .nil, [], ruleAllClosed.conclusion.atSub (sub2 A xs)⟩
      ⟨slots ruleAllClosed.telescope .nil (sub2 A xs) ++
        (Request.mk 0 .nil [] (ruleAllClosed.conclusion.atSub (sub2 A xs))).guards ++ _, _⟩ = _
  rw [hReq]
  rfl

/-- General derivation lemma for `AllClosed(A, xs)` from typing of `A`, `xs`, every member `y ∈ ys`,
and `Closed(A, y)` for every `y ∈ ys`. -/
theorem derives_allClosed_of (C : DependentClasses) {A xs : Tower.Tm 0} {ys : List (Tower.Tm 0)}
    (hMem : members C .nil .hashBag (tEl A) xs = some ys)
    (hA : FormationSensitive.Typing protoR .nil A type0)
    (hxs : FormationSensitive.Typing protoR .nil xs (collTy .hashBag (tEl A)))
    (hElem : ∀ y ∈ ys, FormationSensitive.Typing protoR .nil y (tEl A))
    (hClosed : ∀ y ∈ ys, (protoTheory C).Derives ⟨0, .nil, [], mkClosed A y⟩) :
    (protoTheory C).Derives (reqAllClosed A xs) := by
  have hInst := instantiate_allClosed C A xs ys hMem
  refine CollTheory.Derives.rule (T := protoTheory C) ⟨3, by simp [protoTheory, protoRules]⟩
    .nil [] (sub2 A xs) _ hInst ?_ ?_
  · intro q hq
    simp only [List.mem_append, List.mem_cons, List.mem_flatMap] at hq
    rcases hq with ((hSlot | hGuard) | (rfl | ⟨y, hy, rfl | hReq⟩))
    · simp only [slots, List.mem_cons, List.mem_ofFn] at hSlot
      rcases hSlot with rfl | ⟨i, rfl⟩
      · exact answers_nil_scope
      · fin_cases i
        · exact answers_nil_field hA
        · exact answers_nil_field hxs
    · simp only [Request.guards, reqAllClosed, Call.requirements, slots, List.nil_append,
        List.flatMap_nil, List.mem_cons, List.mem_ofFn] at hGuard
      rcases hGuard with rfl | ⟨i, rfl⟩
      · exact answers_nil_scope
      · fin_cases i
        · exact answers_nil_field hA
        · exact answers_nil_field hxs
    · exact answers_nil_field hxs
    · exact answers_nil_field (hElem y hy)
    · simp only [Call.requirements, slots, List.mem_cons, List.mem_ofFn] at hReq
      rcases hReq with rfl | ⟨i, rfl⟩
      · exact answers_nil_scope
      · fin_cases i
        · exact answers_nil_field hA
        · exact answers_nil_field (hElem y hy)
  · intro q hq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
    exact hClosed y hy

/-- **Acceptance Criterion 1:** `(Nat, {zero})` derives in `AllClosed` (and in `machine.leastModel`),
and so does the spliced bag `(Nat, {zero, ...{one}})`. -/
theorem accept1_nat_zero_derives (C : DependentClasses := structuralClasses) :
    (protoTheory C).Derives (reqAllClosed tNat (collLit .hashBag (tEl tNat) [tZero])) ∧
    (protoTheory C).machine.leastModel (reqAllClosed tNat (collLit .hashBag (tEl tNat) [tZero])) () ∧
    (protoTheory C).Derives
      (reqAllClosed tNat (collSplice .hashBag (tEl tNat) [tZero]
        (collLit .hashBag (tEl tNat) [tOne]))) := by
  have hSingle : (protoTheory C).Derives
      (reqAllClosed tNat (collLit .hashBag (tEl tNat) [tZero])) := by
    refine derives_allClosed_of C (ys := [tZero]) (by rw [members_collLit]; rfl)
      nat_typed (collLit1_typed (Or.inl rfl) (el_typed nat_typed) zero_typed) ?_ ?_
    · intro y hy; simp at hy; subst hy; exact zero_typed
    · intro y hy; simp at hy; subst hy; exact derives_closed_const C ⟨0, by decide⟩
  have hSplice : (protoTheory C).Derives
      (reqAllClosed tNat (collSplice .hashBag (tEl tNat) [tZero]
        (collLit .hashBag (tEl tNat) [tOne]))) := by
    refine derives_allClosed_of C (ys := [tZero, tOne]) (by rw [members_collSplice]; rfl)
      nat_typed
      (collSplice1_bag_typed (el_typed nat_typed) zero_typed
        (collLit1_typed (Or.inl rfl) (el_typed nat_typed) one_typed)) ?_ ?_
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact zero_typed
      · exact one_typed
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact derives_closed_const C ⟨0, by decide⟩
      · exact derives_closed_const C ⟨1, by decide⟩
  exact ⟨hSingle, ((protoTheory C).answer_iff _).mpr hSingle, hSplice⟩

/-- Extract the bag-slot `FormationSensitive.Judgment` from any `AllClosed(A, xs)` derivation. -/
private theorem allClosed_bag_judgment {C : DependentClasses} {A xs : Tower.Tm 0}
    (h : (protoTheory C).Derives (reqAllClosed A xs)) :
    FormationSensitive.Judgment protoR .nil xs (collTy .hashBag (tEl A)) := by
  have hGuards := (protoTheory C).derives_guards h
  have hSlotMem : Check.field .nil xs (collTy .hashBag (tEl A)) ∈ (reqAllClosed A xs).guards := by
    simp only [Request.guards, reqAllClosed, Call.requirements, slots, List.nil_append,
      List.flatMap_nil, List.mem_cons, List.mem_ofFn]
    refine Or.inr ⟨⟨1, by simp [protoSig, mkAllClosed]⟩, ?_⟩
    rfl
  exact (DependentFormation.answers_iff (P := protoReg.program) _).mp (hGuards _ hSlotMem)

private theorem lookup_of_nodup {α β : Type} [BEq α] [LawfulBEq α]
    {ps : List (α × β)} (hNodup : (ps.map Prod.fst).Nodup) {x : α × β} (hMem : x ∈ ps) :
    ps.lookup x.1 = some x.2 := by
  induction ps with
  | nil => cases hMem
  | cons p ps ih =>
      obtain ⟨hAvoid, hRest⟩ := List.nodup_cons.mp hNodup
      rcases List.mem_cons.mp hMem with rfl | hTail
      · simp [List.lookup]
      · have hNe : x.1 ≠ p.1 := fun hSame =>
          hAvoid (hSame ▸ List.mem_map_of_mem (f := Prod.fst) hTail)
        have hBeq : (x.1 == p.1) = false := beq_false_of_ne hNe
        simp only [List.lookup, hBeq]
        exact ih hRest hTail

private theorem principal_of_args {P : Program Tower.Head} {n : Nat} {x : Tower.Tm n}
    {head : DeclName} {xs : List (Tower.Tm n)} {p : Profile Tower.Head}
    (hArg : DependentFormation.arguments x [] = some (head, xs))
    (hLk : P.profiles.lookup head = some p)
    (hLen : xs.length = p.arity)
    (hApp : p.apply (.const head) (DependentFormation.assignment xs hLen) = x) :
    DependentFormation.principal P x =
      some (subst (DependentFormation.assignment xs hLen) p.result) := by
  unfold DependentFormation.principal
  rw [hArg]
  change (P.profiles.lookup head).bind _ = _
  rw [hLk]
  change (if len : xs.length = p.arity then _ else none) = _
  rw [dite_eq_left hLen]
  change (if p.apply (.const head) (DependentFormation.assignment xs hLen) = x then
      some (subst (DependentFormation.assignment xs hLen) p.result) else none) = _
  rw [ite_eq_left hApp]

private theorem principal_bag_zero :
    DependentFormation.principal protoReg.program (collLit .hashBag (tEl (n := 0) tNat) [tZero]) =
      some (collTy .hashBag (tEl tNat)) :=
  principal_of_args
    (p := collLitProfile .hashBag 1)
    (xs := [tEl tNat, tZero])
    (by simp [DependentFormation.arguments, collLit, appSpine])
    (lookup_of_nodup protoReg.unique (x := (collLitName .hashBag 1, collLitProfile .hashBag 1))
      (by simp [protoReg, protoProfiles]))
    rfl
    rfl

private theorem principal_zero :
    DependentFormation.principal protoReg.program (tZero (n := 0)) = some (tEl tNat) :=
  principal_of_args
    (p := ⟨0, .nil, tEl tNat⟩)
    (xs := [])
    rfl
    (lookup_of_nodup protoReg.unique (x := (zeroName, ⟨0, .nil, tEl tNat⟩))
      (by simp [protoReg, protoProfiles]))
    rfl
    rfl

private theorem principal_tt :
    DependentFormation.principal protoReg.program (tTt (n := 0)) = some (tEl tBool) :=
  principal_of_args
    (p := ⟨0, .nil, tEl tBool⟩)
    (xs := [])
    rfl
    (lookup_of_nodup protoReg.unique (x := (ttName, ⟨0, .nil, tEl tBool⟩))
      (by simp [protoReg, protoProfiles]))
    rfl
    rfl

/-- **Acceptance Criterion 2:** `(Bool, {zero})` is refuted directly by the **UNCHANGED**
`DependentFormation.mismatchAt_refutes` — both when `{zero}` is tagged at `El Nat` (bag-slot
mismatch against `Bag(El Bool)`) and when `{zero}` is constructed directly at `El Bool`
(member-slot mismatch `zero : El Bool`). -/
theorem accept2_bool_zero_refuted_by_unchanged_mismatchAt (C : DependentClasses := structuralClasses) :
    (DependentFormation.mismatchAt protoReg
        (collLit .hashBag (tEl (n := 0) tNat) [tZero]) (collTy .hashBag (tEl tBool)) = true) ∧
    (¬ (protoTheory C).Derives (reqAllClosed tBool (collLit .hashBag (tEl tNat) [tZero]))) ∧
    (DependentFormation.mismatchAt protoReg (tZero (n := 0)) (tEl tBool) = true) ∧
    (¬ (protoTheory C).Derives (reqAllClosed tBool (collLit .hashBag (tEl tBool) [tZero]))) := by
  have hMisBag : DependentFormation.mismatchAt protoReg
      (collLit .hashBag (tEl (n := 0) tNat) [tZero]) (collTy .hashBag (tEl tBool)) = true := by
    unfold DependentFormation.mismatchAt
    rw [principal_bag_zero]
    simp [DependentFormation.rigid, collTy, bne_iff_ne]
  have hMisElem : DependentFormation.mismatchAt protoReg (tZero (n := 0)) (tEl tBool) = true := by
    unfold DependentFormation.mismatchAt
    rw [principal_zero]
    simp [DependentFormation.rigid, bne_iff_ne]
  refine ⟨hMisBag, ?_, hMisElem, ?_⟩
  · intro hDer
    exact DependentFormation.mismatchAt_refutes hMisBag .nil (allClosed_bag_judgment hDer)
  · intro hDer
    have hMemReg : (collLitName .hashBag 1, collLitProfile .hashBag 1) ∈ protoReg.profiles := by
      simp [protoReg, protoProfiles]
    exact collLit_refuted_by_member_mismatch hMemReg (List.mem_cons_self) hMisElem
      (allClosed_bag_judgment hDer)

/-- **Acceptance Criterion 3:** the heterogeneous bag `(Nat, {zero, tt})` is refused directly by
`recoverTelescope` + the unchanged `DependentFormation.mismatchAt_refutes` on `tt : El Nat`. -/
theorem accept3_heterogeneous_nat_zero_tt_refused (C : DependentClasses := structuralClasses) :
    (DependentFormation.mismatchAt protoReg (tTt (n := 0)) (tEl tNat) = true) ∧
    (¬ FormationSensitive.Judgment protoR .nil
        (collLit .hashBag (tEl tNat) [tZero, tTt]) (collTy .hashBag (tEl tNat))) ∧
    (¬ (protoTheory C).Derives (reqAllClosed tNat (collLit .hashBag (tEl tNat) [tZero, tTt]))) := by
  have hMisTt : DependentFormation.mismatchAt protoReg (tTt (n := 0)) (tEl tNat) = true := by
    unfold DependentFormation.mismatchAt
    rw [principal_tt]
    simp [DependentFormation.rigid, bne_iff_ne]
  have hMemReg : (collLitName .hashBag 2, collLitProfile .hashBag 2) ∈ protoReg.profiles := by
    simp [protoReg, protoProfiles]
  have hNoForm : ¬ FormationSensitive.Judgment protoR .nil
      (collLit .hashBag (tEl tNat) [tZero, tTt]) (collTy .hashBag (tEl tNat)) :=
    collLit_refuted_by_member_mismatch hMemReg
      (List.mem_cons_of_mem _ List.mem_cons_self) hMisTt
  exact ⟨hMisTt, hNoForm, fun hDer => hNoForm (allClosed_bag_judgment hDer)⟩

/-- **Acceptance Criterion 4:** `(F(0), {zero})` with `F(0) ↦_β Nat` derives genuinely through
dependent conversion — firing `ruleAllClosed` at `(F(0), {zero})`, extracting `zero : El(F(0))`
via `El(F(0)) ≡ El(Nat)`, and deriving `Closed(F(0), zero)` via `Conv` from `Closed(Nat, zero)` —
for BOTH `{zero}` tagged at `El Nat` (`Bag(El Nat) ≡ Bag(El F(0))`) and `{zero}` tagged at
`El F(0)`. -/
theorem accept4_conv_F0_zero_derives (C : DependentClasses := structuralClasses) :
    Conv protoR.headEq (tF0 (n := 0)) tNat protoR.computation ∧
    (protoTheory C).Derives (reqAllClosed tF0 (collLit .hashBag (tEl tNat) [tZero])) ∧
    (protoTheory C).Derives (reqAllClosed tF0 (collLit .hashBag (tEl tF0) [tZero])) := by
  have hClosedF0 : (protoTheory C).Derives ⟨0, .nil, [], mkClosed tF0 tZero⟩ := by
    refine CollTheory.Derives.conv (T := protoTheory C) .nil []
      (⟨0, by simp [protoTheory, protoSig]⟩ : Fin (protoTheory C).judgments.length)
      (sub2 tNat tZero) (sub2 tF0 tZero) ?_ ?_ (derives_closed_const C ⟨0, by decide⟩)
    · intro j
      fin_cases j
      · exact .refl _
      · exact .symm _ _ f0_conv_nat
    · intro q hq
      simp only [Request.guards, Call.requirements, slots, List.nil_append, List.flatMap_nil,
        List.mem_cons, List.mem_ofFn] at hq
      rcases hq with rfl | ⟨i, rfl⟩
      · exact answers_nil_scope
      · fin_cases i
        · exact answers_nil_field f0_typed
        · exact answers_nil_field zero_typed_el_f0
  have hBagNat : (protoTheory C).Derives
      (reqAllClosed tF0 (collLit .hashBag (tEl tNat) [tZero])) := by
    refine derives_allClosed_of C (ys := [tZero]) (by rw [members_collLit]; rfl)
      f0_typed bag_zero_typed_f0 ?_ ?_
    · intro y hy; simp at hy; subst hy; exact zero_typed_el_f0
    · intro y hy; simp at hy; subst hy; exact hClosedF0
  have hBagF0 : (protoTheory C).Derives
      (reqAllClosed tF0 (collLit .hashBag (tEl tF0) [tZero])) := by
    refine derives_allClosed_of C (ys := [tZero]) (by rw [members_collLit]; rfl)
      f0_typed (collLit1_typed (Or.inl rfl) (el_typed f0_typed) zero_typed_el_f0) ?_ ?_
    · intro y hy; simp at hy; subst hy; exact zero_typed_el_f0
    · intro y hy; simp at hy; subst hy; exact hClosedF0
  exact ⟨f0_conv_nat, hBagNat, hBagF0⟩

/-! ### Acceptance Criterion 5: Bag permutation invariance & Set collapse strictly via declared equality -/

private theorem instantiate_allClosedSet (C : DependentClasses) (A xs : Tower.Tm 0)
    (ys : List (Tower.Tm 0)) (hMem : members C .nil .hashSet (tEl A) xs = some ys) :
    instantiateColl C ruleAllClosedSet .nil [] (sub2 A xs) =
      some ⟨reqAllClosedSet A xs,
        ⟨slots ruleAllClosedSet.telescope .nil (sub2 A xs) ++ (reqAllClosedSet A xs).guards ++
          (Check.field .nil xs (collTy .hashSet (tEl A)) ::
            (ys.flatMap fun y => Check.field .nil y (tEl A) :: (mkClosed A y).requirements .nil)),
          ys.map fun y => ⟨0, .nil, [], mkClosed A y⟩⟩⟩ := by
  have hSub0 : subst (sub2 A xs) (.var 0) = xs := rfl
  have hSubEl : subst (sub2 A xs) (tEl (.var 1)) = tEl A := rfl
  have hMap : ∀ y : Tower.Tm 0,
      openCollCondition C (.claim (mkClosed (.var 2) (.var 0))) (consSub y (sub2 A xs)) .nil [] =
        some ⟨(mkClosed A y).requirements .nil, [⟨0, .nil, [], mkClosed A y⟩]⟩ := by
    intro y
    have hAt : (mkClosed (.var 2) (.var 0)).atSub (consSub y (sub2 A xs)) = mkClosed A y := by
      unfold Call.atSub mkClosed
      congr 1
      funext i
      fin_cases i <;> rfl
    simp [openCollCondition, hAt, Request.guards]
  have hOpenEach :
      openCollCondition C
        (.each .hashSet (tEl (.var 1)) (.var 0) 1
          (fun _ => .claim (mkClosed (.var 2) (.var 0))))
        (sub2 A xs) .nil [] =
      some ⟨Check.field .nil xs (collTy .hashSet (tEl A)) ::
          (ys.flatMap fun y => Check.field .nil y (tEl A) :: (mkClosed A y).requirements .nil),
        ys.map fun y => ⟨0, .nil, [], mkClosed A y⟩⟩ := by
    unfold openCollCondition
    simp only [hSub0, hSubEl, hMem, bind, Option.bind, pure]
    rw [list_mapM_eq_some _ (fun y =>
      (⟨Check.field .nil y (tEl A) :: (mkClosed A y).requirements .nil,
        [⟨0, .nil, [], mkClosed A y⟩]⟩ : Family protoSig))]
    · simp only [Family.all, List.flatMap_map, flatMap_singleton_eq_map]
    · intro y _
      simp [List.finRange_succ, List.finRange_zero, List.mapM_cons, List.mapM_nil, hMap,
        Family.all]
  have hConcl : ruleAllClosedSet.conclusion.atSub (sub2 A xs) = mkAllClosedSet A xs := by
    unfold Call.atSub ruleAllClosedSet mkAllClosedSet
    congr 1
    funext i
    fin_cases i <;> rfl
  unfold instantiateColl
  simp only [ruleAllClosedSet, List.mapM_cons, List.mapM_nil, hOpenEach, bind, Option.bind, pure,
    Family.all, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  congr 1
  have hReq : (Request.mk 0 .nil [] (ruleAllClosedSet.conclusion.atSub (sub2 A xs))) =
      reqAllClosedSet A xs := by
    unfold reqAllClosedSet; rw [hConcl]
  change CollInstance.mk ⟨0, .nil, [], ruleAllClosedSet.conclusion.atSub (sub2 A xs)⟩
      ⟨slots ruleAllClosedSet.telescope .nil (sub2 A xs) ++
        (Request.mk 0 .nil [] (ruleAllClosedSet.conclusion.atSub (sub2 A xs))).guards ++ _, _⟩ = _
  rw [hReq]
  rfl

/-- Restricted theory where ONLY `two` is closed (`closed_zero` is omitted!), exposing whether
a `Set` collapses `{zero, two}` to `[two]` through the declared equality. -/
def onlyTwoTheory (C : DependentClasses) : CollTheory where
  reg := protoReg
  judgments := protoSig
  eqs := C
  instructions := [ ruleClosedConst "closed_two" tTwo, ruleAllClosedSet ]

private theorem onlyTwo_derives_closed_two (C : DependentClasses) :
    (onlyTwoTheory C).Derives ⟨0, .nil, [], mkClosed tNat tTwo⟩ := by
  refine CollTheory.Derives.rule (T := onlyTwoTheory C) ⟨0, by simp [onlyTwoTheory]⟩
    .nil [] Fin.elim0 _ (instantiate_closed_const C "closed_two" tTwo rfl) ?_
    (fun _ hm => by cases hm)
  intro q hq
  simp only [slots, Request.guards, Call.requirements, List.ofFn_zero, List.cons_append,
    List.nil_append, List.flatMap_nil, List.mem_cons, List.mem_ofFn] at hq
  rcases hq with rfl | rfl | ⟨i, rfl⟩
  · exact answers_nil_scope
  · exact answers_nil_scope
  · fin_cases i
    · exact answers_nil_field nat_typed
    · exact answers_nil_field two_typed

private theorem request_mk_inj {ds : Signature} {n : Nat} {Γ₁ Γ₂ : Context n}
    {hs₁ hs₂ : List (Call ds n)} {g₁ g₂ : Call ds n}
    (h : (⟨n, Γ₁, hs₁, g₁⟩ : Request ds) = ⟨n, Γ₂, hs₂, g₂⟩) :
    Γ₁ = Γ₂ ∧ hs₁ = hs₂ ∧ g₁ = g₂ := by
  cases h; exact ⟨rfl, rfl, rfl⟩

private theorem call_values_at {ds : Signature} {n : Nat} {idx : Fin ds.length}
    {v₁ v₂ : Assignment (ds.get idx).count n}
    (h : (⟨idx, v₁⟩ : Call ds n) = ⟨idx, v₂⟩) (j : Fin (ds.get idx).count) :
    v₁ j = v₂ j := by
  cases h; rfl

private theorem conv_rigid_eq {x y : Tower.Tm 0}
    (hx : DependentFormation.rigid x) (hy : DependentFormation.rigid y)
    (hConv : Conv protoR.headEq x y protoR.computation) : x = y :=
  DependentFormation.rigid_equality rfl
    (EmptyRootConversion.churchRosser protoR rfl LevelTower.headEq_symmetric)
    hx hy (.conversion hConv)

private theorem onlyTwo_closed_must_conv_two {C : DependentClasses} {q : Request protoSig}
    (h : (onlyTwoTheory C).Derives q) :
    ∀ (A x : Tower.Tm 0), q = ⟨0, .nil, [], mkClosed A x⟩ →
      Conv protoR.headEq tTwo x protoR.computation :=
  CollTheory.Derives.rec (T := onlyTwoTheory C)
    (motive := fun q _ =>
      ∀ (A x : Tower.Tm 0), q = ⟨0, .nil, [], mkClosed A x⟩ →
        Conv protoR.headEq tTwo x protoR.computation)
    (fun {_} _ _ _ mem _ _ _ hEq => by cases hEq; cases mem)
    (fun i {n} Γ hs σ inst opened _ _ _ A x hEq => by
      fin_cases i
      · simp only [onlyTwoTheory, List.length_nil, List.get_eq_getElem, List.getElem_cons_zero,
          instantiateColl, ruleClosedConst, List.mapM_nil, bind, Option.bind, pure] at opened
        obtain rfl := Option.some.inj opened
        have hD : n = 0 := congrArg Request.depth hEq
        subst hD
        obtain ⟨_, _, hGoalEq⟩ := request_mk_inj hEq
        have hVal0 := call_values_at hGoalEq (0 : Fin 2)
        have hxEq : tTwo = x := by
          simpa [Call.atSub, mkClosed, subst] using hVal0
        subst hxEq
        exact .refl _
      · unfold instantiateColl at opened
        obtain ⟨parts, _, hOpenEq⟩ := Option.bind_eq_some_iff.mp opened
        obtain rfl := Option.some.inj hOpenEq
        cases hEq)
    (fun {n} Γ hs idx src dst converts _ _ ih A x hEq => by
      have hD : n = 0 := congrArg Request.depth hEq
      subst hD
      obtain ⟨rfl, rfl, hGoalEq⟩ := request_mk_inj hEq
      have hIdx : idx = ⟨0, by simp [onlyTwoTheory, protoSig]⟩ := congrArg Call.index hGoalEq
      subst hIdx
      have hPrev := ih (src ⟨1, by simp [onlyTwoTheory, protoSig]⟩)
        (src ⟨0, by simp [onlyTwoTheory, protoSig]⟩) (by
          congr 1
          unfold mkClosed
          congr 1
          funext i
          fin_cases i <;> rfl)
      have hDst0 : dst ⟨0, by simp [onlyTwoTheory, protoSig]⟩ = x := by
        exact call_values_at hGoalEq (0 : Fin 2)
      have hStep := converts ⟨0, by simp [onlyTwoTheory, protoSig]⟩
      rw [hDst0] at hStep
      exact .trans _ _ _ hPrev hStep)
    h

private theorem onlyTwo_not_derives_closed_zero (C : DependentClasses) :
    ¬ (onlyTwoTheory C).Derives ⟨0, .nil, [], mkClosed tNat tZero⟩ := by
  intro h
  have hConv := onlyTwo_closed_must_conv_two h tNat tZero rfl
  have hEq : (tTwo : Tower.Tm 0) = tZero :=
    conv_rigid_eq (by decide) (by decide) hConv
  simp [tTwo, tZero] at hEq

private theorem appSpine_const_ne_lam {n : Nat} (c : DeclName) (xs : List (Tower.Tm n))
    (b : Tower.Tm (n + 1)) : appSpine (.const c) xs ≠ .lam b := by
  induction xs using List.reverseRecOn with
  | nil => intro h; cases h
  | append_singleton init a _ => rw [appSpine_snoc]; intro h; cases h

private theorem appSpine_const_inj {n : Nat} {c₁ c₂ : DeclName} {xs₁ xs₂ : List (Tower.Tm n)}
    (h : appSpine (.const c₁) xs₁ = appSpine (.const c₂) xs₂) : c₁ = c₂ ∧ xs₁ = xs₂ := by
  have h1 := arguments_appSpine c₁ xs₁ []
  have h2 := arguments_appSpine c₂ xs₂ []
  rw [h] at h1
  have hEq := Option.some.inj (h1.symm.trans h2)
  simpa using hEq

private theorem arguments_eq_some {n : Nat} {t : Tower.Tm n} {acc : List (Tower.Tm n)}
    {c : DeclName} {ys : List (Tower.Tm n)}
    (h : DependentFormation.arguments t acc = some (c, ys)) :
    ∃ xs, t = appSpine (.const c) xs ∧ ys = xs ++ acc := by
  induction t with
  | const d =>
      simp only [DependentFormation.arguments, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, rfl⟩
  | app f a ihf _ =>
      simp only [DependentFormation.arguments] at h
      obtain ⟨xs, rfl, hys⟩ := ihf h
      exact ⟨xs ++ [a], by rw [appSpine_snoc], by simpa [List.append_assoc] using hys⟩
  | var _ | head _ | pi _ _ | sigma _ _ | id _ _ _ | lam _ | pair _ _ | fst _ | snd _ | refl _ =>
      simp [DependentFormation.arguments] at h

private theorem forall₂_refl_step {n : Nat} (xs : List (Tower.Tm n)) :
    List.Forall₂ (StepStar protoR) xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons .refl ih

private theorem forall₂_append_step {n : Nat} {xs₁ xs₂ ys₁ ys₂ : List (Tower.Tm n)}
    (h1 : List.Forall₂ (StepStar protoR) xs₁ xs₂)
    (h2 : List.Forall₂ (StepStar protoR) ys₁ ys₂) :
    List.Forall₂ (StepStar protoR) (xs₁ ++ ys₁) (xs₂ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons hx _ ih => exact .cons hx ih

private theorem forall₂_trans_step {n : Nat} {xs ys zs : List (Tower.Tm n)}
    (h1 : List.Forall₂ (StepStar protoR) xs ys)
    (h2 : List.Forall₂ (StepStar protoR) ys zs) :
    List.Forall₂ (StepStar protoR) xs zs := by
  induction h1 generalizing zs with
  | nil => exact h2
  | cons hx _ ih =>
      cases h2 with
      | cons hy hrest => exact .cons (Relation.ReflTransGen.trans hx hy) (ih hrest)

private theorem stepCore_appSpine_const {n : Nat} {c : DeclName} {xs : List (Tower.Tm n)}
    {y : Tower.Tm n} (h : StepCore protoR.computation protoR.headEq (appSpine (.const c) xs) y) :
    ∃ xs', y = appSpine (.const c) xs' ∧ List.Forall₂ (StepStar protoR) xs xs' := by
  induction xs using List.reverseRecOn generalizing y with
  | nil =>
      cases h with
      | root hr => exact False.elim hr
  | append_singleton init a ih =>
      rw [appSpine_snoc] at h
      generalize hFn : appSpine (.const c) init = fn at h
      cases h with
      | betaPi body arg =>
          exact False.elim (appSpine_const_ne_lam c init body hFn)
      | root hr => exact False.elim hr
      | congAppFun hf =>
          subst hFn
          obtain ⟨init', rfl, hRel⟩ := ih hf
          exact ⟨init' ++ [a], (appSpine_snoc _ _ _).symm,
            forall₂_append_step hRel (.cons .refl .nil)⟩
      | congAppArg ha =>
          subst hFn
          exact ⟨init ++ [_], (appSpine_snoc _ _ _).symm,
            forall₂_append_step (forall₂_refl_step init) (.cons (.tail .refl ha) .nil)⟩

private theorem stepStar_appSpine_const {n : Nat} {c : DeclName} {xs : List (Tower.Tm n)}
    {y : Tower.Tm n} (h : StepStar protoR (appSpine (.const c) xs) y) :
    ∃ xs', y = appSpine (.const c) xs' ∧ List.Forall₂ (StepStar protoR) xs xs' := by
  induction h with
  | refl => exact ⟨xs, rfl, forall₂_refl_step xs⟩
  | tail _ step ih =>
      obtain ⟨mid, rfl, h1⟩ := ih
      obtain ⟨last, rfl, h2⟩ := stepCore_appSpine_const step
      exact ⟨last, rfl, forall₂_trans_step h1 h2⟩

private theorem stepStar_to_conv {n : Nat} {a b : Tower.Tm n} (h : StepStar protoR a b) :
    Conv protoR.headEq a b protoR.computation := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih => exact .trans _ _ _ ih (.rel _ _ s)

private theorem onlyTwo_set_derives_witness {C : DependentClasses} {q : Request protoSig}
    (h : (onlyTwoTheory C).Derives q) :
    ∀ (A xs : Tower.Tm 0), q = reqAllClosedSet A xs →
      ∃ (A' xs' : Tower.Tm 0) (ys : List (Tower.Tm 0)),
        Conv protoR.headEq A' A protoR.computation ∧
        Conv protoR.headEq xs' xs protoR.computation ∧
        members C .nil .hashSet (tEl A') xs' = some ys ∧
        ∀ y ∈ ys, (onlyTwoTheory C).Derives ⟨0, .nil, [], mkClosed A' y⟩ :=
  CollTheory.Derives.rec (T := onlyTwoTheory C)
    (motive := fun q _ =>
      ∀ (A xs : Tower.Tm 0), q = reqAllClosedSet A xs →
        ∃ (A' xs' : Tower.Tm 0) (ys : List (Tower.Tm 0)),
          Conv protoR.headEq A' A protoR.computation ∧
          Conv protoR.headEq xs' xs protoR.computation ∧
          members C .nil .hashSet (tEl A') xs' = some ys ∧
          ∀ y ∈ ys, (onlyTwoTheory C).Derives ⟨0, .nil, [], mkClosed A' y⟩)
    (fun {_} _ _ _ mem _ _ _ hEq => by cases hEq; cases mem)
    (fun i {n} Γ hs σ inst opened _ premises _ A xs hEq => by
      fin_cases i
      · simp only [onlyTwoTheory, List.length_nil, List.get_eq_getElem, List.getElem_cons_zero,
          instantiateColl, ruleClosedConst, List.mapM_nil, bind, Option.bind, pure] at opened
        obtain rfl := Option.some.inj opened
        cases hEq
      · unfold instantiateColl at opened
        obtain ⟨parts, hParts, hOpenEq⟩ := Option.bind_eq_some_iff.mp opened
        obtain rfl := Option.some.inj hOpenEq
        have hDepth : n = 0 := congrArg Request.depth hEq
        subst hDepth
        obtain ⟨rfl, rfl, hGoalEq⟩ := request_mk_inj hEq
        let σ' : Assignment 2 0 := σ
        have hSig : σ' = sub2 (σ' ⟨1, by decide⟩) (σ' ⟨0, by decide⟩) := by
          funext j; fin_cases j <;> rfl
        have hParts' : ruleAllClosedSet.premises.mapM
            (fun p => openCollCondition C p σ' .nil []) = some parts := hParts
        rw [hSig] at hParts'
        cases hm : members C .nil .hashSet (tEl (σ' ⟨1, by decide⟩)) (σ' ⟨0, by decide⟩) with
        | none =>
            have hS0 : subst (sub2 (σ' ⟨1, by decide⟩) (σ' ⟨0, by decide⟩)) (.var 0) =
                σ' ⟨0, by decide⟩ := rfl
            have hSEl : subst (sub2 (σ' ⟨1, by decide⟩) (σ' ⟨0, by decide⟩)) (tEl (.var 1)) =
                tEl (σ' ⟨1, by decide⟩) := rfl
            simp only [ruleAllClosedSet, List.mapM_cons, openCollCondition, hS0, hSEl, hm,
              bind, Option.bind] at hParts'
            cases hParts'
        | some ys =>
            have hInstFull :=
              instantiate_allClosedSet C (σ' ⟨1, by decide⟩) (σ' ⟨0, by decide⟩) ys hm
            unfold instantiateColl at hInstFull
            obtain ⟨parts', hParts2, hEqInst⟩ := Option.bind_eq_some_iff.mp hInstFull
            have hSameParts : parts = parts' := Option.some.inj (hParts'.symm.trans hParts2)
            subst hSameParts
            have hChildren : (Family.all parts).children =
                ys.map fun y => ⟨0, .nil, [], mkClosed (σ' ⟨1, by decide⟩) y⟩ :=
              congrArg (fun x => x.obligations.children) (Option.some.inj hEqInst)
            have hGoal' : ruleAllClosedSet.conclusion.atSub σ' = mkAllClosedSet A xs := hGoalEq
            have hEqA : σ' ⟨1, by decide⟩ = A := by
              have h : subst σ' (Fin.cases (Tm.var 0) (fun i => Fin.cases (Tm.var 1) Fin.elim0 i)
                  (Fin.succ 0)) = Fin.cases xs (fun i => Fin.cases A Fin.elim0 i) (Fin.succ 0) :=
                call_values_at hGoal' (Fin.succ 0)
              exact h
            have hEqXs : σ' ⟨0, by decide⟩ = xs := by
              have h : subst σ' (Fin.cases (Tm.var 0) (fun i => Fin.cases (Tm.var 1) Fin.elim0 i)
                  0) = Fin.cases xs (fun i => Fin.cases A Fin.elim0 i) 0 :=
                call_values_at hGoal' (0 : Fin 2)
              exact h
            subst hEqA; subst hEqXs
            refine ⟨σ' ⟨1, by decide⟩, σ' ⟨0, by decide⟩, ys, .refl _, .refl _, hm, ?_⟩
            intro y hy
            apply premises
            change ⟨0, .nil, [], mkClosed (σ' ⟨1, by decide⟩) y⟩ ∈ (Family.all parts).children
            rw [hChildren]
            exact List.mem_map.mpr ⟨y, hy, rfl⟩)
    (fun {n} Γ hs idx src dst converts _ _ ih A xs hEq => by
      have hD : n = 0 := congrArg Request.depth hEq
      subst hD
      obtain ⟨rfl, rfl, hGoalEq⟩ := request_mk_inj hEq
      have hIdx : idx = ⟨2, by simp [onlyTwoTheory, protoSig]⟩ := congrArg Call.index hGoalEq
      subst hIdx
      obtain ⟨A', xs', ys, hA, hXs, hMem, hAll⟩ :=
        ih (src ⟨1, by simp [onlyTwoTheory, protoSig]⟩)
          (src ⟨0, by simp [onlyTwoTheory, protoSig]⟩) (by
            unfold reqAllClosedSet mkAllClosedSet
            congr 1
            congr 1
            funext i
            fin_cases i <;> rfl)
      have hDstA : dst ⟨1, by simp [onlyTwoTheory, protoSig]⟩ = A :=
        call_values_at hGoalEq (Fin.succ (0 : Fin 1))
      have hDstXs : dst ⟨0, by simp [onlyTwoTheory, protoSig]⟩ = xs :=
        call_values_at hGoalEq (0 : Fin 2)
      have hStepA := converts ⟨1, by simp [onlyTwoTheory, protoSig]⟩
      have hStepXs := converts ⟨0, by simp [onlyTwoTheory, protoSig]⟩
      rw [hDstA] at hStepA
      rw [hDstXs] at hStepXs
      exact ⟨A', xs', ys, .trans _ _ _ hA hStepA, .trans _ _ _ hXs hStepXs, hMem, hAll⟩)
    h

/-- **Acceptance Criterion 5:**
1. **Bag permutation invariance:** `(Nat, {zero, one})` and `(Nat, {one, zero})` both derive in
   `AllClosed`, paired with general `members_bag_perm_iff` and multiplicity retention on
   `{zero, zero}`.
2. **Set duplicate collapse strictly via declared equality:**
   - Under structural equality (`structuralClasses`): `{zero, zero} ↦ [zero]`, while
     `{zero, two} ↦ [zero, two]` and `{zero, one} ↦ [zero, one]` do NOT collapse.
   - Under declared equality `modZeroTwoClasses` (`zero ~ two`, `zero ≁ one`):
     `{zero, two} ↦ [two]` collapses, while `{zero, one} ↦ [zero, one]` still does NOT collapse.
   - Observable derivation separation on `onlyTwoTheory` (only `closed_two` holds):
     `AllClosedSet(Nat, {zero, two})` **derives** under `modZeroTwoClasses`, yet is **refused**
     under `structuralClasses` (even with ambient `Derives.conv` enabled). -/
theorem accept5_bag_perm_and_set_declared_equality :
    ((protoTheory structuralClasses).Derives
        (reqAllClosed tNat (collLit .hashBag (tEl tNat) [tZero, tOne])) ∧
      (protoTheory structuralClasses).Derives
        (reqAllClosed tNat (collLit .hashBag (tEl tNat) [tOne, tZero])) ∧
      members structuralClasses .nil .hashBag (tEl tNat)
        (collLit .hashBag (tEl tNat) [tZero, tZero]) = some [tZero, tZero]) ∧
    (members structuralClasses .nil .hashSet (tEl tNat)
        (collLit .hashSet (tEl tNat) [tZero, tZero]) = some [tZero] ∧
      members structuralClasses .nil .hashSet (tEl tNat)
        (collLit .hashSet (tEl tNat) [tZero, tTwo]) = some [tZero, tTwo] ∧
      members structuralClasses .nil .hashSet (tEl tNat)
        (collLit .hashSet (tEl tNat) [tZero, tOne]) = some [tZero, tOne] ∧
      members modZeroTwoClasses .nil .hashSet (tEl tNat)
        (collLit .hashSet (tEl tNat) [tZero, tTwo]) = some [tTwo] ∧
      members modZeroTwoClasses .nil .hashSet (tEl tNat)
        (collLit .hashSet (tEl tNat) [tZero, tOne]) = some [tZero, tOne]) ∧
    ((onlyTwoTheory modZeroTwoClasses).Derives
        (reqAllClosedSet tNat (collLit .hashSet (tEl tNat) [tZero, tTwo])) ∧
      ¬ (onlyTwoTheory structuralClasses).Derives
        (reqAllClosedSet tNat (collLit .hashSet (tEl tNat) [tZero, tTwo]))) := by
  have hBag01 : (protoTheory structuralClasses).Derives
      (reqAllClosed tNat (collLit .hashBag (tEl tNat) [tZero, tOne])) := by
    refine derives_allClosed_of structuralClasses (ys := [tZero, tOne])
      (by rw [members_collLit]; rfl) nat_typed
      (collLit2_typed (Or.inl rfl) (el_typed nat_typed) zero_typed one_typed) ?_ ?_
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> [exact zero_typed; exact one_typed]
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact derives_closed_const structuralClasses ⟨0, by decide⟩
      · exact derives_closed_const structuralClasses ⟨1, by decide⟩
  have hBag10 : (protoTheory structuralClasses).Derives
      (reqAllClosed tNat (collLit .hashBag (tEl tNat) [tOne, tZero])) := by
    refine derives_allClosed_of structuralClasses (ys := [tOne, tZero])
      (by rw [members_collLit]; rfl) nat_typed
      (collLit2_typed (Or.inl rfl) (el_typed nat_typed) one_typed zero_typed) ?_ ?_
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> [exact one_typed; exact zero_typed]
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact derives_closed_const structuralClasses ⟨1, by decide⟩
      · exact derives_closed_const structuralClasses ⟨0, by decide⟩
  have hSetMod : (onlyTwoTheory modZeroTwoClasses).Derives
      (reqAllClosedSet tNat (collLit .hashSet (tEl tNat) [tZero, tTwo])) := by
    have hMem : members modZeroTwoClasses .nil .hashSet (tEl tNat)
        (collLit .hashSet (tEl tNat) [tZero, tTwo]) = some [tTwo] :=
      (members_set_collapse_iff modZeroTwoClasses .nil (tEl tNat) (tEl tNat) tZero tTwo).1.mpr
        (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hInst := instantiate_allClosedSet modZeroTwoClasses tNat
      (collLit .hashSet (tEl tNat) [tZero, tTwo]) [tTwo] hMem
    refine CollTheory.Derives.rule (T := onlyTwoTheory modZeroTwoClasses) ⟨1, by decide⟩ .nil []
      (sub2 tNat (collLit .hashSet (tEl tNat) [tZero, tTwo])) _ hInst ?_ ?_
    · intro q hq
      simp only [List.mem_append, List.mem_cons, List.mem_flatMap] at hq
      rcases hq with ((hSlot | hGuard) | (rfl | ⟨y, hy, rfl | hReq⟩))
      · simp only [slots, List.mem_cons, List.mem_ofFn] at hSlot
        rcases hSlot with rfl | ⟨i, rfl⟩
        · exact answers_nil_scope
        · fin_cases i
          · exact answers_nil_field nat_typed
          · exact answers_nil_field
              (collLit2_typed (Or.inr rfl) (el_typed nat_typed) zero_typed two_typed)
      · simp only [Request.guards, reqAllClosedSet, Call.requirements, slots, List.nil_append,
          List.flatMap_nil, List.mem_cons, List.mem_ofFn] at hGuard
        rcases hGuard with rfl | ⟨i, rfl⟩
        · exact answers_nil_scope
        · fin_cases i
          · exact answers_nil_field nat_typed
          · exact answers_nil_field
              (collLit2_typed (Or.inr rfl) (el_typed nat_typed) zero_typed two_typed)
      · exact answers_nil_field
          (collLit2_typed (Or.inr rfl) (el_typed nat_typed) zero_typed two_typed)
      · simp only [List.not_mem_nil, or_false] at hy
        subst hy
        exact answers_nil_field two_typed
      · simp only [List.not_mem_nil, or_false] at hy
        subst hy
        simp only [Call.requirements, slots, List.mem_cons, List.mem_ofFn] at hReq
        rcases hReq with rfl | ⟨i, rfl⟩
        · exact answers_nil_scope
        · fin_cases i
          · exact answers_nil_field nat_typed
          · exact answers_nil_field two_typed
    · intro q hq
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      simp only [List.mem_singleton] at hy
      subst hy
      exact onlyTwo_derives_closed_two modZeroTwoClasses
  have hSetStructRefused : ¬ (onlyTwoTheory structuralClasses).Derives
      (reqAllClosedSet tNat (collLit .hashSet (tEl tNat) [tZero, tTwo])) := by
    intro hDer
    obtain ⟨A', xs', ys, _, hConvXs, hMem, hAll⟩ :=
      onlyTwo_set_derives_witness hDer tNat
        (collLit .hashSet (tEl tNat) [tZero, tTwo]) rfl
    obtain ⟨mid, hLeft, hRight⟩ :=
      EmptyRootConversion.churchRosser protoR rfl LevelTower.headEq_symmetric hConvXs
    have hRigTgt : DependentFormation.rigid (collLit .hashSet (tEl (n := 0) tNat) [tZero, tTwo]) := by
      decide
    have hMid : collLit .hashSet (tEl tNat) [tZero, tTwo] = mid :=
      DependentFormation.rigid_result rfl hRigTgt hRight
    subst hMid
    obtain ⟨raw, hEnt, hYsEq⟩ := Option.map_eq_some_iff.mp hMem
    cases hXsShape : xs' with
    | app l r =>
        rw [hXsShape] at hEnt hLeft
        simp only [entriesRec] at hEnt
        cases hArg : DependentFormation.arguments (.app l r) [] with
        | none => rw [hArg] at hEnt; cases hEnt
        | some pair =>
            rcases pair with ⟨head, args⟩
            rw [hArg] at hEnt
            obtain ⟨spineArgs, hSpineEq, hArgsEq⟩ := arguments_eq_some hArg
            simp only [List.append_nil] at hArgsEq
            subst hArgsEq
            rw [hSpineEq] at hLeft
            obtain ⟨reducedArgs, hRedEq, hStepArgs⟩ := stepStar_appSpine_const hLeft
            have hTgtSpine : collLit .hashSet (tEl (n := 0) tNat) [tZero, tTwo] =
                appSpine (.const (collLitName .hashSet 2)) [tEl tNat, tZero, tTwo] := rfl
            rw [hTgtSpine] at hRedEq
            obtain ⟨hHeadEq, hReducedEq⟩ := appSpine_const_inj hRedEq.symm
            subst hHeadEq
            subst hReducedEq
            cases args with
            | nil => cases hStepArgs
            | cons As rest1 =>
                cases rest1 with
                | nil => cases hStepArgs with | cons _ hRest => cases hRest
                | cons u rest2 =>
                    cases rest2 with
                    | nil =>
                        cases hStepArgs with
                        | cons _ hRest => cases hRest with | cons _ hRest2 => cases hRest2
                    | cons v rest3 =>
                        cases rest3 with
                        | cons _ _ =>
                            cases hStepArgs with
                            | cons _ hRest =>
                                cases hRest with
                                | cons _ hRest2 =>
                                    cases hRest2 with
                                    | cons _ hRest3 => cases hRest3
                        | nil =>
                            cases hStepArgs with
                            | cons _ hRest =>
                                cases hRest with
                                | cons hStepU hRest2 =>
                                    cases hRest2 with
                                    | cons hStepV _ =>
                                        simp only [List.length_cons, List.length_nil,
                                          beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hEnt
                                        subst hEnt
                                        have hNeUV : u ≠ v := by
                                          intro hEqUV
                                          subst hEqUV
                                          have hConv02 : Conv protoR.headEq tZero tTwo
                                              protoR.computation :=
                                            .trans _ _ _ (.symm _ _ (stepStar_to_conv hStepU))
                                              (stepStar_to_conv hStepV)
                                          have hEq02 : (tZero : Tower.Tm 0) = tTwo :=
                                            conv_rigid_eq (by decide) (by decide) hConv02
                                          simp [tZero, tTwo] at hEq02
                                        have hInYs : u ∈ ys := by
                                          rw [← hYsEq]
                                          have hDec : decide (u = v) = false :=
                                            decide_eq_false hNeUV
                                          simp [structuralClasses, Classes.equality, Classes.visits,
                                            Classes.distinct, hDec]
                                        have hClosedU := hAll u hInYs
                                        have hConvTwoU :=
                                          onlyTwo_closed_must_conv_two hClosedU A' u rfl
                                        have hConvTwoZero : Conv protoR.headEq tTwo tZero
                                            protoR.computation :=
                                          .trans _ _ _ hConvTwoU (stepStar_to_conv hStepU)
                                        have hEq20 : (tTwo : Tower.Tm 0) = tZero :=
                                          conv_rigid_eq (by decide) (by decide) hConvTwoZero
                                        simp [tTwo, tZero] at hEq20
    | var _ | const _ | head _ | pi _ _ | sigma _ _ | id _ _ _ | lam _ | pair _ _ | fst _ | snd _ | refl _ =>
        rw [hXsShape] at hEnt; cases hEnt
  refine ⟨⟨hBag01, hBag10, by rw [members_collLit]; rfl⟩,
    ⟨(members_set_collapse_iff structuralClasses .nil (tEl tNat) (tEl tNat) tZero tZero).1.mpr rfl,
     (members_set_collapse_iff structuralClasses .nil (tEl tNat) (tEl tNat) tZero tTwo).2
       (by intro h; change tZero = tTwo at h; simp [tZero, tTwo] at h),
     (members_set_collapse_iff structuralClasses .nil (tEl tNat) (tEl tNat) tZero tOne).2
       (by intro h; change tZero = tOne at h; simp [tZero, tOne] at h),
     (members_set_collapse_iff modZeroTwoClasses .nil (tEl tNat) (tEl tNat) tZero tTwo).1.mpr
       (Or.inr (Or.inl ⟨rfl, rfl⟩)),
     (members_set_collapse_iff modZeroTwoClasses .nil (tEl tNat) (tEl tNat) tZero tOne).2
       (by rintro (h | ⟨_, h⟩ | ⟨h, _⟩) <;> simp [tZero, tOne, tTwo] at h)⟩,
    ⟨hSetMod, hSetStructRefused⟩⟩

/-! ### Part 5b: `observesOrder` negative control & extensional set judgment controls -/

/-- **Permanent negative control (`observesOrder`):** under representative-sensitive traversal
(`CollTheory.Derives`) on ONE AND THE SAME `(onlyTwoTheory modZeroTwoClasses)`, swapping the two
elements of `{zero, two}` flips derivability: `[zero, two]` derives while `[two, zero]` does not.
This proves why representative-sensitive traversal must be separated from the extensional set
judgment (`ExtDerives`). -/
theorem observesOrder :
    (onlyTwoTheory modZeroTwoClasses).Derives
      (reqAllClosedSet tNat (collLit .hashSet (tEl tNat) [tZero, tTwo])) ∧
    ¬ (onlyTwoTheory modZeroTwoClasses).Derives
      (reqAllClosedSet tNat (collLit .hashSet (tEl tNat) [tTwo, tZero])) := by
  refine ⟨accept5_bag_perm_and_set_declared_equality.2.2.1, ?_⟩
  intro hDer
  obtain ⟨A', xs', ys, _, hConvXs, hMem, hAll⟩ :=
    onlyTwo_set_derives_witness hDer tNat
      (collLit .hashSet (tEl tNat) [tTwo, tZero]) rfl
  obtain ⟨mid, hLeft, hRight⟩ :=
    EmptyRootConversion.churchRosser protoR rfl LevelTower.headEq_symmetric hConvXs
  have hRigTgt : DependentFormation.rigid (collLit .hashSet (tEl (n := 0) tNat) [tTwo, tZero]) := by
    decide
  have hMid : collLit .hashSet (tEl tNat) [tTwo, tZero] = mid :=
    DependentFormation.rigid_result rfl hRigTgt hRight
  subst hMid
  obtain ⟨raw, hEnt, hYsEq⟩ := Option.map_eq_some_iff.mp hMem
  cases hXsShape : xs' with
  | app l r =>
      rw [hXsShape] at hEnt hLeft
      simp only [entriesRec] at hEnt
      cases hArg : DependentFormation.arguments (.app l r) [] with
      | none => rw [hArg] at hEnt; cases hEnt
      | some pair =>
          rcases pair with ⟨head, args⟩
          rw [hArg] at hEnt
          obtain ⟨spineArgs, hSpineEq, hArgsEq⟩ := arguments_eq_some hArg
          simp only [List.append_nil] at hArgsEq
          subst hArgsEq
          rw [hSpineEq] at hLeft
          obtain ⟨reducedArgs, hRedEq, hStepArgs⟩ := stepStar_appSpine_const hLeft
          have hTgtSpine : collLit .hashSet (tEl (n := 0) tNat) [tTwo, tZero] =
              appSpine (.const (collLitName .hashSet 2)) [tEl tNat, tTwo, tZero] := rfl
          rw [hTgtSpine] at hRedEq
          obtain ⟨hHeadEq, hReducedEq⟩ := appSpine_const_inj hRedEq.symm
          subst hHeadEq
          subst hReducedEq
          cases args with
          | nil => cases hStepArgs
          | cons As rest1 =>
              cases rest1 with
              | nil => cases hStepArgs with | cons _ hRest => cases hRest
              | cons u rest2 =>
                  cases rest2 with
                  | nil =>
                      cases hStepArgs with
                      | cons _ hRest => cases hRest with | cons _ hRest2 => cases hRest2
                  | cons v rest3 =>
                      cases rest3 with
                      | cons _ _ =>
                          cases hStepArgs with
                          | cons _ hRest =>
                              cases hRest with
                              | cons _ hRest2 =>
                                  cases hRest2 with
                                  | cons _ hRest3 => cases hRest3
                      | nil =>
                          cases hStepArgs with
                          | cons _ hRest =>
                              cases hRest with
                              | cons _ hRest2 =>
                                  cases hRest2 with
                                  | cons hStepV _ =>
                                      simp only [List.length_cons, List.length_nil,
                                        beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hEnt
                                      subst hEnt
                                      have hInYs : v ∈ ys := by
                                        rw [← hYsEq]
                                        simp only [Classes.visits, beq_self_eq_true, ↓reduceIte,
                                          Classes.distinct, List.any_nil, Bool.false_eq_true, ↓reduceIte]
                                        split <;> simp
                                      have hClosedV := hAll v hInYs
                                      have hConvTwoV :=
                                        onlyTwo_closed_must_conv_two hClosedV A' v rfl
                                      have hConvTwoZero : Conv protoR.headEq tTwo tZero
                                          protoR.computation :=
                                        .trans _ _ _ hConvTwoV (stepStar_to_conv hStepV)
                                      have hEq20 : (tTwo : Tower.Tm 0) = tZero :=
                                        conv_rigid_eq (by decide) (by decide) hConvTwoZero
                                      simp [tTwo, tZero] at hEq20
  | var _ | const _ | head _ | pi _ _ | sigma _ _ | id _ _ _ | lam _ | pair _ _ | fst _ | snd _ | refl _ =>
      rw [hXsShape] at hEnt; cases hEnt

theorem modZeroTwoClasses_respectsConv :
    CollTheory.DependentClasses.RespectsConv protoR modZeroTwoClasses :=
  fun _ _ _ _ _ _ _ => Iff.rfl

/-- Inversion for `ExtDerives` on `onlyTwoTheory`: any extensional derivation of
`allClosedSet A xs` produces convertible `(A', xs')` whose observed set members `ys` satisfy
the whole-body `EquivMod` respect obligation on every well-typed equivalent representative. -/
private theorem onlyTwo_ext_set_witness {C : DependentClasses} {A xs : Tower.Tm 0}
    (h : (onlyTwoTheory C).ExtDerives (reqAllClosedSet A xs)) :
    ∃ A' xs' ys,
      Conv protoR.headEq A' A protoR.computation ∧
      Conv protoR.headEq xs' xs protoR.computation ∧
      ValidReg protoReg [Check.field .nil A' type0] ∧
      members C .nil .hashSet (tEl A') xs' = some ys ∧
      (∀ y ∈ ys, (onlyTwoTheory C).Derives ⟨0, .nil, [], mkClosed A' y⟩) ∧
      (∀ y ∈ ys, ∀ x, CollTheory.EquivMod protoR (C 0 .nil (tEl A')) x y →
        ValidReg protoReg [Check.field .nil x (tEl A')] →
        (onlyTwoTheory C).Derives ⟨0, .nil, [], mkClosed A' x⟩) := by
  let P : Request protoSig → Prop := fun q =>
    ∀ (A xs : Tower.Tm 0), q = reqAllClosedSet A xs →
      ∃ A' xs' ys,
        Conv protoR.headEq A' A protoR.computation ∧
        Conv protoR.headEq xs' xs protoR.computation ∧
        ValidReg protoReg [Check.field .nil A' type0] ∧
        members C .nil .hashSet (tEl A') xs' = some ys ∧
        (∀ y ∈ ys, (onlyTwoTheory C).Derives ⟨0, .nil, [], mkClosed A' y⟩) ∧
        (∀ y ∈ ys, ∀ x, CollTheory.EquivMod protoR (C 0 .nil (tEl A')) x y →
          ValidReg protoReg [Check.field .nil x (tEl A')] →
          (onlyTwoTheory C).Derives ⟨0, .nil, [], mkClosed A' x⟩)
  have hClosed : (onlyTwoTheory C).ExtClosed (fun q => (onlyTwoTheory C).ExtDerives q ∧ P q) := by
    refine ⟨?_, ?_, ?_⟩
    · intro n Γ hs j mem hG
      refine ⟨(CollTheory.extClosed_extDerives _).hypothesis Γ hs j mem hG, fun A xs hEq => ?_⟩
      have hD : n = 0 := congrArg Request.depth hEq
      subst hD
      obtain ⟨_, rfl, _⟩ := request_mk_inj hEq
      cases mem
    · intro i n Γ hs σ hG hPrems
      refine ⟨(CollTheory.extClosed_extDerives _).rule i Γ hs σ hG
          (fun p hp => CollTheory.CollCondition.holdsExt_mono (T := onlyTwoTheory C) (fun _ hq => hq.1) p σ Γ hs (hPrems p hp)),
        fun A xs hEq => ?_⟩
      have hD : n = 0 := congrArg Request.depth hEq
      subst hD
      obtain ⟨rfl, rfl, hGoalEq⟩ := request_mk_inj hEq
      fin_cases i
      · have hIdx := congrArg Call.index hGoalEq
        simp [onlyTwoTheory, ruleClosedConst, Call.atSub, mkClosed, mkAllClosedSet] at hIdx
      · change Assignment 2 0 at σ
        have hP := hPrems _ List.mem_cons_self
        have hP' := CollTheory.CollCondition.holdsExt_mono (T := onlyTwoTheory C)
          (fun _ hq => CollTheory.extDerives_to_derives _ hq.1) _ σ .nil [] hP
        simp only [onlyTwoTheory, ruleAllClosedSet, CollTheory.CollCondition.HoldsExt, subst, tEl] at hP'
        obtain ⟨_, ys, hMem, hAll, hSet⟩ := hP'
        have hEqA : σ ⟨1, by decide⟩ = A := call_values_at hGoalEq (Fin.succ (0 : Fin 1))
        have hEqXs : σ ⟨0, by decide⟩ = xs := call_values_at hGoalEq (0 : Fin 2)
        subst hEqA; subst hEqXs
        have hWTA : ValidReg protoReg [Check.field .nil (σ ⟨1, by decide⟩) type0] := by
          intro c hc
          simp only [List.mem_singleton] at hc; subst hc
          have hG' : ValidReg protoReg (slots ruleAllClosedSet.telescope .nil σ ++
              Request.guards ⟨0, .nil, [], ruleAllClosedSet.conclusion.atSub σ⟩) := hG
          refine hG' _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨⟨0, by decide⟩, ?_⟩)))
          rfl
        refine ⟨σ ⟨1, by decide⟩, σ ⟨0, by decide⟩, ys, .refl _, .refl _, hWTA, hMem, ?_, ?_⟩
        · intro y hy
          have h0 := (hAll y hy).2 ⟨0, by decide⟩
          have hD : (onlyTwoTheory C).Derives ⟨0, .nil, [], (mkClosed (Tm.var 2) (Tm.var 0)).atSub (consSub y σ)⟩ := h0.2
          have hEqCall : (mkClosed (Tm.var 2) (Tm.var 0)).atSub (consSub y σ) = mkClosed (σ ⟨1, by decide⟩) y := by
            unfold Call.atSub mkClosed
            congr 1; funext j; fin_cases j <;> rfl
          exact congrArg (fun c => Request.mk 0 .nil [] c) hEqCall ▸ hD
        · intro y hy x hRel hWT
          have h0 := (hSet trivial y hy x hRel hWT).2 ⟨0, by decide⟩
          have hD : (onlyTwoTheory C).Derives ⟨0, .nil, [], (mkClosed (Tm.var 2) (Tm.var 0)).atSub (consSub x σ)⟩ := h0.2
          have hEqCall : (mkClosed (Tm.var 2) (Tm.var 0)).atSub (consSub x σ) = mkClosed (σ ⟨1, by decide⟩) x := by
            unfold Call.atSub mkClosed
            congr 1; funext j; fin_cases j <;> rfl
          exact congrArg (fun c => Request.mk 0 .nil [] c) hEqCall ▸ hD
    · intro n Γ hs idx src dst hConv hG hSrc
      refine ⟨(CollTheory.extClosed_extDerives _).conv Γ hs idx src dst hConv hG hSrc.1,
        fun A xs hEq => ?_⟩
      have hD : n = 0 := congrArg Request.depth hEq
      subst hD
      obtain ⟨rfl, rfl, hGoalEq⟩ := request_mk_inj hEq
      have hIdx : idx = ⟨2, by simp [onlyTwoTheory, protoSig]⟩ := congrArg Call.index hGoalEq
      subst hIdx
      obtain ⟨A', xs', ys, hA, hXs, hWTA, hMem, hAll, hSet⟩ :=
        hSrc.2 (src ⟨1, by simp [onlyTwoTheory, protoSig]⟩)
          (src ⟨0, by simp [onlyTwoTheory, protoSig]⟩) (by
            unfold reqAllClosedSet mkAllClosedSet
            congr 1; congr 1; funext j; fin_cases j <;> rfl)
      have hDstA : dst ⟨1, by simp [onlyTwoTheory, protoSig]⟩ = A :=
        call_values_at hGoalEq (Fin.succ (0 : Fin 1))
      have hDstXs : dst ⟨0, by simp [onlyTwoTheory, protoSig]⟩ = xs :=
        call_values_at hGoalEq (0 : Fin 2)
      have hStepA := hConv ⟨1, by simp [onlyTwoTheory, protoSig]⟩
      have hStepXs := hConv ⟨0, by simp [onlyTwoTheory, protoSig]⟩
      rw [hDstA] at hStepA; rw [hDstXs] at hStepXs
      exact ⟨A', xs', ys, .trans _ _ _ hA hStepA, .trans _ _ _ hXs hStepXs, hWTA, hMem, hAll, hSet⟩
  exact (h _ hClosed).2 A xs rfl

/-- Under `onlyTwoTheory modZeroTwoClasses`, EVERY nonempty well-formed set literal at `Nat` is
refuted extensionally: any element `y ∈ ys` must convert to `tTwo` (by `onlyTwo_closed_must_conv_two`),
which places `tZero` in the same `EquivMod` class (`tZero ~_C tTwo ~_Conv y`), demanding
`Closed(A', tZero)` and contradicting `tTwo ≠ tZero`. -/
theorem onlyTwo_ext_refutes_nonempty (l : List (Tower.Tm 0)) (hNonempty : l ≠ [])
    (hRig : DependentFormation.rigid (collLit .hashSet (tEl (n := 0) tNat) l)) :
    ¬ (onlyTwoTheory modZeroTwoClasses).ExtDerives
        (reqAllClosedSet tNat (collLit .hashSet (tEl tNat) l)) := by
  intro hDer
  obtain ⟨A', xs', ys, hConvA, hConvXs, hWTA, hMem, hAll, hSet⟩ := onlyTwo_ext_set_witness hDer
  obtain ⟨mid, hLeft, hRight⟩ :=
    EmptyRootConversion.churchRosser protoR rfl LevelTower.headEq_symmetric hConvXs
  have hMid : collLit .hashSet (tEl tNat) l = mid :=
    DependentFormation.rigid_result rfl hRig hRight
  subst hMid
  obtain ⟨raw, hEnt, hYsEq⟩ := Option.map_eq_some_iff.mp hMem
  have hYsNonempty : ys ≠ [] := by
    intro hEmpty
    subst hEmpty
    cases hRaw : raw with
    | nil =>
        cases hXsShape : xs' with
        | app l' r' =>
            rw [hXsShape] at hEnt hLeft
            simp only [entriesRec] at hEnt
            cases hArg : DependentFormation.arguments (.app l' r') [] with
            | none => rw [hArg] at hEnt; cases hEnt
            | some pair =>
                rcases pair with ⟨head, args⟩
                rw [hArg] at hEnt
                obtain ⟨spineArgs, hSpineEq, hArgsEq⟩ := arguments_eq_some hArg
                simp only [List.append_nil] at hArgsEq; subst hArgsEq
                rw [hSpineEq] at hLeft
                obtain ⟨reducedArgs, hRedEq, hStepArgs⟩ := stepStar_appSpine_const hLeft
                have hTgtSpine : collLit .hashSet (tEl (n := 0) tNat) l =
                    appSpine (.const (collLitName .hashSet l.length)) (tEl tNat :: l) := rfl
                rw [hTgtSpine] at hRedEq
                obtain ⟨hHeadEq, hRedListEq⟩ := appSpine_const_inj hRedEq.symm
                subst hHeadEq; subst hRedListEq
                cases args with
                | nil => cases hStepArgs
                | cons _ rest =>
                    have hLenEq : rest.length = l.length := by
                      cases hStepArgs with | cons _ hR => exact hR.length_eq
                    simp only [hLenEq, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hEnt
                    rw [hRaw] at hEnt
                    have hL0 : l.length = 0 := by rw [← hLenEq, hEnt]; rfl
                    exact hNonempty (List.eq_nil_of_length_eq_zero hL0)
        | var _ | const _ | head _ | pi _ _ | sigma _ _ | id _ _ _ | lam _ | pair _ _ | fst _ | snd _ | refl _ =>
            rw [hXsShape] at hEnt; cases hEnt
    | cons r0 rs =>
        rw [hRaw] at hYsEq
        obtain ⟨y, hy, _⟩ := (modZeroTwoClasses 0 .nil (tEl A')).classes (r0 :: rs) r0 List.mem_cons_self
        have hy' : y ∈ (modZeroTwoClasses 0 .nil (tEl A')).visits .hashSet (r0 :: rs) := by
          simpa [Classes.visits] using hy
        rw [hYsEq] at hy'
        cases hy'
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil ys hYsNonempty
  have hClosedY := hAll y hy
  have hConvTwoY := onlyTwo_closed_must_conv_two hClosedY A' y rfl
  have hZeroEqvY : CollTheory.EquivMod protoR (modZeroTwoClasses 0 .nil (tEl A')) tZero y :=
    .trans _ tTwo _ (CollTheory.equivMod_of_rel (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (CollTheory.equivMod_of_conv hConvTwoY)
  have hA'Typed : FormationSensitive.Judgment protoR .nil A' type0 :=
    (DependentFormation.answers_iff (P := protoReg.program) (.check ⟨0, .nil, A', type0⟩)).mp
      (hWTA _ List.mem_cons_self)
  have hZeroAtA' : ValidReg protoReg [Check.field .nil tZero (tEl A')] := by
    intro c hc
    simp only [List.mem_singleton] at hc; subst hc
    have hElConv : Conv protoR.headEq (tEl tNat) (tEl A') protoR.computation := by
      have hGen : ∀ {X Y : Tower.Tm 0}, Conv protoR.headEq X Y protoR.computation →
          Conv protoR.headEq (tEl X) (tEl Y) protoR.computation := by
        intro X Y hXY
        induction hXY with
        | refl t => exact .refl (tEl t)
        | rel _ _ s => exact .rel _ _ (.congAppArg s)
        | symm _ _ _ ih => exact .symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
      exact hGen (.symm _ _ hConvA)
    exact answers_nil_field (.conv zero_typed (el_typed hA'Typed.typing) (isUniv _) hElConv)
  have hClosedZero := hSet y hy tZero hZeroEqvY hZeroAtA'
  have hConvTwoZero := onlyTwo_closed_must_conv_two hClosedZero A' tZero rfl
  have hEq20 : (tTwo : Tower.Tm 0) = tZero :=
    conv_rigid_eq (by decide) (by decide) hConvTwoZero
  simp [tTwo, tZero] at hEq20

/-- **Extensional set judgment refuses all four non-respecting queries on `(onlyTwoTheory modZeroTwoClasses)`:**
neither `[zero, two]`, `[two, zero]`, `[zero]`, nor `[two]` derives extensionally, eliminating
order-dependent truth AND representative-dependent singleton truth. -/
theorem extensional_refuses_onlyTwo_all_four :
    ¬ (onlyTwoTheory modZeroTwoClasses).ExtDerives
        (reqAllClosedSet tNat (collLit .hashSet (tEl tNat) [tZero, tTwo])) ∧
    ¬ (onlyTwoTheory modZeroTwoClasses).ExtDerives
        (reqAllClosedSet tNat (collLit .hashSet (tEl tNat) [tTwo, tZero])) ∧
    ¬ (onlyTwoTheory modZeroTwoClasses).ExtDerives
        (reqAllClosedSet tNat (collLit .hashSet (tEl tNat) [tZero])) ∧
    ¬ (onlyTwoTheory modZeroTwoClasses).ExtDerives
        (reqAllClosedSet tNat (collLit .hashSet (tEl tNat) [tTwo])) :=
  ⟨onlyTwo_ext_refutes_nonempty [tZero, tTwo] (by decide) (by decide),
   onlyTwo_ext_refutes_nonempty [tTwo, tZero] (by decide) (by decide),
   onlyTwo_ext_refutes_nonempty [tZero] (by decide) (by decide),
   onlyTwo_ext_refutes_nonempty [tTwo] (by decide) (by decide)⟩

/-- A congruent version of `onlyTwoTheory` where `Closed` respects `zero ~ two` (both `zero` and
`two` are closed at `Nat`). -/
def congruentTwoTheory (C : DependentClasses := modZeroTwoClasses) : CollTheory where
  reg := protoReg
  judgments := protoSig
  eqs := C
  instructions := [ruleClosedConst "closed_zero" tZero, ruleClosedConst "closed_two" tTwo,
    ruleAllClosed, ruleAllClosedSet]

private theorem equivMod_modZeroTwo_of_zero_or_two {x y : Tower.Tm 0}
    (hEqv : CollTheory.EquivMod protoR (modZeroTwoClasses 0 .nil (tEl tNat)) x y) :
    (Conv protoR.headEq y tZero protoR.computation ∨ Conv protoR.headEq y tTwo protoR.computation) →
    (Conv protoR.headEq x tZero protoR.computation ∨ Conv protoR.headEq x tTwo protoR.computation) := by
  have hBidir : ∀ {a b : Tower.Tm 0}, CollTheory.EquivMod protoR (modZeroTwoClasses 0 .nil (tEl tNat)) a b →
      ((Conv protoR.headEq a tZero protoR.computation ∨ Conv protoR.headEq a tTwo protoR.computation) ↔
       (Conv protoR.headEq b tZero protoR.computation ∨ Conv protoR.headEq b tTwo protoR.computation)) := by
    intro a b hab
    induction hab with
    | rel u v huv =>
        rcases huv with hRel | hConv
        · rcases hRel with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Iff.rfl
          · exact ⟨fun _ => Or.inr (.refl _), fun _ => Or.inl (.refl _)⟩
          · exact ⟨fun _ => Or.inl (.refl _), fun _ => Or.inr (.refl _)⟩
        · exact ⟨fun h => h.imp (.trans _ _ _ (.symm _ _ hConv)) (.trans _ _ _ (.symm _ _ hConv)),
                 fun h => h.imp (.trans _ _ _ hConv) (.trans _ _ _ hConv)⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (hBidir hEqv).mpr

private theorem congruentTwo_ext_closed_const (idx : Fin 2) :
    (congruentTwoTheory modZeroTwoClasses).ExtDerives
      ⟨0, .nil, [], mkClosed tNat (if idx.val = 0 then tZero else tTwo)⟩ := by
  let sub0 : Assignment 0 0 := Fin.elim0
  fin_cases idx
  · have hRule := (CollTheory.extClosed_extDerives (congruentTwoTheory modZeroTwoClasses)).rule
      ⟨0, by decide⟩ .nil [] sub0 (by
        intro c hc
        simp only [congruentTwoTheory, CollTheory.ruleAt, ruleClosedConst, slots, Request.guards,
          Call.requirements, Call.atSub, mkClosed, List.flatMap_nil, List.nil_append, List.mem_append,
          List.mem_cons, List.mem_ofFn] at hc
        rcases hc with (rfl | ⟨j, _⟩) | (rfl | ⟨j, rfl⟩)
        · exact answers_nil_scope
        · exact Fin.elim0 j
        · exact answers_nil_scope
        · fin_cases j
          · exact answers_nil_field nat_typed
          · exact answers_nil_field zero_typed)
      (fun _ h => by cases h)
    have hEqCall : ((congruentTwoTheory modZeroTwoClasses).ruleAt ⟨0, by decide⟩).conclusion.atSub sub0 =
        mkClosed (n := 0) tNat tZero := by
      unfold Call.atSub congruentTwoTheory CollTheory.ruleAt ruleClosedConst mkClosed
      congr 1; funext j; fin_cases j <;> rfl
    exact congrArg (fun c => Request.mk 0 .nil [] c) hEqCall ▸ hRule
  · have hRule := (CollTheory.extClosed_extDerives (congruentTwoTheory modZeroTwoClasses)).rule
      ⟨1, by decide⟩ .nil [] sub0 (by
        intro c hc
        simp only [congruentTwoTheory, CollTheory.ruleAt, ruleClosedConst, slots, Request.guards,
          Call.requirements, Call.atSub, mkClosed, List.flatMap_nil, List.nil_append, List.mem_append,
          List.mem_cons, List.mem_ofFn] at hc
        rcases hc with (rfl | ⟨j, _⟩) | (rfl | ⟨j, rfl⟩)
        · exact answers_nil_scope
        · exact Fin.elim0 j
        · exact answers_nil_scope
        · fin_cases j
          · exact answers_nil_field nat_typed
          · exact answers_nil_field two_typed)
      (fun _ h => by cases h)
    have hEqCall : ((congruentTwoTheory modZeroTwoClasses).ruleAt ⟨1, by decide⟩).conclusion.atSub sub0 =
        mkClosed (n := 0) tNat tTwo := by
      unfold Call.atSub congruentTwoTheory CollTheory.ruleAt ruleClosedConst mkClosed
      congr 1; funext j; fin_cases j <;> rfl
    exact congrArg (fun c => Request.mk 0 .nil [] c) hEqCall ▸ hRule

private theorem congruentTwo_ext_allClosedSet {xs : List (Tower.Tm 0)}
    (hCarrier : FormationSensitive.Typing protoR .nil (collLit .hashSet (tEl tNat) xs)
      (collTy .hashSet (tEl tNat)))
    (hElems : ∀ x ∈ xs, x = tZero ∨ x = tTwo) :
    (congruentTwoTheory modZeroTwoClasses).ExtDerives
      (reqAllClosedSet tNat (collLit .hashSet (tEl tNat) xs)) := by
  have hClosedOfConv : ∀ x,
      (Conv protoR.headEq x tZero protoR.computation ∨ Conv protoR.headEq x tTwo protoR.computation) →
      ValidReg protoReg [Check.field .nil x (tEl tNat)] →
      (congruentTwoTheory modZeroTwoClasses).ExtDerives ⟨0, .nil, [], mkClosed tNat x⟩ := by
    intro x hC hWTx
    have hGuardsX : ValidReg protoReg (Request.guards ⟨0, .nil, [], mkClosed tNat x⟩) := by
      intro c hc
      simp only [Request.guards, Call.requirements, mkClosed, slots, List.flatMap_nil,
        List.nil_append, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨j, rfl⟩
      · exact answers_nil_scope
      · fin_cases j
        · exact answers_nil_field nat_typed
        · exact hWTx _ List.mem_cons_self
    rcases hC with h0 | h2
    · refine (CollTheory.extClosed_extDerives (congruentTwoTheory modZeroTwoClasses)).conv .nil []
        ⟨0, by decide⟩ (sub2 tNat tZero) (sub2 tNat x)
        (fun j => by fin_cases j <;> [exact .symm _ _ h0; exact .refl _])
        hGuardsX (congruentTwo_ext_closed_const ⟨0, by decide⟩)
    · refine (CollTheory.extClosed_extDerives (congruentTwoTheory modZeroTwoClasses)).conv .nil []
        ⟨0, by decide⟩ (sub2 tNat tTwo) (sub2 tNat x)
        (fun j => by fin_cases j <;> [exact .symm _ _ h2; exact .refl _])
        hGuardsX (congruentTwo_ext_closed_const ⟨1, by decide⟩)
  have hEqGoal : ((congruentTwoTheory modZeroTwoClasses).ruleAt ⟨3, by decide⟩).conclusion.atSub
      (sub2 tNat (collLit .hashSet (tEl tNat) xs)) =
      mkAllClosedSet tNat (collLit .hashSet (tEl tNat) xs) := by
    unfold Call.atSub congruentTwoTheory CollTheory.ruleAt ruleAllClosedSet mkAllClosedSet sub2
    congr 1; funext j; fin_cases j <;> rfl
  have hMain : (congruentTwoTheory modZeroTwoClasses).ExtDerives
      ⟨0, .nil, [], ((congruentTwoTheory modZeroTwoClasses).ruleAt ⟨3, by decide⟩).conclusion.atSub
        (sub2 tNat (collLit .hashSet (tEl tNat) xs))⟩ := by
    refine (CollTheory.extClosed_extDerives (congruentTwoTheory modZeroTwoClasses)).rule
      ⟨3, by decide⟩ .nil [] (sub2 tNat (collLit .hashSet (tEl tNat) xs)) ?_ ?_
    · intro c hc
      simp only [congruentTwoTheory, CollTheory.ruleAt, ruleAllClosedSet, slots, Request.guards,
        Call.requirements, Call.atSub, mkAllClosedSet, sub2, List.flatMap_nil, List.nil_append,
        List.mem_append, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with (rfl | ⟨j, rfl⟩) | (rfl | ⟨j, rfl⟩) <;>
        first | exact answers_nil_scope | (fin_cases j <;> first | exact answers_nil_field nat_typed | exact answers_nil_field hCarrier)
    · intro p hp
      change p ∈ ruleAllClosedSet.premises at hp
      rcases List.mem_singleton.mp hp with rfl
      refine ⟨by intro c hc; simp at hc; subst hc; exact answers_nil_field hCarrier,
        (modZeroTwoClasses 0 .nil (tEl tNat)).visits .hashSet xs,
        ?_, ?_, ?_⟩
      · exact members_collLit modZeroTwoClasses .nil .hashSet (tEl tNat) (tEl tNat) xs
      · intro y hy
        have hyIn : y ∈ xs := ((modZeroTwoClasses 0 .nil (tEl tNat)).sublist xs).subset
          (by simpa [Classes.visits] using hy)
        have hWTy : ValidReg protoReg [Check.field .nil y (tEl tNat)] := by
          intro c hc; simp at hc; subst hc
          rcases hElems y hyIn with rfl | rfl <;> [exact answers_nil_field zero_typed; exact answers_nil_field two_typed]
        have hConvY : Conv protoR.headEq y tZero protoR.computation ∨ Conv protoR.headEq y tTwo protoR.computation := by
          rcases hElems y hyIn with rfl | rfl
          · exact Or.inl (.refl _)
          · exact Or.inr (.refl _)
        refine ⟨hWTy, fun i => ?_⟩
        fin_cases i
        refine ⟨?_, ?_⟩
        · intro c hc
          simp only [Request.guards, Call.requirements, Call.atSub, mkClosed,
            slots, List.flatMap_nil, List.nil_append, List.mem_cons, List.mem_ofFn] at hc
          rcases hc with rfl | ⟨j, rfl⟩
          · exact answers_nil_scope
          · fin_cases j
            · exact answers_nil_field nat_typed
            · exact hWTy _ List.mem_cons_self
        · have hC := hClosedOfConv y hConvY hWTy
          have hEqCall : (mkClosed (Tm.var 2) (Tm.var 0)).atSub (consSub y (sub2 tNat (collLit .hashSet (tEl tNat) xs))) =
              mkClosed tNat y := by
            unfold Call.atSub mkClosed; congr 1; funext j; fin_cases j <;> rfl
          exact congrArg (fun c => Request.mk 0 .nil [] c) hEqCall.symm ▸ hC
      · intro _ y hy x hEqv hWTx
        have hyIn : y ∈ xs := ((modZeroTwoClasses 0 .nil (tEl tNat)).sublist xs).subset
          (by simpa [Classes.visits] using hy)
        have hConvY : Conv protoR.headEq y tZero protoR.computation ∨ Conv protoR.headEq y tTwo protoR.computation := by
          rcases hElems y hyIn with rfl | rfl
          · exact Or.inl (.refl _)
          · exact Or.inr (.refl _)
        have hEqv' : CollTheory.EquivMod protoR (modZeroTwoClasses 0 .nil (tEl tNat)) x y := hEqv
        have hConvX := equivMod_modZeroTwo_of_zero_or_two hEqv' hConvY
        have hWTx' : ValidReg protoReg [Check.field .nil x (tEl tNat)] := hWTx
        refine ⟨hWTx, fun i => ?_⟩
        fin_cases i
        refine ⟨?_, ?_⟩
        · intro c hc
          simp only [Request.guards, Call.requirements, Call.atSub, mkClosed,
            slots, List.flatMap_nil, List.nil_append, List.mem_cons, List.mem_ofFn] at hc
          rcases hc with rfl | ⟨j, rfl⟩
          · exact answers_nil_scope
          · fin_cases j
            · exact answers_nil_field nat_typed
            · exact hWTx' _ List.mem_cons_self
        · have hC := hClosedOfConv x hConvX hWTx'
          have hEqCall : (mkClosed (Tm.var 2) (Tm.var 0)).atSub (consSub x (sub2 tNat (collLit .hashSet (tEl tNat) xs))) =
              mkClosed tNat x := by
            unfold Call.atSub mkClosed; congr 1; funext j; fin_cases j <;> rfl
          exact congrArg (fun c => Request.mk 0 .nil [] c) hEqCall.symm ▸ hC
  unfold reqAllClosedSet
  exact congrArg (fun c => Request.mk 0 .nil [] c) hEqGoal ▸ hMain

/-- **Extensional invariance & dependent-index transport on `congruentTwoTheory`:**
1. Every pair `[zero, two]`, `[two, zero]`, singleton `[zero]`, and singleton `[two]` derives
   extensionally under `modZeroTwoClasses`.
2. Dependent-index conversion `F0 ≡ Nat` transports `AllClosedSet(Nat, {zero})` to
   `AllClosedSet(F0, {zero})`. -/
theorem extensional_congruent_and_index_transport :
    (congruentTwoTheory modZeroTwoClasses).ExtDerives
      (reqAllClosedSet tNat (collLit .hashSet (tEl tNat) [tZero, tTwo])) ∧
    (congruentTwoTheory modZeroTwoClasses).ExtDerives
      (reqAllClosedSet tNat (collLit .hashSet (tEl tNat) [tTwo, tZero])) ∧
    (congruentTwoTheory modZeroTwoClasses).ExtDerives
      (reqAllClosedSet tNat (collLit .hashSet (tEl tNat) [tZero])) ∧
    (congruentTwoTheory modZeroTwoClasses).ExtDerives
      (reqAllClosedSet tNat (collLit .hashSet (tEl tNat) [tTwo])) ∧
    (congruentTwoTheory modZeroTwoClasses).ExtDerives
      (reqAllClosedSet tF0 (collLit .hashSet (tEl tNat) [tZero])) := by
  have h02 := congruentTwo_ext_allClosedSet
    (collLit2_typed (Or.inr rfl) (el_typed nat_typed) zero_typed two_typed)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; exact hx)
  have h20 := congruentTwo_ext_allClosedSet
    (collLit2_typed (Or.inr rfl) (el_typed nat_typed) two_typed zero_typed)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; exact hx.symm)
  have h0 := congruentTwo_ext_allClosedSet
    (collLit1_typed (Or.inr rfl) (el_typed nat_typed) zero_typed)
    (by intro x hx; simp only [List.mem_singleton] at hx; exact Or.inl hx)
  have h2 := congruentTwo_ext_allClosedSet
    (collLit1_typed (Or.inr rfl) (el_typed nat_typed) two_typed)
    (by intro x hx; simp only [List.mem_singleton] at hx; exact Or.inr hx)
  have hF0 : (congruentTwoTheory modZeroTwoClasses).ExtDerives
      (reqAllClosedSet tF0 (collLit .hashSet (tEl tNat) [tZero])) := by
    refine (CollTheory.extClosed_extDerives (congruentTwoTheory modZeroTwoClasses)).conv .nil []
      ⟨2, by decide⟩
      (sub2 tNat (collLit .hashSet (tEl tNat) [tZero]))
      (sub2 tF0 (collLit .hashSet (tEl tNat) [tZero]))
      (fun j => by fin_cases j <;> [exact .refl _; exact .symm _ _ f0_conv_nat]) ?_ h0
    intro c hc
    simp only [Request.guards, Call.requirements, slots, List.flatMap_nil, List.nil_append,
      List.mem_cons, List.mem_ofFn] at hc
    rcases hc with rfl | ⟨j, rfl⟩
    · exact answers_nil_scope
    · fin_cases j
      · exact answers_nil_field f0_typed
      · have hSetF0 : FormationSensitive.Typing protoR .nil (collLit .hashSet (tEl tNat) [tZero])
            (collTy .hashSet (tEl tF0)) :=
          .conv (collLit1_typed (Or.inr rfl) (el_typed nat_typed) zero_typed)
            (collTy_typed (Or.inr rfl) (el_typed f0_typed)) (isUniv _)
            (conv_collTy .hashSet (.symm _ _ el_f0_conv_el_nat))
        exact answers_nil_field hSetF0
  exact ⟨h02, h20, h0, h2, hF0⟩

end Prototype

#print axioms conv_collTy
#print axioms entriesRec_collLit
#print axioms entriesRec_collSplice
#print axioms container_all_iff
#print axioms members_bag_perm_iff
#print axioms members_set_collapse_iff
#print axioms collLit_members_typed
#print axioms collLit_refuted_by_member_mismatch
#print axioms CollTheory.answer_iff
#print axioms CollTheory.derives_guards
#print axioms Prototype.accept1_nat_zero_derives
#print axioms Prototype.accept2_bool_zero_refuted_by_unchanged_mismatchAt
#print axioms Prototype.accept3_heterogeneous_nat_zero_tt_refused
#print axioms Prototype.accept4_conv_F0_zero_derives
#print axioms Prototype.accept5_bag_perm_and_set_declared_equality
#print axioms CollTheory.equivMod_structural_iff_conv
#print axioms CollTheory.equivMod_respectsConv
#print axioms CollTheory.extDerives_to_derives
#print axioms CollTheory.holdsExt_claim_conv_respects
#print axioms CollTheory.holdsExt_set_iff_class_mem
#print axioms CollTheory.holdsExt_each_set_conv_equiv
#print axioms CollTheory.holdsExt_each_set_of_respects
#print axioms CollTheory.holdsExt_each_bag_perm
#print axioms Prototype.observesOrder
#print axioms Prototype.onlyTwo_ext_refutes_nonempty
#print axioms Prototype.extensional_refuses_onlyTwo_all_four
#print axioms Prototype.extensional_congruent_and_index_transport

end Mettapedia.GSLT.Compilation.Correctness.DependentCollections
