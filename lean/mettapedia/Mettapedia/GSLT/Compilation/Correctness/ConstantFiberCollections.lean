module

public import Mettapedia.GSLT.Compilation.Correctness.DependentLiterals
public import Mettapedia.GSLT.Compilation.Correctness.SharedJudgmentRun
public import Mettapedia.GSLT.Compilation.Correctness.GuardedFamilies
public import Mettapedia.GSLT.Compilation.Correctness.DependentGuardEvidence
public import Mettapedia.GSLT.Compilation.Correctness.DependentGuardReplay
public import Mettapedia.GSLT.Compilation.Correctness.DependentSeparation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.BindingSignatureInterpretation

/-!
# Constant families of dependent collections

Embedding a collection folds its elements over either the empty
collection or its open remainder. Extracting members commutes with
this embedding at every scope, including nested splices.

An aligned elaborated family gives both directions of the local
transfer between the family and dependent judgment programs. The
result relates their least models, derivations and executable checks.
The specialization to reconstructed declarations follows by applying
the same theorem to that family.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ConstantFiberCollections

open Mettapedia.OSLF
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.BindingSignatureEmbedding
open Mettapedia.GSLT.Compilation.Correctness.ParametricSource (ParameterTerms)
open Mettapedia.GSLT.Compilation.Correctness.PremiseValues
  (Item Col Classes Equalities literal splice entries entriesWithTail fieldsWithTail asCol)
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames
  (collTag collTyName collNilName collConsName collTy collNil collCons collLit collSplice subst_collLit)

/-! ## Part 1: Direct live-fold embedding and tail-preserving extraction -/

section LiveFoldEmbedding

variable {H : Sorts} {V : Type} {cs : Schemes H Constructor}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}

abbrev Sig (cs : Schemes H Constructor)
    (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) : Binding.Signature :=
  ParameterTerms (CollectionSplices.extend cs) B

/-- Naming of non-collection sorts, constructors, structural operators, and ambient atoms
into `DeclName`s disjoint from the live `DependentConstructorNames` fold constants. -/
structure ConstantFiberFoldNames (H : Sorts) (V : Type) (cs : Schemes H Constructor)
    (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) where
  sortName : Ty H V → DeclName
  ctorName : Occurrence cs V → DeclName
  structName : Constructor.Operator (CollectionSplices.extend cs) V → DeclName
  atomName : B.Names → DeclName
  ctor_ne_nil : ∀ o k, ctorName o ≠ collNilName k
  ctor_ne_cons : ∀ o k, ctorName o ≠ collConsName k
  struct_ne_nil : ∀ op k, structName op ≠ collNilName k
  struct_ne_cons : ∀ op k, structName op ≠ collConsName k
  atom_ne_nil : ∀ a k, atomName a ≠ collNilName k
  atom_ne_cons : ∀ a k, atomName a ≠ collConsName k

/-- Constant-fiber sort interpretation targeting live `ConstructorNames.collTy`. -/
def cfFoldTypes (N : ConstantFiberFoldNames H V cs B) :
    ClosedOperators.Types (Sig cs B) Tower.Head
  | ⟨.collection k a, h⟩ =>
      have ha : a.formed H (fun _ => true) := by simpa [SortExpr.formed] using h
      collTy k (cfFoldTypes N ⟨a, ha⟩)
  | s => .const (N.sortName s)

/-- Element sort carried by a splice occurrence `⟨.inr p, argFn⟩`. -/
def spliceElem {p : CollectionSplices.Splice}
    (argFn : Parameter ((CollectionSplices.extend cs).entry (.inr p)).names → Ty H V) : Ty H V :=
  argFn ⟨"A", by change "A" ∈ ["A"]; exact List.mem_singleton_self "A"⟩

/-- Fold a non-empty splice argument list `[x₀, ..., xₘ₋₁, tail]` into `collSplice k A xs tail`. -/
def foldSpliceList {n : Nat} (k : CollType) (A : Tower.Tm n) : List (Tower.Tm n) → Tower.Tm n
  | [] => collNil k A
  | [tail] => tail
  | x :: y :: rest => collCons k A x (foldSpliceList k A (y :: rest))

theorem foldSpliceList_append_singleton {n : Nat} (k : CollType) (A : Tower.Tm n)
    (xs : List (Tower.Tm n)) (tail : Tower.Tm n) :
    foldSpliceList k A (xs ++ [tail]) = collSplice k A xs tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          change collCons k A x (foldSpliceList k A (y :: ys ++ [tail])) =
            collCons k A x (collSplice k A (y :: ys) tail)
          rw [ih]

mutual
/-- Direct constant-fiber embedding into the live `DependentConstructorNames` fold
representation (`collLit` / `collSplice` over `collNil` / `collCons`). -/
def embedFold (N : ConstantFiberFoldNames H V cs B) {Γ : List (Ty H V)} :
    {s : Ty H V} → Item B Γ s → Tower.Tm Γ.length
  | _, .var i => .var (varIdx (S := Sig cs B) (Γ := Γ) i)
  | _, .op (.inl ⟨.collection k a _, _⟩) args =>
      collLit k (liftClosed (cfFoldTypes N a)) (embedFoldArgs N args)
  | _, .op (.inl ⟨.declared ⟨.inr p, argFn⟩, _⟩) args =>
      foldSpliceList p.kind (liftClosed (cfFoldTypes N (spliceElem argFn))) (embedFoldArgs N args)
  | _, .op (.inl ⟨.declared ⟨.inl c, argFn⟩, _⟩) args =>
      (embedFoldArgs N args).foldl Tm.app (.const (N.ctorName ⟨c, argFn⟩))
  | _, .op (.inl ⟨.lambda _ _, _⟩) (.cons body .nil) =>
      .lam (embedFold N body)
  | _, .op (.inl ⟨.multiLambda u v m, _⟩) args =>
      (embedFoldArgs N args).foldl Tm.app (.const (N.structName (.multiLambda u v m)))
  | _, .op (.inl ⟨.substitute u v, _⟩) args =>
      (embedFoldArgs N args).foldl Tm.app (.const (N.structName (.substitute u v)))
  | _, .op (.inr op) args =>
      (embedFoldArgs N args).foldl Tm.app (.const (N.atomName op.key))

def embedFoldArgs (N : ConstantFiberFoldNames H V cs B) {Γ : List (Ty H V)} :
    {ps : List (MetaArity (Sig cs B))} → Args (Sig cs B) ps Γ → List (Tower.Tm Γ.length)
  | _, .nil => []
  | _, .cons (bs := bs) body tail =>
      abstract bs (embedFold N body) :: embedFoldArgs N tail
end

abbrev embedFoldCtx (N : ConstantFiberFoldNames H V cs B) (Γ : List (Ty H V)) : Tower.Ctx Γ.length :=
  ClosedOperators.typeContext (cfFoldTypes N) Γ

theorem embedFoldArgs_pack (N : ConstantFiberFoldNames H V cs B)
    {Γ : List (Ty H V)} {a : Ty H V} (xs : List (Item B Γ a)) :
    embedFoldArgs N (PremiseValues.pack a xs) = xs.map (embedFold N) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [PremiseValues.pack, embedFoldArgs, abstract, List.map_cons, ih]

theorem embedFold_literal (N : ConstantFiberFoldNames H V cs B) {Γ : List (Ty H V)}
    (k : CollType) (a : Ty H V) (xs : List (Item B Γ a)) :
    embedFold N (literal k a xs) =
      collLit k (liftClosed (cfFoldTypes N a)) (xs.map (embedFold N)) := by
  change collLit k (liftClosed (cfFoldTypes N a)) (embedFoldArgs N (PremiseValues.pack a xs)) = _
  rw [embedFoldArgs_pack]

mutual
def termSize {H : Sorts} {V : Type} {cs : Schemes H Constructor}
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
    {Γ : List (Ty H V)} : {s : Ty H V} → Item B Γ s → Nat
  | _, .var _ => 1
  | _, .op _ args => argsSize args + 1

def argsSize {H : Sorts} {V : Type} {cs : Schemes H Constructor}
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
    {Γ : List (Ty H V)} : {ps : List (MetaArity (Sig cs B))} → Args (Sig cs B) ps Γ → Nat
  | _, .nil => 0
  | _, .cons body rest => termSize body + argsSize rest + 1
end

private theorem argsSize_castArgsArity {Γ : List (Ty H V)}
    {ps qs : List (MetaArity (Sig cs B))} (h : ps = qs) (args : Args (Sig cs B) ps Γ) :
    argsSize (castArgsArity (T := Sig cs B) h args) = argsSize args := by
  cases h; rfl

theorem castArgsArity_symm_eq {Γ : List (Ty H V)} {ps qs : List (MetaArity (Sig cs B))}
    (h : ps = qs) (args : Args (Sig cs B) ps Γ) :
    castArgsArity (T := Sig cs B) h.symm (castArgsArity (T := Sig cs B) h args) = args := by
  cases h; rfl

theorem embedFoldArgs_cast (N : ConstantFiberFoldNames H V cs B)
    {Γ : List (Ty H V)} {ps qs : List (MetaArity (Sig cs B))}
    (h : ps = qs) (args : Args (Sig cs B) ps Γ) :
    embedFoldArgs N (castArgsArity (T := Sig cs B) h args) = embedFoldArgs N args := by
  cases h; rfl

theorem embedFoldArgs_packTail (N : ConstantFiberFoldNames H V cs B)
    {Γ : List (Ty H V)} {k : CollType} {a : Ty H V}
    (xs : List (Item B Γ a)) (tail : Col B Γ k a) :
    embedFoldArgs N (PremiseValues.packTail k a tail xs) =
      xs.map (embedFold N) ++ [embedFold N tail] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [PremiseValues.packTail, embedFoldArgs, abstract, List.map_cons, List.cons_append, ih]

theorem embedFold_splice (N : ConstantFiberFoldNames H V cs B) {Γ : List (Ty H V)}
    (k : CollType) (a : Ty H V) (xs : List (Item B Γ a)) (tail : Col B Γ k a) :
    embedFold N (splice k a xs tail) =
      collSplice k (liftClosed (cfFoldTypes N a)) (xs.map (embedFold N)) (embedFold N tail) := by
  unfold PremiseValues.splice
  change foldSpliceList k (liftClosed (cfFoldTypes N a))
      (embedFoldArgs N (castArgsArity (T := Sig cs B)
        (CollectionSplices.spread_arity cs ⟨k, xs.length⟩ a).symm
        (PremiseValues.packTail k a tail xs))) = _
  rw [embedFoldArgs_cast, embedFoldArgs_packTail, foldSpliceList_append_singleton]

/-- Exact live fold extractor over `DependentConstructorNames.collNil` / `collCons`:
peels every `collCons k` prefix and preserves any non-`collNil k` remainder. -/
def foldEntries {n : Nat} (k : CollType) :
    Tower.Tm n → List (Tower.Tm n) × Option (Tower.Tm n)
  | .app (.const c) A =>
      if c == collNilName k then ([], none)
      else ([], some (.app (.const c) A))
  | .app (.app (.app (.const c) A) x) rest =>
      if c == collConsName k then
        let (ys, rem) := foldEntries k rest
        (x :: ys, rem)
      else ([], some (.app (.app (.app (.const c) A) x) rest))
  | t => ([], some t)

/-- Closed-list extractor on the live fold representation: succeeds iff the fold ends in
`collNil k` with no unresolved remainder. -/
def foldComplete {n : Nat} (k : CollType) (t : Tower.Tm n) : Option (List (Tower.Tm n)) :=
  match foldEntries k t with
  | (xs, none) => some xs
  | (_, some _) => none

/-- Member-visit extractor on the live fold representation, respecting `C.visits k`. -/
def foldMembers {n : Nat} (C : Classes (Tower.Tm n)) (k : CollType) (t : Tower.Tm n) :
    Option (List (Tower.Tm n)) :=
  (foldComplete k t).map (C.visits k)

theorem collTag_injective : Function.Injective collTag := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [collTag] at h)

theorem collNilName_injective : Function.Injective collNilName := by
  intro a b h
  have hStr : collTag a = collTag b := by
    injection h
  exact collTag_injective hStr

theorem collConsName_injective : Function.Injective collConsName := by
  intro a b h
  have hStr : collTag a = collTag b := by
    injection h
  exact collTag_injective hStr

theorem collNilName_ne_collConsName {k l : CollType} : collNilName k ≠ collConsName l := by
  cases k <;> cases l <;> simp [collNilName, collConsName, collTag]

theorem foldEntries_collNil {n : Nat} (k : CollType) (A : Tower.Tm n) :
    foldEntries k (collNil k A) = ([], none) := by
  simp [collNil, foldEntries]

theorem foldEntries_collCons {n : Nat} (k : CollType) (A x rest : Tower.Tm n) :
    foldEntries k (collCons k A x rest) =
      let (ys, rem) := foldEntries k rest
      (x :: ys, rem) := by
  simp [collCons, foldEntries]

theorem foldEntries_collLit {n : Nat} (k : CollType) (A : Tower.Tm n) (xs : List (Tower.Tm n)) :
    foldEntries k (collLit k A xs) = (xs, none) := by
  induction xs with
  | nil => exact foldEntries_collNil k A
  | cons x xs ih =>
      change foldEntries k (collCons k A x (collLit k A xs)) = _
      rw [foldEntries_collCons, ih]

theorem foldEntries_collSplice {n : Nat} (k : CollType) (A : Tower.Tm n)
    (xs : List (Tower.Tm n)) (rest : Tower.Tm n) :
    foldEntries k (collSplice k A xs rest) =
      let (ys, rem) := foldEntries k rest
      (xs ++ ys, rem) := by
  induction xs with
  | nil =>
      change foldEntries k rest = (let (ys, rem) := foldEntries k rest; (ys, rem))
      cases foldEntries k rest; rfl
  | cons x xs ih =>
      change foldEntries k (collCons k A x (collSplice k A xs rest)) = _
      rw [foldEntries_collCons, ih]
      cases foldEntries k rest; rfl

private theorem foldl_app_depth_ge4 {n : Nat} (head : Tower.Tm n)
    (a0 a1 a2 a3 : Tower.Tm n) (rest : List (Tower.Tm n)) :
    ∃ (u v : Tower.Tm n),
      (a0 :: a1 :: a2 :: a3 :: rest).foldl Tm.app head = .app u v ∧
      (∀ c, u ≠ .const c) ∧
      (∀ c A x, u ≠ .app (.app (.const c) A) x) := by
  induction rest generalizing head a0 a1 a2 a3 with
  | nil =>
      refine ⟨.app (.app (.app head a0) a1) a2, a3, rfl, ?_, ?_⟩
      · intro c h; cases h
      · intro c A x h; cases h
  | cons a4 tail ih =>
      exact ih (.app head a0) a1 a2 a3 a4

private theorem foldEntries_foldl_const {n : Nat} (k : CollType) (c : DeclName)
    (hNil : c ≠ collNilName k) (hCons : c ≠ collConsName k) (xs : List (Tower.Tm n)) :
    foldEntries k (xs.foldl Tm.app (.const c)) = ([], some (xs.foldl Tm.app (.const c))) := by
  match xs with
  | [] => rfl
  | [a0] =>
      have hB : (c == collNilName k) = false := beq_eq_false_iff_ne.mpr hNil
      simp [List.foldl, foldEntries, hB]
  | [a0, a1] => rfl
  | [a0, a1, a2] =>
      have hB : (c == collConsName k) = false := beq_eq_false_iff_ne.mpr hCons
      simp [List.foldl, foldEntries, hB]
  | a0 :: a1 :: a2 :: a3 :: rest =>
      obtain ⟨u, v, hEq, hNoConst, hNoTri⟩ := foldl_app_depth_ge4 (.const c) a0 a1 a2 a3 rest
      rw [hEq]
      cases u with
      | const d => exact False.elim (hNoConst d rfl)
      | app u1 u2 =>
          cases u1 with
          | app u11 u12 =>
              cases u11 with
              | const d => exact False.elim (hNoTri d u12 u2 rfl)
              | _ => rfl
          | _ => rfl
      | _ => rfl

private theorem foldEntries_wrongKind_collLit {n : Nat} {k l : CollType} (hNe : l ≠ k)
    (A : Tower.Tm n) (xs : List (Tower.Tm n)) :
    foldEntries k (collLit l A xs) = ([], some (collLit l A xs)) := by
  cases xs with
  | nil =>
      have hB : (collNilName l == collNilName k) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hNe (collNilName_injective h))
      simp [collLit, collNil, foldEntries, hB]
  | cons x xs =>
      have hB : (collConsName l == collConsName k) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hNe (collConsName_injective h))
      simp [collLit, collCons, foldEntries, hB]

private theorem foldEntries_wrongKind_foldSplice {n : Nat} {k l : CollType} (hNe : l ≠ k)
    (A : Tower.Tm n) : (xs : List (Tower.Tm n)) →
    (∀ tail, xs = [tail] → foldComplete k tail = none) →
    foldComplete k (foldSpliceList l A xs) = none
  | [], _ => by
      have hB : (collNilName l == collNilName k) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hNe (collNilName_injective h))
      simp [foldSpliceList, collNil, foldComplete, foldEntries, hB]
  | [tail], hTail => hTail tail rfl
  | x :: y :: rest, _ => by
      have hB : (collConsName l == collConsName k) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hNe (collConsName_injective h))
      simp [foldSpliceList, collCons, foldComplete, foldEntries, hB]

private theorem ty_ext {x y : Ty H V} (h : x.expr = y.expr) : x = y := by
  cases x; cases y; cases h; rfl

private theorem spliceElem_eq {p : CollectionSplices.Splice}
    {argFn : Parameter ((CollectionSplices.extend cs).entry (.inr p)).names → Ty H V}
    {k : CollType} {a : Ty H V}
    (hSort : Constructor.resultAt (⟨.inr p, argFn⟩ : Occurrence (CollectionSplices.extend cs) V) =
      Ty.collection k a) :
    p.kind = k ∧ spliceElem argFn = a := by
  have hExpr : SortExpr.collection p.kind (spliceElem argFn).expr = SortExpr.collection k a.expr :=
    congrArg Ty.expr hSort
  injection hExpr with hK hE
  exact ⟨hK, ty_ext hE⟩

private theorem splice_args_arity {p : CollectionSplices.Splice}
    {argFn : Parameter ((CollectionSplices.extend cs).entry (.inr p)).names → Ty H V} :
    Occurrence.arity Constructor.fields (⟨.inr p, argFn⟩ : Occurrence (CollectionSplices.extend cs) V) =
      List.replicate p.length ([], spliceElem argFn) ++ [([], Ty.collection p.kind (spliceElem argFn))] := by
  have hSpread :
      (⟨.inr p, argFn⟩ : Occurrence (CollectionSplices.extend cs) V) =
        CollectionSplices.spread cs p (spliceElem argFn) := by
    change Occurrence.mk (decls := CollectionSplices.extend cs) (Sum.inr p) argFn =
      Occurrence.mk (decls := CollectionSplices.extend cs) (Sum.inr p) _
    congr 1
    funext ⟨nm, hMem⟩
    have hEq : nm = "A" := by
      change nm ∈ ["A"] at hMem
      simpa using hMem
    subst hEq
    rfl
  rw [hSpread]
  exact CollectionSplices.spread_arity cs p (spliceElem argFn)

private theorem fieldsWithTail_replicate_eq [DecidableEq V]
    (N : ConstantFiberFoldNames H V cs B) {Γ : List (Ty H V)} (k : CollType) (a : Ty H V) :
    (m : Nat) → (args : Args (Sig cs B) (List.replicate m ([], a)) Γ) →
    ∃ xs : List (Item B Γ a),
      fieldsWithTail k a false args = some (xs, none) ∧
      embedFoldArgs N args = xs.map (embedFold N)
  | 0, .nil => ⟨[], rfl, rfl⟩
  | m + 1, .cons x tail => by
      obtain ⟨xs, hF, hE⟩ := fieldsWithTail_replicate_eq N k a m tail
      refine ⟨x :: xs, ?_, ?_⟩
      · simp [fieldsWithTail, hF]
      · simp [embedFoldArgs, abstract, hE]

private theorem fieldsWithTail_splice_eq [DecidableEq V]
    (N : ConstantFiberFoldNames H V cs B) {Γ : List (Ty H V)} (k : CollType) (a : Ty H V) :
    (m : Nat) →
    (args : Args (Sig cs B) (List.replicate m ([], a) ++ [([], Ty.collection k a)]) Γ) →
    ∃ (xs : List (Item B Γ a)) (tail : Col B Γ k a),
      fieldsWithTail k a true args =
        (entriesWithTail k a tail).map (fun p => (xs ++ p.1, p.2)) ∧
      embedFoldArgs N args = xs.map (embedFold N) ++ [embedFold N tail] ∧
      termSize tail < argsSize args
  | 0, .cons tail .nil => by
      refine ⟨[], tail, ?_, rfl, by simp [argsSize]⟩
      simp only [fieldsWithTail, List.isEmpty_nil, Bool.and_self, ite_true, List.nil_append]
      cases entriesWithTail k a tail <;> rfl
  | m + 1, .cons x rest => by
      obtain ⟨xs, tail, hF, hE, hSz⟩ := fieldsWithTail_splice_eq N k a m rest
      refine ⟨x :: xs, tail, ?_, ?_, by simp only [argsSize]; omega⟩
      · simp only [fieldsWithTail, hF]
        cases entriesWithTail k a tail <;> simp
      · simp only [embedFoldArgs, abstract, hE, List.map_cons, List.cons_append]

/-- **Exact tail-preserving fold equivalence** (for arbitrary scope `Γ`, including nonempty
scopes, variable tails, nested splices, and non-collection constructors of collection sort). -/
theorem foldEntries_embedFold [DecidableEq V] (N : ConstantFiberFoldNames H V cs B)
    {Γ : List (Ty H V)} (k : CollType) (a : Ty H V) (t : Col B Γ k a) :
    some (foldEntries k (embedFold N t)) =
      (entriesWithTail k a t).map fun p => (p.1.map (embedFold N), p.2.map (embedFold N)) := by
  match t with
  | .var i =>
      simp [embedFold, foldEntries, entriesWithTail, asCol]
  | .op (.inl ⟨.collection l elem ar, hSort⟩) args =>
      have hExpr : SortExpr.collection l elem.expr = SortExpr.collection k a.expr :=
        congrArg Ty.expr hSort
      injection hExpr with hK hE
      subst hK
      have hElem : a = elem := (ty_ext hE).symm
      subst hElem
      obtain ⟨xs, hF, hE⟩ := fieldsWithTail_replicate_eq N l a ar args
      change some (foldEntries l (collLit l (liftClosed (cfFoldTypes N a))
          (embedFoldArgs N (ps := List.replicate ar ([], a)) args))) = _
      rw [hE, foldEntries_collLit]
      simp [entriesWithTail]
      exact ⟨xs, hF, rfl⟩
  | .op (.inl ⟨.declared ⟨.inr p, argFn⟩, hSort⟩) args =>
      obtain ⟨hKind, hElem⟩ := spliceElem_eq hSort
      have hArity : Occurrence.arity Constructor.fields
          (⟨.inr p, argFn⟩ : Occurrence (CollectionSplices.extend cs) V) =
          List.replicate p.length ([], a) ++ [([], Ty.collection k a)] := by
        rw [splice_args_arity, hKind, hElem]
      let args' : Args (Sig cs B) (List.replicate p.length ([], a) ++ [([], Ty.collection k a)]) Γ :=
        castArgsArity (T := Sig cs B) hArity args
      have hCastBack : args = castArgsArity (T := Sig cs B) hArity.symm args' :=
        (castArgsArity_symm_eq hArity args).symm
      obtain ⟨xs, tail, hF, hE, hSz⟩ := fieldsWithTail_splice_eq N k a p.length args'
      have hF' : fieldsWithTail k a true args =
          (entriesWithTail k a tail).map (fun q => (xs ++ q.1, q.2)) := by
        rw [hCastBack]
        exact (PremiseValues.fieldsWithTail_cast k a hArity.symm args').trans hF
      have hE' : embedFoldArgs N args = xs.map (embedFold N) ++ [embedFold N tail] := by
        rw [hCastBack]
        exact (embedFoldArgs_cast N hArity.symm args').trans hE
      have hTailSz : termSize tail < termSize (Term.op (S := Sig cs B) (.inl ⟨.declared ⟨.inr p, argFn⟩, hSort⟩) args) := by
        have hEqSz : argsSize args' = argsSize args := argsSize_castArgsArity hArity args
        simp only [termSize]
        omega
      have ih := foldEntries_embedFold N k a tail
      change some (foldEntries k (foldSpliceList p.kind
        (liftClosed (cfFoldTypes N (spliceElem argFn))) (embedFoldArgs N args))) = _
      rw [hE', hKind, foldSpliceList_append_singleton, foldEntries_collSplice]
      simp only [entriesWithTail, hKind, beq_self_eq_true, ite_true, hF']
      cases hTail : entriesWithTail k a tail with
      | none =>
          rw [hTail] at ih
          cases ih
      | some q =>
          rw [hTail] at ih
          simp only [Option.map_some, Option.some.injEq] at ih ⊢
          rw [ih]
          simp [List.map_append]
  | .op (.inl ⟨.declared ⟨.inl c, argFn⟩, _⟩) args =>
      simp only [embedFold, entriesWithTail, dite_true, asCol, Option.map_some, Option.some.injEq]
      exact foldEntries_foldl_const k (N.ctorName ⟨c, argFn⟩)
        (N.ctor_ne_nil ⟨c, argFn⟩ k) (N.ctor_ne_cons ⟨c, argFn⟩ k) (embedFoldArgs N args)
  | .op (.inl ⟨.lambda u v, hSort⟩) _ =>
      have h : SortExpr.arrow u.expr v.expr = SortExpr.collection k a.expr := congrArg Ty.expr hSort
      cases h
  | .op (.inl ⟨.multiLambda u v _, hSort⟩) _ =>
      have h : SortExpr.arrow (SortExpr.multiBinder u.expr) v.expr =
        SortExpr.collection k a.expr := congrArg Ty.expr hSort
      cases h
  | .op (.inl ⟨.substitute u v, _⟩) args =>
      simp only [embedFold, entriesWithTail, dite_true, asCol, Option.map_some, Option.some.injEq]
      exact foldEntries_foldl_const k (N.structName (.substitute u v))
        (N.struct_ne_nil _ k) (N.struct_ne_cons _ k) (embedFoldArgs N args)
  | .op (.inr op) args =>
      simp only [embedFold, entriesWithTail, dite_true, asCol, Option.map_some, Option.some.injEq]
      exact foldEntries_foldl_const k (N.atomName op.key)
        (N.atom_ne_nil op.key k) (N.atom_ne_cons op.key k) (embedFoldArgs N args)
termination_by termSize t

/-- **Exact closed-list extraction equivalence** for every `Col B Γ k a`. -/
theorem foldComplete_embedFold [DecidableEq V] (N : ConstantFiberFoldNames H V cs B)
    {Γ : List (Ty H V)} (k : CollType) (a : Ty H V) (t : Col B Γ k a) :
    foldComplete k (embedFold N t) = (entries k a t).map (List.map (embedFold N)) := by
  rw [PremiseValues.entries_eq_entriesWithTail]
  have h := foldEntries_embedFold N k a t
  cases hT : entriesWithTail k a t with
  | none => rw [hT] at h; cases h
  | some p =>
      rcases p with ⟨xs, rem⟩
      rw [hT] at h
      simp only [Option.map_some, Option.some.injEq] at h
      unfold foldComplete
      rw [h]
      cases rem <;> rfl

/-- **Exact wrong-kind refusal equivalence:** a collection term of kind `l ≠ k` yields `none`
in both `PremiseValues.entries k a` and `foldComplete k`. -/
theorem foldComplete_embedFold_wrongKind [DecidableEq V] (N : ConstantFiberFoldNames H V cs B)
    {Γ : List (Ty H V)} {k l : CollType} (hNe : l ≠ k) (a : Ty H V) (t : Col B Γ l a) :
    entries k a t = none ∧ foldComplete k (embedFold N t) = none := by
  match t with
  | .var i =>
      exact ⟨rfl, rfl⟩
  | .op (.inl ⟨.collection l' elem ar, hSort⟩) args =>
      have hExpr : SortExpr.collection l' elem.expr = SortExpr.collection l a.expr :=
        congrArg Ty.expr hSort
      injection hExpr with hK _
      subst hK
      have hB : (l' == k) = false := beq_eq_false_iff_ne.mpr hNe
      refine ⟨by simp [entries, hB], ?_⟩
      simp only [embedFold, foldComplete]
      rw [foldEntries_wrongKind_collLit hNe]
  | .op (.inl ⟨.declared ⟨.inr p, argFn⟩, hSort⟩) args =>
      obtain ⟨hKind, hElem⟩ := spliceElem_eq hSort
      have hB : (p.kind == k) = false := beq_eq_false_iff_ne.mpr (hKind ▸ hNe)
      refine ⟨by simp [entries, hB], ?_⟩
      have hArity : Occurrence.arity Constructor.fields
          (⟨.inr p, argFn⟩ : Occurrence (CollectionSplices.extend cs) V) =
          List.replicate p.length ([], a) ++ [([], Ty.collection l a)] := by
        rw [splice_args_arity, hKind, hElem]
      let args' : Args (Sig cs B) (List.replicate p.length ([], a) ++ [([], Ty.collection l a)]) Γ :=
        castArgsArity (T := Sig cs B) hArity args
      have hCastBack : args = castArgsArity (T := Sig cs B) hArity.symm args' :=
        (castArgsArity_symm_eq hArity args).symm
      obtain ⟨xs, tail, _, hE, hSz⟩ := fieldsWithTail_splice_eq N l a p.length args'
      have hE' : embedFoldArgs N args = xs.map (embedFold N) ++ [embedFold N tail] := by
        rw [hCastBack]
        exact (embedFoldArgs_cast N hArity.symm args').trans hE
      have hTailSz : termSize tail < termSize (Term.op (S := Sig cs B) (.inl ⟨.declared ⟨.inr p, argFn⟩, hSort⟩) args) := by
        have hEqSz : argsSize args' = argsSize args := argsSize_castArgsArity hArity args
        simp only [termSize]
        omega
      have ih := (foldComplete_embedFold_wrongKind N hNe a tail).2
      change foldComplete k (foldSpliceList p.kind
        (liftClosed (cfFoldTypes N (spliceElem argFn))) (embedFoldArgs N args)) = none
      rw [hE', hKind]
      apply foldEntries_wrongKind_foldSplice hNe
      intro t' hSing
      cases xs with
      | nil =>
          simp only [List.map_nil, List.nil_append, List.cons.injEq, and_true] at hSing
          rw [← hSing]; exact ih
      | cons _ _ => simp at hSing
  | .op (.inl ⟨.declared ⟨.inl c, argFn⟩, _⟩) args =>
      refine ⟨rfl, ?_⟩
      simp only [embedFold, foldComplete]
      rw [foldEntries_foldl_const k _ (N.ctor_ne_nil ⟨c, argFn⟩ k) (N.ctor_ne_cons ⟨c, argFn⟩ k)]
  | .op (.inl ⟨.lambda u v, hSort⟩) _ =>
      have h : SortExpr.arrow u.expr v.expr = SortExpr.collection l a.expr := congrArg Ty.expr hSort
      cases h
  | .op (.inl ⟨.multiLambda u v _, hSort⟩) _ =>
      have h : SortExpr.arrow (SortExpr.multiBinder u.expr) v.expr =
        SortExpr.collection l a.expr := congrArg Ty.expr hSort
      cases h
  | .op (.inl ⟨.substitute u v, _⟩) args =>
      refine ⟨rfl, ?_⟩
      simp only [embedFold, foldComplete]
      rw [foldEntries_foldl_const k _ (N.struct_ne_nil _ k) (N.struct_ne_cons _ k)]
  | .op (.inr op) args =>
      refine ⟨rfl, ?_⟩
      simp only [embedFold, foldComplete]
      rw [foldEntries_foldl_const k _ (N.atom_ne_nil op.key k) (N.atom_ne_cons op.key k)]
termination_by termSize t

/-- **Exact member-visit equivalence on the live fold representation:** for every `Vec`,
`HashBag`, or `HashSet` in arbitrary scope `Γ`, whenever target `Classes` preserves and
reflects the source equality along `embedFold N`, `foldMembers` returns the exact embedded
visit list of `PremiseValues.members` and refuses the exact same carriers. -/
theorem foldMembers_embedFold [DecidableEq V] (N : ConstantFiberFoldNames H V cs B)
    (E : Equalities B) {Γ : List (Ty H V)} (k : CollType) (a : Ty H V)
    (D : Classes (Tower.Tm Γ.length))
    (hAgree : ∀ x y : Item B Γ a, D.relation.r (embedFold N x) (embedFold N y) ↔ (E Γ a).relation.r x y)
    (t : Col B Γ k a) :
    foldMembers D k (embedFold N t) =
      (PremiseValues.members E k a t).map (List.map (embedFold N)) := by
  unfold foldMembers PremiseValues.members
  rw [foldComplete_embedFold N k a t]
  cases entries k a t with
  | none => rfl
  | some xs =>
      simp only [Option.map_some, Option.some.injEq]
      exact (E Γ a).visits_map D (embedFold N) hAgree k xs

theorem foldMembers_embedFold_none_iff [DecidableEq V] (N : ConstantFiberFoldNames H V cs B)
    (E : Equalities B) {Γ : List (Ty H V)} (k : CollType) (a : Ty H V)
    (D : Classes (Tower.Tm Γ.length))
    (hAgree : ∀ x y : Item B Γ a, D.relation.r (embedFold N x) (embedFold N y) ↔ (E Γ a).relation.r x y)
    (t : Col B Γ k a) :
    foldMembers D k (embedFold N t) = none ↔ PremiseValues.members E k a t = none := by
  rw [foldMembers_embedFold N E k a D hAgree t]
  cases PremiseValues.members E k a t <;> simp

end LiveFoldEmbedding

/-! ## Part 2A: Canonical empty-frame interpretation, `Conv` reflection, and constant-fiber transfer -/

section ConstantFiberTransfer

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness.ParametricSource
  (objects constructors relations arities ParameterTerms)
open Mettapedia.GSLT.Compilation.Correctness.HypotheticalJudgments (Sequent JudgmentAt HypotheticalPremise)
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
  (Declaration Call Request Inference Condition Valid openCondition
   activate machine Derives)
open Mettapedia.GSLT.Compilation.Hosting.Premises
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)

abbrev DJLanguage := DependentJudgments.Language

/-- Constructor scheme table of `d` before splice extension. -/
abbrev baseSchemes {H : Sorts} (d : ParametricDecode.Declarations H) : Schemes H Constructor :=
  Schemes.ofList d.constructors

/-- The empty ambient frame for closed constant-fiber terms (no ambient free-name atoms). -/
abbrev emptyFrame {H : Sorts} (d : ParametricDecode.Declarations H) :
    Frame (Constructor.signature (CollectionSplices.extend (baseSchemes d)) Empty) :=
  ⟨Empty, Empty.elim⟩

/-- Canonical guard interpretation on `emptyFrame d`: literal equality on every collection sort
and no ambient free-name atoms (unique since `(emptyFrame d).Names = Empty`).

Scope note: working over `emptyFrame d` intentionally excludes ambient free-name atoms and
custom equational setoids. Lifting to an arbitrary frame `B` requires a spelling-insensitive
atom injection `ι : B.Names → Tower.Tm 0` disjoint from declared constructors and collection
fold constants, together with equational `Classes` agreeing along `embedFold`; that lift is
factored through `foldMembers_embedFold` (Part 1) and the equational stage-transport theorems
in `DependentGuardStageTransport`. -/
noncomputable def canonicalInterpretation {H : Sorts} (d : ParametricDecode.Declarations H) :
    GuardedPremises.Interpretation (cs := constructors d) (V := Empty) (emptyFrame d) where
  elements := fun _ _ => @Classes.equality _ (Classical.decEq _)
  atom := fun _ => none

/-- A collection kind `k` has its reserved `collTy`/`collNil`/`collCons` profiles registered in `L`. -/
def CollRegistered (L : DJLanguage) (k : CollType) : Prop :=
  (collTyName k, DependentJudgments.ConstructorNames.collTyProfile k) ∈ (DependentJudgments.program L.entry).profiles ∧
  (collNilName k, DependentJudgments.ConstructorNames.collNilProfile k) ∈ (DependentJudgments.program L.entry).profiles ∧
  (collConsName k, DependentJudgments.ConstructorNames.collConsProfile k) ∈ (DependentJudgments.program L.entry).profiles

/-- First-order constant-fiber sorts using collection kinds satisfying `allowed`: declared base
sorts and nested `allowed` collections, with no arrows or variadic binders. -/
def FirstOrderSortExpr (allowed : CollType → Prop) : SortExpr Empty → Prop
  | .con _ args => args = []
  | .collection k a => allowed k ∧ FirstOrderSortExpr allowed a
  | .arrow _ _ => False
  | .multiBinder _ => False
  | .param v => nomatch v

def FirstOrderSort (allowed : CollType → Prop) {H : Sorts} (s : Ty H Empty) : Prop :=
  FirstOrderSortExpr allowed s.expr

-- First-order terms in `emptyFrame d` (no lambdas, multi-lambdas, substitutions, or binders in
-- constructor fields).
mutual
def FirstOrderTerm {H : Sorts} {d : ParametricDecode.Declarations H} {Γ : List (Ty H Empty)} :
    {s : Ty H Empty} → Item (emptyFrame d) Γ s → Prop
  | _, .var _ => True
  | _, .op (.inl ⟨.collection _ _ _, _⟩) args => FirstOrderArgs args
  | _, .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) args => FirstOrderArgs args
  | _, .op (.inl ⟨.declared ⟨.inl _, _⟩, _⟩) args => FirstOrderArgs args
  | _, .op (.inl ⟨.lambda _ _, _⟩) _ => False
  | _, .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => False
  | _, .op (.inl ⟨.substitute _ _, _⟩) _ => False
  | _, .op (.inr op) _ => nomatch op.key

def FirstOrderArgs {H : Sorts} {d : ParametricDecode.Declarations H} {Γ : List (Ty H Empty)} :
    {ps : List (MetaArity (Sig (baseSchemes d) (emptyFrame d)))} →
    Args (Sig (baseSchemes d) (emptyFrame d)) ps Γ → Prop
  | _, .nil => True
  | _, .cons (bs := bs) body rest => bs = [] ∧ FirstOrderTerm body ∧ FirstOrderArgs rest
end

private theorem rigid_rename {m n : Nat} (ρ : Ren m n) {t : Tower.Tm m}
    (h : DependentFormation.rigid t = true) :
    DependentFormation.rigid
      (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename ρ t) = true := by
  induction t generalizing n with
  | var _ => rfl
  | const _ => rfl
  | app f x ihf ihx =>
      simp only [DependentFormation.rigid, Bool.and_eq_true] at h
      simp only [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename,
        DependentFormation.rigid, Bool.and_eq_true]
      exact ⟨ihf ρ h.1, ihx ρ h.2⟩
  | _ => simp [DependentFormation.rigid] at h

private theorem rigid_liftClosed {n : Nat} {t : Tower.Tm 0}
    (h : DependentFormation.rigid t = true) :
    DependentFormation.rigid (liftClosed (n := n) t) = true :=
  rigid_rename Fin.elim0 h

private theorem rigid_foldl_app {n : Nat} {head : Tower.Tm n} {xs : List (Tower.Tm n)}
    (hH : DependentFormation.rigid head = true)
    (hXs : ∀ x ∈ xs, DependentFormation.rigid x = true) :
    DependentFormation.rigid (xs.foldl Tm.app head) = true := by
  induction xs generalizing head with
  | nil => exact hH
  | cons x xs ih =>
      apply ih
      · simp [DependentFormation.rigid, hH, hXs x List.mem_cons_self]
      · intro y hy; exact hXs y (List.mem_cons_of_mem _ hy)

private theorem rigid_collLit {n : Nat} (k : CollType) {A : Tower.Tm n} {xs : List (Tower.Tm n)}
    (hA : DependentFormation.rigid A = true)
    (hXs : ∀ x ∈ xs, DependentFormation.rigid x = true) :
    DependentFormation.rigid (collLit k A xs) = true := by
  induction xs with
  | nil => simp [collLit, collNil, DependentFormation.rigid, hA]
  | cons x xs ih =>
      have hRest := ih (fun y hy => hXs y (List.mem_cons_of_mem _ hy))
      change DependentFormation.rigid (collCons k A x (collLit k A xs)) = true
      simp [collCons, DependentFormation.rigid, hA, hXs x List.mem_cons_self, hRest]

private theorem rigid_foldSpliceList {n : Nat} (k : CollType) {A : Tower.Tm n}
    {xs : List (Tower.Tm n)}
    (hA : DependentFormation.rigid A = true)
    (hXs : ∀ x ∈ xs, DependentFormation.rigid x = true) :
    DependentFormation.rigid (foldSpliceList k A xs) = true := by
  match xs with
  | [] => simp [foldSpliceList, collNil, DependentFormation.rigid, hA]
  | [tail] => exact hXs tail List.mem_cons_self
  | x :: y :: rest =>
      have hRest := rigid_foldSpliceList k hA (fun z hz => hXs z (List.mem_cons_of_mem _ hz))
      simp [foldSpliceList, collCons, DependentFormation.rigid, hA, hXs x List.mem_cons_self, hRest]

/-- Every constant-fiber sort embeds as a rigid `Tower.Tm 0`. -/
theorem cfFoldTypes_rigid {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)) :
    (s : Ty H Empty) → DependentFormation.rigid (cfFoldTypes N s) = true
  | ⟨.collection k a, h⟩ => by
      have ha : a.formed H (fun _ => true) := by simpa [SortExpr.formed] using h
      simp [cfFoldTypes, collTy, DependentFormation.rigid, cfFoldTypes_rigid N ⟨a, ha⟩]
  | ⟨.con _ _, _⟩ => by simp [cfFoldTypes, DependentFormation.rigid]
  | ⟨.arrow _ _, _⟩ => by simp [cfFoldTypes, DependentFormation.rigid]
  | ⟨.multiBinder _, _⟩ => by simp [cfFoldTypes, DependentFormation.rigid]
  | ⟨.param v, _⟩ => nomatch v

mutual
/-- Every first-order term embeds as a rigid `Tower.Tm Γ.length`. -/
theorem embedFold_rigid {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    {Γ : List (Ty H Empty)} {s : Ty H Empty} {t : Item (emptyFrame d) Γ s}
    (hFO : FirstOrderTerm t) :
    DependentFormation.rigid (embedFold N t) = true := by
  match t with
  | .var _ => rfl
  | .op (.inl ⟨.collection k a _, _⟩) args =>
      exact rigid_collLit k (rigid_liftClosed (cfFoldTypes_rigid N a))
        (embedFoldArgs_rigid N hFO)
  | .op (.inl ⟨.declared ⟨.inr p, argFn⟩, _⟩) args =>
      exact rigid_foldSpliceList p.kind (rigid_liftClosed (cfFoldTypes_rigid N (spliceElem argFn)))
        (embedFoldArgs_rigid N hFO)
  | .op (.inl ⟨.declared ⟨.inl c, argFn⟩, _⟩) args =>
      exact rigid_foldl_app rfl (embedFoldArgs_rigid N hFO)
  | .op (.inl ⟨.lambda _ _, _⟩) _ => exact False.elim hFO
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => exact False.elim hFO
  | .op (.inl ⟨.substitute _ _, _⟩) _ => exact False.elim hFO
  | .op (.inr op) _ => exact nomatch op.key
termination_by termSize t
decreasing_by all_goals (simp only [termSize]; omega)

theorem embedFoldArgs_rigid {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    {Γ : List (Ty H Empty)} {ps : List (MetaArity (Sig (baseSchemes d) (emptyFrame d)))}
    {args : Args (Sig (baseSchemes d) (emptyFrame d)) ps Γ}
    (hFO : FirstOrderArgs args) :
    ∀ x ∈ embedFoldArgs N args, DependentFormation.rigid x = true := by
  match ps, args with
  | _, .nil => intro _ h; cases h
  | ([], _) :: _, .cons body rest =>
      rcases hFO with ⟨_, hB, hR⟩
      intro x hx
      simp only [embedFoldArgs, abstract, List.mem_cons] at hx
      rcases hx with rfl | hMem
      · exact embedFold_rigid N hB
      · exact embedFoldArgs_rigid N hR x hMem
  | (_ :: _, _) :: _, .cons _ _ =>
      exact False.elim (List.cons_ne_nil _ _ hFO.1)
termination_by argsSize args
decreasing_by all_goals (simp only [argsSize]; omega)
end

/-- Target conversion and type adjustment reflect syntactic equality on every rigid term in
`L.entry`'s registered `Tower.rules` (which has empty root computation). -/
theorem rigid_conv_iff (e : DependentJudgments.Entry) {n : Nat} {x y : Tower.Tm n}
    (hx : DependentFormation.rigid x = true) (hy : DependentFormation.rigid y = true) :
    Conv (DependentJudgments.rules e).headEq x y (DependentJudgments.rules e).computation ↔ x = y := by
  constructor
  · intro hConv
    have join : ConversionCoherence.ChurchRosser (DependentJudgments.rules e) :=
      EmptyRootConversion.churchRosser (DependentJudgments.rules e) rfl LevelTower.headEq_symmetric
    exact DependentFormation.rigid_equality rfl join hx hy (.conversion hConv)
  · rintro rfl
    exact .refl _

theorem rigid_typeAdjustment_iff (e : DependentJudgments.Entry) {n : Nat} {x y : Tower.Tm n}
    (hx : DependentFormation.rigid x = true) (hy : DependentFormation.rigid y = true) :
    TypeAdjustment (DependentJudgments.rules e) x y ↔ x = y := by
  constructor
  · intro hAdj
    have join : ConversionCoherence.ChurchRosser (DependentJudgments.rules e) :=
      EmptyRootConversion.churchRosser (DependentJudgments.rules e) rfl LevelTower.headEq_symmetric
    exact DependentFormation.rigid_equality rfl join hx hy hAdj
  · rintro rfl
    exact .refl _

/-- Conversion in `DependentJudgments.rules e` reflects equality on all first-order embedded terms. -/
theorem embedFold_conv_iff {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    (e : DependentJudgments.Entry) {Γ : List (Ty H Empty)} {s₁ s₂ : Ty H Empty}
    {t₁ : Item (emptyFrame d) Γ s₁} {t₂ : Item (emptyFrame d) Γ s₂}
    (h₁ : FirstOrderTerm t₁) (h₂ : FirstOrderTerm t₂) :
    Conv (DependentJudgments.rules e).headEq (embedFold N t₁) (embedFold N t₂)
      (DependentJudgments.rules e).computation ↔ embedFold N t₁ = embedFold N t₂ :=
  rigid_conv_iff e (embedFold_rigid N h₁) (embedFold_rigid N h₂)

private theorem towerZero_isUniverse (e : DependentJudgments.Entry) :
    (DependentJudgments.rules e).isUniverse (.sort Tower.zero) :=
  show Tower.rules.isUniverse (.sort Tower.zero) from by decide

/-- Target typing is closed under `Conv` on the target type (witnessed at universe `Tower.zero`). -/
theorem typing_conv_closed {e : DependentJudgments.Entry} {n : Nat} {Γ : Tower.Ctx n}
    {t A B : Tower.Tm n}
    (hT : FormationSensitive.Typing (DependentJudgments.rules e) Γ t A)
    (hB : FormationSensitive.Typing (DependentJudgments.rules e) Γ B (.head (.sort Tower.zero)))
    (hConv : Conv (DependentJudgments.rules e).headEq A B (DependentJudgments.rules e).computation) :
    FormationSensitive.Typing (DependentJudgments.rules e) Γ t B :=
  .conv hT hB (towerZero_isUniverse e) hConv

/-- Helper: length of `embedFoldArgs` equals the arity length. -/
theorem embedFoldArgs_length {H : Sorts} {V : Type} {cs : Schemes H Constructor}
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
    (N : ConstantFiberFoldNames H V cs B) {Γ : List (Ty H V)} :
    {ps : List (MetaArity (Sig cs B))} → (args : Args (Sig cs B) ps Γ) →
    (embedFoldArgs N args).length = ps.length
  | _, .nil => rfl
  | _, .cons _ rest => by simp [embedFoldArgs, embedFoldArgs_length N rest]

private theorem foldl_app_const_inj {n : Nat} {c₁ c₂ : DeclName} {xs₁ xs₂ : List (Tower.Tm n)}
    (h : xs₁.foldl Tm.app (.const c₁) = xs₂.foldl Tm.app (.const c₂)) :
    c₁ = c₂ ∧ xs₁ = xs₂ := by
  have aux : ∀ (l₁ l₂ : List (Tower.Tm n)),
      l₁.reverse.foldl Tm.app (.const c₁) = l₂.reverse.foldl Tm.app (.const c₂) →
      c₁ = c₂ ∧ l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ hEq
        cases l₂ with
        | nil =>
            simp only [List.reverse_nil, List.foldl_nil, Tm.const.injEq] at hEq
            exact ⟨hEq, rfl⟩
        | cons b bs =>
            simp only [List.reverse_nil, List.foldl_nil, List.reverse_cons, List.foldl_append,
              List.foldl_cons, List.foldl_nil] at hEq
            cases hEq
    | cons a as ih =>
        intro l₂ hEq
        cases l₂ with
        | nil =>
            simp only [List.reverse_nil, List.foldl_nil, List.reverse_cons, List.foldl_append,
              List.foldl_cons, List.foldl_nil] at hEq
            cases hEq
        | cons b bs =>
            simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
              Tm.app.injEq] at hEq
            obtain ⟨hC, hTail⟩ := ih bs hEq.1
            exact ⟨hC, congrArg₂ List.cons hEq.2 hTail⟩
  have hRev := aux xs₁.reverse xs₂.reverse (by simpa using h)
  exact ⟨hRev.1, by simpa using congrArg List.reverse hRev.2⟩

private theorem foldl_app_const_ne_var {n : Nat} (c : DeclName) (xs : List (Tower.Tm n)) (i : Fin n) :
    xs.foldl Tm.app (.const c) ≠ .var i := by
  cases h : xs.reverse with
  | nil =>
      have : xs = [] := List.reverse_eq_nil_iff.mp h
      subst this; intro hEq; cases hEq
  | cons a as =>
      have hxs : xs = as.reverse ++ [a] := by
        simpa using congrArg List.reverse h
      rw [hxs, List.foldl_append, List.foldl_cons, List.foldl_nil]
      intro hEq; cases hEq

private theorem varIdx_injective {S : Binding.Signature} {Γ : List S.Srt} {s₁ s₂ : S.Srt}
    {v₁ : Binding.Var Γ s₁} {v₂ : Binding.Var Γ s₂}
    (h : varIdx (S := S) (Γ := Γ) v₁ = varIdx (S := S) (Γ := Γ) v₂) :
    s₁ = s₂ ∧ HEq v₁ v₂ := by
  induction v₁ with
  | zero =>
      cases v₂ with
      | zero => exact ⟨rfl, HEq.rfl⟩
      | succ v₂ =>
          have hv := congrArg Fin.val h
          simp [varIdx] at hv
  | succ v₁ ih =>
      cases v₂ with
      | zero =>
          have hv := congrArg Fin.val h
          simp [varIdx] at hv
      | succ v₂ =>
          have h' : varIdx (S := S) v₁ = varIdx (S := S) v₂ := by
            apply Fin.ext
            have hv := congrArg Fin.val h
            simp only [varIdx, Fin.val_succ] at hv
            omega
          obtain ⟨rfl, hEq⟩ := ih h'
          cases eq_of_heq hEq
          exact ⟨rfl, HEq.rfl⟩

theorem embedFold_var_eq {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    {Γ : List (Ty H Empty)} {s : Ty H Empty} {v₁ v₂ : Binding.Var Γ s}
    (h : embedFold N (Term.var (S := Sig (baseSchemes d) (emptyFrame d)) v₁) =
         embedFold N (Term.var (S := Sig (baseSchemes d) (emptyFrame d)) v₂)) :
    v₁ = v₂ := by
  simp only [embedFold, Tm.var.injEq] at h
  exact eq_of_heq (varIdx_injective h).2

/-- Field sorts of a monomorphic constructor occurrence `⟨c, argFn⟩`. -/
def ctorFieldSorts {H : Sorts} {d : ParametricDecode.Declarations H}
    (c : Fin d.constructors.length)
    (argFn : Parameter ((baseSchemes d).entry c).names → Ty H Empty) : List (Ty H Empty) :=
  (Occurrence.arity Constructor.fields (⟨.inl c, argFn⟩ :
    Occurrence (CollectionSplices.extend (baseSchemes d)) Empty)).map Prod.snd

/-- Result sort of a monomorphic constructor occurrence `⟨c, argFn⟩`. -/
def ctorResultSort {H : Sorts} {d : ParametricDecode.Declarations H}
    (c : Fin d.constructors.length)
    (argFn : Parameter ((baseSchemes d).entry c).names → Ty H Empty) : Ty H Empty :=
  Constructor.resultAt (⟨.inl c, argFn⟩ :
    Occurrence (CollectionSplices.extend (baseSchemes d)) Empty)

/-- Registered constant-fiber signature inside a `DependentJudgments.Language`: every base sort,
collection profile (`collTy`/`collNil`/`collCons`), and monomorphic first-order constructor is
present in `(DependentJudgments.program L.entry).profiles` with its exact `cfFoldTypes N` profile. -/
structure RegisteredConstantFiber (allowed : CollType → Prop) {H : Sorts}
    (d : ParametricDecode.Declarations H)
    (L : DJLanguage) (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)) : Prop where
  sort_registered : ∀ s : Ty H Empty, FirstOrderSort allowed s →
    (∃ nm, s.expr = .con nm [] ∧
      (N.sortName s, ⟨0, .nil, .head (.sort Tower.zero)⟩) ∈ (DependentJudgments.program L.entry).profiles) ∨
    (∃ k a, s.expr = .collection k a)
  coll_registered : ∀ k : CollType, allowed k → CollRegistered L k
  ctor_mono : ∀ c : Fin d.constructors.length, (d.constructors.get c).names = []
  ctor_firstOrder : ∀ c : Fin d.constructors.length,
    ∀ f ∈ (d.constructors.get c).body.fields, f.binders = []
  ctor_registered : ∀ (c : Fin d.constructors.length)
      (argFn : Parameter ((baseSchemes d).entry c).names → Ty H Empty),
    (N.ctorName ⟨c, argFn⟩,
      ⟨(ctorFieldSorts c argFn).reverse.length,
       ClosedOperators.typeContext (cfFoldTypes N) (ctorFieldSorts c argFn).reverse,
       liftClosed (cfFoldTypes N (ctorResultSort c argFn))⟩) ∈
      (DependentJudgments.program L.entry).profiles
  ctor_fields_fo : ∀ (c : Fin d.constructors.length)
      (argFn : Parameter ((baseSchemes d).entry c).names → Ty H Empty) (s : Ty H Empty),
    s ∈ ctorFieldSorts c argFn → FirstOrderSort allowed s

/-- Helper: extracting `DeclarationSpine` for any constant registered in a formed `Language`. -/
theorem registered_declarationSpine {L : DJLanguage} (hFormed : DependentJudgments.Formed L)
    {c : DeclName} {p : DependentSignatures.Profile Tower.Head}
    (hMem : (c, p) ∈ (DependentJudgments.program L.entry).profiles)
    {n : Nat} (Γ : Tower.Ctx n) :
    FormationSensitive.DeclarationSpine (DependentJudgments.rules L.entry) Γ
      (.const c) (liftClosed p.type) := by
  obtain ⟨idx, hIdx⟩ := List.mem_iff_get.mp hMem
  have hReg := (DependentJudgments.program L.entry).registered idx
  rw [hIdx] at hReg
  have hCtx := hFormed.objects (c, p) hMem
  cases hCtx with
  | snoc _ hTy hUniv =>
      exact .constant hReg hTy hUniv

/-- Helper: applying a registered `Profile` yields `FormationSensitive.Typing`. -/
theorem registered_apply_typing {L : DJLanguage} (hFormed : DependentJudgments.Formed L)
    {c : DeclName} {p : DependentSignatures.Profile Tower.Head}
    (hMem : (c, p) ∈ (DependentJudgments.program L.entry).profiles)
    {n : Nat} {Γ : Tower.Ctx n} {σ : Sub Tower.Head p.arity n}
    (hArgs : FormationSensitive.CtxMor (DependentJudgments.rules L.entry) p.arguments Γ σ) :
    FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ
      (p.apply (.const c) σ) (subst σ p.result) :=
  (p.application σ (registered_declarationSpine hFormed hMem Γ) hArgs).typing

/-- Every first-order sort embeds as a well-formed type in `Tower.zero` in any formed registered
`Language`. -/
theorem cfFoldTypes_typing {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hReg : RegisteredConstantFiber allowed d L N) (hFormed : DependentJudgments.Formed L)
    {n : Nat} (Γ : Tower.Ctx n) :
    (s : Ty H Empty) → FirstOrderSort allowed s →
    FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ
      (liftClosed (cfFoldTypes N s)) (.head (.sort Tower.zero))
  | ⟨.collection k a, h⟩, hFO => by
      have ha : a.formed H (fun _ => true) := by simpa [SortExpr.formed] using h
      have hA := cfFoldTypes_typing hReg hFormed Γ ⟨a, ha⟩ hFO.2
      have hCollMem := (hReg.coll_registered k hFO.1).1
      let σ : Sub Tower.Head 1 n := fun _ => liftClosed (cfFoldTypes N ⟨a, ha⟩)
      have hMor : FormationSensitive.CtxMor (DependentJudgments.rules L.entry)
          (DependentJudgments.ConstructorNames.collTyProfile k).arguments Γ σ := by
        intro i
        fin_cases i
        simpa [DependentJudgments.ConstructorNames.collTyProfile, Ctx.lookup,
          Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst,
          Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename, σ] using hA
      have hApp := registered_apply_typing hFormed hCollMem hMor
      simpa [cfFoldTypes, collTy, liftClosed,
        Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst,
        Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename,
        DependentJudgments.ConstructorNames.collTyProfile,
        DependentSignatures.Profile.apply, TelescopeAbstraction.applyClosed, σ] using hApp
  | ⟨.con nm args, h⟩, hFO => by
      rcases hReg.sort_registered ⟨.con nm args, h⟩ hFO with ⟨nm', _, hMem⟩ | ⟨k, a, hEq⟩
      · have hMor : FormationSensitive.CtxMor (DependentJudgments.rules L.entry) .nil Γ Fin.elim0 :=
          fun i => nomatch i
        have hApp := registered_apply_typing hFormed hMem hMor
        simpa [cfFoldTypes, liftClosed,
          Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst,
          Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename,
          DependentSignatures.Profile.apply, TelescopeAbstraction.applyClosed] using hApp
      · cases hEq
  | ⟨.arrow _ _, _⟩, hFO => False.elim hFO
  | ⟨.multiBinder _, _⟩, hFO => False.elim hFO
  | ⟨.param v, _⟩, _ => nomatch v

/-- Every context of first-order sorts embeds as a formed `Tower.Ctx` in `L.entry`. -/
theorem embedFoldCtx_formed {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hReg : RegisteredConstantFiber allowed d L N) (hFormed : DependentJudgments.Formed L)
    (Γ : List (Ty H Empty)) (hFO : ∀ s ∈ Γ, FirstOrderSort allowed s) :
    FormationSensitive.ContextFormation (DependentJudgments.rules L.entry) (embedFoldCtx N Γ) := by
  induction Γ with
  | nil => exact .nil
  | cons a Γ ih =>
      exact .snoc (ih (fun s hs => hFO s (List.mem_cons_of_mem _ hs)))
        (cfFoldTypes_typing hReg hFormed (embedFoldCtx N Γ) a (hFO a List.mem_cons_self))
        (towerZero_isUniverse L.entry)

/-- `collNil` typing in a formed registered `Language`. -/
theorem collNil_typing {allowed : CollType → Prop} {L : DJLanguage} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hReg : RegisteredConstantFiber allowed d L N) (hFormed : DependentJudgments.Formed L)
    {n : Nat} {Γ : Tower.Ctx n} (k : CollType) (hk : allowed k) {A : Tower.Tm n}
    (hA : FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ A (.head (.sort Tower.zero))) :
    FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ (collNil k A) (collTy k A) := by
  let σ : Sub Tower.Head 1 n := fun _ => A
  have hMor : FormationSensitive.CtxMor (DependentJudgments.rules L.entry)
      (DependentJudgments.ConstructorNames.collNilProfile k).arguments Γ σ := by
    intro i; fin_cases i
    simpa [DependentJudgments.ConstructorNames.collNilProfile, Ctx.lookup,
      Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst,
      Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename, σ] using hA
  have hApp := registered_apply_typing hFormed (hReg.coll_registered k hk).2.1 hMor
  simpa [collNil, collTy, DependentJudgments.ConstructorNames.collNilProfile,
    Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst,
    DependentSignatures.Profile.apply, TelescopeAbstraction.applyClosed, σ] using hApp

/-- `collCons` typing in a formed registered `Language`. -/
theorem collCons_typing {allowed : CollType → Prop} {L : DJLanguage} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hReg : RegisteredConstantFiber allowed d L N) (hFormed : DependentJudgments.Formed L)
    {n : Nat} {Γ : Tower.Ctx n} (k : CollType) (hk : allowed k) {A x xs : Tower.Tm n}
    (hA : FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ A (.head (.sort Tower.zero)))
    (hx : FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ x A)
    (hxs : FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ xs (collTy k A)) :
    FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ (collCons k A x xs) (collTy k A) := by
  let σ : Sub Tower.Head 3 n := fun
    | ⟨0, _⟩ => xs
    | ⟨1, _⟩ => x
    | ⟨2, _⟩ => A
  have hMor : FormationSensitive.CtxMor (DependentJudgments.rules L.entry)
      (DependentJudgments.ConstructorNames.collConsProfile k).arguments Γ σ := by
    intro i
    fin_cases i
    · change FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ xs (collTy k A)
      exact hxs
    · change FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ x A
      exact hx
    · change FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ A (.head (.sort Tower.zero))
      exact hA
  have hApp := registered_apply_typing hFormed (hReg.coll_registered k hk).2.2 hMor
  simpa [collCons, collTy, DependentJudgments.ConstructorNames.collConsProfile,
    DependentSignatures.Profile.apply, TelescopeAbstraction.applyClosed,
    Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst, σ] using hApp

/-- `collLit` typing in a formed registered `Language`. -/
theorem collLit_typing {allowed : CollType → Prop} {L : DJLanguage} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hReg : RegisteredConstantFiber allowed d L N) (hFormed : DependentJudgments.Formed L)
    {n : Nat} {Γ : Tower.Ctx n} (k : CollType) (hk : allowed k) {A : Tower.Tm n}
    (hA : FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ A (.head (.sort Tower.zero)))
    {xs : List (Tower.Tm n)}
    (hXs : ∀ x ∈ xs, FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ x A) :
    FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ (collLit k A xs) (collTy k A) := by
  induction xs with
  | nil => exact collNil_typing hReg hFormed k hk hA
  | cons x xs ih =>
      exact collCons_typing hReg hFormed k hk hA (hXs x List.mem_cons_self)
        (ih (fun y hy => hXs y (List.mem_cons_of_mem _ hy)))

/-- `collSplice` typing in a formed registered `Language`. -/
theorem collSplice_typing {allowed : CollType → Prop} {L : DJLanguage} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hReg : RegisteredConstantFiber allowed d L N) (hFormed : DependentJudgments.Formed L)
    {n : Nat} {Γ : Tower.Ctx n} (k : CollType) (hk : allowed k) {A rest : Tower.Tm n}
    (hA : FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ A (.head (.sort Tower.zero)))
    {xs : List (Tower.Tm n)}
    (hXs : ∀ x ∈ xs, FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ x A)
    (hRest : FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ rest (collTy k A)) :
    FormationSensitive.Typing (DependentJudgments.rules L.entry) Γ (collSplice k A xs rest) (collTy k A) := by
  induction xs with
  | nil => exact hRest
  | cons x xs ih =>
      exact collCons_typing hReg hFormed k hk hA (hXs x List.mem_cons_self)
        (ih (fun y hy => hXs y (List.mem_cons_of_mem _ hy)))

/-- Context lookup in `embedFoldCtx N Γ` matches `liftClosed (cfFoldTypes N s)` at `varIdx v`. -/
theorem embedFoldCtx_lookup {H : Sorts} {V : Type} {cs : Schemes H Constructor}
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
    (N : ConstantFiberFoldNames H V cs B) {Γ : List (Ty H V)} {s : Ty H V}
    (v : Binding.Var Γ s) :
    (embedFoldCtx N Γ).lookup (varIdx (S := Sig cs B) (Γ := Γ) v) =
      liftClosed (cfFoldTypes N s) := by
  induction v with
  | zero =>
      simp only [embedFoldCtx, ClosedOperators.typeContext, varIdx, Ctx.lookup, liftClosed,
        Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename_comp]
      exact congrArg
        (fun ρ => Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename ρ (cfFoldTypes N _))
        (funext fun i => nomatch i)
  | succ v ih =>
      change Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename wk
        ((embedFoldCtx N _).lookup (varIdx (S := Sig cs B) v)) = _
      rw [ih]
      simp only [liftClosed,
        Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename_comp]
      exact congrArg
        (fun ρ => Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename ρ (cfFoldTypes N _))
        (funext fun i => nomatch i)

private theorem valid_append_iff {e : DependentJudgments.Entry}
    {xs ys : List DependentJudgments.Check} :
    Valid e (xs ++ ys) ↔ Valid e xs ∧ Valid e ys := by
  simp only [Valid, List.mem_append, or_imp, forall_and]

/-- General `Valid` preservation for `openCondition` under `CtxMor`: if `openCondition p ids Δ hs₁`
is valid in `L.entry`, then substituting any well-typed `σ : CtxMor Δ Γ` and valid assumptions `hs₂`
produces valid checks. -/
theorem valid_openCondition_subst {L : DJLanguage} {m : Nat} (p : Condition L.judgments m) :
    ∀ {n : Nat} {Δ : Tower.Ctx m} {Γ : Tower.Ctx n}
      {σ : DependentJudgments.Assignment m n}
      {hs₁ : List (Call L.judgments m)} {hs₂ : List (Call L.judgments n)},
      FormationSensitive.ContextFormation (DependentJudgments.rules L.entry) Γ →
      FormationSensitive.CtxMor (DependentJudgments.rules L.entry) Δ Γ σ →
      (∀ h ∈ hs₂, Valid L.entry (h.requirements Γ)) →
      Valid L.entry (openCondition p ids Δ hs₁).checks →
      Valid L.entry (openCondition p σ Γ hs₂).checks := by
  induction p with
  | claim q =>
      intro n Δ Γ σ hs₁ hs₂ hCtx hMor hHs hVal
      simp only [openCondition, DependentJudgments.Request.guards] at hVal ⊢
      rw [valid_append_iff] at hVal ⊢
      refine ⟨fun c hc => ?_, ?_⟩
      · obtain ⟨h, hM, hcM⟩ := List.mem_flatMap.mp hc
        exact hHs h hM c hcM
      · rw [Call.requirements, DependentJudgments.slots_iff] at hVal ⊢
        refine ⟨hCtx, fun i => ?_⟩
        simpa [Call.atSub, subst_ids, subst_comp] using (hVal.2.2 i).substitute hMor
  | @fresh m' hint a count body ih =>
      intro n Δ Γ σ hs₁ hs₂ hCtx hMor hHs hVal
      simp only [openCondition, Valid, List.mem_cons, forall_eq_or_imp] at hVal ⊢
      have hSB := (DependentFormation.answers_iff (P := DependentJudgments.program L.entry)
        (.context (.snoc Δ (subst ids a)))).mp hVal.1
      have hNF : FormationSensitive.ContextFormation (DependentJudgments.rules L.entry)
          (.snoc Γ (subst σ a)) := by
        cases hSB with
        | snoc _ hA hU =>
            simpa [subst_ids] using FormationSensitive.ContextFormation.snoc hCtx (hA.substitute hMor) hU
      have hHsWk : ∀ h ∈ hs₂.map Call.weaken,
          Valid L.entry (h.requirements (.snoc Γ (subst σ a))) := by
        intro h hM
        obtain ⟨h0, h0M, rfl⟩ := List.mem_map.mp hM
        rw [Call.requirements, DependentJudgments.slots_iff]
        have h0Ok := (DependentJudgments.slots_iff _ _ _ _).mp (hHs h0 h0M)
        refine ⟨hNF, fun i => ?_⟩
        simpa [Call.weaken,
          Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename_subst] using
          FormationSensitive.Typing.weaken (extension := subst σ a) (h0Ok.2 i)
      refine ⟨(DependentFormation.answers_iff (P := DependentJudgments.program L.entry)
        (.context (.snoc Γ (subst σ a)))).mpr hNF, ?_⟩
      intro c hc
      simp only [DependentJudgments.Family.all, List.mem_flatMap, List.mem_ofFn] at hc
      obtain ⟨_, ⟨i, rfl⟩, hcM⟩ := hc
      have hLift : liftSub (Head := Tower.Head) (ids (n := m')) = ids := by
        funext idx; refine Fin.cases rfl (fun _ => rfl) idx
      have hBV : Valid L.entry (openCondition (body i) ids (.snoc Δ (subst ids a))
          (hs₁.map Call.weaken)).checks := by
        rw [← hLift]
        intro z hz
        apply hVal.2 z
        simp only [DependentJudgments.Family.all, List.mem_flatMap, List.mem_ofFn]
        exact ⟨_, ⟨i, rfl⟩, hz⟩
      rw [subst_ids] at hBV
      exact ih i hNF (hMor.lift a) hHsWk hBV c hcM
  | assuming q count body ih =>
      intro n Δ Γ σ hs₁ hs₂ hCtx hMor hHs hVal
      simp only [openCondition] at hVal ⊢
      rw [valid_append_iff] at hVal ⊢
      have hQB := (DependentJudgments.slots_iff _ _ _ _).mp hVal.1
      have hQOk : Valid L.entry ((q.atSub σ).requirements Γ) := by
        rw [Call.requirements, DependentJudgments.slots_iff]
        refine ⟨hCtx, fun i => ?_⟩
        simpa [Call.atSub, subst_ids, subst_comp] using (hQB.2 i).substitute hMor
      refine ⟨hQOk, ?_⟩
      intro c hc
      simp only [DependentJudgments.Family.all, List.mem_flatMap, List.mem_ofFn] at hc
      obtain ⟨_, ⟨i, rfl⟩, hcM⟩ := hc
      have hBV : Valid L.entry (openCondition (body i) ids Δ (q.atSub ids :: hs₁)).checks := by
        intro z hz
        apply hVal.2 z
        simp only [DependentJudgments.Family.all, List.mem_flatMap, List.mem_ofFn]
        exact ⟨_, ⟨i, rfl⟩, hz⟩
      exact ih i hCtx hMor
        (fun h hM => (List.mem_cons.mp hM).elim (· ▸ hQOk) (hHs h)) hBV c hcM

/-- General `Valid` theorem for `instantiate inst Γ hs σ` in any formed `DependentJudgments.Language`:
whenever `inst ∈ L.instructions`, `Γ` is formed, `σ : CtxMor inst.telescope Γ`, and every
assumption `h ∈ hs` has valid requirements in `Γ`, every obligation check of `instantiate` holds. -/
theorem valid_instantiate_of_formed {L : DJLanguage} (hFormed : DependentJudgments.Formed L)
    {inst : Inference L.judgments} (hMem : inst ∈ L.instructions)
    {n : Nat} {Γ : Tower.Ctx n} {hs : List (Call L.judgments n)}
    {σ : DependentJudgments.Assignment inst.size n}
    (hCtx : FormationSensitive.ContextFormation (DependentJudgments.rules L.entry) Γ)
    (hMor : FormationSensitive.CtxMor (DependentJudgments.rules L.entry) inst.telescope Γ σ)
    (hHs : ∀ h ∈ hs, Valid L.entry (h.requirements Γ)) :
    Valid L.entry (DependentJudgments.instantiate inst Γ hs σ).obligations.checks := by
  have hInstForm : Valid L.entry inst.formation := hFormed.instructions inst hMem
  simp only [Inference.formation, DependentJudgments.instantiate] at hInstForm ⊢
  rw [valid_append_iff, valid_append_iff] at hInstForm ⊢
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (DependentJudgments.slots_iff _ _ _ _).mpr ⟨hCtx, hMor⟩
  · simp only [DependentJudgments.Request.guards] at hInstForm ⊢
    rw [valid_append_iff]
    refine ⟨fun c hc => ?_, ?_⟩
    · obtain ⟨h, hM, hcM⟩ := List.mem_flatMap.mp hc
      exact hHs h hM c hcM
    · have hConcl := (DependentJudgments.slots_iff _ _ _ _).mp
        (by simpa [Call.requirements] using hInstForm.1.2)
      rw [Call.requirements, DependentJudgments.slots_iff]
      refine ⟨hCtx, fun i => ?_⟩
      have hSub := (hConcl.2 i).substitute hMor
      simp only [Call.atSub, subst_ids, subst_comp] at hSub ⊢
      exact hSub
  · intro c hc
    simp only [DependentJudgments.Family.all, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨_, ⟨p, hpMem, rfl⟩, hcM⟩ := hc
    have hPVal : Valid L.entry (openCondition p ids inst.telescope []).checks := by
      intro x hx
      apply hInstForm.2 x
      simp only [DependentJudgments.Family.all, List.mem_flatMap, List.mem_map]
      exact ⟨_, ⟨p, hpMem, rfl⟩, hx⟩
    exact valid_openCondition_subst p hCtx hMor hHs hPVal c hcM

/-! ### `embedFold_typing`, `SpliceFree` injectivity / `Conv` reflection, and splice separation -/

private theorem applyClosed_eq_foldl_forward {m n : Nat} (Δ : Tower.Ctx m)
    (σ : DependentJudgments.Assignment m n) (head : Tower.Tm n) :
    TelescopeAbstraction.applyClosed Δ σ head = (DependentJudgments.forward σ).foldl Tm.app head := by
  induction Δ with
  | nil => rfl
  | @snoc m' Δ A ih =>
      rw [TelescopeAbstraction.applyClosed, ih]
      have hFwd : DependentJudgments.forward σ =
          DependentJudgments.forward (fun i => σ i.succ) ++ [σ 0] := by
        simp only [DependentJudgments.forward]
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          simp only [List.length_ofFn] at hk1
          by_cases hLast : k < m'
          · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hLast]), List.getElem_ofFn]
            congr 1
            apply Fin.ext
            simp only [Fin.val_rev, Fin.val_succ]
            omega
          · have hkEq : k = m' := by omega
            subst hkEq
            rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
            simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
            congr 1
            apply Fin.ext
            simp [Fin.val_rev]
      rw [hFwd, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Helper: `lookup` in `ClosedOperators.typeContext f ts.reverse` equals `liftClosed (f ts[i.rev])`. -/
private theorem typeContext_reverse_lookup {H : Sorts} {V : Type} {cs : Schemes H Constructor}
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
    (N : ConstantFiberFoldNames H V cs B) (ts : List (Ty H V)) (i : Fin ts.reverse.length) :
    (ClosedOperators.typeContext (cfFoldTypes N) ts.reverse).lookup i =
      liftClosed (cfFoldTypes N (ts.get ⟨i.rev.val, by simpa using i.rev.isLt⟩)) := by
  have hAux : ∀ (ls : List (Ty H V)) (j : Fin ls.length),
      (ClosedOperators.typeContext (cfFoldTypes N) ls).lookup j =
        liftClosed (cfFoldTypes N (ls.get j)) := by
    intro ls
    induction ls with
    | nil => intro j; exact nomatch j
    | cons a ls ih =>
        intro j
        refine Fin.cases ?_ ?_ j
        · simp only [ClosedOperators.typeContext, Ctx.lookup, Fin.cases_zero, liftClosed,
            Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename_comp,
            List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero]
          exact congrArg
            (fun ρ => Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename ρ (cfFoldTypes N a))
            (funext fun k => nomatch k)
        · intro k
          simp only [ClosedOperators.typeContext, Ctx.lookup, Fin.cases_succ]
          rw [ih k]
          simp only [liftClosed,
            Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename_comp,
            List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ]
          exact congrArg
            (fun ρ => Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename ρ _)
            (funext fun x => nomatch x)
  rw [hAux ts.reverse i]
  congr 2
  simp only [List.get_eq_getElem, List.getElem_reverse, Fin.val_rev, List.length_reverse]
  congr 1
  omega

private theorem subst_liftClosed_eq {m n : Nat} (σ : Sub Tower.Head m n) (t : Tower.Tm 0) :
    Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst σ (liftClosed (n := m) t) =
      liftClosed (n := n) t :=
  subst_liftClosed σ t

/-- Total vector-to-assignment builder when list length matches `k`. -/
def argsToAssignment {k n : Nat} (xs : List (Tower.Tm n)) (h : xs.length = k) :
    DependentJudgments.Assignment k n :=
  fun i => xs.get ⟨i.rev.val, by rw [h]; exact i.rev.isLt⟩

theorem forward_argsToAssignment {k n : Nat} (xs : List (Tower.Tm n)) (h : xs.length = k) :
    DependentJudgments.forward (argsToAssignment xs h) = xs :=
  ((DependentJudgments.vector_iff xs (argsToAssignment xs h)).mp
    (by simp [DependentJudgments.vector, h]; rfl)).symm

-- `embedFold_typing` for every first-order term of a first-order sort (including collection
-- literals and splices) in any formed registered `DependentJudgments.Language`.
mutual
theorem embedFold_typing {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hReg : RegisteredConstantFiber allowed d L N) (hFormed : DependentJudgments.Formed L)
    {Γ : List (Ty H Empty)} {s : Ty H Empty} {t : Item (emptyFrame d) Γ s}
    (hSortFO : FirstOrderSort allowed s) (hFO : FirstOrderTerm t) :
    FormationSensitive.Typing (DependentJudgments.rules L.entry) (embedFoldCtx N Γ)
      (embedFold N t) (liftClosed (cfFoldTypes N s)) := by
  match t with
  | .var v =>
      have hV := FormationSensitive.Typing.var (R := DependentJudgments.rules L.entry)
        (Γ := embedFoldCtx N Γ) (varIdx (S := Sig (baseSchemes d) (emptyFrame d)) (Γ := Γ) v)
      simpa [embedFold, embedFoldCtx_lookup] using hV
  | .op (.inl ⟨.collection k a ar, hSort⟩) args =>
      have hKAll : allowed k ∧ FirstOrderSort allowed a := by
        rw [← hSort] at hSortFO
        exact hSortFO
      have hAll := embedFoldArgs_typing hReg hFormed (by
        intro p hp
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hp
        exact hKAll.2) hFO
      cases hSort
      have hElem : FormationSensitive.Typing (DependentJudgments.rules L.entry) (embedFoldCtx N Γ)
          (liftClosed (cfFoldTypes N a)) (.head (.sort Tower.zero)) :=
        cfFoldTypes_typing hReg hFormed (embedFoldCtx N Γ) a hKAll.2
      have hLen : (embedFoldArgs N args).length = ar := by
        have hL := embedFoldArgs_length N args
        change (embedFoldArgs N args).length = (List.replicate ar (([] : List (Ty H Empty)), a)).length at hL
        simpa using hL
      have hList : ∀ x ∈ embedFoldArgs N args,
          FormationSensitive.Typing (DependentJudgments.rules L.entry) (embedFoldCtx N Γ)
            x (liftClosed (cfFoldTypes N a)) := by
        intro x hx
        obtain ⟨idx, hIdx⟩ := List.mem_iff_get.mp hx
        have hIdxLt : idx.val < (List.replicate ar (([] : List (Ty H Empty)), a)).length := by
          simp [← hLen, idx.isLt]
        have hAt := hAll ⟨idx.val, hIdxLt⟩
        have hSortAt : ((List.replicate ar (([] : List (Ty H Empty)), a)).get ⟨idx.val, hIdxLt⟩).2 = a := by
          simp
        change FormationSensitive.Typing _ _
          ((embedFoldArgs N args).get idx)
          (liftClosed (cfFoldTypes N ((List.replicate ar (([] : List (Ty H Empty)), a)).get ⟨idx.val, hIdxLt⟩).2)) at hAt
        rw [hSortAt] at hAt
        rw [← hIdx]
        exact hAt
      have hRes := collLit_typing hReg hFormed k hKAll.1 hElem hList
      have hTyEq : liftClosed (n := Γ.length) (cfFoldTypes N (Ty.collection k a)) =
          collTy k (liftClosed (n := Γ.length) (cfFoldTypes N a)) := by
        simp [Ty.collection, cfFoldTypes, collTy, liftClosed,
          Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename]
      change FormationSensitive.Typing _ _ (collLit k (liftClosed (cfFoldTypes N a)) (embedFoldArgs N args))
        (liftClosed (cfFoldTypes N (Ty.collection k a)))
      rw [hTyEq]
      exact hRes
  | .op (.inl ⟨.declared ⟨.inr p, argFn⟩, hSort⟩) args =>
      have hArity : Occurrence.arity Constructor.fields
          (⟨.inr p, argFn⟩ : Occurrence (CollectionSplices.extend (baseSchemes d)) Empty) =
          List.replicate p.length ([], spliceElem argFn) ++
            [([], Ty.collection p.kind (spliceElem argFn))] := splice_args_arity
      have hResSort : Constructor.resultAt
          (⟨.inr p, argFn⟩ : Occurrence (CollectionSplices.extend (baseSchemes d)) Empty) =
          Ty.collection p.kind (spliceElem argFn) := by
        apply ty_ext
        rfl
      have hKAll : allowed p.kind ∧ FirstOrderSort allowed (spliceElem argFn) := by
        rw [← hSort] at hSortFO
        change FirstOrderSort allowed (Constructor.resultAt
          (⟨.inr p, argFn⟩ : Occurrence (CollectionSplices.extend (baseSchemes d)) Empty)) at hSortFO
        rw [hResSort] at hSortFO
        exact hSortFO
      have hAll := embedFoldArgs_typing hReg hFormed (by
        intro q hq
        change q ∈ Occurrence.arity Constructor.fields
          (⟨.inr p, argFn⟩ : Occurrence (CollectionSplices.extend (baseSchemes d)) Empty) at hq
        rw [hArity] at hq
        rcases List.mem_append.mp hq with h1 | h2
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h1
          exact hKAll.2
        · simp only [List.mem_singleton] at h2
          subst h2
          exact hKAll) hFO
      cases hSort
      have hA : FormationSensitive.Typing (DependentJudgments.rules L.entry) (embedFoldCtx N Γ)
          (liftClosed (cfFoldTypes N (spliceElem argFn))) (.head (.sort Tower.zero)) :=
        cfFoldTypes_typing hReg hFormed (embedFoldCtx N Γ) (spliceElem argFn) hKAll.2
      have hLen : (embedFoldArgs N args).length = p.length + 1 := by
        have hL := embedFoldArgs_length N args
        change (embedFoldArgs N args).length =
          (Occurrence.arity Constructor.fields
            (⟨.inr p, argFn⟩ : Occurrence (CollectionSplices.extend (baseSchemes d)) Empty)).length at hL
        rw [hL, hArity]; simp
      have hSplit : ∃ (xs : List (Tower.Tm Γ.length)) (tail : Tower.Tm Γ.length),
          embedFoldArgs N args = xs ++ [tail] ∧ xs.length = p.length := by
        refine ⟨(embedFoldArgs N args).take p.length,
          (embedFoldArgs N args).get ⟨p.length, by omega⟩, ?_, by simp [hLen]⟩
        apply List.ext_getElem (by simp [hLen])
        intro i hi1 hi2
        by_cases hLt : i < p.length
        · rw [List.getElem_append_left (by simp [hLen, hLt]), List.getElem_take]
        · have hiEq : i = p.length := by omega
          subst hiEq
          rw [List.getElem_append_right (by simp [hLen])]
          simp [hLen]
      obtain ⟨xs, tail, hEqArgs, hXsLen⟩ := hSplit
      have hXsTyped : ∀ x ∈ xs,
          FormationSensitive.Typing (DependentJudgments.rules L.entry) (embedFoldCtx N Γ)
            x (liftClosed (cfFoldTypes N (spliceElem argFn))) := by
        intro x hx
        obtain ⟨idx, hIdx⟩ := List.mem_iff_get.mp hx
        have hIdxLt : idx.val < (Occurrence.arity Constructor.fields
            (⟨.inr p, argFn⟩ : Occurrence (CollectionSplices.extend (baseSchemes d)) Empty)).length := by
          rw [hArity]; simp; omega
        have hT := hAll ⟨idx.val, hIdxLt⟩
        have hArgAt : (embedFoldArgs N args).get ⟨idx.val, by rw [embedFoldArgs_length]; exact hIdxLt⟩ = x := by
          simp only [List.get_eq_getElem, hEqArgs, List.getElem_append_left (by omega : idx.val < xs.length)]
          exact hIdx
        have hSortAt : ((Occurrence.arity Constructor.fields
            (⟨.inr p, argFn⟩ : Occurrence (CollectionSplices.extend (baseSchemes d)) Empty)).get
            ⟨idx.val, hIdxLt⟩).2 = spliceElem argFn := by
          simp only [List.get_eq_getElem, hArity,
            List.getElem_append_left (by simp; omega : idx.val < (List.replicate p.length ([], spliceElem argFn)).length),
            List.getElem_replicate]
        change FormationSensitive.Typing _ _
          ((embedFoldArgs N args).get ⟨idx.val, by rw [embedFoldArgs_length]; exact hIdxLt⟩)
          (liftClosed (cfFoldTypes N ((Occurrence.arity Constructor.fields
            (⟨.inr p, argFn⟩ : Occurrence (CollectionSplices.extend (baseSchemes d)) Empty)).get ⟨idx.val, hIdxLt⟩).2)) at hT
        rw [hArgAt, hSortAt] at hT
        exact hT
      have hTailTyped :
          FormationSensitive.Typing (DependentJudgments.rules L.entry) (embedFoldCtx N Γ)
            tail (collTy p.kind (liftClosed (cfFoldTypes N (spliceElem argFn)))) := by
        have hIdxLt : p.length < (Occurrence.arity Constructor.fields
            (⟨.inr p, argFn⟩ : Occurrence (CollectionSplices.extend (baseSchemes d)) Empty)).length := by
          rw [hArity]; simp
        have hT := hAll ⟨p.length, hIdxLt⟩
        have hArgAt : (embedFoldArgs N args).get ⟨p.length, by rw [embedFoldArgs_length]; exact hIdxLt⟩ = tail := by
          simp only [List.get_eq_getElem, hEqArgs,
            List.getElem_append_right (by omega : xs.length ≤ p.length), hXsLen, Nat.sub_self,
            List.getElem_singleton]
        have hSortAt : ((Occurrence.arity Constructor.fields
            (⟨.inr p, argFn⟩ : Occurrence (CollectionSplices.extend (baseSchemes d)) Empty)).get
            ⟨p.length, hIdxLt⟩).2 = Ty.collection p.kind (spliceElem argFn) := by
          simp only [List.get_eq_getElem, hArity,
            List.getElem_append_right (by simp : (List.replicate p.length ([], spliceElem argFn)).length ≤ p.length)]
          simp
        change FormationSensitive.Typing _ _
          ((embedFoldArgs N args).get ⟨p.length, by rw [embedFoldArgs_length]; exact hIdxLt⟩)
          (liftClosed (cfFoldTypes N ((Occurrence.arity Constructor.fields
            (⟨.inr p, argFn⟩ : Occurrence (CollectionSplices.extend (baseSchemes d)) Empty)).get ⟨p.length, hIdxLt⟩).2)) at hT
        rw [hArgAt, hSortAt] at hT
        simpa [Ty.collection, cfFoldTypes, collTy, liftClosed,
          Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename] using hT
      have hRes := collSplice_typing hReg hFormed p.kind hKAll.1 hA hXsTyped hTailTyped
      have hTyEq : liftClosed (n := Γ.length) (cfFoldTypes N (Constructor.resultAt
          (⟨.inr p, argFn⟩ : Occurrence (CollectionSplices.extend (baseSchemes d)) Empty))) =
          collTy p.kind (liftClosed (n := Γ.length) (cfFoldTypes N (spliceElem argFn))) := by
        rw [hResSort]
        simp [Ty.collection, cfFoldTypes, collTy, liftClosed,
          Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename]
      change FormationSensitive.Typing _ _
        (foldSpliceList p.kind (liftClosed (cfFoldTypes N (spliceElem argFn))) (embedFoldArgs N args))
        (liftClosed (cfFoldTypes N (Constructor.resultAt
          (⟨.inr p, argFn⟩ : Occurrence (CollectionSplices.extend (baseSchemes d)) Empty))))
      rw [hTyEq, hEqArgs, foldSpliceList_append_singleton]
      exact hRes
  | .op (.inl ⟨.declared ⟨.inl c, argFn⟩, hSort⟩) args =>
      have hAll := embedFoldArgs_typing hReg hFormed (by
        intro q hq
        exact hReg.ctor_fields_fo c argFn q.2 (List.mem_map.mpr ⟨q, hq, rfl⟩)) hFO
      cases hSort
      have hProfMem := hReg.ctor_registered c argFn
      have hLen : (embedFoldArgs N args).length = (ctorFieldSorts c argFn).reverse.length := by
        have hL := embedFoldArgs_length N args
        change (embedFoldArgs N args).length =
          (Occurrence.arity Constructor.fields
            (⟨.inl c, argFn⟩ : Occurrence (CollectionSplices.extend (baseSchemes d)) Empty)).length at hL
        rw [hL, List.length_reverse]
        simp [ctorFieldSorts]
      let σ := argsToAssignment (embedFoldArgs N args) hLen
      have hMor : FormationSensitive.CtxMor (DependentJudgments.rules L.entry)
          (ClosedOperators.typeContext (cfFoldTypes N) (ctorFieldSorts c argFn).reverse)
          (embedFoldCtx N Γ) σ := by
        intro i
        rw [typeContext_reverse_lookup N (ctorFieldSorts c argFn) i, subst_liftClosed_eq]
        have hIdxLt : i.rev.val < (Occurrence.arity Constructor.fields
            (⟨.inl c, argFn⟩ : Occurrence (CollectionSplices.extend (baseSchemes d)) Empty)).length := by
          have := i.rev.isLt
          simp only [List.length_reverse, ctorFieldSorts, List.length_map] at this
          exact this
        have hT := hAll ⟨i.rev.val, hIdxLt⟩
        change FormationSensitive.Typing _ _
          ((embedFoldArgs N args).get ⟨i.rev.val, by rw [hLen]; exact i.rev.isLt⟩)
          (liftClosed (cfFoldTypes N ((Occurrence.arity Constructor.fields
            (⟨.inl c, argFn⟩ : Occurrence (CollectionSplices.extend (baseSchemes d)) Empty)).get ⟨i.rev.val, hIdxLt⟩).2)) at hT
        simpa [σ, argsToAssignment, ctorFieldSorts, List.get_eq_getElem] using hT
      have hApp := registered_apply_typing hFormed hProfMem hMor
      rw [DependentSignatures.Profile.apply, applyClosed_eq_foldl_forward,
        forward_argsToAssignment, subst_liftClosed_eq] at hApp
      exact hApp
  | .op (.inl ⟨.lambda _ _, _⟩) _ => exact False.elim hFO
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => exact False.elim hFO
  | .op (.inl ⟨.substitute _ _, _⟩) _ => exact False.elim hFO
  | .op (.inr op) _ => exact nomatch op.key
termination_by termSize t
decreasing_by all_goals (simp only [termSize]; omega)

theorem embedFoldArgs_typing {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hReg : RegisteredConstantFiber allowed d L N) (hFormed : DependentJudgments.Formed L)
    {Γ : List (Ty H Empty)} {ps : List (MetaArity (Sig (baseSchemes d) (emptyFrame d)))}
    {args : Args (Sig (baseSchemes d) (emptyFrame d)) ps Γ}
    (hPsFO : ∀ p ∈ ps, FirstOrderSort allowed p.2)
    (hFO : FirstOrderArgs args) :
    ∀ i : Fin ps.length,
      FormationSensitive.Typing (DependentJudgments.rules L.entry) (embedFoldCtx N Γ)
        ((embedFoldArgs N args).get ⟨i.val, by rw [embedFoldArgs_length]; exact i.isLt⟩)
        (liftClosed (cfFoldTypes N (ps.get i).2)) := by
  match ps, args with
  | _, .nil => intro i; exact nomatch i
  | ([], s0) :: restPs, .cons body rest =>
      rcases hFO with ⟨_, hB, hR⟩
      intro i
      refine Fin.cases ?_ ?_ i
      · exact embedFold_typing hReg hFormed (hPsFO ([], s0) List.mem_cons_self) hB
      · intro j
        exact embedFoldArgs_typing hReg hFormed
          (fun p hp => hPsFO p (List.mem_cons_of_mem _ hp)) hR j
  | (_ :: _, _) :: _, .cons _ _ =>
      exact False.elim (List.cons_ne_nil _ _ hFO.1)
termination_by argsSize args
decreasing_by all_goals (simp only [argsSize]; omega)
end

-- Splice-free first-order terms (every collection is a literal `literal k a xs`, no splice operator).
mutual
def SpliceFreeTerm {H : Sorts} {d : ParametricDecode.Declarations H} {Γ : List (Ty H Empty)} :
    {s : Ty H Empty} → Item (emptyFrame d) Γ s → Prop
  | _, .var _ => True
  | _, .op (.inl ⟨.collection _ _ _, _⟩) args => SpliceFreeArgs args
  | _, .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => False
  | _, .op (.inl ⟨.declared ⟨.inl _, _⟩, _⟩) args => SpliceFreeArgs args
  | _, .op (.inl ⟨.lambda _ _, _⟩) _ => False
  | _, .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => False
  | _, .op (.inl ⟨.substitute _ _, _⟩) _ => False
  | _, .op (.inr op) _ => nomatch op.key

def SpliceFreeArgs {H : Sorts} {d : ParametricDecode.Declarations H} {Γ : List (Ty H Empty)} :
    {ps : List (MetaArity (Sig (baseSchemes d) (emptyFrame d)))} →
    Args (Sig (baseSchemes d) (emptyFrame d)) ps Γ → Prop
  | _, .nil => True
  | _, .cons (bs := bs) body rest => bs = [] ∧ SpliceFreeTerm body ∧ SpliceFreeArgs rest
end

mutual
theorem spliceFree_firstOrder {H : Sorts} {d : ParametricDecode.Declarations H}
    {Γ : List (Ty H Empty)} {s : Ty H Empty} {t : Item (emptyFrame d) Γ s}
    (hSF : SpliceFreeTerm t) : FirstOrderTerm t := by
  match t with
  | .var _ => trivial
  | .op (.inl ⟨.collection _ _ _, _⟩) args => exact spliceFreeArgs_firstOrder hSF
  | .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => exact False.elim hSF
  | .op (.inl ⟨.declared ⟨.inl _, _⟩, _⟩) args => exact spliceFreeArgs_firstOrder hSF
  | .op (.inl ⟨.lambda _ _, _⟩) _ => exact False.elim hSF
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => exact False.elim hSF
  | .op (.inl ⟨.substitute _ _, _⟩) _ => exact False.elim hSF
  | .op (.inr op) _ => exact nomatch op.key
termination_by termSize t
decreasing_by all_goals (simp only [termSize]; omega)

theorem spliceFreeArgs_firstOrder {H : Sorts} {d : ParametricDecode.Declarations H}
    {Γ : List (Ty H Empty)} {ps : List (MetaArity (Sig (baseSchemes d) (emptyFrame d)))}
    {args : Args (Sig (baseSchemes d) (emptyFrame d)) ps Γ}
    (hSF : SpliceFreeArgs args) : FirstOrderArgs args := by
  match ps, args with
  | _, .nil => trivial
  | ([], _) :: _, .cons body rest =>
      exact ⟨rfl, spliceFree_firstOrder hSF.2.1, spliceFreeArgs_firstOrder hSF.2.2⟩
  | (_ :: _, _) :: _, .cons _ _ =>
      exact False.elim (List.cons_ne_nil _ _ hSF.1)
termination_by argsSize args
decreasing_by all_goals (simp only [argsSize]; omega)
end

private theorem collLit_ne_var {n : Nat} (k : CollType) (A : Tower.Tm n) (xs : List (Tower.Tm n))
    (i : Fin n) : collLit k A xs ≠ .var i := by
  cases xs <;> (intro h; cases h)

private theorem collLit_ne_foldl_const {n : Nat} (k : CollType) (A : Tower.Tm n)
    (xs : List (Tower.Tm n)) (c : DeclName) (ys : List (Tower.Tm n))
    (hNil : c ≠ collNilName k) (hCons : c ≠ collConsName k) :
    collLit k A xs ≠ ys.foldl Tm.app (.const c) := by
  intro h
  have hFE := congrArg (foldEntries k) h
  rw [foldEntries_collLit, foldEntries_foldl_const k c hNil hCons ys] at hFE
  cases hFE

private theorem collLit_inj_list {n : Nat} {k₁ k₂ : CollType} {A₁ A₂ : Tower.Tm n}
    {xs₁ xs₂ : List (Tower.Tm n)}
    (h : collLit k₁ A₁ xs₁ = collLit k₂ A₂ xs₂) :
    k₁ = k₂ ∧ xs₁ = xs₂ := by
  have hk : k₁ = k₂ := by
    by_contra hNe
    have hFE := congrArg (foldEntries k₁) h
    rw [foldEntries_collLit, foldEntries_wrongKind_collLit (Ne.symm hNe)] at hFE
    cases hFE
  subst hk
  have hFE := congrArg (foldEntries k₁) h
  rw [foldEntries_collLit, foldEntries_collLit] at hFE
  exact ⟨rfl, congrArg Prod.fst hFE⟩

-- Exact injectivity of `embedFold` on splice-free first-order terms whenever `N.ctorName` is
-- injective on declared constructors.
mutual
theorem embedFold_injective {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    (hCtorInj : Function.Injective N.ctorName)
    {Γ : List (Ty H Empty)} {s : Ty H Empty}
    {t₁ t₂ : Item (emptyFrame d) Γ s}
    (h₁ : SpliceFreeTerm t₁) (h₂ : SpliceFreeTerm t₂)
    (hEq : embedFold N t₁ = embedFold N t₂) : t₁ = t₂ := by
  match t₁, t₂ with
  | .var v₁, .var v₂ =>
      exact congrArg Term.var (embedFold_var_eq N hEq)
  | .var i, .op (.inl ⟨.collection k a _, _⟩) args =>
      exact False.elim (collLit_ne_var k _ _ _ hEq.symm)
  | .var i, .op (.inl ⟨.declared ⟨.inl c, argFn⟩, _⟩) args =>
      exact False.elim (foldl_app_const_ne_var _ _ _ hEq.symm)
  | .op (.inl ⟨.collection k a _, _⟩) args, .var i =>
      exact False.elim (collLit_ne_var k _ _ _ hEq)
  | .op (.inl ⟨.declared ⟨.inl c, argFn⟩, _⟩) args, .var i =>
      exact False.elim (foldl_app_const_ne_var _ _ _ hEq)
  | .op (.inl ⟨.collection k₁ a₁ ar₁, hS₁⟩) args₁, .op (.inl ⟨.collection k₂ a₂ ar₂, hS₂⟩) args₂ =>
      obtain ⟨rfl, hXs⟩ := collLit_inj_list hEq
      have hArEq : ar₁ = ar₂ := by
        have hL := congrArg List.length hXs
        have hL1 := embedFoldArgs_length N args₁
        have hL2 := embedFoldArgs_length N args₂
        change (embedFoldArgs N args₁).length = (List.replicate ar₁ (([] : List (Ty H Empty)), a₁)).length at hL1
        change (embedFoldArgs N args₂).length = (List.replicate ar₂ (([] : List (Ty H Empty)), a₂)).length at hL2
        rw [hL1, hL2] at hL
        simpa using hL
      have hAExpr : SortExpr.collection k₁ a₁.expr = SortExpr.collection k₁ a₂.expr :=
        congrArg Ty.expr (hS₁.trans hS₂.symm)
      injection hAExpr with _ hAE
      have hAEq : a₁ = a₂ := ty_ext hAE
      subst hArEq; subst hAEq
      have hArgs := embedFoldArgs_injective N hCtorInj h₁ h₂ hXs
      subst hArgs; rfl
  | .op (.inl ⟨.collection k a _, _⟩) _, .op (.inl ⟨.declared ⟨.inl c, argFn⟩, _⟩) _ =>
      exact False.elim (collLit_ne_foldl_const k _ _ _ _ (N.ctor_ne_nil ⟨c, argFn⟩ k)
        (N.ctor_ne_cons ⟨c, argFn⟩ k) hEq)
  | .op (.inl ⟨.declared ⟨.inl c, argFn⟩, _⟩) _, .op (.inl ⟨.collection k a _, _⟩) _ =>
      exact False.elim (collLit_ne_foldl_const k _ _ _ _ (N.ctor_ne_nil ⟨c, argFn⟩ k)
        (N.ctor_ne_cons ⟨c, argFn⟩ k) hEq.symm)
  | .op (.inl ⟨.declared ⟨.inl c₁, argFn₁⟩, hS₁⟩) args₁,
    .op (.inl ⟨.declared ⟨.inl c₂, argFn₂⟩, hS₂⟩) args₂ =>
      obtain ⟨hName, hXs⟩ := foldl_app_const_inj hEq
      have hOcc : (⟨c₁, argFn₁⟩ : Occurrence (baseSchemes d) Empty) = ⟨c₂, argFn₂⟩ :=
        hCtorInj hName
      cases hOcc
      have hArgs := embedFoldArgs_injective N hCtorInj h₁ h₂ hXs
      subst hArgs; rfl
  | .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _, _ => exact False.elim h₁
  | _, .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => exact False.elim h₂
  | .op (.inl ⟨.lambda _ _, _⟩) _, _ => exact False.elim h₁
  | _, .op (.inl ⟨.lambda _ _, _⟩) _ => exact False.elim h₂
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _, _ => exact False.elim h₁
  | _, .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => exact False.elim h₂
  | .op (.inl ⟨.substitute _ _, _⟩) _, _ => exact False.elim h₁
  | _, .op (.inl ⟨.substitute _ _, _⟩) _ => exact False.elim h₂
  | .op (.inr op) _, _ => exact nomatch op.key
  | _, .op (.inr op) _ => exact nomatch op.key
termination_by termSize t₁
decreasing_by all_goals (simp only [termSize]; omega)

theorem embedFoldArgs_injective {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    (hCtorInj : Function.Injective N.ctorName)
    {Γ : List (Ty H Empty)} {ps : List (MetaArity (Sig (baseSchemes d) (emptyFrame d)))}
    {args₁ args₂ : Args (Sig (baseSchemes d) (emptyFrame d)) ps Γ}
    (h₁ : SpliceFreeArgs args₁) (h₂ : SpliceFreeArgs args₂)
    (hEq : embedFoldArgs N args₁ = embedFoldArgs N args₂) : args₁ = args₂ := by
  match ps, args₁, args₂ with
  | _, .nil, .nil => rfl
  | ([], _) :: _, .cons b₁ r₁, .cons b₂ r₂ =>
      simp only [embedFoldArgs, abstract, List.cons.injEq] at hEq
      have hb := embedFold_injective N hCtorInj h₁.2.1 h₂.2.1 hEq.1
      have hr := embedFoldArgs_injective N hCtorInj h₁.2.2 h₂.2.2 hEq.2
      subst hb; subst hr; rfl
  | (_ :: _, _) :: _, .cons _ _, .cons _ _ =>
      exact False.elim (List.cons_ne_nil _ _ h₁.1)
termination_by argsSize args₁
decreasing_by all_goals (simp only [argsSize]; omega)
end

/-- **Target `Conv` reflection on splice-free constant-fiber terms:** two splice-free first-order
terms of the same sort are convertible in `DependentJudgments.rules e` iff they are syntactically
equal in `ParameterTerms`. -/
theorem embedFold_reflects_conv {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    (hCtorInj : Function.Injective N.ctorName)
    (e : DependentJudgments.Entry) {Γ : List (Ty H Empty)} {s : Ty H Empty}
    {t₁ t₂ : Item (emptyFrame d) Γ s}
    (h₁ : SpliceFreeTerm t₁) (h₂ : SpliceFreeTerm t₂) :
    Conv (DependentJudgments.rules e).headEq (embedFold N t₁) (embedFold N t₂)
      (DependentJudgments.rules e).computation ↔ t₁ = t₂ := by
  rw [embedFold_conv_iff N e (spliceFree_firstOrder h₁) (spliceFree_firstOrder h₂)]
  exact ⟨embedFold_injective N hCtorInj h₁ h₂, congrArg (embedFold N)⟩

/-- **Separating control for collection splices:** in `ParameterTerms`, `literal k a [x, y]` and
`splice k a [x] (literal k a [y])` are syntactically distinct terms (different outer operators),
whereas under the live `DependentConstructorNames` fold embedding `embedFold N`, both denote the
exact same `collCons k A (embedFold N x) (collCons k A (embedFold N y) (collNil k A))`. This
explains why backward reflection onto literal-only `FamilyFormation` requests requires splice-free
conclusions while the live `collNil`/`collCons` fold automatically identifies spliced and literal
spellings of the same collection. -/
theorem splice_literal_separation {H : Sorts} {V : Type} {cs : Schemes H Constructor}
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
    (N : ConstantFiberFoldNames H V cs B) {Γ : List (Ty H V)} (k : CollType) (a : Ty H V)
    (x y : Item B Γ a) :
    splice k a [x] (literal k a [y]) ≠ literal k a [x, y] ∧
    embedFold N (splice k a [x] (literal k a [y])) = embedFold N (literal k a [x, y]) := by
  constructor
  · intro h
    cases h
  · rw [embedFold_splice, embedFold_literal, embedFold_literal]
    rfl

/-! ### Request translation, pattern matching, and internal `CallReturn.LocalTransfer` equivalence -/

/-- A call uses a declared judgment (`.inl i`, not a built-in `.inr claim`) with splice-free
first-order arguments. -/
def DeclaredOnlyCall {H : Sorts} {d : ParametricDecode.Declarations H} {Γ : List (Ty H Empty)}
    (j : JudgmentAt (arities d Empty) (emptyFrame d) Γ) : Prop :=
  (∃ i : Fin d.judgments.length, j.head.index = .inl i) ∧ SpliceFreeArgs j.arguments

/-- A `FamilyFormation.Request d (emptyFrame d)` whose assumptions and conclusion are declared-only
splice-free first-order calls and whose ambient context carries `allowed` first-order sorts. -/
def DeclaredOnly (allowed : CollType → Prop) {H : Sorts} (d : ParametricDecode.Declarations H)
    (q : FamilyFormation.Request d (emptyFrame d)) : Prop :=
  (∀ h ∈ q.hypotheses, DeclaredOnlyCall h) ∧
  (DeclaredOnlyCall q.conclusion ∧ (∀ s ∈ q.context, FirstOrderSort allowed s))

/-- Field sorts of a declared monomorphic judgment `j`. -/
def judgmentFieldSorts {H : Sorts} {d : ParametricDecode.Declarations H}
    (j : Fin d.judgments.length)
    (argFn : Parameter ((relations d).entry (.inl j)).names → Ty H Empty) : List (Ty H Empty) :=
  (arities d Empty ⟨.inl j, argFn⟩).map Prod.snd

/-- Purely structural alignment of judgment declarations between `d` and `L`. -/
structure JudgmentAligned (allowed : CollType → Prop) {H : Sorts}
    (d : ParametricDecode.Declarations H)
    (L : DJLanguage) (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)) : Prop where
  judgments_len : L.judgments.length = d.judgments.length
  judgment_mono : ∀ j : Fin d.judgments.length, (d.judgments.get j).names = []
  judgment_fields_fo : ∀ (j : Fin d.judgments.length)
      (argFn : Parameter ((relations d).entry (.inl j)).names → Ty H Empty) (s : Ty H Empty),
    s ∈ judgmentFieldSorts j argFn → FirstOrderSort allowed s
  judgment_count : ∀ (j : Fin d.judgments.length)
      (argFn : Parameter ((relations d).entry (.inl j)).names → Ty H Empty),
    (L.judgments.get ⟨j.val, judgments_len.symm ▸ j.isLt⟩).count =
      (judgmentFieldSorts j argFn).reverse.length
  judgment_telescope : ∀ (j : Fin d.judgments.length)
      (argFn : Parameter ((relations d).entry (.inl j)).names → Ty H Empty),
    HEq (L.judgments.get ⟨j.val, judgments_len.symm ▸ j.isLt⟩).telescope
      (ClosedOperators.typeContext (cfFoldTypes N) (judgmentFieldSorts j argFn).reverse)

/-- Explicit function translating a declared-only `JudgmentAt` into `DependentJudgments.Call`. -/
def translateCall {allowed : CollType → Prop} {H : Sorts} {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hJ : JudgmentAligned allowed d L N) {Γ : List (Ty H Empty)} :
    (j : JudgmentAt (arities d Empty) (emptyFrame d) Γ) →
    DeclaredOnlyCall j → Call L.judgments Γ.length
  | ⟨⟨.inl idx, argFn⟩, args⟩, _ =>
      let idx' : Fin L.judgments.length := ⟨idx.val, hJ.judgments_len.symm ▸ idx.isLt⟩
      let hLen : (embedFoldArgs N args).length = (L.judgments.get idx').count := by
        rw [embedFoldArgs_length, hJ.judgment_count idx argFn, List.length_reverse,
          judgmentFieldSorts, List.length_map]
      Call.mk idx' (argsToAssignment (embedFoldArgs N args) hLen)
  | ⟨⟨.inr _, _⟩, _⟩, hDecl =>
      False.elim (by obtain ⟨⟨i, hi⟩, _⟩ := hDecl; cases hi)

theorem translateCall_forward {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hJ : JudgmentAligned allowed d L N) {Γ : List (Ty H Empty)}
    (j : JudgmentAt (arities d Empty) (emptyFrame d) Γ) (hDecl : DeclaredOnlyCall j) :
    DependentJudgments.forward (translateCall hJ j hDecl).values = embedFoldArgs N j.arguments := by
  rcases j with ⟨⟨idx, argFn⟩, args⟩
  cases idx with
  | inl idx =>
      simp only [translateCall]
      exact forward_argsToAssignment (embedFoldArgs N args) _
  | inr _ => exact False.elim (by obtain ⟨⟨i, hi⟩, _⟩ := hDecl; cases hi)

theorem translateCall_index {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hJ : JudgmentAligned allowed d L N) {Γ : List (Ty H Empty)}
    (j : JudgmentAt (arities d Empty) (emptyFrame d) Γ) (hDecl : DeclaredOnlyCall j)
    {idx : Fin d.judgments.length} (hIdx : j.head.index = .inl idx) :
    (translateCall hJ j hDecl).index = ⟨idx.val, hJ.judgments_len.symm ▸ idx.isLt⟩ := by
  rcases j with ⟨⟨idx', argFn⟩, args⟩
  cases idx' with
  | inl idx' =>
      simp only at hIdx
      injection hIdx with hEq
      subst hEq; rfl
  | inr _ => cases hIdx

/-- Explicit function translating a list of declared-only hypotheses. -/
def translateFacts {allowed : CollType → Prop} {H : Sorts} {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hJ : JudgmentAligned allowed d L N) {Γ : List (Ty H Empty)} :
    (hs : List (JudgmentAt (arities d Empty) (emptyFrame d) Γ)) →
    (∀ h ∈ hs, DeclaredOnlyCall h) → List (Call L.judgments Γ.length)
  | [], _ => []
  | h :: hs, hAll =>
      translateCall hJ h (hAll h List.mem_cons_self) ::
        translateFacts hJ hs (fun x hx => hAll x (List.mem_cons_of_mem _ hx))

theorem translateFacts_length {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hJ : JudgmentAligned allowed d L N) {Γ : List (Ty H Empty)}
    (hs : List (JudgmentAt (arities d Empty) (emptyFrame d) Γ))
    (hAll : ∀ h ∈ hs, DeclaredOnlyCall h) :
    (translateFacts hJ hs hAll).length = hs.length := by
  induction hs with
  | nil => rfl
  | cons _ _ ih => simp [translateFacts, ih]

theorem translateFacts_get {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hJ : JudgmentAligned allowed d L N) {Γ : List (Ty H Empty)}
    (hs : List (JudgmentAt (arities d Empty) (emptyFrame d) Γ))
    (hAll : ∀ h ∈ hs, DeclaredOnlyCall h) (i : Fin hs.length) :
    (translateFacts hJ hs hAll).get ⟨i.val, by rw [translateFacts_length]; exact i.isLt⟩ =
      translateCall hJ (hs.get i) (hAll _ (List.get_mem hs i)) := by
  induction hs with
  | nil => exact nomatch i
  | cons h rest ih =>
      refine Fin.cases rfl (fun j => ?_) i
      exact ih (fun x hx => hAll x (List.mem_cons_of_mem _ hx)) j

/-- **Explicit total request translator:** maps any declared-only `FamilyFormation.Request` directly
to `DependentJudgments.Request L.judgments`. -/
def translateRequest {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hJ : JudgmentAligned allowed d L N)
    (q : FamilyFormation.Request d (emptyFrame d)) (hDecl : DeclaredOnly allowed d q) :
    Request L.judgments :=
  ⟨q.context.length, embedFoldCtx N q.context,
   translateFacts hJ q.hypotheses hDecl.1,
   translateCall hJ q.conclusion hDecl.2.1⟩

/-- `translateCall` is injective on declared-only splice-free calls! -/
theorem translateCall_injective {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hJ : JudgmentAligned allowed d L N) (hCtorInj : Function.Injective N.ctorName)
    {Γ : List (Ty H Empty)}
    {j₁ j₂ : JudgmentAt (arities d Empty) (emptyFrame d) Γ}
    (h₁ : DeclaredOnlyCall j₁) (h₂ : DeclaredOnlyCall j₂)
    (hEq : translateCall hJ j₁ h₁ = translateCall hJ j₂ h₂) : j₁ = j₂ := by
  rcases j₁ with ⟨⟨idx₁, argFn₁⟩, args₁⟩
  rcases j₂ with ⟨⟨idx₂, argFn₂⟩, args₂⟩
  obtain ⟨⟨i₁, hi₁⟩, hSF₁⟩ := h₁
  obtain ⟨⟨i₂, hi₂⟩, hSF₂⟩ := h₂
  cases hi₁; cases hi₂
  have hIdxEq : i₁ = i₂ := by
    have hI := congrArg Call.index hEq
    rw [translateCall_index hJ _ ⟨⟨i₁, rfl⟩, hSF₁⟩ rfl,
      translateCall_index hJ _ ⟨⟨i₂, rfl⟩, hSF₂⟩ rfl] at hI
    exact Fin.ext (by simpa using congrArg Fin.val hI)
  subst hIdxEq
  have hArgFnEq : argFn₁ = argFn₂ := by
    funext ⟨nm, hMem⟩
    have hEmp : ((relations d).entry (.inl i₁)).names = [] := hJ.judgment_mono i₁
    rw [hEmp] at hMem
    cases hMem
  subst hArgFnEq
  have hFwdEq : embedFoldArgs N args₁ = embedFoldArgs N args₂ := by
    have hF := congrArg (fun c => DependentJudgments.forward c.values) hEq
    exact (translateCall_forward hJ _ _).symm.trans (hF.trans (translateCall_forward hJ _ _))
  have hArgsEq := embedFoldArgs_injective N hCtorInj hSF₁ hSF₂ hFwdEq
  subst hArgsEq
  rfl

/-- Every `translateCall` of a declared-only call in a first-order context has `Valid`
requirements in `L.entry`. -/
theorem translateCall_requirements_valid {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hReg : RegisteredConstantFiber allowed d L N) (hJ : JudgmentAligned allowed d L N)
    (hFormed : DependentJudgments.Formed L)
    {Γ : List (Ty H Empty)} (hCtxFO : ∀ s ∈ Γ, FirstOrderSort allowed s)
    (j : JudgmentAt (arities d Empty) (emptyFrame d) Γ) (hDecl : DeclaredOnlyCall j) :
    Valid L.entry ((translateCall hJ j hDecl).requirements (embedFoldCtx N Γ)) := by
  rw [Call.requirements, DependentJudgments.slots_iff]
  refine ⟨embedFoldCtx_formed hReg hFormed Γ hCtxFO, ?_⟩
  rcases j with ⟨⟨idx, argFn⟩, args⟩
  obtain ⟨⟨i, hi⟩, hSF⟩ := hDecl
  cases hi
  have hIdx := translateCall_index hJ ⟨⟨.inl i, argFn⟩, args⟩ ⟨⟨i, rfl⟩, hSF⟩ rfl
  have hCnt := hJ.judgment_count i argFn
  have hTel := hJ.judgment_telescope i argFn
  have hPsFO : ∀ p ∈ arities d Empty ⟨.inl i, argFn⟩, FirstOrderSort allowed p.2 :=
    fun p hp => hJ.judgment_fields_fo i argFn p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hAll := embedFoldArgs_typing hReg hFormed hPsFO (spliceFreeArgs_firstOrder hSF)
  have hFwd := translateCall_forward hJ ⟨⟨.inl i, argFn⟩, args⟩ ⟨⟨i, rfl⟩, hSF⟩
  have hArgsLen : (embedFoldArgs N args).length = (arities d Empty ⟨.inl i, argFn⟩).length :=
    embedFoldArgs_length N args
  intro slot
  have hAux : ∀ {m : Nat} {Δ : Tower.Ctx m} (σ : DependentJudgments.Assignment m Γ.length)
      (hM : m = (judgmentFieldSorts i argFn).reverse.length)
      (hD : HEq Δ (ClosedOperators.typeContext (cfFoldTypes N) (judgmentFieldSorts i argFn).reverse))
      (hF : DependentJudgments.forward σ = embedFoldArgs N args) (sl : Fin m),
      FormationSensitive.Typing (DependentJudgments.rules L.entry) (embedFoldCtx N Γ) (σ sl)
        (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst σ (Δ.lookup sl)) := by
    intro m Δ σ hM hD hF sl
    subst hM
    cases eq_of_heq hD
    rw [typeContext_reverse_lookup N (judgmentFieldSorts i argFn) sl, subst_liftClosed_eq]
    have hSlLt : sl.rev.val < (arities d Empty ⟨.inl i, argFn⟩).length := by
      have := sl.rev.isLt
      simp only [List.length_reverse, judgmentFieldSorts, List.length_map] at this
      exact this
    have hT := hAll ⟨sl.rev.val, hSlLt⟩
    have hValEq : σ sl = (embedFoldArgs N args).get ⟨sl.rev.val, by rw [hArgsLen]; exact hSlLt⟩ := by
      have hGet := congrArg (fun xs => xs[sl.rev.val]?) hF
      simp only [DependentJudgments.forward, List.getElem?_ofFn, sl.rev.isLt, dite_true] at hGet
      rw [List.getElem?_eq_getElem (by rw [hArgsLen]; exact hSlLt)] at hGet
      have hFinEq : (⟨sl.rev.val, sl.rev.isLt⟩ : Fin (judgmentFieldSorts i argFn).reverse.length).rev = sl :=
        Fin.rev_rev sl
      rw [hFinEq] at hGet
      exact Option.some.inj hGet
    rw [hValEq]
    simpa [judgmentFieldSorts, List.get_eq_getElem] using hT
  have hCnt' : (L.judgments.get (translateCall hJ ⟨⟨.inl i, argFn⟩, args⟩ ⟨⟨i, rfl⟩, hSF⟩).index).count =
      (judgmentFieldSorts i argFn).reverse.length := by
    rw [hIdx]; exact hCnt
  have hTel' : HEq (L.judgments.get (translateCall hJ ⟨⟨.inl i, argFn⟩, args⟩ ⟨⟨i, rfl⟩, hSF⟩).index).telescope
      (ClosedOperators.typeContext (cfFoldTypes N) (judgmentFieldSorts i argFn).reverse) := by
    rw [hIdx]; exact hTel
  exact hAux _ hCnt' hTel' hFwd slot

/-! ### Pattern embedding, substitution commutation, and conclusion-determined structural matching -/

/-- Iterated `liftSub` across a local binder list `Γ` over ambient context `Ω` (definitionally
aligned with `embedFoldCtx N (Γ ++ Ω)` and `HypotheticalPremise` contexts `Γ ++ []` without index casts!). -/
def liftSubFor {H : Sorts} {m : Nat} (Ω : List (Ty H Empty))
    (σ : DependentJudgments.Assignment m Ω.length) :
    (Γ : List (Ty H Empty)) → DependentJudgments.Assignment (m + (Γ ++ []).length) (Γ ++ Ω).length
  | [] => σ
  | _ :: Γ => liftSub (liftSubFor Ω σ Γ)

private theorem liftSubFor_inner {H : Sorts} {m : Nat} (Ω : List (Ty H Empty))
    (σ : DependentJudgments.Assignment m Ω.length) :
    ∀ (Γ : List (Ty H Empty)) (j : Fin (Γ ++ []).length),
      liftSubFor Ω σ Γ ⟨j.val, by omega⟩ = .var ⟨j.val, by have := j.isLt; simp at this ⊢; omega⟩
  | [], j => nomatch j
  | _ :: Γ, j => by
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro j'
        have hLt : j'.val < (Γ ++ []).length := by have := j'.isLt; simp at this ⊢; omega
        have ih := liftSubFor_inner Ω σ Γ ⟨j'.val, hLt⟩
        change Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename wk
          (liftSubFor Ω σ Γ ⟨j'.val, by omega⟩) = .var ⟨j'.val + 1, by simp at hLt ⊢; omega⟩
        rw [ih]; rfl

private theorem liftSubFor_outer {H : Sorts} {m : Nat} (Ω : List (Ty H Empty))
    (σ : DependentJudgments.Assignment m Ω.length) :
    ∀ (Γ : List (Ty H Empty)) (i : Fin m),
      liftSubFor Ω σ Γ ⟨(Γ ++ []).length + i.val, by omega⟩ =
        Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename
          (fun x : Fin Ω.length => ⟨Γ.length + x.val, by simp⟩) (σ i)
  | [], i => by
      simp only [liftSubFor, List.nil_append, List.length_nil, Nat.zero_add]
      have hId : (fun x : Fin Ω.length => (⟨x.val, x.isLt⟩ : Fin Ω.length)) = idRen := funext fun _ => rfl
      rw [hId, Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename_id]
      rfl
  | _ :: Γ, i => by
      have ih := liftSubFor_outer Ω σ Γ i
      have hIdx : (⟨((Γ ++ []).length + 1) + i.val, by omega⟩ : Fin (m + (Γ ++ []).length + 1)) =
          (⟨(Γ ++ []).length + i.val, by omega⟩ : Fin (m + (Γ ++ []).length)).succ := by
        apply Fin.ext; simp; omega
      change liftSub (liftSubFor Ω σ Γ) ⟨((Γ ++ []).length + 1) + i.val, by omega⟩ = _
      rw [hIdx, liftSub_succ, ih,
        Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename_comp]
      congr 1
      funext x
      apply Fin.ext
      simp only [wk, Fin.val_succ, List.length_cons]
      omega

private theorem rename_collLit {m n : Nat} (ρ : Ren m n) (k : CollType) (A : Tower.Tm m)
    (xs : List (Tower.Tm m)) :
    Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename ρ (collLit k A xs) =
      collLit k (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename ρ A)
        (xs.map (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename ρ)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename ρ
        (collCons k A x (collLit k A xs)) = _
      simp only [collCons, Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename,
        ih, List.map_cons]
      rfl

private theorem rename_foldSpliceList {m n : Nat} (ρ : Ren m n) (k : CollType) (A : Tower.Tm m)
    (xs : List (Tower.Tm m)) :
    Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename ρ (foldSpliceList k A xs) =
      foldSpliceList k (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename ρ A)
        (xs.map (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename ρ)) := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
      have ih := rename_foldSpliceList ρ k A (y :: rest)
      simp only [foldSpliceList, collCons, List.map_cons,
        Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename] at ih ⊢
      rw [ih]

private theorem rename_foldl_app {m n : Nat} (ρ : Ren m n) (hd : Tower.Tm m)
    (xs : List (Tower.Tm m)) :
    Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename ρ (xs.foldl Tm.app hd) =
      (xs.map (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename ρ)).foldl
        Tm.app (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename ρ hd) := by
  induction xs generalizing hd with
  | nil => rfl
  | cons x xs ih => exact ih (.app hd x)

private theorem varIdx_weakenVar {S : Binding.Signature} (bs Ω : List S.Srt) {s : S.Srt}
    (v : Binding.Var Ω s) :
    varIdx (S := S) (Binding.weakenVar bs v) =
      ⟨bs.length + (varIdx (S := S) v).val, by simp⟩ := by
  induction bs with
  | nil => apply Fin.ext; simp [Binding.weakenVar]
  | cons _ bs ih =>
      apply Fin.ext
      simp only [Binding.weakenVar, varIdx, Fin.val_succ, List.length_cons]
      have := congrArg Fin.val ih
      simp only at this
      omega

private theorem rename_liftClosed_eq {m n : Nat} (ρ : Ren m n) (t : Tower.Tm 0) :
    Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename ρ (liftClosed (n := m) t) =
      liftClosed (n := n) t := by
  simp only [liftClosed, Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename_comp]
  exact congrArg
    (fun r => Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename r t)
    (funext fun i => nomatch i)

mutual
private theorem embedFold_rename_weaken {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    {bs Ω : List (Ty H Empty)} {s : Ty H Empty} (t : Item (emptyFrame d) Ω s)
    (hFO : FirstOrderTerm t) :
    embedFold N (Binding.rename (S := Sig (baseSchemes d) (emptyFrame d))
      (fun _ v => Binding.weakenVar bs v) t) =
      Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename
        (fun x : Fin Ω.length => ⟨bs.length + x.val, by simp⟩) (embedFold N t) := by
  match t with
  | .var v =>
      simp only [Binding.rename, embedFold,
        Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename, Tm.var.injEq]
      exact varIdx_weakenVar (S := Sig (baseSchemes d) (emptyFrame d)) bs Ω v
  | .op (.inl ⟨.collection k a _, _⟩) args =>
      have hA := embedFoldArgs_rename_weaken N (bs := bs) args hFO
      simp only [Binding.rename, embedFold, hA, rename_collLit, rename_liftClosed_eq]
  | .op (.inl ⟨.declared ⟨.inr p, argFn⟩, _⟩) args =>
      have hA := embedFoldArgs_rename_weaken N (bs := bs) args hFO
      simp only [Binding.rename, embedFold, hA, rename_foldSpliceList, rename_liftClosed_eq]
  | .op (.inl ⟨.declared ⟨.inl c, argFn⟩, _⟩) args =>
      have hA := embedFoldArgs_rename_weaken N (bs := bs) args hFO
      simp only [Binding.rename, embedFold, hA, rename_foldl_app,
        Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename]
  | .op (.inl ⟨.lambda _ _, _⟩) _ => exact False.elim hFO
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => exact False.elim hFO
  | .op (.inl ⟨.substitute _ _, _⟩) _ => exact False.elim hFO
  | .op (.inr op) _ => exact nomatch op.key
termination_by termSize t
decreasing_by all_goals (simp only [termSize]; omega)

private theorem embedFoldArgs_rename_weaken {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    {bs Ω : List (Ty H Empty)} {ps : List (MetaArity (Sig (baseSchemes d) (emptyFrame d)))}
    (args : Args (Sig (baseSchemes d) (emptyFrame d)) ps Ω) (hFO : FirstOrderArgs args) :
    embedFoldArgs N (Binding.renameArgs (S := Sig (baseSchemes d) (emptyFrame d))
      (fun _ v => Binding.weakenVar bs v) args) =
      (embedFoldArgs N args).map
        (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename
          (fun x : Fin Ω.length => ⟨bs.length + x.val, by simp⟩)) := by
  match ps, args with
  | _, .nil => rfl
  | ([], _) :: _, .cons body rest =>
      have hB := embedFold_rename_weaken N (bs := bs) body hFO.2.1
      have hR := embedFoldArgs_rename_weaken N (bs := bs) rest hFO.2.2
      simp only [Binding.renameArgs, embedFoldArgs, abstract, List.map_cons] at hB hR ⊢
      exact congrArg₂ List.cons hB hR
  | (_ :: _, _) :: _, .cons _ _ => exact False.elim (List.cons_ne_nil _ _ hFO.1)
termination_by argsSize args
decreasing_by all_goals (simp only [argsSize]; omega)
end

/-- First-order formal frame: `m` schematic parameters with no local dependency binders. -/
abbrev FormalFrame {H : Sorts} (d : ParametricDecode.Declarations H) (m : Nat)
    (paramSorts : Fin m → Ty H Empty) :
    Frame (Constructor.signature (CollectionSplices.extend (baseSchemes d)) Empty) :=
  ⟨Fin m, fun j => ([], paramSorts j)⟩

-- Splice-free first-order schematic pattern over a `FormalFrame d m paramSorts`.
mutual
def SpliceFreePattern {H : Sorts} {d : ParametricDecode.Declarations H} {m : Nat}
    {paramSorts : Fin m → Ty H Empty} {Γ : List (Ty H Empty)} :
    {s : Ty H Empty} → Item (FormalFrame d m paramSorts) Γ s → Prop
  | _, .var _ => True
  | _, .op (.inl ⟨.collection _ _ _, _⟩) args => SpliceFreePatternArgs args
  | _, .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => False
  | _, .op (.inl ⟨.declared ⟨.inl _, _⟩, _⟩) args => SpliceFreePatternArgs args
  | _, .op (.inl ⟨.lambda _ _, _⟩) _ => False
  | _, .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => False
  | _, .op (.inl ⟨.substitute _ _, _⟩) _ => False
  | _, .op (.inr _) _ => True

def SpliceFreePatternArgs {H : Sorts} {d : ParametricDecode.Declarations H} {m : Nat}
    {paramSorts : Fin m → Ty H Empty} {Γ : List (Ty H Empty)} :
    {ps : List (MetaArity (Sig (baseSchemes d) (FormalFrame d m paramSorts)))} →
    Args (Sig (baseSchemes d) (FormalFrame d m paramSorts)) ps Γ → Prop
  | _, .nil => True
  | _, .cons (bs := bs) body rest => bs = [] ∧ SpliceFreePattern body ∧ SpliceFreePatternArgs rest
end

/-- Wrap `k` outer lambdas around a `Tower.Tm (n + k)` (definitionally identity at `k = 0`). -/
def lamN {n : Nat} : (k : Nat) → Tower.Tm (n + k) → Tower.Tm n
  | 0, t => t
  | k + 1, t => lamN k (.lam t)

-- Embed a schematic pattern in scope `Γ` over `m` formal parameters directly into
-- `Tower.Tm (m + Γ.length)`: inner binders occupy `0 .. Γ.length - 1`, and formal parameter `j`
-- occupies `Γ.length + j.rev` (matching `DependentRequests.parameters` telescope order).
mutual
def embedPattern {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    {m : Nat} {paramSorts : Fin m → Ty H Empty} {Γ : List (Ty H Empty)} :
    {s : Ty H Empty} → Item (FormalFrame d m paramSorts) Γ s → Tower.Tm (m + Γ.length)
  | _, .var v =>
      .var ⟨(varIdx (S := Sig (baseSchemes d) (FormalFrame d m paramSorts)) (Γ := Γ) v).val,
        by have := (varIdx (S := Sig (baseSchemes d) (FormalFrame d m paramSorts)) (Γ := Γ) v).isLt; omega⟩
  | _, .op (.inl ⟨.collection k a _, _⟩) args =>
      collLit k (liftClosed (cfFoldTypes N a)) (embedPatternArgs N args)
  | _, .op (.inl ⟨.declared ⟨.inr p, argFn⟩, _⟩) args =>
      foldSpliceList p.kind (liftClosed (cfFoldTypes N (spliceElem argFn))) (embedPatternArgs N args)
  | _, .op (.inl ⟨.declared ⟨.inl c, argFn⟩, _⟩) args =>
      (embedPatternArgs N args).foldl Tm.app (.const (N.ctorName ⟨c, argFn⟩))
  | _, .op (.inl ⟨.lambda _ _, _⟩) (.cons body .nil) =>
      .lam (embedPattern N body)
  | _, .op (.inl ⟨.multiLambda u v k, _⟩) args =>
      (embedPatternArgs N args).foldl Tm.app (.const (N.structName (.multiLambda u v k)))
  | _, .op (.inl ⟨.substitute u v, _⟩) args =>
      (embedPatternArgs N args).foldl Tm.app (.const (N.structName (.substitute u v)))
  | _, .op (.inr op) _ =>
      .var ⟨Γ.length + op.key.rev.val, by have := op.key.rev.isLt; omega⟩

def embedPatternArgs {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    {m : Nat} {paramSorts : Fin m → Ty H Empty} {Γ : List (Ty H Empty)} :
    {ps : List (MetaArity (Sig (baseSchemes d) (FormalFrame d m paramSorts)))} →
    Args (Sig (baseSchemes d) (FormalFrame d m paramSorts)) ps Γ → List (Tower.Tm (m + Γ.length))
  | _, .nil => []
  | _, .cons (bs := bs) body rest =>
      have hLen : m + (bs ++ Γ).length = (m + Γ.length) + bs.length := by simp; omega
      lamN bs.length (hLen ▸ embedPattern N body) :: embedPatternArgs N rest
end

theorem embedPatternArgs_length {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    {m : Nat} {paramSorts : Fin m → Ty H Empty} {Γ : List (Ty H Empty)} :
    {ps : List (MetaArity (Sig (baseSchemes d) (FormalFrame d m paramSorts)))} →
    (args : Args (Sig (baseSchemes d) (FormalFrame d m paramSorts)) ps Γ) →
    (embedPatternArgs N args).length = ps.length
  | _, .nil => rfl
  | _, .cons _ rest => by simp [embedPatternArgs, embedPatternArgs_length N rest]

/-- Embed a schematic `FormalFrame` open assignment `θ` into a `DependentJudgments.Assignment`. -/
def embedTheta {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    {m : Nat} {paramSorts : Fin m → Ty H Empty} {Ω : List (Ty H Empty)}
    (θ : OpenAssignment (FormalFrame d m paramSorts).arity (emptyFrame d).arity Ω) :
    DependentJudgments.Assignment m Ω.length :=
  fun i => embedFold N (θ i.rev)

private theorem subst_foldl_app {m n : Nat} (σ : Sub Tower.Head m n) (hd : Tower.Tm m)
    (xs : List (Tower.Tm m)) :
    Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst σ (xs.foldl Tm.app hd) =
      (xs.map (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst σ)).foldl
        Tm.app (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst σ hd) := by
  induction xs generalizing hd with
  | nil => rfl
  | cons x xs ih => exact ih (.app hd x)

private def weakenVarRight {S : Binding.Signature} (Ω : List S.Srt) :
    {Γ : List S.Srt} → {s : S.Srt} → Binding.Var (Γ ++ []) s → Binding.Var (Γ ++ Ω) s
  | [], _, v => nomatch v
  | _ :: _, _, .zero => .zero
  | _ :: _, _, .succ v => .succ (weakenVarRight Ω v)

private theorem liftSub_empty_var {H : Sorts} {d : ParametricDecode.Declarations H}
    (Γ Ω : List (Ty H Empty)) {s : Ty H Empty}
    (v : Binding.Var (Γ ++ []) s) :
    Binding.liftSub (S := Sig (baseSchemes d) (emptyFrame d))
      (GuardedPremises.empty (emptyFrame d) (Δ := Ω)) Γ s v =
      .var (weakenVarRight (S := Sig (baseSchemes d) (emptyFrame d)) Ω v) := by
  induction Γ with
  | nil => exact nomatch v
  | cons _ Γ ih =>
      cases v with
      | zero => rfl
      | succ v =>
          change Binding.weaken (S := Sig (baseSchemes d) (emptyFrame d))
            (Binding.liftSub (S := Sig (baseSchemes d) (emptyFrame d))
              (GuardedPremises.empty (emptyFrame d) (Δ := Ω)) Γ s v) = _
          rw [ih]; rfl

private theorem varIdx_weakenVarRight {S : Binding.Signature} (Γ Ω : List S.Srt) {s : S.Srt}
    (v : Binding.Var (Γ ++ []) s) :
    (varIdx (S := S) (Γ := Γ ++ Ω) (weakenVarRight Ω v)).val =
      (varIdx (S := S) (Γ := Γ ++ []) v).val := by
  induction Γ with
  | nil => exact nomatch v
  | cons _ Γ ih =>
      cases v with
      | zero => rfl
      | succ v => simp only [weakenVarRight, varIdx, Fin.val_succ, ih]

private theorem bind_joinSub_nil_liftCaller {H : Sorts} {d : ParametricDecode.Declarations H}
    {Γ Ω : List (Ty H Empty)} {s : Ty H Empty} (t : Item (emptyFrame d) Ω s) :
    Binding.bind (S := Sig (baseSchemes d) (emptyFrame d))
      (Binding.ContextualAssignment.joinSub
        (Binding.argsToSub (S := Sig (baseSchemes d) (emptyFrame d)) (bs := []) .nil)
        (GuardedPremises.liftCaller (cs := constructors d) Γ (GuardedPremises.unit (emptyFrame d)))) t =
    Binding.rename (S := Sig (baseSchemes d) (emptyFrame d))
      (fun _ v => Binding.weakenVar Γ v) t := by
  rw [← Binding.bind_var_eq_rename]
  congr 1

-- Arbitrary variable renaming preserves and reflects `SpliceFreeTerm` / `SpliceFreeArgs`.
mutual
private theorem rename_spliceFree_iff {H : Sorts} {d : ParametricDecode.Declarations H}
    {Ω Δ : List (Ty H Empty)} (ρ : ∀ s, Binding.Var Ω s → Binding.Var Δ s)
    {s : Ty H Empty} (u : Item (emptyFrame d) Ω s) :
    SpliceFreeTerm (Binding.rename (S := Sig (baseSchemes d) (emptyFrame d)) ρ u) ↔
      SpliceFreeTerm u := by
  match u with
  | .var _ => exact Iff.rfl
  | .op (.inl ⟨.collection _ _ _, _⟩) args => exact renameArgs_spliceFree_iff ρ args
  | .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => exact Iff.rfl
  | .op (.inl ⟨.declared ⟨.inl _, _⟩, _⟩) args => exact renameArgs_spliceFree_iff ρ args
  | .op (.inl ⟨.lambda _ _, _⟩) _ => exact Iff.rfl
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => exact Iff.rfl
  | .op (.inl ⟨.substitute _ _, _⟩) _ => exact Iff.rfl
  | .op (.inr op) _ => exact nomatch op.key
termination_by termSize u
decreasing_by all_goals (simp only [termSize]; omega)

private theorem renameArgs_spliceFree_iff {H : Sorts} {d : ParametricDecode.Declarations H}
    {Ω Δ : List (Ty H Empty)} (ρ : ∀ s, Binding.Var Ω s → Binding.Var Δ s)
    {ps : List (MetaArity (Sig (baseSchemes d) (emptyFrame d)))}
    (us : Args (Sig (baseSchemes d) (emptyFrame d)) ps Ω) :
    SpliceFreeArgs (Binding.renameArgs (S := Sig (baseSchemes d) (emptyFrame d)) ρ us) ↔
      SpliceFreeArgs us := by
  match ps, us with
  | _, .nil => exact Iff.rfl
  | ([], _) :: _, .cons b r =>
      have hB := rename_spliceFree_iff ρ b
      have hR := renameArgs_spliceFree_iff ρ r
      constructor
      · intro h; exact ⟨rfl, hB.mp h.2.1, hR.mp h.2.2⟩
      · intro h; exact ⟨rfl, hB.mpr h.2.1, hR.mpr h.2.2⟩
  | (_ :: _, _) :: _, .cons _ _ =>
      constructor
      · intro h; exact False.elim (List.cons_ne_nil _ _ h.1)
      · intro h; exact False.elim (List.cons_ne_nil _ _ h.1)
termination_by argsSize us
decreasing_by all_goals (simp only [argsSize]; omega)
end

-- Arbitrary variable renaming preserves `SpliceFreePattern` / `SpliceFreePatternArgs`.
mutual
private theorem rename_spliceFreePattern {H : Sorts} {d : ParametricDecode.Declarations H}
    {m : Nat} {paramSorts : Fin m → Ty H Empty}
    {Γ Δ : List (Ty H Empty)} (ρ : ∀ s, Binding.Var Γ s → Binding.Var Δ s)
    {s : Ty H Empty} (p : Item (FormalFrame d m paramSorts) Γ s) (hSF : SpliceFreePattern p) :
    SpliceFreePattern (Binding.rename (S := Sig (baseSchemes d) (FormalFrame d m paramSorts)) ρ p) := by
  match p with
  | .var _ => trivial
  | .op (.inl ⟨.collection _ _ _, _⟩) args => exact renameArgs_spliceFreePattern ρ args hSF
  | .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => exact False.elim hSF
  | .op (.inl ⟨.declared ⟨.inl _, _⟩, _⟩) args => exact renameArgs_spliceFreePattern ρ args hSF
  | .op (.inl ⟨.lambda _ _, _⟩) _ => exact False.elim hSF
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => exact False.elim hSF
  | .op (.inl ⟨.substitute _ _, _⟩) _ => exact False.elim hSF
  | .op (.inr _) _ => trivial
termination_by termSize p
decreasing_by all_goals (simp only [termSize]; omega)

private theorem renameArgs_spliceFreePattern {H : Sorts} {d : ParametricDecode.Declarations H}
    {m : Nat} {paramSorts : Fin m → Ty H Empty}
    {Γ Δ : List (Ty H Empty)} (ρ : ∀ s, Binding.Var Γ s → Binding.Var Δ s)
    {ps : List (MetaArity (Sig (baseSchemes d) (FormalFrame d m paramSorts)))}
    (pargs : Args (Sig (baseSchemes d) (FormalFrame d m paramSorts)) ps Γ)
    (hSF : SpliceFreePatternArgs pargs) :
    SpliceFreePatternArgs (Binding.renameArgs (S := Sig (baseSchemes d) (FormalFrame d m paramSorts)) ρ pargs) := by
  match ps, pargs with
  | _, .nil => trivial
  | ([], _) :: _, .cons b r =>
      exact ⟨rfl, rename_spliceFreePattern ρ b hSF.2.1, renameArgs_spliceFreePattern ρ r hSF.2.2⟩
  | (_ :: _, _) :: _, .cons _ _ => exact False.elim (List.cons_ne_nil _ _ hSF.1)
termination_by argsSize pargs
decreasing_by all_goals (simp only [argsSize]; omega)
end

-- `OpenAssignment.act` preserves `SpliceFreeTerm` when all formal values are splice-free.
mutual
theorem act_spliceFree {H : Sorts} {d : ParametricDecode.Declarations H}
    {m : Nat} {paramSorts : Fin m → Ty H Empty} {Γ Ω : List (Ty H Empty)}
    (θ : OpenAssignment (FormalFrame d m paramSorts).arity (emptyFrame d).arity Ω)
    (hθ : ∀ j : Fin m, SpliceFreeTerm (θ j))
    {s : Ty H Empty} (t : Item (FormalFrame d m paramSorts) (Γ ++ []) s)
    (hPat : SpliceFreePattern t) :
    SpliceFreeTerm (OpenAssignment.act θ
      (GuardedPremises.liftCaller (cs := constructors d) Γ (GuardedPremises.unit (emptyFrame d)))
      (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) Γ) t) := by
  match t with
  | .var v =>
      change SpliceFreeTerm (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) Γ s v)
      rw [liftSub_empty_var Γ Ω v]
      trivial
  | .op (.inl ⟨.collection _ _ _, _⟩) args =>
      exact actArgs_spliceFree θ hθ args hPat
  | .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => exact False.elim hPat
  | .op (.inl ⟨.declared ⟨.inl _, _⟩, _⟩) args =>
      exact actArgs_spliceFree θ hθ args hPat
  | .op (.inl ⟨.lambda _ _, _⟩) _ => exact False.elim hPat
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => exact False.elim hPat
  | .op (.inl ⟨.substitute _ _, _⟩) _ => exact False.elim hPat
  | .op (.inr (.mk j)) .nil =>
      simp only [OpenAssignment.act, OpenAssignment.actArgs, bind_joinSub_nil_liftCaller]
      exact (rename_spliceFree_iff
        (fun _ v => Binding.weakenVar (S := Sig (baseSchemes d) (emptyFrame d)) Γ v) (θ j)).mpr (hθ j)
termination_by termSize t
decreasing_by all_goals (simp only [termSize]; omega)

theorem actArgs_spliceFree {H : Sorts} {d : ParametricDecode.Declarations H}
    {m : Nat} {paramSorts : Fin m → Ty H Empty} {Γ Ω : List (Ty H Empty)}
    (θ : OpenAssignment (FormalFrame d m paramSorts).arity (emptyFrame d).arity Ω)
    (hθ : ∀ j : Fin m, SpliceFreeTerm (θ j))
    {ps : List (MetaArity (Sig (baseSchemes d) (FormalFrame d m paramSorts)))}
    (args : Args (Sig (baseSchemes d) (FormalFrame d m paramSorts)) ps (Γ ++ []))
    (hPat : SpliceFreePatternArgs args) :
    SpliceFreeArgs (OpenAssignment.actArgs θ
      (GuardedPremises.liftCaller (cs := constructors d) Γ (GuardedPremises.unit (emptyFrame d)))
      (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) Γ) args) := by
  match ps, args with
  | _, .nil => trivial
  | ([], _) :: _, .cons body rest =>
      refine ⟨rfl, ?_, actArgs_spliceFree θ hθ rest hPat.2.2⟩
      change SpliceFreeTerm (OpenAssignment.act θ
        (Binding.ContextualAssignment.weakenSub [] (GuardedPremises.liftCaller (cs := constructors d) Γ (GuardedPremises.unit (emptyFrame d))))
        (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) Γ) body)
      rw [Binding.ContextualAssignment.weakenSub_nil]
      exact act_spliceFree θ hθ body hPat.2.1
  | (_ :: _, _) :: _, .cons _ _ => exact False.elim (List.cons_ne_nil _ _ hPat.1)
termination_by argsSize args
decreasing_by all_goals (simp only [argsSize]; omega)
end

-- Exact commutativity between `subst (liftSubFor Ω (embedTheta N θ) Γ)` on `embedPattern`
-- and `embedFold N (OpenAssignment.act θ ...)` (cast-free!).
mutual
theorem subst_embedPattern_eq_embedFold_act {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    {m : Nat} {paramSorts : Fin m → Ty H Empty} {Γ Ω : List (Ty H Empty)}
    (θ : OpenAssignment (FormalFrame d m paramSorts).arity (emptyFrame d).arity Ω)
    (hθ : ∀ j : Fin m, FirstOrderTerm (θ j))
    {s : Ty H Empty} (t : Item (FormalFrame d m paramSorts) (Γ ++ []) s)
    (hPat : SpliceFreePattern t) :
    Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst
        (liftSubFor Ω (embedTheta N θ) Γ) (embedPattern N t) =
      embedFold N (OpenAssignment.act θ
        (GuardedPremises.liftCaller (cs := constructors d) Γ (GuardedPremises.unit (emptyFrame d)))
        (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) Γ) t) := by
  match t with
  | .var v =>
      change Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst
          (liftSubFor Ω (embedTheta N θ) Γ)
          (.var ⟨(varIdx (S := Sig (baseSchemes d) (FormalFrame d m paramSorts)) (Γ := Γ ++ []) v).val, _⟩) =
        embedFold N (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) Γ s v)
      rw [liftSub_empty_var Γ Ω v]
      simp only [Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst, embedFold]
      have hIn := liftSubFor_inner Ω (embedTheta N θ) Γ
        (varIdx (S := Sig (baseSchemes d) (FormalFrame d m paramSorts)) (Γ := Γ ++ []) v)
      rw [hIn]
      congr 1
      apply Fin.ext
      have hVR := varIdx_weakenVarRight (S := Sig (baseSchemes d) (emptyFrame d)) Γ Ω v
      have hSameIdx : ∀ {Δ : List (Ty H Empty)} {s' : Ty H Empty} (w : Binding.Var Δ s'),
          (varIdx (S := Sig (baseSchemes d) (FormalFrame d m paramSorts)) (Γ := Δ) w).val =
          (varIdx (S := Sig (baseSchemes d) (emptyFrame d)) (Γ := Δ) w).val := by
        intro Δ s' w
        induction w with
        | zero => rfl
        | succ w' ih => simp only [varIdx, Fin.val_succ, ih]
      rw [hSameIdx v]
      exact hVR.symm
  | .op (.inl ⟨.collection k a _, _⟩) args =>
      have hA := subst_embedPatternArgs_eq_embedFold_act N θ hθ args hPat
      simp only [embedPattern, OpenAssignment.act, embedFold, subst_collLit, subst_liftClosed_eq, hA]
  | .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => exact False.elim hPat
  | .op (.inl ⟨.declared ⟨.inl c, argFn⟩, _⟩) args =>
      have hA := subst_embedPatternArgs_eq_embedFold_act N θ hθ args hPat
      simp only [embedPattern, OpenAssignment.act, embedFold, subst_foldl_app,
        Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst, hA]
  | .op (.inl ⟨.lambda _ _, _⟩) _ => exact False.elim hPat
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => exact False.elim hPat
  | .op (.inl ⟨.substitute _ _, _⟩) _ => exact False.elim hPat
  | .op (.inr (.mk j)) .nil =>
      simp only [embedPattern, OpenAssignment.act, OpenAssignment.actArgs, bind_joinSub_nil_liftCaller,
        Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst]
      have hRW : embedFold N (Binding.rename (S := Sig (baseSchemes d) (emptyFrame d))
            (fun _ v => Binding.weakenVar Γ v) (θ j)) =
          Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename
            (fun x : Fin Ω.length => ⟨Γ.length + x.val, by simp⟩) (embedFold N (θ j)) :=
        embedFold_rename_weaken N (bs := Γ) (θ j) (hθ j)
      have hOut := liftSubFor_outer Ω (embedTheta N θ) Γ j.rev
      simp only [embedTheta] at hOut
      rw [Fin.rev_rev] at hOut
      exact hOut.trans hRW.symm
termination_by termSize t
decreasing_by all_goals (simp only [termSize]; omega)

theorem subst_embedPatternArgs_eq_embedFold_act {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    {m : Nat} {paramSorts : Fin m → Ty H Empty} {Γ Ω : List (Ty H Empty)}
    (θ : OpenAssignment (FormalFrame d m paramSorts).arity (emptyFrame d).arity Ω)
    (hθ : ∀ j : Fin m, FirstOrderTerm (θ j))
    {ps : List (MetaArity (Sig (baseSchemes d) (FormalFrame d m paramSorts)))}
    (args : Args (Sig (baseSchemes d) (FormalFrame d m paramSorts)) ps (Γ ++ []))
    (hPat : SpliceFreePatternArgs args) :
    (embedPatternArgs N args).map
        (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst
          (liftSubFor Ω (embedTheta N θ) Γ)) =
      embedFoldArgs N (OpenAssignment.actArgs θ
        (GuardedPremises.liftCaller (cs := constructors d) Γ (GuardedPremises.unit (emptyFrame d)))
        (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) Γ) args) := by
  match ps, args with
  | _, .nil => rfl
  | ([], _) :: _, .cons body rest =>
      have hB := subst_embedPattern_eq_embedFold_act N θ hθ body hPat.2.1
      have hR := subst_embedPatternArgs_eq_embedFold_act N θ hθ rest hPat.2.2
      simp only [embedPatternArgs, OpenAssignment.actArgs, embedFoldArgs, abstract,
        List.map_cons] at hB hR ⊢
      refine congrArg₂ List.cons ?_ hR
      change Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst
          (liftSubFor Ω (embedTheta N θ) Γ) (embedPattern N body) =
        embedFold N (OpenAssignment.act θ
          (Binding.ContextualAssignment.weakenSub [] (GuardedPremises.liftCaller (cs := constructors d) Γ (GuardedPremises.unit (emptyFrame d))))
          (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) Γ) body)
      rw [Binding.ContextualAssignment.weakenSub_nil]
      exact hB
  | (_ :: _, _) :: _, .cons _ _ => exact False.elim (List.cons_ne_nil _ _ hPat.1)
termination_by argsSize args
decreasing_by all_goals (simp only [argsSize]; omega)
end

-- Purely syntactic occurrence predicate for formal parameter `j : Fin m` in a pattern.
mutual
def FormalOccurs {H : Sorts} {d : ParametricDecode.Declarations H} {m : Nat}
    {paramSorts : Fin m → Ty H Empty} {Γ : List (Ty H Empty)} (j : Fin m) :
    {s : Ty H Empty} → Item (FormalFrame d m paramSorts) Γ s → Prop
  | _, .var _ => False
  | _, .op (.inl ⟨.collection _ _ _, _⟩) args => ArgsFormalOccurs j args
  | _, .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) args => ArgsFormalOccurs j args
  | _, .op (.inl ⟨.declared ⟨.inl _, _⟩, _⟩) args => ArgsFormalOccurs j args
  | _, .op (.inl ⟨.lambda _ _, _⟩) _ => False
  | _, .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => False
  | _, .op (.inl ⟨.substitute _ _, _⟩) _ => False
  | _, .op (.inr op) _ => op.key = j

def ArgsFormalOccurs {H : Sorts} {d : ParametricDecode.Declarations H} {m : Nat}
    {paramSorts : Fin m → Ty H Empty} {Γ : List (Ty H Empty)} (j : Fin m) :
    {ps : List (MetaArity (Sig (baseSchemes d) (FormalFrame d m paramSorts)))} →
    Args (Sig (baseSchemes d) (FormalFrame d m paramSorts)) ps Γ → Prop
  | _, .nil => False
  | _, .cons (bs := []) body rest => FormalOccurs j body ∨ ArgsFormalOccurs j rest
  | _, .cons (bs := _ :: _) _ rest => ArgsFormalOccurs j rest
end

-- **Structural matching inversion:** if substituting `σ' : Assignment m Ω.length` into a
-- splice-free first-order pattern equals `embedFold N w` for a splice-free first-order term `w`,
-- then EVERY formal parameter `j` occurring in the pattern has `σ' j.rev = embedFold N u_j` for a
-- splice-free first-order term `u_j : Item (emptyFrame d) Ω (paramSorts j)`.
mutual
theorem match_embedPattern_eq {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    (hCtorInj : Function.Injective N.ctorName)
    {m : Nat} {paramSorts : Fin m → Ty H Empty} {Ω : List (Ty H Empty)}
    (σ' : DependentJudgments.Assignment m Ω.length)
    {s : Ty H Empty} (pat : Item (FormalFrame d m paramSorts) [] s) (hPat : SpliceFreePattern pat)
    (w : Item (emptyFrame d) Ω s) (hW : SpliceFreeTerm w)
    (hEq : Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst σ'
        (embedPattern N pat) = embedFold N w) :
    ∀ j : Fin m, FormalOccurs j pat →
      ∃ u : Item (emptyFrame d) Ω (paramSorts j), SpliceFreeTerm u ∧ σ' j.rev = embedFold N u := by
  match pat with
  | .var v => exact nomatch v
  | .op (.inr (.mk j₀)) .nil =>
      intro j hOcc
      simp only [FormalOccurs] at hOcc
      subst hOcc
      refine ⟨w, hW, ?_⟩
      simp only [embedPattern, Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst] at hEq
      have hFin : (⟨([] : List (Ty H Empty)).length + j₀.rev.val,
          by have := j₀.rev.isLt; simp only [List.length_nil]; omega⟩ : Fin m) = j₀.rev :=
        Fin.ext (Nat.zero_add _)
      exact (congrArg σ' hFin.symm).trans hEq
  | .op (.inl ⟨.collection k₁ a₁ ar₁, hS₁⟩) pargs =>
      intro j hOcc
      match w with
      | .var v =>
          simp only [embedPattern, subst_collLit, subst_liftClosed_eq, embedFold] at hEq
          exact False.elim (collLit_ne_var k₁ _ _ _ hEq)
      | .op (.inl ⟨.declared ⟨.inl c, argFn⟩, _⟩) _ =>
          simp only [embedPattern, subst_collLit, subst_liftClosed_eq, embedFold] at hEq
          exact False.elim (collLit_ne_foldl_const k₁ _ _ _ _ (N.ctor_ne_nil ⟨c, argFn⟩ k₁)
            (N.ctor_ne_cons ⟨c, argFn⟩ k₁) hEq)
      | .op (.inl ⟨.collection k₂ a₂ ar₂, hS₂⟩) wargs =>
          simp only [embedPattern, subst_collLit, subst_liftClosed_eq, embedFold] at hEq
          obtain ⟨rfl, hXs⟩ := collLit_inj_list hEq
          have hArEq : ar₁ = ar₂ := by
            have hL := congrArg List.length hXs
            have hL1 := embedPatternArgs_length N pargs
            have hL2 := embedFoldArgs_length N wargs
            change (embedPatternArgs N pargs).length = (List.replicate ar₁ (([] : List (Ty H Empty)), a₁)).length at hL1
            change (embedFoldArgs N wargs).length = (List.replicate ar₂ (([] : List (Ty H Empty)), a₂)).length at hL2
            simp only [List.length_map, hL1, hL2, List.length_replicate] at hL
            exact hL
          have hAExpr : SortExpr.collection k₁ a₁.expr = SortExpr.collection k₁ a₂.expr :=
            congrArg Ty.expr (hS₁.trans hS₂.symm)
          injection hAExpr with _ hAE
          have hAEq : a₁ = a₂ := ty_ext hAE
          subst hArEq; subst hAEq
          exact match_embedPatternArgs_eq N hCtorInj σ' pargs hPat wargs hW hXs j hOcc
      | .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => exact False.elim hW
      | .op (.inl ⟨.lambda _ _, _⟩) _ => exact False.elim hW
      | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => exact False.elim hW
      | .op (.inl ⟨.substitute _ _, _⟩) _ => exact False.elim hW
      | .op (.inr op) _ => exact nomatch op.key
  | .op (.inl ⟨.declared ⟨.inl c₁, argFn₁⟩, hS₁⟩) pargs =>
      intro j hOcc
      match w with
      | .var v =>
          simp only [embedPattern, subst_foldl_app,
            Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst, embedFold] at hEq
          exact False.elim (foldl_app_const_ne_var _ _ _ hEq)
      | .op (.inl ⟨.collection k a _, _⟩) _ =>
          simp only [embedPattern, subst_foldl_app,
            Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst, embedFold] at hEq
          exact False.elim (collLit_ne_foldl_const k _ _ _ _ (N.ctor_ne_nil ⟨c₁, argFn₁⟩ k)
            (N.ctor_ne_cons ⟨c₁, argFn₁⟩ k) hEq.symm)
      | .op (.inl ⟨.declared ⟨.inl c₂, argFn₂⟩, hS₂⟩) wargs =>
          simp only [embedPattern, subst_foldl_app,
            Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst, embedFold] at hEq
          obtain ⟨hName, hXs⟩ := foldl_app_const_inj hEq
          have hOccEq : (⟨c₁, argFn₁⟩ : Occurrence (baseSchemes d) Empty) = ⟨c₂, argFn₂⟩ :=
            hCtorInj hName
          cases hOccEq
          exact match_embedPatternArgs_eq N hCtorInj σ' pargs hPat wargs hW hXs j hOcc
      | .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => exact False.elim hW
      | .op (.inl ⟨.lambda _ _, _⟩) _ => exact False.elim hW
      | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => exact False.elim hW
      | .op (.inl ⟨.substitute _ _, _⟩) _ => exact False.elim hW
      | .op (.inr op) _ => exact nomatch op.key
  | .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => exact False.elim hPat
  | .op (.inl ⟨.lambda _ _, _⟩) _ => exact False.elim hPat
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => exact False.elim hPat
  | .op (.inl ⟨.substitute _ _, _⟩) _ => exact False.elim hPat
termination_by termSize pat
decreasing_by all_goals (simp only [termSize]; omega)

theorem match_embedPatternArgs_eq {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    (hCtorInj : Function.Injective N.ctorName)
    {m : Nat} {paramSorts : Fin m → Ty H Empty} {Ω : List (Ty H Empty)}
    (σ' : DependentJudgments.Assignment m Ω.length)
    {ps : List (MetaArity (Sig (baseSchemes d) (FormalFrame d m paramSorts)))}
    (pargs : Args (Sig (baseSchemes d) (FormalFrame d m paramSorts)) ps [])
    (hPat : SpliceFreePatternArgs pargs)
    (wargs : Args (Sig (baseSchemes d) (emptyFrame d)) ps Ω) (hW : SpliceFreeArgs wargs)
    (hEq : (embedPatternArgs N pargs).map
        (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst σ') =
      embedFoldArgs N wargs) :
    ∀ j : Fin m, ArgsFormalOccurs j pargs →
      ∃ u : Item (emptyFrame d) Ω (paramSorts j), SpliceFreeTerm u ∧ σ' j.rev = embedFold N u := by
  match ps, pargs, wargs with
  | _, .nil, .nil => intro _ h; exact False.elim h
  | ([], _) :: _, .cons pb pr, .cons wb wr =>
      intro j hOcc
      simp only [embedPatternArgs, List.map_cons, embedFoldArgs, abstract,
        List.cons.injEq] at hEq
      simp only [ArgsFormalOccurs] at hOcc
      rcases hOcc with hHead | hTail
      · exact match_embedPattern_eq N hCtorInj σ' pb hPat.2.1 wb hW.2.1 hEq.1 j hHead
      · exact match_embedPatternArgs_eq N hCtorInj σ' pr hPat.2.2 wr hW.2.2 hEq.2 j hTail
  | (_ :: _, _) :: _, .cons _ _, .cons _ _ =>
      exact False.elim (List.cons_ne_nil _ _ hPat.1)
termination_by argsSize pargs
decreasing_by all_goals (simp only [argsSize]; omega)
end

/-! ### Splice-free inversion on `OpenAssignment.act`, pattern calls, and syntactic condition alignment -/

-- If instantiating a splice-free pattern produces a splice-free term, then every formal parameter
-- occurring in the pattern was instantiated with a splice-free term.
mutual
theorem act_spliceFree_inv {H : Sorts} {d : ParametricDecode.Declarations H}
    {m : Nat} {paramSorts : Fin m → Ty H Empty} {Ω : List (Ty H Empty)}
    (θ : OpenAssignment (FormalFrame d m paramSorts).arity (emptyFrame d).arity Ω)
    {s : Ty H Empty} (pat : Item (FormalFrame d m paramSorts) [] s) (hPat : SpliceFreePattern pat)
    (hAct : SpliceFreeTerm (OpenAssignment.act θ
      (GuardedPremises.liftCaller (cs := constructors d) [] (GuardedPremises.unit (emptyFrame d)))
      (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) []) pat)) :
    ∀ j : Fin m, FormalOccurs j pat → SpliceFreeTerm (θ j) := by
  match pat with
  | .var v => exact nomatch v
  | .op (.inl ⟨.collection _ _ _, _⟩) args =>
      exact actArgs_spliceFree_inv θ args hPat hAct
  | .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => exact False.elim hPat
  | .op (.inl ⟨.declared ⟨.inl _, _⟩, _⟩) args =>
      exact actArgs_spliceFree_inv θ args hPat hAct
  | .op (.inl ⟨.lambda _ _, _⟩) _ => exact False.elim hPat
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => exact False.elim hPat
  | .op (.inl ⟨.substitute _ _, _⟩) _ => exact False.elim hPat
  | .op (.inr (.mk j₀)) .nil =>
      intro j hOcc
      simp only [FormalOccurs] at hOcc
      subst hOcc
      simp only [OpenAssignment.act, OpenAssignment.actArgs, bind_joinSub_nil_liftCaller] at hAct
      exact (rename_spliceFree_iff
        (fun _ v => Binding.weakenVar (S := Sig (baseSchemes d) (emptyFrame d)) [] v) (θ j₀)).mp hAct
termination_by termSize pat
decreasing_by all_goals (simp only [termSize]; omega)

theorem actArgs_spliceFree_inv {H : Sorts} {d : ParametricDecode.Declarations H}
    {m : Nat} {paramSorts : Fin m → Ty H Empty} {Ω : List (Ty H Empty)}
    (θ : OpenAssignment (FormalFrame d m paramSorts).arity (emptyFrame d).arity Ω)
    {ps : List (MetaArity (Sig (baseSchemes d) (FormalFrame d m paramSorts)))}
    (pargs : Args (Sig (baseSchemes d) (FormalFrame d m paramSorts)) ps [])
    (hPat : SpliceFreePatternArgs pargs)
    (hAct : SpliceFreeArgs (OpenAssignment.actArgs θ
      (GuardedPremises.liftCaller (cs := constructors d) [] (GuardedPremises.unit (emptyFrame d)))
      (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) []) pargs)) :
    ∀ j : Fin m, ArgsFormalOccurs j pargs → SpliceFreeTerm (θ j) := by
  match ps, pargs with
  | _, .nil => intro _ h; exact False.elim h
  | ([], _) :: _, .cons body rest =>
      intro j hOcc
      simp only [OpenAssignment.actArgs] at hAct
      simp only [ArgsFormalOccurs] at hOcc
      rcases hOcc with hHead | hTail
      · have hB : SpliceFreeTerm (OpenAssignment.act θ
            (GuardedPremises.liftCaller (cs := constructors d) [] (GuardedPremises.unit (emptyFrame d)))
            (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) []) body) := by
          have := hAct.2.1
          rw [Binding.ContextualAssignment.weakenSub_nil] at this
          exact this
        exact act_spliceFree_inv θ body hPat.2.1 hB j hHead
      · exact actArgs_spliceFree_inv θ rest hPat.2.2 hAct.2.2 j hTail
  | (_ :: _, _) :: _, .cons _ _ => exact False.elim (List.cons_ne_nil _ _ hPat.1)
termination_by argsSize pargs
decreasing_by all_goals (simp only [argsSize]; omega)
end

/-- A pattern call uses a declared judgment (`.inl i`) with splice-free first-order pattern arguments. -/
def DeclaredOnlyPatternCall {H : Sorts} {d : ParametricDecode.Declarations H}
    {m : Nat} {paramSorts : Fin m → Ty H Empty} {Γ : List (Ty H Empty)}
    (j : JudgmentAt (arities d Empty) (FormalFrame d m paramSorts) Γ) : Prop :=
  (∃ i : Fin d.judgments.length, j.head.index = .inl i) ∧ SpliceFreePatternArgs j.arguments

theorem declaredOnlyCall_weaken {H : Sorts} {d : ParametricDecode.Declarations H}
    {bs Ω : List (Ty H Empty)} {j : JudgmentAt (arities d Empty) (emptyFrame d) Ω}
    (hDecl : DeclaredOnlyCall j) : DeclaredOnlyCall (j.weaken bs) :=
  ⟨hDecl.1, (renameArgs_spliceFree_iff
    (fun _ position => Binding.weakenVar (S := Constructor.signature (constructors d) Empty) bs position)
    j.arguments).mpr hDecl.2⟩

theorem declaredOnlyPatternCall_weaken {H : Sorts} {d : ParametricDecode.Declarations H}
    {m : Nat} {paramSorts : Fin m → Ty H Empty} {bs Γ : List (Ty H Empty)}
    {j : JudgmentAt (arities d Empty) (FormalFrame d m paramSorts) Γ}
    (hDecl : DeclaredOnlyPatternCall j) : DeclaredOnlyPatternCall (j.weaken bs) :=
  ⟨hDecl.1, renameArgs_spliceFreePattern
    (fun _ position => Binding.weakenVar (S := Constructor.signature (constructors d) Empty) bs position)
    j.arguments hDecl.2⟩

theorem declaredOnlyCall_supply {H : Sorts} {d : ParametricDecode.Declarations H}
    {m : Nat} {paramSorts : Fin m → Ty H Empty} {Γ Ω : List (Ty H Empty)}
    (θ : OpenAssignment (FormalFrame d m paramSorts).arity (emptyFrame d).arity Ω)
    (hθ : ∀ j, SpliceFreeTerm (θ j))
    {j : JudgmentAt (arities d Empty) (FormalFrame d m paramSorts) (Γ ++ [])}
    (hDecl : DeclaredOnlyPatternCall j) :
    DeclaredOnlyCall (GuardedPremises.supply θ
      (GuardedPremises.liftCaller (cs := constructors d) Γ (GuardedPremises.unit (emptyFrame d)))
      (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) Γ) j) :=
  ⟨hDecl.1, actArgs_spliceFree θ hθ j.arguments hDecl.2⟩

/-- Embed a declared-only schematic pattern call into `DependentJudgments.Call L.judgments (m + Γ.length)`. -/
def embedPatternCall {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hJ : JudgmentAligned allowed d L N) {m : Nat} {paramSorts : Fin m → Ty H Empty}
    {Γ : List (Ty H Empty)} :
    (j : JudgmentAt (arities d Empty) (FormalFrame d m paramSorts) Γ) →
    DeclaredOnlyPatternCall j → Call L.judgments (m + Γ.length)
  | ⟨⟨.inl idx, argFn⟩, pargs⟩, _ =>
      let idx' : Fin L.judgments.length := ⟨idx.val, hJ.judgments_len.symm ▸ idx.isLt⟩
      let hLen : (embedPatternArgs N pargs).length = (L.judgments.get idx').count := by
        rw [embedPatternArgs_length, hJ.judgment_count idx argFn, List.length_reverse,
          judgmentFieldSorts, List.length_map]
      Call.mk idx' (argsToAssignment (embedPatternArgs N pargs) hLen)
  | ⟨⟨.inr _, _⟩, _⟩, hDecl =>
      False.elim (by obtain ⟨⟨i, hi⟩, _⟩ := hDecl; cases hi)

theorem embedPatternCall_forward {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hJ : JudgmentAligned allowed d L N) {m : Nat} {paramSorts : Fin m → Ty H Empty}
    {Γ : List (Ty H Empty)}
    (j : JudgmentAt (arities d Empty) (FormalFrame d m paramSorts) Γ)
    (hDecl : DeclaredOnlyPatternCall j) :
    DependentJudgments.forward (embedPatternCall hJ j hDecl).values =
      embedPatternArgs N j.arguments := by
  rcases j with ⟨⟨idx, argFn⟩, pargs⟩
  cases idx with
  | inl idx =>
      simp only [embedPatternCall]
      exact forward_argsToAssignment (embedPatternArgs N pargs) _
  | inr _ => exact False.elim (by obtain ⟨⟨i, hi⟩, _⟩ := hDecl; cases hi)

theorem embedPatternCall_index {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hJ : JudgmentAligned allowed d L N) {m : Nat} {paramSorts : Fin m → Ty H Empty}
    {Γ : List (Ty H Empty)}
    (j : JudgmentAt (arities d Empty) (FormalFrame d m paramSorts) Γ)
    (hDecl : DeclaredOnlyPatternCall j)
    {idx : Fin d.judgments.length} (hIdx : j.head.index = .inl idx) :
    (embedPatternCall hJ j hDecl).index = ⟨idx.val, hJ.judgments_len.symm ▸ idx.isLt⟩ := by
  rcases j with ⟨⟨idx', argFn⟩, pargs⟩
  cases idx' with
  | inl idx' =>
      simp only at hIdx
      injection hIdx with hEq
      subst hEq; rfl
  | inr _ => cases hIdx

private theorem call_eq_of_index_forward {ds : DependentJudgments.Signature} {n : Nat}
    {c₁ c₂ : Call ds n} (hI : c₁.index = c₂.index)
    (hF : DependentJudgments.forward c₁.values = DependentJudgments.forward c₂.values) :
    c₁ = c₂ := by
  rcases c₁ with ⟨i₁, v₁⟩
  rcases c₂ with ⟨i₂, v₂⟩
  simp only at hI
  subst hI
  congr 1
  funext slot
  have hGet := congrArg (fun xs => xs[slot.rev.val]?) hF
  simp only [DependentJudgments.forward, List.getElem?_ofFn, slot.rev.isLt, dite_true,
    Option.some.injEq] at hGet
  rw [Fin.eta, Fin.rev_rev] at hGet
  exact hGet

private theorem forward_call_weaken {ds : DependentJudgments.Signature} {n : Nat} (c : Call ds n) :
    DependentJudgments.forward (Call.weaken c).values =
      (DependentJudgments.forward c.values).map
        (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename wk) := by
  apply List.ext_getElem
  · simp [DependentJudgments.forward, Call.weaken]
  · intro i h1 h2
    simp [DependentJudgments.forward, Call.weaken]

private theorem forward_call_atSub {ds : DependentJudgments.Signature} {m n : Nat}
    (c : Call ds m) (σ : DependentJudgments.Assignment m n) :
    DependentJudgments.forward (c.atSub σ).values =
      (DependentJudgments.forward c.values).map
        (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst σ) :=
  c.forward_atSub σ

/-- Substituting `liftSubFor Ω (embedTheta N θ) Γ` into `embedPatternCall` equals `translateCall`
of `GuardedPremises.supply`! -/
theorem atSub_embedPatternCall {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hJ : JudgmentAligned allowed d L N) {m : Nat} {paramSorts : Fin m → Ty H Empty}
    {Γ Ω : List (Ty H Empty)}
    (θ : OpenAssignment (FormalFrame d m paramSorts).arity (emptyFrame d).arity Ω)
    (hθ : ∀ j, SpliceFreeTerm (θ j))
    (j : JudgmentAt (arities d Empty) (FormalFrame d m paramSorts) (Γ ++ []))
    (hDecl : DeclaredOnlyPatternCall j) :
    (embedPatternCall hJ j hDecl).atSub (liftSubFor Ω (embedTheta N θ) Γ) =
      translateCall hJ
        (GuardedPremises.supply θ
          (GuardedPremises.liftCaller (cs := constructors d) Γ (GuardedPremises.unit (emptyFrame d)))
          (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) Γ) j)
        (declaredOnlyCall_supply θ hθ hDecl) := by
  have ⟨⟨idx, hIdx⟩, hSF⟩ := hDecl
  apply call_eq_of_index_forward
  · change (embedPatternCall hJ j hDecl).index = _
    rw [embedPatternCall_index hJ j hDecl hIdx,
      translateCall_index hJ _ _ (by simpa [GuardedPremises.supply] using hIdx)]
  · rw [forward_call_atSub, embedPatternCall_forward hJ j hDecl, translateCall_forward]
    exact subst_embedPatternArgs_eq_embedFold_act N θ (fun k => spliceFree_firstOrder (hθ k))
      j.arguments hSF

-- Weakening a pattern by one fresh binder `[a]` matches `Presentation.rename wk` on `embedPattern`.
mutual
private theorem embedPattern_weaken_one {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    {m : Nat} {paramSorts : Fin m → Ty H Empty} {Γ : List (Ty H Empty)} (a : Ty H Empty)
    {s : Ty H Empty} (p : Item (FormalFrame d m paramSorts) Γ s) (hPat : SpliceFreePattern p) :
    embedPattern N (Binding.rename (S := Sig (baseSchemes d) (FormalFrame d m paramSorts))
        (fun _ v => Binding.weakenVar [a] v) p) =
      Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename wk
        (embedPattern N p) := by
  match p with
  | .var v =>
      simp only [Binding.rename, Binding.weakenVar, embedPattern, varIdx,
        Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename, Tm.var.injEq]
      apply Fin.ext; rfl
  | .op (.inl ⟨.collection k b _, _⟩) args =>
      have hA := embedPatternArgs_weaken_one N a args hPat
      simp only [Binding.rename, embedPattern, rename_collLit, rename_liftClosed_eq, hA]
  | .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => exact False.elim hPat
  | .op (.inl ⟨.declared ⟨.inl c, argFn⟩, _⟩) args =>
      have hA := embedPatternArgs_weaken_one N a args hPat
      simp only [Binding.rename, embedPattern, rename_foldl_app,
        Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename, hA]
  | .op (.inl ⟨.lambda _ _, _⟩) _ => exact False.elim hPat
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => exact False.elim hPat
  | .op (.inl ⟨.substitute _ _, _⟩) _ => exact False.elim hPat
  | .op (.inr (.mk j)) .nil =>
      simp only [Binding.rename, Binding.renameArgs, embedPattern,
        Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename, Tm.var.injEq]
      apply Fin.ext; simp [wk]; omega
termination_by termSize p
decreasing_by all_goals (simp only [termSize]; omega)

private theorem embedPatternArgs_weaken_one {H : Sorts} {d : ParametricDecode.Declarations H}
    (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    {m : Nat} {paramSorts : Fin m → Ty H Empty} {Γ : List (Ty H Empty)} (a : Ty H Empty)
    {ps : List (MetaArity (Sig (baseSchemes d) (FormalFrame d m paramSorts)))}
    (pargs : Args (Sig (baseSchemes d) (FormalFrame d m paramSorts)) ps Γ)
    (hPat : SpliceFreePatternArgs pargs) :
    embedPatternArgs N (Binding.renameArgs (S := Sig (baseSchemes d) (FormalFrame d m paramSorts))
        (fun _ v => Binding.weakenVar [a] v) pargs) =
      (embedPatternArgs N pargs).map
        (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename wk) := by
  match ps, pargs with
  | _, .nil => rfl
  | ([], _) :: _, .cons body rest =>
      have hB := embedPattern_weaken_one N a body hPat.2.1
      have hR := embedPatternArgs_weaken_one N a rest hPat.2.2
      simp only [Binding.renameArgs, embedPatternArgs, List.map_cons] at hB hR ⊢
      exact congrArg₂ List.cons hB hR
  | (_ :: _, _) :: _, .cons _ _ => exact False.elim (List.cons_ne_nil _ _ hPat.1)
termination_by argsSize pargs
decreasing_by all_goals (simp only [argsSize]; omega)
end

private theorem embedPatternCall_weaken_one {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hJ : JudgmentAligned allowed d L N) {m : Nat} {paramSorts : Fin m → Ty H Empty}
    {Γ : List (Ty H Empty)} (a : Ty H Empty)
    (j : JudgmentAt (arities d Empty) (FormalFrame d m paramSorts) Γ)
    (hDecl : DeclaredOnlyPatternCall j) :
    embedPatternCall hJ (j.weaken [a]) (declaredOnlyPatternCall_weaken hDecl) =
      Call.weaken (embedPatternCall hJ j hDecl) := by
  have ⟨⟨idx, hIdx⟩, hSF⟩ := hDecl
  apply call_eq_of_index_forward
  · rw [embedPatternCall_index hJ (j.weaken [a]) _ (by simpa [JudgmentAt.weaken] using hIdx)]
    exact (embedPatternCall_index hJ j hDecl hIdx).symm
  · rw [embedPatternCall_forward hJ (j.weaken [a]) _, forward_call_weaken,
      embedPatternCall_forward hJ j hDecl]
    exact embedPatternArgs_weaken_one N a j.arguments hSF

private theorem translateCall_weaken_one {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hJ : JudgmentAligned allowed d L N) {Ω : List (Ty H Empty)} (a : Ty H Empty)
    (j : JudgmentAt (arities d Empty) (emptyFrame d) Ω) (hDecl : DeclaredOnlyCall j) :
    translateCall hJ (j.weaken [a]) (declaredOnlyCall_weaken hDecl) =
      Call.weaken (translateCall hJ j hDecl) := by
  have ⟨⟨idx, hIdx⟩, hSF⟩ := hDecl
  apply call_eq_of_index_forward
  · rw [translateCall_index hJ (j.weaken [a]) _ (by simpa [JudgmentAt.weaken] using hIdx)]
    exact (translateCall_index hJ j hDecl hIdx).symm
  · rw [translateCall_forward hJ (j.weaken [a]) _, forward_call_weaken,
      translateCall_forward hJ j hDecl]
    have hW := embedFoldArgs_rename_weaken N (bs := [a]) j.arguments (spliceFreeArgs_firstOrder hSF)
    have hWkEq : (fun x : Fin Ω.length => (⟨[a].length + x.val, by have := x.isLt; simp; omega⟩ :
        Fin ([a] ++ Ω).length)) = wk := by
      funext x; apply Fin.ext; simp [wk]; omega
    rw [hWkEq] at hW
    exact hW

private theorem call_weaken_atSub {ds : DependentJudgments.Signature} {m n : Nat}
    (c : Call ds m) (σ : DependentJudgments.Assignment m n) :
    (Call.weaken c).atSub (liftSub σ) = Call.weaken (c.atSub σ) := by
  apply call_eq_of_index_forward
  · rfl
  · rw [forward_call_atSub, forward_call_weaken, forward_call_weaken, forward_call_atSub,
      List.map_map, List.map_map]
    congr 1
    funext t
    exact subst_liftSub_wk σ t

private theorem weaken_nil {S : Binding.Signature} {Head : Type} {arity : Head → List (MetaArity S)}
    {F : Frame S} {Γ : List S.Srt} (j : JudgmentAt arity F Γ) :
    j.weaken [] = j := by
  rcases j with ⟨hd, args⟩
  simp only [JudgmentAt.weaken]
  congr 1
  have hId : (fun s (v : Binding.Var Γ s) => Binding.weakenVar [] v) = (fun _ v => v) := rfl
  rw [hId, Binding.renameArgs_id]

private theorem weaken_cons {S : Binding.Signature} {Head : Type} {arity : Head → List (MetaArity S)}
    {F : Frame S} {Γ : List S.Srt} (a : S.Srt) (bs : List S.Srt)
    (j : JudgmentAt arity F Γ) :
    j.weaken (a :: bs) = (j.weaken bs).weaken [a] := by
  rcases j with ⟨hd, args⟩
  simp only [JudgmentAt.weaken]
  congr 1
  rw [Binding.renameArgs_comp]
  rfl

private theorem translateFacts_append {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hJ : JudgmentAligned allowed d L N) {Γ : List (Ty H Empty)}
    (hs₁ hs₂ : List (JudgmentAt (arities d Empty) (emptyFrame d) Γ))
    (h : ∀ j ∈ hs₁ ++ hs₂, DeclaredOnlyCall j) :
    translateFacts hJ (hs₁ ++ hs₂) h =
      translateFacts hJ hs₁ (fun j hj => h j (List.mem_append_left _ hj)) ++
      translateFacts hJ hs₂ (fun j hj => h j (List.mem_append_right _ hj)) := by
  induction hs₁ with
  | nil => rfl
  | cons x xs ih =>
    exact congrArg (List.cons _) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem translateFacts_map {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hJ : JudgmentAligned allowed d L N) {Γ : List (Ty H Empty)} {α : Type}
    (xs : List α) (f : α → JudgmentAt (arities d Empty) (emptyFrame d) Γ)
    (h : ∀ j ∈ xs.map f, DeclaredOnlyCall j) :
    translateFacts hJ (xs.map f) h =
      xs.attach.map fun x => translateCall hJ (f x.val) (h _ (List.mem_map_of_mem x.property)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, translateFacts, List.attach_cons, List.map_map, Function.comp_def]
    exact congrArg (List.cons _) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- **Purely syntactic correspondence between a live `DependentJudgments.Condition` tree and the
flattened list of `HypotheticalPremise`s produced by `ParametricSource.premises`.** No semantic
firing or `openCondition` assumption appears here. -/
inductive ConditionMatches {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hJ : JudgmentAligned allowed d L N) {m : Nat} {paramSorts : Fin m → Ty H Empty} :
    {Γ : List (Ty H Empty)} →
    List (JudgmentAt (arities d Empty) (FormalFrame d m paramSorts) (Γ ++ [])) →
    DependentJudgments.Condition L.judgments (m + (Γ ++ []).length) →
    List (HypotheticalPremise (arities d Empty) (FormalFrame d m paramSorts) []) → Prop where
  | claim {Γ : List (Ty H Empty)}
      {lHs : List (JudgmentAt (arities d Empty) (FormalFrame d m paramSorts) (Γ ++ []))}
      {g : JudgmentAt (arities d Empty) (FormalFrame d m paramSorts) (Γ ++ [])}
      (hΓFO : ∀ s ∈ Γ, FirstOrderSort allowed s)
      (hLHs : ∀ h ∈ lHs, DeclaredOnlyPatternCall h)
      (hG : DeclaredOnlyPatternCall g) :
      ConditionMatches hJ lHs (.claim (embedPatternCall hJ g hG)) [⟨Γ, lHs, g⟩]
  | fresh {Γ : List (Ty H Empty)}
      {lHs : List (JudgmentAt (arities d Empty) (FormalFrame d m paramSorts) (Γ ++ []))}
      (hint : String) (a : Ty H Empty) (hAFO : FirstOrderSort allowed a) (k : Nat)
      (body : Fin k → DependentJudgments.Condition L.judgments (m + (Γ ++ []).length + 1))
      (chunks : Fin k → List (HypotheticalPremise (arities d Empty) (FormalFrame d m paramSorts) []))
      (hBody : ∀ i : Fin k,
        ConditionMatches hJ (Γ := a :: Γ) (lHs.map fun h => h.weaken [a]) (body i) (chunks i)) :
      ConditionMatches hJ lHs
        (.fresh hint (liftClosed (cfFoldTypes N a)) k body)
        ((List.ofFn chunks).flatten)
  | assuming {Γ : List (Ty H Empty)}
      {lHs : List (JudgmentAt (arities d Empty) (FormalFrame d m paramSorts) (Γ ++ []))}
      {fact : JudgmentAt (arities d Empty) (FormalFrame d m paramSorts) (Γ ++ [])}
      (hFact : DeclaredOnlyPatternCall fact) (k : Nat)
      (body : Fin k → DependentJudgments.Condition L.judgments (m + (Γ ++ []).length))
      (chunks : Fin k → List (HypotheticalPremise (arities d Empty) (FormalFrame d m paramSorts) []))
      (hBody : ∀ i : Fin k, ConditionMatches hJ (fact :: lHs) (body i) (chunks i)) :
      ConditionMatches hJ lHs
        (.assuming (embedPatternCall hJ fact hFact) k body)
        ((List.ofFn chunks).flatten)

theorem conditionMatches_declared {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    {hJ : JudgmentAligned allowed d L N} {m : Nat} {paramSorts : Fin m → Ty H Empty}
    {Γ : List (Ty H Empty)}
    {lHs : List (JudgmentAt (arities d Empty) (FormalFrame d m paramSorts) (Γ ++ []))}
    {c : DependentJudgments.Condition L.judgments (m + (Γ ++ []).length)}
    {ps : List (HypotheticalPremise (arities d Empty) (FormalFrame d m paramSorts) [])}
    (hM : ConditionMatches hJ lHs c ps) :
    ∀ hp ∈ ps, (∀ s ∈ hp.binders, FirstOrderSort allowed s) ∧
      (∀ h ∈ hp.hypotheses, DeclaredOnlyPatternCall h) ∧
      DeclaredOnlyPatternCall hp.judgment := by
  induction hM with
  | claim hΓFO hLHs hG =>
      intro hp hMem
      simp only [List.mem_singleton] at hMem
      subst hMem
      exact ⟨hΓFO, hLHs, hG⟩
  | fresh _ _ _ _ _ chunks _ ih =>
      intro hp hMem
      obtain ⟨ch, hChMem, hHpMem⟩ := List.mem_flatten.mp hMem
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hChMem
      exact ih i hp hHpMem
  | assuming _ _ _ chunks _ ih =>
      intro hp hMem
      obtain ⟨ch, hChMem, hHpMem⟩ := List.mem_flatten.mp hMem
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hChMem
      exact ih i hp hHpMem

theorem declaredOnly_request {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {m : Nat} {paramSorts : Fin m → Ty H Empty} {Ω : List (Ty H Empty)}
    (hΩFO : ∀ s ∈ Ω, FirstOrderSort allowed s)
    (θ : OpenAssignment (FormalFrame d m paramSorts).arity (emptyFrame d).arity Ω)
    (hθ : ∀ j, SpliceFreeTerm (θ j))
    (hs : List (JudgmentAt (arities d Empty) (emptyFrame d) Ω))
    (hHs : ∀ h ∈ hs, DeclaredOnlyCall h)
    (hp : HypotheticalPremise (arities d Empty) (FormalFrame d m paramSorts) [])
    (hHp : (∀ s ∈ hp.binders, FirstOrderSort allowed s) ∧
      (∀ h ∈ hp.hypotheses, DeclaredOnlyPatternCall h) ∧ DeclaredOnlyPatternCall hp.judgment) :
    DeclaredOnly allowed d (GuardedPremises.request θ (GuardedPremises.unit (emptyFrame d))
      (GuardedPremises.empty (emptyFrame d)) hs hp) := by
  refine ⟨?_, declaredOnlyCall_supply θ hθ hHp.2.2, ?_⟩
  · intro h hMem
    dsimp only [GuardedPremises.request] at hMem
    rcases List.mem_append.mp hMem with h1 | h2
    · obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp h1
      exact declaredOnlyCall_supply θ hθ (hHp.2.1 p hpMem)
    · obtain ⟨q, hqMem, rfl⟩ := List.mem_map.mp h2
      exact declaredOnlyCall_weaken (hHs q hqMem)
  · intro s hsMem
    dsimp only [GuardedPremises.request] at hsMem
    rcases List.mem_append.mp hsMem with h1 | h2
    · exact hHp.1 s h1
    · exact hΩFO s h2

/-- A proof-dependent map over a flattened family can be computed
one list at a time. Order and repeated occurrences are preserved. -/
private theorem map_chunks {α β : Type*} {k : ℕ} (chunks : Fin k → List α)
    (f : {x // x ∈ (List.ofFn chunks).flatten} → β) :
    (List.ofFn fun i => (chunks i).attach.map fun x =>
      f ⟨x.val, List.mem_flatten.mpr ⟨chunks i, List.mem_ofFn.mpr ⟨i, rfl⟩, x.property⟩⟩).flatten =
      (List.ofFn chunks).flatten.attach.map f := by
  let includeAt (i : Fin k) (x : {a // a ∈ chunks i}) : {a // a ∈ (List.ofFn chunks).flatten} :=
    ⟨x.val, List.mem_flatten.mpr ⟨chunks i, List.mem_ofFn.mpr ⟨i, rfl⟩, x.property⟩⟩
  have lists : (List.ofFn fun i => (chunks i).attach.map (includeAt i)).flatten =
      (List.ofFn chunks).flatten.attach := by
    apply List.map_injective_iff.mpr Subtype.val_injective
    simp only [List.map_flatten, List.map_ofFn, List.map_map, Function.comp_def,
      includeAt, List.attach_map_subtype_val]
  simpa only [List.map_flatten, List.map_ofFn, List.map_map, Function.comp_def, includeAt] using
    congrArg (List.map f) lists

/-- Opening a matched dependent condition produces exactly the translated
requests of its hypothetical premises in order. -/
theorem conditionMatches_openCondition_children {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    {hJ : JudgmentAligned allowed d L N} {m : Nat} {paramSorts : Fin m → Ty H Empty}
    {Γ Ω : List (Ty H Empty)}
    {lHs : List (JudgmentAt (arities d Empty) (FormalFrame d m paramSorts) (Γ ++ []))}
    {c : DependentJudgments.Condition L.judgments (m + (Γ ++ []).length)}
    {ps : List (HypotheticalPremise (arities d Empty) (FormalFrame d m paramSorts) [])}
    (hM : ConditionMatches hJ lHs c ps)
    (hΩFO : ∀ s ∈ Ω, FirstOrderSort allowed s)
    (hLHs : ∀ h ∈ lHs, DeclaredOnlyPatternCall h)
    (θ : OpenAssignment (FormalFrame d m paramSorts).arity (emptyFrame d).arity Ω)
    (hθ : ∀ j, SpliceFreeTerm (θ j))
    (hs : List (JudgmentAt (arities d Empty) (emptyFrame d) Ω))
    (hHs : ∀ h ∈ hs, DeclaredOnlyCall h) :
    let lowered : JudgmentAt (arities d Empty) (FormalFrame d m paramSorts) (Γ ++ []) →
        JudgmentAt (arities d Empty) (emptyFrame d) (Γ ++ Ω) :=
      GuardedPremises.supply θ
        (GuardedPremises.liftCaller (cs := constructors d) Γ (GuardedPremises.unit (emptyFrame d)))
        (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) Γ)
    let accHs : List (JudgmentAt (arities d Empty) (emptyFrame d) (Γ ++ Ω)) :=
      lHs.map lowered ++ hs.map (·.weaken Γ)
    have hAcc : ∀ h ∈ accHs, DeclaredOnlyCall h := by
      intro h hm
      rcases List.mem_append.mp hm with h1 | h2
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
        exact declaredOnlyCall_supply θ hθ (hLHs p hp)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
        exact declaredOnlyCall_weaken (hHs q hq)
    (openCondition c (liftSubFor Ω (embedTheta N θ) Γ)
      (embedFoldCtx N (Γ ++ Ω)) (translateFacts hJ accHs hAcc)).children =
    ps.attach.map fun ⟨hp, hMem⟩ =>
      translateRequest hJ
        (GuardedPremises.request θ (GuardedPremises.unit (emptyFrame d))
          (GuardedPremises.empty (emptyFrame d)) hs hp)
        (declaredOnly_request hΩFO θ hθ hs hHs hp (conditionMatches_declared hM hp hMem)) := by
  induction hM with
  | @claim Γ lHs g hΓFO hLHs' hG =>
      dsimp only
      simp only [openCondition, List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
      congr 1
      change DependentJudgments.Request.mk (Γ ++ Ω).length (embedFoldCtx N (Γ ++ Ω)) _ _ =
        translateRequest hJ (GuardedPremises.request θ _ _ hs ⟨Γ, lHs, g⟩) _
      simp only [translateRequest, GuardedPremises.request]
      congr 1
      exact atSub_embedPatternCall hJ θ hθ g hG
  | @fresh Γ lHs hint a hAFO k body chunks hBody ih =>
      dsimp only
      have hLHsNext : ∀ h ∈ lHs.map (fun h => h.weaken [a]), DeclaredOnlyPatternCall h := by
        intro h hm
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
        exact declaredOnlyPatternCall_weaken (hLHs p hp)
      have hSubClosed :
          Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst
            (liftSubFor Ω (embedTheta N θ) Γ) (liftClosed (cfFoldTypes N a)) =
          liftClosed (cfFoldTypes N a) := subst_liftClosed_eq _ _
      have hCtxEq :
          Ctx.snoc (embedFoldCtx N (Γ ++ Ω))
            (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst
              (liftSubFor Ω (embedTheta N θ) Γ) (liftClosed (cfFoldTypes N a))) =
          embedFoldCtx N ((a :: Γ) ++ Ω) := by
        rw [hSubClosed]; rfl
      have hHsWk : ∀ (hAcc1 hAcc2),
          (translateFacts hJ
            (lHs.map (GuardedPremises.supply θ
              (GuardedPremises.liftCaller (cs := constructors d) Γ (GuardedPremises.unit (emptyFrame d)))
              (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) Γ)) ++ hs.map (·.weaken Γ))
            hAcc1).map Call.weaken =
          translateFacts hJ
            ((lHs.map (fun h => h.weaken [a])).map (GuardedPremises.supply θ
              (GuardedPremises.liftCaller (cs := constructors d) (a :: Γ) (GuardedPremises.unit (emptyFrame d)))
              (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) (a :: Γ))) ++ hs.map (·.weaken (a :: Γ)))
            hAcc2 := by
        intro hAcc1 hAcc2
        rw [translateFacts_append, translateFacts_append, List.map_append]
        congr 1
        · simp only [List.map_map, translateFacts_map, Function.comp_def]
          apply List.map_congr_left
          rintro ⟨p,hp⟩ _
          have declared := hLHs p hp
          rw [← atSub_embedPatternCall hJ θ hθ p declared,
            ← atSub_embedPatternCall hJ θ hθ (Γ := a :: Γ) (p.weaken [a])
              (declaredOnlyPatternCall_weaken (bs := [a]) declared),
            embedPatternCall_weaken_one hJ a p declared]
          exact (call_weaken_atSub _ _).symm
        · simp only [translateFacts_map, List.map_map, Function.comp_def]
          apply List.map_congr_left
          rintro ⟨q,hq⟩ _
          dsimp only
          rw [← translateCall_weaken_one hJ a (q.weaken Γ) (declaredOnlyCall_weaken (hHs q hq))]
          congr 1
          exact (weaken_cons a Γ q).symm
      simp only [openCondition, DependentJudgments.Family.all, List.flatMap_def,
        List.map_ofFn, Function.comp_def]
      rw [hCtxEq, ← map_chunks chunks]
      apply congrArg List.flatten
      apply congrArg List.ofFn
      funext i
      rw [hHsWk]
      exact ih i hLHsNext
  | @assuming Γ lHs fact hFact k body chunks hBody ih =>
      dsimp only
      have hLHsNext : ∀ h ∈ fact :: lHs, DeclaredOnlyPatternCall h := by
        intro h hm
        rcases List.mem_cons.mp hm with rfl | hM
        · exact hFact
        · exact hLHs h hM
      simp only [openCondition, DependentJudgments.Family.all, List.flatMap_def,
        List.map_ofFn, Function.comp_def]
      rw [← map_chunks chunks]
      apply congrArg List.flatten
      apply congrArg List.ofFn
      funext i
      rw [atSub_embedPatternCall hJ θ hθ fact hFact]
      exact ih i hLHsNext

private theorem forall₂_conditionMatches_declared {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    {hJ : JudgmentAligned allowed d L N} {m : Nat} {paramSorts : Fin m → Ty H Empty}
    {cs : List (DependentJudgments.Condition L.judgments m)}
    {chunks : List (List (HypotheticalPremise (arities d Empty) (FormalFrame d m paramSorts) []))}
    (hAll : List.Forall₂ (ConditionMatches hJ (Γ := []) []) cs chunks)
    {hp : HypotheticalPremise (arities d Empty) (FormalFrame d m paramSorts) []}
    (hMem : hp ∈ chunks.flatten) :
    (∀ s ∈ hp.binders, FirstOrderSort allowed s) ∧
    (∀ h ∈ hp.hypotheses, DeclaredOnlyPatternCall h) ∧ DeclaredOnlyPatternCall hp.judgment := by
  induction hAll with
  | nil => cases hMem
  | cons hHead hTail ih =>
      simp only [List.flatten_cons] at hMem
      rcases List.mem_append.mp hMem with h1 | h2
      · exact conditionMatches_declared hHead hp h1
      · exact ih h2

private theorem list_conditionMatches_children {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    {hJ : JudgmentAligned allowed d L N} {m : Nat} {paramSorts : Fin m → Ty H Empty}
    {Ω : List (Ty H Empty)}
    (cs : List (DependentJudgments.Condition L.judgments m))
    (chunks : List (List (HypotheticalPremise (arities d Empty) (FormalFrame d m paramSorts) [])))
    (hAll : List.Forall₂ (ConditionMatches hJ (Γ := []) []) cs chunks)
    (hΩFO : ∀ s ∈ Ω, FirstOrderSort allowed s)
    (θ : OpenAssignment (FormalFrame d m paramSorts).arity (emptyFrame d).arity Ω)
    (hθ : ∀ j, SpliceFreeTerm (θ j))
    (hs : List (JudgmentAt (arities d Empty) (emptyFrame d) Ω))
    (hHs : ∀ h ∈ hs, DeclaredOnlyCall h) :
    (DependentJudgments.Family.all
      (cs.map fun p => openCondition p (embedTheta N θ)
        (embedFoldCtx N Ω) (translateFacts hJ hs hHs))).children =
    chunks.flatten.attach.map fun ⟨hp, hMem⟩ =>
      translateRequest hJ
        (GuardedPremises.request θ (GuardedPremises.unit (emptyFrame d))
          (GuardedPremises.empty (emptyFrame d)) hs hp)
        (declaredOnly_request hΩFO θ hθ hs hHs hp (forall₂_conditionMatches_declared hAll hMem)) := by
  induction hAll with
  | nil => rfl
  | @cons c ch cs' chunks' hHead hTail ih =>
      simp only [List.map_cons, DependentJudgments.Family.all, List.flatMap_cons,
        List.flatten_cons, List.attach_append, List.map_append] at ih ⊢
      congr 1
      · have hC := conditionMatches_openCondition_children (Γ := []) (lHs := []) hHead hΩFO
          (fun _ hm => nomatch hm) θ hθ hs hHs
        have hHsEq : ([] : List (JudgmentAt (arities d Empty) (emptyFrame d) ([] ++ Ω))) ++
            hs.map (·.weaken []) = hs := by
          simp only [List.nil_append]
          have : (fun j : JudgmentAt (arities d Empty) (emptyFrame d) Ω => j.weaken []) = id :=
            funext weaken_nil
          rw [this, List.map_id]
        have hOpenEq :
            openCondition c (embedTheta N θ) (embedFoldCtx N Ω) (translateFacts hJ hs hHs) =
            openCondition c (liftSubFor Ω (embedTheta N θ) []) (embedFoldCtx N ([] ++ Ω))
              (translateFacts hJ
                (([] : List (JudgmentAt (arities d Empty) (FormalFrame d m paramSorts) ([] ++ []))).map
                  (GuardedPremises.supply θ
                    (GuardedPremises.liftCaller (cs := constructors d) [] (GuardedPremises.unit (emptyFrame d)))
                    (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) [])) ++
                  hs.map (·.weaken []))
                (by
                  intro h hm
                  rcases List.mem_append.mp hm with h1 | h2
                  · cases h1
                  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
                    exact declaredOnlyCall_weaken (hHs q hq))) := by
          congr 1
          simp only [List.map_nil, hHsEq]
        rw [hOpenEq, hC]
        simp [List.map_map, Function.comp_def]
      · simpa [List.map_map, Function.comp_def] using ih

/-! ### Purely syntactic rule alignment and internal proofs of both `CallReturn.LocalTransfer` obligations -/

/-- Purely syntactic rule alignment between an elaborated guarded family `F` and the
live target `Inference L.judgments` at index `idx`. Every field is syntactic equality of sorts,
patterns, and `ConditionMatches` trees — no firing or `LocalTransfer` assumption appears here. -/
structure RuleAlignedOf {allowed : CollType → Prop} {H : Sorts}
    (d : ParametricDecode.Declarations H)
    (F : FamilyFormation.ElaboratedFamily (baseSchemes d) (relations d))
    (L : DJLanguage) (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d))
    (hJ : JudgmentAligned allowed d L N)
    (siteIndex : F.Site → DependentJudgments.Index L)
    (idx : DependentJudgments.Index L) (inst : Inference L.judgments) where
  canonicalSite : F.Site
  canonicalIdx : siteIndex canonicalSite = idx
  canonicalEmpty : F.Parameters canonicalSite → Empty
  paramSorts : Fin inst.size → Ty H Empty
  paramSorts_fo : ∀ j : Fin inst.size, FirstOrderSort allowed (paramSorts j)
  telescope_eq : HEq inst.telescope
    (ClosedOperators.typeContext (cfFoldTypes N) (List.ofFn paramSorts).reverse)
  frame_eq : ∀ (s : F.Site), siteIndex s = idx →
      ∀ (σ : FamilyFormation.ArgumentsOf F (V := Empty) s),
    (SortInstantiation.change (constructors d) (relations d) σ).frame (F.frame s) =
    FormalFrame d inst.size paramSorts
  conclusion_aligned : ∀ (s : F.Site) (hIdx : siteIndex s = idx)
      (σ : FamilyFormation.ArgumentsOf F (V := Empty) s),
    let concl : JudgmentAt (arities d Empty) (FormalFrame d inst.size paramSorts) [] :=
      (frame_eq s hIdx σ) ▸ SortInstantiation.atContext σ (F.conclusion s)
    ∃ (hDecl : DeclaredOnlyPatternCall concl),
      (∀ j : Fin inst.size, ArgsFormalOccurs j concl.arguments) ∧
      inst.conclusion = embedPatternCall hJ concl hDecl
  premises_aligned : ∀ (s : F.Site) (hIdx : siteIndex s = idx)
      (σ : FamilyFormation.ArgumentsOf F (V := Empty) s),
    ∃ (rawPs : List (HypotheticalPremise (arities d (F.Parameters s)) (F.frame s) []))
      (chunks : List (List (HypotheticalPremise (arities d Empty) (FormalFrame d inst.size paramSorts) []))),
      F.premises s = rawPs.map ParametricSource.Condition.claim ∧
      rawPs.map (fun hp => (frame_eq s hIdx σ) ▸ SortInstantiation.under σ hp) = chunks.flatten ∧
      List.Forall₂ (ConditionMatches hJ (Γ := []) []) inst.premises chunks

/-- Full purely syntactic constant-fiber alignment between an elaborated guarded family `F` over
`(baseSchemes d, relations d)` and a live `DependentJudgments.Language`. -/
structure ConstantFiberAlignedOf (allowed : CollType → Prop) {H : Sorts}
    (d : ParametricDecode.Declarations H)
    (F : FamilyFormation.ElaboratedFamily (baseSchemes d) (relations d))
    (L : DJLanguage) (N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)) where
  registered : RegisteredConstantFiber allowed d L N
  ctorInj : Function.Injective N.ctorName
  judgments : JudgmentAligned allowed d L N
  siteIndex : F.Site → DependentJudgments.Index L
  rules : ∀ idx : DependentJudgments.Index L,
    RuleAlignedOf d F L N judgments siteIndex idx (L.instructions.get idx)

/-- Graph relation of the explicit function `translateRequest` on declared-only requests. -/
def ConstantFiberRel {allowed : CollType → Prop} {H : Sorts} {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hJ : JudgmentAligned allowed d L N) :
    FamilyFormation.Request d (emptyFrame d) → Unit → Request L.judgments → Unit → Prop :=
  fun q _ q' _ => ∃ hDecl : DeclaredOnly allowed d q, translateRequest hJ q hDecl = q'

private def castOpenAssignment {H : Sorts} {d : ParametricDecode.Declarations H}
    {F₁ F₂ : Frame (Constructor.signature (CollectionSplices.extend (baseSchemes d)) Empty)}
    (hF : F₁ = F₂) {Ω : List (Ty H Empty)}
    (θ : OpenAssignment F₁.arity (emptyFrame d).arity Ω) :
    OpenAssignment F₂.arity (emptyFrame d).arity Ω :=
  hF ▸ θ

private theorem castOpenAssignment_symm {H : Sorts} {d : ParametricDecode.Declarations H}
    {F₁ F₂ : Frame (Constructor.signature (CollectionSplices.extend (baseSchemes d)) Empty)}
    (hF : F₁ = F₂) {Ω : List (Ty H Empty)}
    (θ : OpenAssignment F₂.arity (emptyFrame d).arity Ω) :
    castOpenAssignment hF (castOpenAssignment hF.symm θ) = θ := by
  cases hF; rfl

private theorem supply_cast_frame {H : Sorts} {d : ParametricDecode.Declarations H}
    {F₁ F₂ : Frame (Constructor.signature (CollectionSplices.extend (baseSchemes d)) Empty)}
    (hF : F₁ = F₂) {Ω : List (Ty H Empty)}
    (θ : OpenAssignment F₁.arity (emptyFrame d).arity Ω)
    (j : JudgmentAt (arities d Empty) F₁ []) :
    GuardedPremises.supply θ (GuardedPremises.unit (emptyFrame d))
      (GuardedPremises.empty (emptyFrame d)) j =
    GuardedPremises.supply (castOpenAssignment hF θ) (GuardedPremises.unit (emptyFrame d))
      (GuardedPremises.empty (emptyFrame d)) (hF ▸ j) := by
  cases hF; rfl

private theorem request_cast_frame {H : Sorts} {d : ParametricDecode.Declarations H}
    {F₁ F₂ : Frame (Constructor.signature (CollectionSplices.extend (baseSchemes d)) Empty)}
    (hF : F₁ = F₂) {Ω : List (Ty H Empty)}
    (θ : OpenAssignment F₁.arity (emptyFrame d).arity Ω)
    (hs : List (JudgmentAt (arities d Empty) (emptyFrame d) Ω))
    (hp : HypotheticalPremise (arities d Empty) F₁ []) :
    GuardedPremises.request θ (GuardedPremises.unit (emptyFrame d))
      (GuardedPremises.empty (emptyFrame d)) hs hp =
    GuardedPremises.request (castOpenAssignment hF θ) (GuardedPremises.unit (emptyFrame d))
      (GuardedPremises.empty (emptyFrame d)) hs (hF ▸ hp) := by
  cases hF; rfl

private theorem ctxMor_embedTheta_at {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hReg : RegisteredConstantFiber allowed d L N) (hFormed : DependentJudgments.Formed L)
    {m : Nat} {Δ : Tower.Ctx m} {paramSorts : Fin m → Ty H Empty}
    (hParamFO : ∀ j : Fin m, FirstOrderSort allowed (paramSorts j))
    (hTel : HEq Δ (ClosedOperators.typeContext (cfFoldTypes N) (List.ofFn paramSorts).reverse))
    {Ω : List (Ty H Empty)}
    (θ : OpenAssignment (FormalFrame d m paramSorts).arity (emptyFrame d).arity Ω)
    (hθ : ∀ j, SpliceFreeTerm (θ j)) :
    FormationSensitive.CtxMor (DependentJudgments.rules L.entry) Δ
      (embedFoldCtx N Ω) (embedTheta N θ) := by
  have hLen : m = (List.ofFn paramSorts).reverse.length := by simp
  have hAux : ∀ {m' : Nat} {Δ' : Tower.Ctx m'} (hM : m' = (List.ofFn paramSorts).reverse.length)
      (hD : HEq Δ' (ClosedOperators.typeContext (cfFoldTypes N) (List.ofFn paramSorts).reverse))
      (σ : DependentJudgments.Assignment m' Ω.length)
      (hS : ∀ i : Fin m', σ i = embedFold N (θ ⟨m - (i.val + 1), by omega⟩)),
      FormationSensitive.CtxMor (DependentJudgments.rules L.entry) Δ' (embedFoldCtx N Ω) σ := by
    intro m' Δ' hM hD σ hS
    subst hM
    cases eq_of_heq hD
    intro slot
    rw [typeContext_reverse_lookup N (List.ofFn paramSorts) slot, subst_liftClosed_eq]
    have hT := embedFold_typing hReg hFormed
      (hParamFO ⟨m - (slot.val + 1), by have := slot.isLt; simp at this; omega⟩)
      (spliceFree_firstOrder (hθ ⟨m - (slot.val + 1), by have := slot.isLt; simp at this; omega⟩))
    rw [hS slot]
    have hSortEq : (List.ofFn paramSorts).get ⟨slot.rev.val, by have := slot.rev.isLt; simp at this ⊢; exact this⟩ =
        paramSorts ⟨m - (slot.val + 1), by have := slot.isLt; simp at this; omega⟩ := by
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      congr 1; apply Fin.ext; simp [Fin.rev]
    rw [hSortEq]
    exact hT
  refine hAux hLen hTel (embedTheta N θ) (fun i => ?_)
  rfl

private theorem request_guards_valid {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hReg : RegisteredConstantFiber allowed d L N) (hJ : JudgmentAligned allowed d L N)
    (hFormed : DependentJudgments.Formed L)
    (q : FamilyFormation.Request d (emptyFrame d)) (hDecl : DeclaredOnly allowed d q) :
    Valid L.entry (translateRequest hJ q hDecl).guards := by
  simp only [translateRequest, DependentJudgments.Request.guards]
  rw [valid_append_iff]
  refine ⟨fun c hc => ?_,
    translateCall_requirements_valid hReg hJ hFormed hDecl.2.2 q.conclusion hDecl.2.1⟩
  obtain ⟨h', hMem', hcMem⟩ := List.mem_flatMap.mp hc
  obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hMem'
  have hLen := translateFacts_length hJ q.hypotheses hDecl.1
  have hGet := translateFacts_get hJ q.hypotheses hDecl.1 ⟨idx.val, hLen ▸ idx.isLt⟩
  have hEq : (translateFacts hJ q.hypotheses hDecl.1).get idx =
      translateCall hJ (q.hypotheses.get ⟨idx.val, hLen ▸ idx.isLt⟩)
        (hDecl.1 _ (List.get_mem q.hypotheses _)) := by
    simpa using hGet
  rw [hEq] at hcMem
  exact translateCall_requirements_valid hReg hJ hFormed hDecl.2.2 _ _ c hcMem

private theorem compile_claims_some {H : Sorts} {U V : Type} [DecidableEq V]
    {cs : Schemes H Constructor} {rs : Schemes H Relation}
    {A : Frame (Constructor.signature (CollectionSplices.extend cs) U)}
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
    (C : GuardedPremises.Interpretation B) (σ : U → Ty H V) {Ω : List (Ty H V)}
    (θ : OpenAssignment ((SortInstantiation.change (CollectionSplices.extend cs) rs σ).frame A).arity B.arity Ω)
    (hs : GuardedPremises.Facts rs B Ω)
    (ps : List (HypotheticalPremise (SortInstantiation.arities (CollectionSplices.extend cs) rs U) A [])) :
    ∃ b, GuardedPremises.compile C σ θ (ps.map ParametricSource.Condition.claim) hs = some b := by
  induction ps with
  | nil => exact ⟨.yield (), rfl⟩
  | cons p rest ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨.invoke (GuardedPremises.request θ (GuardedPremises.unit B) (GuardedPremises.empty B)
        hs (SortInstantiation.under σ p)) (fun _ => b), ?_⟩
      simp only [GuardedPremises.compile, List.map_cons, List.foldr_cons, GuardedPremises.emit]
      change Option.map _ (GuardedPremises.compile C σ θ (rest.map ParametricSource.Condition.claim) hs) = _
      rw [hb]; rfl

/-- **PROVED (forward `CallReturn.LocalTransfer`):** Every constant-fiber `FamilyFormation.programOf`
step transfers locally into `DependentJudgments.machine L`. -/
theorem constantFiber_localTransferOf_forward {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {F : FamilyFormation.ElaboratedFamily (baseSchemes d) (relations d)}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hA : ConstantFiberAlignedOf allowed d F L N) (hFormed : DependentJudgments.Formed L) :
    CallReturn.LocalTransfer
      (FamilyFormation.programOf F (emptyFrame d) (canonicalInterpretation d))
      (DependentJudgments.machine L)
      (ConstantFiberRel hA.judgments) := by
  intro D hClosed q a cit b hEntry hBody q' c ⟨hDeclQ, hTransQ⟩
  cases a; cases c
  subst hTransQ
  cases hEntry with
  | hypothesis Γ hs index =>
      let pos' : Fin (translateFacts hA.judgments hs hDeclQ.1).length :=
        ⟨index.val, by rw [translateFacts_length]; exact index.isLt⟩
      have hGoalEq : (translateFacts hA.judgments hs hDeclQ.1).get pos' =
          translateCall hA.judgments (hs.get index) hDeclQ.2.1 := by
        simpa [pos'] using translateFacts_get hA.judgments hs hDeclQ.1 index
      have hRes : translateRequest hA.judgments ⟨Γ, hs, hs.get index⟩ hDeclQ =
          (DependentJudgments.activate L
            (.hypothesis (embedFoldCtx N Γ) (translateFacts hA.judgments hs hDeclQ.1) pos')).result := by
        simp only [translateRequest, DependentJudgments.activate, hGoalEq]
      have hValid : Valid L.entry
          (DependentJudgments.activate L
            (.hypothesis (embedFoldCtx N Γ) (translateFacts hA.judgments hs hDeclQ.1) pos')).obligations.checks := by
        change Valid L.entry
          (DependentJudgments.activate L
            (.hypothesis (embedFoldCtx N Γ) (translateFacts hA.judgments hs hDeclQ.1) pos')).result.guards
        rw [← hRes]
        exact request_guards_valid hA.registered hA.judgments hFormed ⟨Γ, hs, hs.get index⟩ hDeclQ
      obtain ⟨cert, hOk⟩ :=
        (DependentJudgments.instructions_iff L.entry D
          (DependentJudgments.activate L
            (.hypothesis (embedFoldCtx N Γ) (translateFacts hA.judgments hs hDeclQ.1) pos')).obligations).mpr
          ⟨hValid, fun _ hm => nomatch hm⟩
      exact hClosed _ () ⟨.hypothesis (embedFoldCtx N Γ) (translateFacts hA.judgments hs hDeclQ.1) pos',
        _, ⟨hRes, cert, rfl⟩, hOk⟩
  | rule s Ω _ σ θ hs b hReady =>
      let idx : DependentJudgments.Index L := hA.siteIndex s
      let inst := DependentJudgments.atIndex L idx
      let RA := hA.rules idx
      have hF := RA.frame_eq s rfl σ
      let θ₀ : OpenAssignment (FormalFrame d inst.size RA.paramSorts).arity (emptyFrame d).arity Ω :=
        hF ▸ θ
      obtain ⟨hDeclConcl, hOccurs, hConclEq⟩ := RA.conclusion_aligned s rfl σ
      obtain ⟨rawPs, chunks, hBodyEq, hRawMap, hMatches⟩ := RA.premises_aligned s rfl σ
      -- Extract `SpliceFreeTerm (θ₀ j)` for every `j` from `hDeclQ.2.1.2` and `hOccurs`!
      have hSupplyEq :
          GuardedPremises.supply θ (GuardedPremises.unit (emptyFrame d))
            (GuardedPremises.empty (emptyFrame d)) (SortInstantiation.atContext σ (F.conclusion s)) =
          GuardedPremises.supply θ₀ (GuardedPremises.unit (emptyFrame d))
            (GuardedPremises.empty (emptyFrame d)) (hF ▸ SortInstantiation.atContext σ (F.conclusion s)) :=
        supply_cast_frame hF θ (SortInstantiation.atContext σ (F.conclusion s))
      have hActSF : SpliceFreeArgs
          (OpenAssignment.actArgs θ₀
            (GuardedPremises.liftCaller (cs := constructors d) [] (GuardedPremises.unit (emptyFrame d)))
            (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) [])
            (hF ▸ SortInstantiation.atContext σ (F.conclusion s)).arguments) := by
        have hSF := hDeclQ.2.1.2
        rw [hSupplyEq] at hSF
        change SpliceFreeArgs (OpenAssignment.actArgs θ₀
          (Binding.ContextualAssignment.weakenSub [] (GuardedPremises.unit (emptyFrame d)))
          (GuardedPremises.empty (emptyFrame d))
          (hF ▸ SortInstantiation.atContext σ (F.conclusion s)).arguments)
        rw [Binding.ContextualAssignment.weakenSub_nil]
        exact hSF
      have hθ : ∀ j : Fin inst.size, SpliceFreeTerm (θ₀ j) :=
        fun j => actArgs_spliceFree_inv θ₀ _ hDeclConcl.2 hActSF j (hOccurs j)
      -- Match conclusion request with `(instantiate inst ...).result`
      have hConclTrans :
          translateCall hA.judgments
            (GuardedPremises.supply θ (GuardedPremises.unit (emptyFrame d))
              (GuardedPremises.empty (emptyFrame d)) (SortInstantiation.atContext σ (F.conclusion s)))
            hDeclQ.2.1 =
          inst.conclusion.atSub (embedTheta N θ₀) := by
        rw [hConclEq]
        have hAt := atSub_embedPatternCall hA.judgments (Γ := []) θ₀ hθ
          (hF ▸ SortInstantiation.atContext σ (F.conclusion s)) hDeclConcl
        have hSup0 :
            GuardedPremises.supply θ₀
              (GuardedPremises.liftCaller (cs := constructors d) [] (GuardedPremises.unit (emptyFrame d)))
              (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) [])
              (hF ▸ SortInstantiation.atContext σ (F.conclusion s)) =
            GuardedPremises.supply θ (GuardedPremises.unit (emptyFrame d))
              (GuardedPremises.empty (emptyFrame d)) (SortInstantiation.atContext σ (F.conclusion s)) := by
          rw [hSupplyEq]
          change GuardedPremises.supply θ₀
            (Binding.ContextualAssignment.weakenSub [] (GuardedPremises.unit (emptyFrame d)))
            (GuardedPremises.empty (emptyFrame d)) _ = _
          rw [Binding.ContextualAssignment.weakenSub_nil]
          rfl
        change _ = (embedPatternCall hA.judgments _ hDeclConcl).atSub (liftSubFor Ω (embedTheta N θ₀) [])
        rw [hAt]
        have : ∀ (j₁ j₂ : JudgmentAt (arities d Empty) (emptyFrame d) Ω)
            (h1 : DeclaredOnlyCall j₁) (h2 : DeclaredOnlyCall j₂), j₁ = j₂ →
            translateCall hA.judgments j₁ h1 = translateCall hA.judgments j₂ h2 := by
          intro j1 j2 h1 h2 hE; subst hE; rfl
        exact (this _ _ _ _ hSup0).symm
      have hRes :
          translateRequest hA.judgments
            ⟨Ω, hs, GuardedPremises.supply θ (GuardedPremises.unit (emptyFrame d))
              (GuardedPremises.empty (emptyFrame d)) (SortInstantiation.atContext σ (F.conclusion s))⟩
            hDeclQ =
          (DependentJudgments.activate L
            (.rule idx (embedFoldCtx N Ω) (translateFacts hA.judgments hs hDeclQ.1)
              (embedTheta N θ₀))).result := by
        change DependentJudgments.Request.mk Ω.length (embedFoldCtx N Ω)
            (translateFacts hA.judgments hs hDeclQ.1) _ =
          DependentJudgments.Request.mk Ω.length (embedFoldCtx N Ω)
            (translateFacts hA.judgments hs hDeclQ.1) (inst.conclusion.atSub (embedTheta N θ₀))
        rw [hConclTrans]
      -- Prove `Valid L.entry (instantiate ...).obligations.checks` via `valid_instantiate_of_formed`
      have hValid : Valid L.entry
          (DependentJudgments.activate L
            (.rule idx (embedFoldCtx N Ω) (translateFacts hA.judgments hs hDeclQ.1)
              (embedTheta N θ₀))).obligations.checks := by
        refine valid_instantiate_of_formed hFormed (List.get_mem L.instructions idx)
          (embedFoldCtx_formed hA.registered hFormed Ω hDeclQ.2.2)
          (ctxMor_embedTheta_at hA.registered hFormed RA.paramSorts_fo RA.telescope_eq θ₀ hθ) ?_
        intro h' hMem'
        obtain ⟨jIdx, rfl⟩ := List.mem_iff_get.mp hMem'
        have hLen := translateFacts_length hA.judgments hs hDeclQ.1
        have hGet := translateFacts_get hA.judgments hs hDeclQ.1 ⟨jIdx.val, hLen ▸ jIdx.isLt⟩
        have hEq : (translateFacts hA.judgments hs hDeclQ.1).get jIdx =
            translateCall hA.judgments (hs.get ⟨jIdx.val, hLen ▸ jIdx.isLt⟩)
              (hDeclQ.1 _ (List.get_mem hs _)) := by
          simpa using hGet
        rw [hEq]
        exact translateCall_requirements_valid hA.registered hA.judgments hFormed hDeclQ.2.2 _ _
      -- Prove every child of `instantiate` satisfies `D` using `list_conditionMatches_children` + `compile_iff`
      have hReqAll :=
        (GuardedPremises.compile_iff (canonicalInterpretation d) σ θ
          (fun y => ∀ z c, ConstantFiberRel hA.judgments y () z c → D z c)
          (F.premises s) hs).mp ⟨b, hReady, hBody⟩
      have hKids : ∀ c' ∈ (DependentJudgments.activate L
            (.rule idx (embedFoldCtx N Ω) (translateFacts hA.judgments hs hDeclQ.1)
              (embedTheta N θ₀))).obligations.children, D c' () := by
        intro c' hMemC
        change c' ∈ (DependentJudgments.Family.all
          (inst.premises.map fun p => openCondition p (embedTheta N θ₀)
            (embedFoldCtx N Ω) (translateFacts hA.judgments hs hDeclQ.1))).children at hMemC
        rw [list_conditionMatches_children inst.premises chunks hMatches hDeclQ.2.2 θ₀ hθ hs hDeclQ.1] at hMemC
        obtain ⟨⟨hp, hHpFlat⟩, _, rfl⟩ := List.mem_map.mp hMemC
        rw [← hRawMap] at hHpFlat
        obtain ⟨rawHp, hRawMem, hHpEq⟩ := List.mem_map.mp hHpFlat
        have hInBody : ParametricSource.Condition.claim rawHp ∈ F.premises s := by
          rw [hBodyEq]; exact List.mem_map_of_mem hRawMem
        have hReqD := hReqAll _ hInBody
        simp only [GuardedPremises.Requires] at hReqD
        have hReqEq :
            GuardedPremises.request θ (GuardedPremises.unit (emptyFrame d))
              (GuardedPremises.empty (emptyFrame d)) hs (SortInstantiation.under σ rawHp) =
            GuardedPremises.request θ₀ (GuardedPremises.unit (emptyFrame d))
              (GuardedPremises.empty (emptyFrame d)) hs hp := by
          rw [← hHpEq]
          exact request_cast_frame hF θ hs (SortInstantiation.under σ rawHp)
        have hDeclHp : DeclaredOnly allowed d
            (GuardedPremises.request θ₀ (GuardedPremises.unit (emptyFrame d))
              (GuardedPremises.empty (emptyFrame d)) hs hp) :=
          declaredOnly_request hDeclQ.2.2 θ₀ hθ hs hDeclQ.1 hp
            (forall₂_conditionMatches_declared hMatches
              (by rw [← hRawMap]; exact List.mem_map.mpr ⟨rawHp, hRawMem, hHpEq⟩))
        exact hReqD _ () ⟨hReqEq.symm ▸ hDeclHp, by
          have : ∀ (q₁ q₂ : FamilyFormation.Request d (emptyFrame d))
              (h1 : DeclaredOnly allowed d q₁) (h2 : DeclaredOnly allowed d q₂), q₁ = q₂ →
              translateRequest hA.judgments q₁ h1 = translateRequest hA.judgments q₂ h2 := by
            intro q1 q2 h1 h2 hE; subst hE; rfl
          exact this _ _ _ _ hReqEq⟩
      obtain ⟨cert, hOk⟩ :=
        (DependentJudgments.instructions_iff L.entry D
          (DependentJudgments.activate L
            (.rule idx (embedFoldCtx N Ω) (translateFacts hA.judgments hs hDeclQ.1)
              (embedTheta N θ₀))).obligations).mpr ⟨hValid, hKids⟩
      exact hClosed _ () ⟨.rule idx (embedFoldCtx N Ω) (translateFacts hA.judgments hs hDeclQ.1)
        (embedTheta N θ₀), _, ⟨hRes, cert, rfl⟩, hOk⟩

/-- **PROVED (backward `CallReturn.LocalTransfer`):** Every live `DependentJudgments.machine L`
step on a translated declared-only request reflects locally back into `FamilyFormation.programOf`. -/
theorem constantFiber_localTransferOf_backward {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {F : FamilyFormation.ElaboratedFamily (baseSchemes d) (relations d)}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hA : ConstantFiberAlignedOf allowed d F L N) :
    CallReturn.LocalTransfer
      (DependentJudgments.machine L)
      (FamilyFormation.programOf F (emptyFrame d) (canonicalInterpretation d))
      (fun q' c q a => ConstantFiberRel hA.judgments q a q' c) := by
  intro D hClosed q' c cit b hEntry hBody q a ⟨hDeclQ, hTransQ⟩
  cases a; cases c
  obtain ⟨hResQ', cert, rfl⟩ := hEntry
  obtain ⟨_, hKids⟩ :=
    (DependentJudgments.instructions_iff L.entry
      (fun y' _ => ∀ y a', ConstantFiberRel hA.judgments y a' y' () → D y a')
      (DependentJudgments.activate L cit).obligations).mp ⟨cert, hBody⟩
  have hReqEq : translateRequest hA.judgments q hDeclQ = (DependentJudgments.activate L cit).result :=
    hTransQ.trans hResQ'
  cases cit with
  | @hypothesis depth Γ' hs' pos =>
      rcases q with ⟨Ω, hs, goal⟩
      have hDepth : Ω.length = depth := congrArg DependentJudgments.Request.depth hReqEq
      subst hDepth
      simp only [translateRequest, DependentJudgments.activate, DependentJudgments.Request.mk.injEq,
        heq_eq_eq, true_and] at hReqEq
      obtain ⟨hCtxEq, hAssEq, hGoalEq'⟩ := hReqEq
      subst hCtxEq; subst hAssEq
      have hLen := translateFacts_length hA.judgments hs hDeclQ.1
      let pos' : Fin hs.length := ⟨pos.val, hLen ▸ pos.isLt⟩
      have hGet := translateFacts_get hA.judgments hs hDeclQ.1 pos'
      have hPosEq : (⟨pos'.val, by rw [translateFacts_length]; exact pos'.isLt⟩ :
          Fin (translateFacts hA.judgments hs hDeclQ.1).length) = pos := Fin.ext rfl
      rw [hPosEq] at hGet
      have hGoalEq : hs.get pos' = goal :=
        translateCall_injective hA.judgments hA.ctorInj (hDeclQ.1 _ (List.get_mem hs pos')) hDeclQ.2.1
          (hGet.symm.trans hGoalEq'.symm)
      rw [← hGoalEq]
      exact hClosed ⟨Ω, hs, hs.get pos'⟩ ()
        ⟨.hypothesis pos'.val, .yield (), .hypothesis Ω hs pos', rfl⟩
  | @rule idx depth Γ' hs' σ' =>
      rcases q with ⟨Ω, hs, goal⟩
      have hDepth : Ω.length = depth := congrArg DependentJudgments.Request.depth hReqEq
      subst hDepth
      simp only [translateRequest, DependentJudgments.activate, DependentJudgments.instantiate,
        DependentJudgments.Request.mk.injEq, heq_eq_eq, true_and] at hReqEq
      obtain ⟨hCtxEq, hAssEq, hGoalEq'⟩ := hReqEq
      subst hCtxEq; subst hAssEq
      let inst := L.instructions.get idx
      let RA := hA.rules idx
      let s := RA.canonicalSite
      have hIdx : hA.siteIndex s = idx := RA.canonicalIdx
      let σ_empty : FamilyFormation.ArgumentsOf F (V := Empty) s :=
        fun x => (RA.canonicalEmpty x).elim
      have hF := RA.frame_eq s hIdx σ_empty
      obtain ⟨hDeclConcl, hOccurs, hConclEq⟩ := RA.conclusion_aligned s hIdx σ_empty
      obtain ⟨rawPs, chunks, hBodyEq, hRawMap, hMatches⟩ := RA.premises_aligned s hIdx σ_empty
      -- Extract `θ₀ : OpenAssignment ...` from `translateCall goal = inst.conclusion.atSub σ'`
      -- via `match_embedPatternArgs_eq`!
      have hGoalMatch : translateCall hA.judgments goal hDeclQ.2.1 =
          (embedPatternCall hA.judgments (hF ▸ SortInstantiation.atContext σ_empty (F.conclusion s))
            hDeclConcl).atSub σ' := by
        rw [hGoalEq']
        change inst.conclusion.atSub σ' = _
        rw [hConclEq]
      have hIdxSame : goal.head.index = (hF ▸ SortInstantiation.atContext σ_empty (F.conclusion s)).head.index := by
        have ⟨⟨i1, hi1⟩, _⟩ := hDeclQ.2.1
        have ⟨⟨i2, hi2⟩, _⟩ := hDeclConcl
        have hI := congrArg Call.index hGoalMatch
        rw [translateCall_index hA.judgments goal hDeclQ.2.1 hi1] at hI
        change ⟨i1.val, _⟩ = (embedPatternCall hA.judgments _ hDeclConcl).index at hI
        rw [embedPatternCall_index hA.judgments _ hDeclConcl hi2] at hI
        have hEqI : i1 = i2 := Fin.ext (by simpa using congrArg Fin.val hI)
        rw [hi1, hi2, hEqI]
      have hHeadSame : goal.head = (hF ▸ SortInstantiation.atContext σ_empty (F.conclusion s)).head := by
        rcases goal with ⟨⟨gIdx, gArg⟩, gArgs⟩
        cases hPatC : (hF ▸ SortInstantiation.atContext σ_empty (F.conclusion s)) with
        | mk hd pargs =>
            rcases hd with ⟨pIdx, pArg⟩
            simp only [hPatC] at hIdxSame
            subst hIdxSame
            have hArgEq : gArg = pArg := by
              have ⟨⟨i1, hi1⟩, _⟩ := hDeclQ.2.1
              cases hi1
              funext ⟨nm, hm⟩
              have hEmp : ((relations d).entry (.inl i1)).names = [] := hA.judgments.judgment_mono i1
              rw [hEmp] at hm
              cases hm
            subst hArgEq; rfl
      have hMatchAll : ∀ j : Fin inst.size,
          ∃ u : Item (emptyFrame d) Ω (RA.paramSorts j),
            SpliceFreeTerm u ∧ σ' j.rev = embedFold N u := by
        have hFwdEq :
            (embedPatternArgs N (Γ := []) (hF ▸ SortInstantiation.atContext σ_empty (F.conclusion s)).arguments).map
              (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst σ') =
            embedFoldArgs N goal.arguments := by
          have hFwd := congrArg (fun x => DependentJudgments.forward x.values) hGoalMatch
          rw [translateCall_forward, forward_call_atSub, embedPatternCall_forward] at hFwd
          exact hFwd.symm
        rcases goal with ⟨gHead, gArgs⟩
        cases hPatC : (hF ▸ SortInstantiation.atContext σ_empty (F.conclusion s)) with
        | mk pHead pArgs =>
            rw [hPatC] at hHeadSame hFwdEq hDeclConcl hOccurs
            subst hHeadSame
            exact fun j => match_embedPatternArgs_eq N hA.ctorInj σ' pArgs hDeclConcl.2 gArgs hDeclQ.2.1.2 hFwdEq j (hOccurs j)
      let θ₀ : OpenAssignment (FormalFrame d inst.size RA.paramSorts).arity (emptyFrame d).arity Ω :=
        fun j => Classical.choose (hMatchAll j)
      have hθ : ∀ j : Fin inst.size, SpliceFreeTerm (θ₀ j) :=
        fun j => (Classical.choose_spec (hMatchAll j)).1
      have hThetaEq : embedTheta N θ₀ = σ' := by
        funext i
        have hSpec := (Classical.choose_spec (hMatchAll i.rev)).2
        simp only [embedTheta, θ₀]
        simpa [Fin.rev_rev] using hSpec.symm
      let θ : FamilyFormation.AssignmentOf F (emptyFrame d) Ω s σ_empty :=
        castOpenAssignment hF.symm θ₀
      have hCastBack : castOpenAssignment hF θ = θ₀ := castOpenAssignment_symm hF θ₀
      -- Confirm `supply θ ... (F.conclusion s) = goal` via `translateCall_injective`!
      have hSupplyGoal :
          GuardedPremises.supply θ (GuardedPremises.unit (emptyFrame d))
            (GuardedPremises.empty (emptyFrame d)) (SortInstantiation.atContext σ_empty (F.conclusion s)) =
          goal := by
        have hSupCast :
            GuardedPremises.supply θ (GuardedPremises.unit (emptyFrame d))
              (GuardedPremises.empty (emptyFrame d)) (SortInstantiation.atContext σ_empty (F.conclusion s)) =
            GuardedPremises.supply θ₀
              (GuardedPremises.liftCaller (cs := constructors d) [] (GuardedPremises.unit (emptyFrame d)))
              (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) [])
              (hF ▸ SortInstantiation.atContext σ_empty (F.conclusion s)) := by
          rw [supply_cast_frame hF θ, hCastBack]
          change _ = GuardedPremises.supply θ₀
            (Binding.ContextualAssignment.weakenSub [] (GuardedPremises.unit (emptyFrame d)))
            (GuardedPremises.empty (emptyFrame d)) _
          rw [Binding.ContextualAssignment.weakenSub_nil]
          rfl
        have hSupDecl : DeclaredOnlyCall
            (GuardedPremises.supply θ (GuardedPremises.unit (emptyFrame d))
              (GuardedPremises.empty (emptyFrame d)) (SortInstantiation.atContext σ_empty (F.conclusion s))) := by
          rw [hSupCast]
          exact declaredOnlyCall_supply θ₀ hθ hDeclConcl
        apply translateCall_injective hA.judgments hA.ctorInj hSupDecl hDeclQ.2.1
        have hAt := atSub_embedPatternCall hA.judgments (Γ := []) θ₀ hθ
          (hF ▸ SortInstantiation.atContext σ_empty (F.conclusion s)) hDeclConcl
        have hTransEq :
            translateCall hA.judgments
              (GuardedPremises.supply θ (GuardedPremises.unit (emptyFrame d))
                (GuardedPremises.empty (emptyFrame d)) (SortInstantiation.atContext σ_empty (F.conclusion s)))
              hSupDecl =
            translateCall hA.judgments
              (GuardedPremises.supply θ₀
                (GuardedPremises.liftCaller (cs := constructors d) [] (GuardedPremises.unit (emptyFrame d)))
                (Binding.liftSub (GuardedPremises.empty (emptyFrame d)) [])
                (hF ▸ SortInstantiation.atContext σ_empty (F.conclusion s)))
              (declaredOnlyCall_supply θ₀ hθ hDeclConcl) := by
          have : ∀ (j₁ j₂ : JudgmentAt (arities d Empty) (emptyFrame d) Ω)
              (h1 : DeclaredOnlyCall j₁) (h2 : DeclaredOnlyCall j₂), j₁ = j₂ →
              translateCall hA.judgments j₁ h1 = translateCall hA.judgments j₂ h2 := by
            intro j1 j2 h1 h2 hE; subst hE; rfl
          exact this _ _ _ _ hSupCast
        rw [hTransEq, ← hAt, hGoalMatch]
        change (embedPatternCall hA.judgments _ hDeclConcl).atSub (embedTheta N θ₀) = _
        rw [hThetaEq]
      -- Compile `F.premises s` (= `rawPs.map .claim`) and verify every child via `hKids`
      obtain ⟨b₀, hReady0⟩ := compile_claims_some (canonicalInterpretation d) σ_empty θ hs rawPs
      have hReady : GuardedPremises.compile (canonicalInterpretation d) σ_empty θ (F.premises s) hs = some b₀ := by
        rw [hBodyEq]; exact hReady0
      have hAllReq : ∀ p ∈ F.premises s,
          GuardedPremises.Requires (canonicalInterpretation d) σ_empty θ (fun x => D x ())
            p (GuardedPremises.unit (emptyFrame d)) (GuardedPremises.empty (emptyFrame d)) hs := by
        intro p hpMem
        rw [hBodyEq] at hpMem
        obtain ⟨rawHp, hRawMem, rfl⟩ := List.mem_map.mp hpMem
        simp only [GuardedPremises.Requires]
        let hp := hF ▸ SortInstantiation.under σ_empty rawHp
        have hHpInFlat : hp ∈ chunks.flatten := by
          rw [← hRawMap]; exact List.mem_map_of_mem hRawMem
        have hReqCast :
            GuardedPremises.request θ (GuardedPremises.unit (emptyFrame d))
              (GuardedPremises.empty (emptyFrame d)) hs (SortInstantiation.under σ_empty rawHp) =
            GuardedPremises.request θ₀ (GuardedPremises.unit (emptyFrame d))
              (GuardedPremises.empty (emptyFrame d)) hs hp := by
          rw [request_cast_frame hF θ hs, hCastBack]
        have hChildMem :
            ∃ hDeclChild : DeclaredOnly allowed d (GuardedPremises.request θ₀ (GuardedPremises.unit (emptyFrame d))
                (GuardedPremises.empty (emptyFrame d)) hs hp),
              translateRequest hA.judgments
                (GuardedPremises.request θ₀ (GuardedPremises.unit (emptyFrame d))
                  (GuardedPremises.empty (emptyFrame d)) hs hp) hDeclChild ∈
              (DependentJudgments.activate L
                (.rule idx (embedFoldCtx N Ω) (translateFacts hA.judgments hs hDeclQ.1) σ')).obligations.children := by
          have hList := list_conditionMatches_children inst.premises chunks hMatches hDeclQ.2.2 θ₀ hθ hs hDeclQ.1
          change ∃ hDeclChild, _ ∈ (DependentJudgments.Family.all
            (inst.premises.map fun p => openCondition p σ'
              (embedFoldCtx N Ω) (translateFacts hA.judgments hs hDeclQ.1))).children
          rw [← hThetaEq, hList]
          refine ⟨_, List.mem_map.mpr ⟨⟨hp, hHpInFlat⟩, List.mem_attach _ _, rfl⟩⟩
        obtain ⟨hDeclChild, hInKids⟩ := hChildMem
        rw [hReqCast]
        exact hKids _ hInKids _ () ⟨hDeclChild, rfl⟩
      have hHolds :=
        (GuardedPremises.compile_iff (canonicalInterpretation d) σ_empty θ (fun x => D x ())
          (F.premises s) hs).mpr hAllReq
      obtain ⟨b₁, hb1, hEn⟩ := hHolds
      have hbEq : b₁ = b₀ := Option.some.inj (hb1.symm.trans hReady)
      subst hbEq
      rw [← hSupplyGoal]
      exact hClosed _ () ⟨.rule s Ω σ_empty θ, b₁, .rule s Ω trivial σ_empty θ hs b₁ hReady, hEn⟩

/-- **Exact least-model equivalence via `CallReturn.transfer_iff`:**
`FamilyFormation.programOf F` agrees identically with `DependentJudgments.machine L` on every
declared-only constant-fiber request! -/
theorem constantFiber_programOf_iff {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {F : FamilyFormation.ElaboratedFamily (baseSchemes d) (relations d)}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hA : ConstantFiberAlignedOf allowed d F L N) (hFormed : DependentJudgments.Formed L)
    (q : FamilyFormation.Request d (emptyFrame d)) (hDecl : DeclaredOnly allowed d q) :
    (FamilyFormation.programOf F (emptyFrame d) (canonicalInterpretation d)).leastModel q () ↔
      (DependentJudgments.machine L).leastModel (translateRequest hA.judgments q hDecl) () :=
  CallReturn.transfer_iff
    (FamilyFormation.programOf F (emptyFrame d) (canonicalInterpretation d))
    (DependentJudgments.machine L)
    (ConstantFiberRel hA.judgments)
    (constantFiber_localTransferOf_forward hA hFormed)
    (constantFiber_localTransferOf_backward hA)
    ⟨hDecl, rfl⟩

/-- Exact derivation equivalence between `FamilyFormation.DerivesOf F` and `DependentJudgments.Derives`. -/
theorem constantFiber_derivesOf_iff {allowed : CollType → Prop} {H : Sorts}
    {d : ParametricDecode.Declarations H}
    {F : FamilyFormation.ElaboratedFamily (baseSchemes d) (relations d)}
    {L : DJLanguage} {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hA : ConstantFiberAlignedOf allowed d F L N) (hFormed : DependentJudgments.Formed L)
    (q : FamilyFormation.Request d (emptyFrame d)) (hDecl : DeclaredOnly allowed d q) :
    FamilyFormation.DerivesOf F (emptyFrame d) (canonicalInterpretation d) q ↔
      DependentJudgments.Derives L (translateRequest hA.judgments q hDecl) := by
  rw [← FamilyFormation.transformOf_iff, ← DependentJudgments.answer_iff]
  exact constantFiber_programOf_iff hA hFormed q hDecl

/-- **Live `SharedJudgmentRun.Reading` endpoint equivalence (`programOf`, `DerivesOf`, `check`, `accepts`):**
for any live `SharedJudgments.Reading` aligned with an elaborated family `F`, all four live evaluator
endpoints (`r.program`, `r.Derives`, `r.check`, `r.accepts`) agree identically with `FamilyFormation`! -/
theorem constantFiber_sharedEndpointOf_iff {allowed : CollType → Prop}
    {files : ModuleGrammar.Files Mettapedia.Languages.MeTTa.OSLFCore.Atom}
    {H : Sorts} {d : ParametricDecode.Declarations H}
    {F : FamilyFormation.ElaboratedFamily (baseSchemes d) (relations d)}
    {r : SharedJudgments.Reading files}
    {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hA : ConstantFiberAlignedOf allowed d F r.language N) (hFormed : r.Formed)
    (q : FamilyFormation.Request d (emptyFrame d)) (hDecl : DeclaredOnly allowed d q) :
    ((FamilyFormation.programOf F (emptyFrame d) (canonicalInterpretation d)).leastModel q () ↔
      r.program.leastModel (translateRequest hA.judgments q hDecl) ()) ∧
    (FamilyFormation.DerivesOf F (emptyFrame d) (canonicalInterpretation d) q ↔
      r.Derives (translateRequest hA.judgments q hDecl)) ∧
    (FamilyFormation.DerivesOf F (emptyFrame d) (canonicalInterpretation d) q ↔
      ∃ moves, r.check (translateRequest hA.judgments q hDecl) moves) ∧
    (FamilyFormation.DerivesOf F (emptyFrame d) (canonicalInterpretation d) q ↔
      ∃ e moves, r.accepts e (translateRequest hA.judgments q hDecl) moves) := by
  have hProg := constantFiber_programOf_iff hA hFormed q hDecl
  have hDer := constantFiber_derivesOf_iff hA hFormed q hDecl
  refine ⟨hProg, hDer, ?_, ?_⟩
  · rw [r.checked]
    exact hDer
  · rw [r.accepts_iff]
    exact ⟨fun h => ⟨hFormed, hDer.mp h⟩, fun h => hDer.mpr h.2⟩

/-- Specialization of `constantFiber_sharedEndpointOf_iff` to `FamilyFormation.reconstructed d`. -/
theorem constantFiber_sharedEndpoint_iff {allowed : CollType → Prop}
    {files : ModuleGrammar.Files Mettapedia.Languages.MeTTa.OSLFCore.Atom}
    {H : Sorts} {d : ParametricDecode.Declarations H}
    {r : SharedJudgments.Reading files}
    {N : ConstantFiberFoldNames H Empty (baseSchemes d) (emptyFrame d)}
    (hA : ConstantFiberAlignedOf allowed d (FamilyFormation.reconstructed d) r.language N)
    (hFormed : r.Formed)
    (q : FamilyFormation.Request d (emptyFrame d)) (hDecl : DeclaredOnly allowed d q) :
    ((FamilyFormation.program d (emptyFrame d) (canonicalInterpretation d)).leastModel q () ↔
      r.program.leastModel (translateRequest hA.judgments q hDecl) ()) ∧
    (FamilyFormation.Derives d (emptyFrame d) (canonicalInterpretation d) q ↔
      r.Derives (translateRequest hA.judgments q hDecl)) ∧
    (FamilyFormation.Derives d (emptyFrame d) (canonicalInterpretation d) q ↔
      ∃ moves, r.check (translateRequest hA.judgments q hDecl) moves) ∧
    (FamilyFormation.Derives d (emptyFrame d) (canonicalInterpretation d) q ↔
      ∃ e moves, r.accepts e (translateRequest hA.judgments q hDecl) moves) :=
  constantFiber_sharedEndpointOf_iff hA hFormed q hDecl

end ConstantFiberTransfer

end Mettapedia.GSLT.Compilation.Correctness.ConstantFiberCollections
