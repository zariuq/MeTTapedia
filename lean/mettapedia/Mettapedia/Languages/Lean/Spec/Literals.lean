module

public import Mettapedia.Languages.Lean.Spec.TypedDefEq

/-!
# Literals in Lean's typed definitional equality

Lean's kernel types a natural-number literal once `Nat` is declared, and a string literal once
`String` is: it trusts that the environment's `Nat`, `Char` and `String` are the Prelude's.
`PreludeLiterals` states that trust as a hypothesis on the environment, made of lookups: the
entries the rules `natLitDF` and `strLitDF` use, with their Prelude signatures.

* **Literals are typed** under the hypothesis: every natural-number literal and its constructor
  form have type `Nat` (`PreludeLiterals.natLit_typed`), every string literal and its
  constructor form have type `String` (`PreludeLiterals.strLit_typed`), the characters forming a
  `List Char` (`PreludeLiterals.charList_typed`).
* **The hypothesis is satisfiable** (`litEnv_prelude`): the Prelude's inductive `Nat` with its
  constructors, and `Char`, `Char.ofNat`, `List`, `List.nil`, `List.cons`, `String`,
  `String.ofList` with their Prelude signatures; there `2 : Nat` and `"a" : String`
  (`LiteralControl.two_typed`, `LiteralControl.a_typed`). It passes to larger environments
  (`PreludeLiterals.mono`).
* **The Prelude's `Nat` is necessary** (`natEnv_noLit`): with an axiom `Nat : Type` in place of
  the inductive type, no derivable judgment mentions a literal, so no literal is typed
  (`natLit_needs_prelude`).
* **The core judgment introduces no literal** (`TypedDefEq.noLit_core`): without the extensions,
  when no record, equation or local declaration holds a literal, no derivable judgment does.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean Expr

/-! ## 1. The Prelude hypothesis -/

/-- `c` is declared in `E`, usable at `safety`, with `U` universe parameters and type `T`. -/
def DeclaredAs (E : Env) (safety : DefinitionSafety) (c : Name) (U : Nat) (T : Expr) : Prop :=
  ∃ ci, E.lookup c = some ci ∧ constAllowed safety ci ∧ ci.uvars = U ∧ ci.type = T

/-- **The environment's literal types are the Prelude's.** `Nat` is the Prelude's inductive type,
and the constants a literal expands to are declared with their Prelude signatures: `Nat.zero`,
`Nat.succ`, `Char`, `Char.ofNat`, `List.nil`, `List.cons` and `String.ofList`; `String` is
declared. Lean's kernel assumes this without checking; each field is a lookup in `E`. -/
structure PreludeLiterals (E : Env) (safety : DefinitionSafety) : Prop where
  nat : E.lookup natName = some natInductInfo
  natZero : DeclaredAs E safety natZeroName 0 (.const natName [])
  natSucc : DeclaredAs E safety natSuccName 0 (.forallE (.const natName []) (.const natName []))
  char : DeclaredAs E safety charName 0 (.sort (.succ .zero))
  charOfNat : DeclaredAs E safety charOfNatName 0 (.forallE (.const natName []) (.const charName
      []))
  listNil : DeclaredAs E safety listNilName 1
    (.forallE (.sort (.succ (.param 0))) (.app (.const listName [.param 0]) (.bvar 0)))
  listCons : DeclaredAs E safety listConsName 1
    (.forallE (.sort (.succ (.param 0)))
      (.forallE (.bvar 0)
        (.forallE (.app (.const listName [.param 0]) (.bvar 1))
          (.app (.const listName [.param 0]) (.bvar 2)))))
  string : ∃ ci, E.lookup stringName = some ci ∧ constAllowed safety ci
  stringOfList : DeclaredAs E safety stringOfListName 0 (.forallE listCharTy (.const stringName []))

theorem DeclaredAs.mono {E E' : Env} {safety : DefinitionSafety} {c : Name} {U : Nat} {T : Expr}
    (hlk : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci)
    (h : DeclaredAs E safety c U T) : DeclaredAs E' safety c U T :=
  let ⟨ci, h1, h2⟩ := h
  ⟨ci, hlk h1, h2⟩

/-- The Prelude hypothesis holds in every environment that extends one where it holds. -/
theorem PreludeLiterals.mono {E E' : Env} {safety : DefinitionSafety} (h : PreludeLiterals E safety)
    (hlk : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci) : PreludeLiterals E' safety where
  nat := hlk h.nat
  natZero := h.natZero.mono hlk
  natSucc := h.natSucc.mono hlk
  char := h.char.mono hlk
  charOfNat := h.charOfNat.mono hlk
  listNil := h.listNil.mono hlk
  listCons := h.listCons.mono hlk
  string := let ⟨ci, h1, h2⟩ := h.string; ⟨ci, hlk h1, h2⟩
  stringOfList := h.stringOfList.mono hlk

/-! ## 2. Literals are typed -/

section LiteralTyping

variable {E : Env} {safety : DefinitionSafety} {pg : ProjGuardPolicy} {eqs : Equation → Prop}
  {U : Nat} {Γ : List LocalDecl}

/-- A declared constant without universe parameters has its declared type. -/
theorem DeclaredAs.typed {c : Name} {T : Expr} (h : DeclaredAs E safety c 0 T) (hT : T.LevelWF 0) :
    TypedHasType true pg E eqs U safety Γ (.const c []) T := by
  obtain ⟨ci, hlk, hall, hlps, hty⟩ := h
  have hcd := TypedDefEq.constDF (ext := true) (pg := pg) (eqs := eqs) (U := U) (Γ := Γ)
    (ls := []) (ls' := []) hlk hall (by rw [hlps, hty]; exact hT)
    (fun _ h => (List.not_mem_nil h).elim) (fun _ h => (List.not_mem_nil h).elim)
    (by simp [hlps]) .nil
  rwa [hty, show ([] : List VLevel) = VLevel.params 0 from rfl, LevelWF.instL_params hT] at hcd

/-- A declared constant with one universe parameter, at universe `0`. -/
theorem DeclaredAs.typed_zero {c : Name} {T : Expr} (h : DeclaredAs E safety c 1 T)
    (hT : T.LevelWF 1) :
    TypedHasType true pg E eqs U safety Γ (.const c [.zero]) (T.instL [.zero]) := by
  obtain ⟨ci, hlk, hall, hlps, hty⟩ := h
  have hcd := TypedDefEq.constDF (ext := true) (pg := pg) (eqs := eqs) (U := U) (Γ := Γ)
    (ls := [.zero]) (ls' := [.zero]) hlk hall (by rw [hlps, hty]; exact hT)
    (by simp [VLevel.WF]) (by simp [VLevel.WF]) (by simp [hlps]) (forall₂_equiv_refl _)
  rwa [hty] at hcd

/-- Under the Prelude hypothesis every natural-number literal, and its constructor form, has
type `Nat`. -/
theorem PreludeLiterals.natLit_typed (hlit : PreludeLiterals E safety) :
    ∀ n : Nat,
      TypedHasType true pg E eqs U safety Γ (natLitToConstructor n) (.const natName []) ∧
      TypedHasType true pg E eqs U safety Γ (.lit (.natVal n)) (.const natName [])
  | 0 => by
      have h0 : TypedHasType true pg E eqs U safety Γ (natLitToConstructor 0)
          (.const natName []) := hlit.natZero.typed (by decide)
      have h := TypedDefEq.natLitDF rfl hlit.nat h0
      exact ⟨h0, .trans h (.symm h)⟩
  | k + 1 => by
      have hk := (PreludeLiterals.natLit_typed hlit k).2
      have h1 : TypedHasType true pg E eqs U safety Γ (natLitToConstructor (k + 1))
          (.const natName []) := .appDF (hlit.natSucc.typed (by decide)) hk
      have h := TypedDefEq.natLitDF rfl hlit.nat h1
      exact ⟨h1, .trans h (.symm h)⟩

/-- The characters of a string literal's constructor form are a `List Char`. -/
theorem PreludeLiterals.charList_typed (hlit : PreludeLiterals E safety) :
    ∀ cs : List Char, TypedHasType true pg E eqs U safety Γ (charListToConstructor cs) listCharTy
  | [] => .appDF (hlit.listNil.typed_zero (by decide)) (hlit.char.typed (by decide))
  | c :: cs => by
      have hchar : TypedHasType true pg E eqs U safety Γ
          (.app (.const charOfNatName []) (.lit (.natVal c.toNat))) (.const charName []) :=
        .appDF (hlit.charOfNat.typed (by decide)) (hlit.natLit_typed c.toNat).2
      exact .appDF (.appDF (.appDF (hlit.listCons.typed_zero (by decide)) (hlit.char.typed (by
          decide)))
        hchar) (PreludeLiterals.charList_typed hlit cs)

/-- Under the Prelude hypothesis every string literal, and its constructor form, has type
`String`. -/
theorem PreludeLiterals.strLit_typed (hlit : PreludeLiterals E safety) (s : String) :
    TypedHasType true pg E eqs U safety Γ (strLitToConstructor s) (.const stringName []) ∧
    TypedHasType true pg E eqs U safety Γ (.lit (.strVal s)) (.const stringName []) := by
  have h1 : TypedHasType true pg E eqs U safety Γ (strLitToConstructor s) (.const stringName []) :=
    .appDF (hlit.stringOfList.typed (by decide)) (hlit.charList_typed s.toList)
  have h := TypedDefEq.strLitDF rfl hlit.string h1
  exact ⟨h1, .trans h (.symm h)⟩

end LiteralTyping

/-! ## 3. The hypothesis is satisfiable -/

/-- `List.{u} : Type u → Type u`. -/
def listTyU : Expr := .forallE (.sort (.succ (.param 0))) (.sort (.succ (.param 0)))

/-- `List.nil.{u} : {α : Type u} → List α`. -/
def listNilTyU : Expr :=
  .forallE (.sort (.succ (.param 0))) (.app (.const listName [.param 0]) (.bvar 0))

/-- `List.cons.{u} : {α : Type u} → α → List α → List α`. -/
def listConsTyU : Expr :=
  .forallE (.sort (.succ (.param 0)))
    (.forallE (.bvar 0)
      (.forallE (.app (.const listName [.param 0]) (.bvar 1))
        (.app (.const listName [.param 0]) (.bvar 2))))

def natZeroInfo : ConstInfo := .ctorInfo natZeroName 0 (.const natName []) natName 0 0 0 false
def natSuccInfo : ConstInfo :=
  .ctorInfo natSuccName 0 (.forallE (.const natName []) (.const natName [])) natName 1 0 1 false
def charInfo : ConstInfo := .axiomInfo charName 0 (.sort (.succ .zero)) false
def charOfNatInfo : ConstInfo :=
  .axiomInfo charOfNatName 0 (.forallE (.const natName []) (.const charName [])) false
def listInfo : ConstInfo := .axiomInfo listName 1 listTyU false
def listNilInfo : ConstInfo := .axiomInfo listNilName 1 listNilTyU false
def listConsInfo : ConstInfo := .axiomInfo listConsName 1 listConsTyU false
def stringInfo : ConstInfo := .axiomInfo stringName 0 (.sort (.succ .zero)) false
def stringOfListInfo : ConstInfo :=
  .axiomInfo stringOfListName 0 (.forallE listCharTy (.const stringName [])) false

/-- The Prelude's literal types: the inductive `Nat` with its constructors, and `Char`,
`Char.ofNat`, `List`, `List.nil`, `List.cons`, `String` and `String.ofList` with their Prelude
signatures. -/
def litEnv : Env :=
  (((((((((Env.empty.extend natInductInfo).extend natZeroInfo).extend natSuccInfo).extend
    charInfo).extend charOfNatInfo).extend listInfo).extend listNilInfo).extend
    listConsInfo).extend stringInfo).extend stringOfListInfo

theorem allowed_axiom {safety : DefinitionSafety} {n : Name} {U : Nat} {T : Expr} :
    constAllowed safety (.axiomInfo n U T false) :=
  ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem allowed_ctor {safety : DefinitionSafety} {n I : Name} {U : Nat} {T : Expr} {c p f : Nat} :
    constAllowed safety (.ctorInfo n U T I c p f false) :=
  ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- **The Prelude hypothesis is satisfiable.** -/
theorem litEnv_prelude (safety : DefinitionSafety) : PreludeLiterals litEnv safety where
  nat := by simp [litEnv, Env.extend, ConstInfo.name, natInductInfo, natZeroInfo, natSuccInfo,
    charInfo, charOfNatInfo, listInfo, listNilInfo, listConsInfo, stringInfo, stringOfListInfo,
    natName, natZeroName, natSuccName, charName, charOfNatName, listName, listNilName,
    listConsName, stringName, stringOfListName]
  natZero := ⟨natZeroInfo, by simp [litEnv, Env.extend, ConstInfo.name, natZeroInfo, natSuccInfo,
    charInfo, charOfNatInfo, listInfo, listNilInfo, listConsInfo, stringInfo, stringOfListInfo,
    natZeroName, natSuccName, charName, charOfNatName, listName, listNilName, listConsName,
    stringName, stringOfListName], allowed_ctor, rfl, rfl⟩
  natSucc := ⟨natSuccInfo, by simp [litEnv, Env.extend, ConstInfo.name, natSuccInfo, charInfo,
    charOfNatInfo, listInfo, listNilInfo, listConsInfo, stringInfo, stringOfListInfo, natSuccName,
    charName, charOfNatName, listName, listNilName, listConsName, stringName, stringOfListName],
    allowed_ctor, rfl, rfl⟩
  char := ⟨charInfo, by simp [litEnv, Env.extend, ConstInfo.name, charInfo, charOfNatInfo,
    listInfo, listNilInfo, listConsInfo, stringInfo, stringOfListInfo, charName, charOfNatName,
    listName, listNilName, listConsName, stringName, stringOfListName], allowed_axiom, rfl, rfl⟩
  charOfNat := ⟨charOfNatInfo, by simp [litEnv, Env.extend, ConstInfo.name, charOfNatInfo,
    listInfo, listNilInfo, listConsInfo, stringInfo, stringOfListInfo, charOfNatName, listName,
    listNilName, listConsName, stringName, stringOfListName], allowed_axiom, rfl, rfl⟩
  listNil := ⟨listNilInfo, by simp [litEnv, Env.extend, ConstInfo.name, listNilInfo, listConsInfo,
    stringInfo, stringOfListInfo, listNilName, listConsName, stringName, stringOfListName],
    allowed_axiom, rfl, rfl⟩
  listCons := ⟨listConsInfo, by simp [litEnv, Env.extend, ConstInfo.name, listConsInfo,
    stringInfo, stringOfListInfo, listConsName, stringName, stringOfListName], allowed_axiom,
    rfl, rfl⟩
  string := ⟨stringInfo, by simp [litEnv, Env.extend, ConstInfo.name, stringInfo, stringOfListInfo,
    stringName, stringOfListName], allowed_axiom⟩
  stringOfList := ⟨stringOfListInfo, by simp [litEnv, Env.extend, ConstInfo.name,
    stringOfListInfo], allowed_axiom, rfl, rfl⟩

namespace LiteralControl

/-- **Positive control:** `2 : Nat` in the Prelude's environment. -/
theorem two_typed (pg : ProjGuardPolicy) :
    TypedHasType true pg litEnv (fun _ => False) 0 .safe [] (.lit (.natVal 2)) (.const natName
        []) :=
  ((litEnv_prelude .safe).natLit_typed 2).2

/-- **Positive control:** `"a" : String` in the Prelude's environment. -/
theorem a_typed (pg : ProjGuardPolicy) :
    TypedHasType true pg litEnv (fun _ => False) 0 .safe [] (.lit (.strVal "a"))
      (.const stringName []) :=
  ((litEnv_prelude .safe).strLit_typed "a").2

end LiteralControl

/-! ## 4. The Prelude's `Nat` is necessary -/

/-- No literal occurs in the term. -/
def Expr.noLit : Expr → Bool
  | .lit _ => false
  | .app f a => f.noLit && a.noLit
  | .lam t b | .forallE t b => t.noLit && b.noLit
  | .letE t v b => t.noLit && v.noLit && b.noLit
  | .proj _ _ s => s.noLit
  | _ => true

theorem Expr.noLit_liftN : ∀ (e : Expr) (n c : Nat), (e.liftN n c).noLit = e.noLit
  | .bvar i, n, c => by rw [liftN_bvar]; rfl
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, n, c => by simp [Expr.liftN, noLit, noLit_liftN f, noLit_liftN a]
  | .lam t b, n, c => by simp [Expr.liftN, noLit, noLit_liftN t, noLit_liftN b]
  | .forallE t b, n, c => by simp [Expr.liftN, noLit, noLit_liftN t, noLit_liftN b]
  | .letE t v b, n, c => by simp [Expr.liftN, noLit, noLit_liftN t, noLit_liftN v, noLit_liftN b]
  | .proj _ _ s, n, c => by simp [Expr.liftN, noLit, noLit_liftN s]

theorem Expr.noLit_inst {u : Expr} (hu : u.noLit = true) :
    ∀ (e : Expr) (c : Nat), e.noLit = true → (e.inst u c).noLit = true
  | .bvar i, c, _ => by
      rw [inst_bvar]
      split
      · rfl
      · split
        · rw [noLit_liftN]; exact hu
        · rfl
  | .sort _, _, h | .const _ _, _, h => h
  | .lit _, _, h => by simp [noLit] at h
  | .app f a, c, h => by
      simp only [noLit, Bool.and_eq_true] at h
      simp [Expr.inst, noLit, noLit_inst hu f c h.1, noLit_inst hu a c h.2]
  | .lam t b, c, h => by
      simp only [noLit, Bool.and_eq_true] at h
      simp [Expr.inst, noLit, noLit_inst hu t c h.1, noLit_inst hu b (c + 1) h.2]
  | .forallE t b, c, h => by
      simp only [noLit, Bool.and_eq_true] at h
      simp [Expr.inst, noLit, noLit_inst hu t c h.1, noLit_inst hu b (c + 1) h.2]
  | .letE t v b, c, h => by
      simp only [noLit, Bool.and_eq_true] at h
      simp [Expr.inst, noLit, noLit_inst hu t c h.1.1, noLit_inst hu v c h.1.2,
        noLit_inst hu b (c + 1) h.2]
  | .proj _ _ s, c, h => by
      simp only [noLit] at h
      simp [Expr.inst, noLit, noLit_inst hu s c h]

theorem Expr.noLit_instL (ls : List VLevel) : ∀ e : Expr, (e.instL ls).noLit = e.noLit
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by simp [Expr.instL, noLit, noLit_instL ls f, noLit_instL ls a]
  | .lam t b => by simp [Expr.instL, noLit, noLit_instL ls t, noLit_instL ls b]
  | .forallE t b => by simp [Expr.instL, noLit, noLit_instL ls t, noLit_instL ls b]
  | .letE t v b => by simp [Expr.instL, noLit, noLit_instL ls t, noLit_instL ls v, noLit_instL ls b]
  | .proj _ _ s => by simp [Expr.instL, noLit, noLit_instL ls s]

/-- No literal occurs in the local declaration. -/
def LocalDecl.noLit : LocalDecl → Bool
  | .cdecl t => t.noLit
  | .ldecl t v => t.noLit && v.noLit

theorem lookupTy_noLit {Γ : List LocalDecl} {i : Nat} {A : Expr} (h : LocalTyLookup Γ i A) :
    Γ.all LocalDecl.noLit = true → A.noLit = true := by
  induction h with
  | zeroC =>
      intro hΓ; simp only [List.all_cons, LocalDecl.noLit, Bool.and_eq_true] at hΓ
      rw [Expr.noLit_liftN]; exact hΓ.1
  | zeroL =>
      intro hΓ; simp only [List.all_cons, LocalDecl.noLit, Bool.and_eq_true] at hΓ
      rw [Expr.noLit_liftN]; exact hΓ.1.1
  | succ _ ih =>
      intro hΓ; simp only [List.all_cons, Bool.and_eq_true] at hΓ
      rw [Expr.noLit_liftN]; exact ih hΓ.2

theorem lookupVal_noLit {Γ : List LocalDecl} {i : Nat} {v A : Expr} (h : LocalValLookup Γ i v A) :
    Γ.all LocalDecl.noLit = true → v.noLit = true ∧ A.noLit = true := by
  induction h with
  | zero =>
      intro hΓ; simp only [List.all_cons, LocalDecl.noLit, Bool.and_eq_true] at hΓ
      rw [Expr.noLit_liftN, Expr.noLit_liftN]; exact ⟨hΓ.1.2, hΓ.1.1⟩
  | succ _ ih =>
      intro hΓ; simp only [List.all_cons, Bool.and_eq_true] at hΓ
      rw [Expr.noLit_liftN, Expr.noLit_liftN]; exact ih hΓ.2

/-- An environment with an axiom `Nat : Type` in place of the Prelude's inductive type. -/
def natAxiomInfo : ConstInfo := .axiomInfo natName 0 (.sort (.succ .zero)) false

def natEnv : Env := Env.empty.extend natAxiomInfo

theorem natEnv_lookup {c : Name} {ci : ConstInfo} (h : natEnv.lookup c = some ci) :
    c = natName ∧ ci = natAxiomInfo := by
  by_cases hc : c = natName
  · subst hc
    simp only [natEnv, Env.extend, natAxiomInfo, ConstInfo.name, ↓reduceIte, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  · simp [natEnv, Env.extend, Env.empty, natAxiomInfo, ConstInfo.name, hc] at h

/-- **The Prelude's `Nat` is necessary.** In `natEnv` (no equations), no derivable judgment
mentions a literal: every rule that introduces one needs the canonical inductive `Nat` or a
declared `String`. -/
theorem natEnv_noLit {ext : Bool} {pg : ProjGuardPolicy} {U : Nat} {safety : DefinitionSafety}
    {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (H : TypedDefEq ext pg natEnv (fun _ => False) U safety Γ e₁ e₂ A) :
    Γ.all LocalDecl.noLit = true → e₁.noLit = true ∧ e₂.noLit = true ∧ A.noLit = true := by
  induction H with
  | bvar hl => intro hΓ; exact ⟨rfl, rfl, lookupTy_noLit hl hΓ⟩
  | symm _ ih => intro hΓ; obtain ⟨a, b, c⟩ := ih hΓ; exact ⟨b, a, c⟩
  | trans _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).2.1, (ih1 hΓ).2.2⟩
  | sortDF => intro _; exact ⟨rfl, rfl, rfl⟩
  | constDF hc =>
      intro _
      obtain ⟨-, rfl⟩ := natEnv_lookup hc
      exact ⟨rfl, rfl, by rw [Expr.noLit_instL]; rfl⟩
  | appDF _ _ ihf iha =>
      intro hΓ
      obtain ⟨hf, hf', hfa⟩ := ihf hΓ
      obtain ⟨ha, ha', _⟩ := iha hΓ
      simp only [Expr.noLit, Bool.and_eq_true] at hfa
      exact ⟨by simp [Expr.noLit, hf, ha], by simp [Expr.noLit, hf', ha'], Expr.noLit_inst ha _ 0
          hfa.2⟩
  | lamDF _ _ ihA ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hb, hb', hB⟩ := ihb (by simp [List.all_cons, LocalDecl.noLit, hA, hΓ])
      exact ⟨by simp [Expr.noLit, hA, hb], by simp [Expr.noLit, hA', hb'], by simp [Expr.noLit,
          hA, hB]⟩
  | forallEDF _ _ ihA ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hb, hb', _⟩ := ihb (by simp [List.all_cons, LocalDecl.noLit, hA, hΓ])
      exact ⟨by simp [Expr.noLit, hA, hb], by simp [Expr.noLit, hA', hb'], rfl⟩
  | defeqDF _ _ ihAB ihe => intro hΓ; exact ⟨(ihe hΓ).1, (ihe hΓ).2.1, (ihAB hΓ).2.1⟩
  | beta _ _ ihe iha =>
      intro hΓ
      obtain ⟨ha, _, hA⟩ := iha hΓ
      obtain ⟨he, _, hB⟩ := ihe (by simp [List.all_cons, LocalDecl.noLit, hA, hΓ])
      exact ⟨by simp [Expr.noLit, hA, he, ha], Expr.noLit_inst ha _ 0 he, Expr.noLit_inst ha _ 0 hB⟩
  | eta _ ih =>
      intro hΓ
      obtain ⟨he, _, hP⟩ := ih hΓ
      simp only [Expr.noLit, Bool.and_eq_true] at hP
      exact ⟨by simp [Expr.noLit, Expr.noLit_liftN, hP.1, he], he, by simp [Expr.noLit, hP.1, hP.2]⟩
  | proofIrrel _ _ _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).1, (ih1 hΓ).2.2⟩
  | delta hc _ hdv =>
      intro _
      obtain ⟨-, rfl⟩ := natEnv_lookup hc
      cases hdv
  | extra hdf => exact hdf.elim
  | bvarZeta _ hl => intro hΓ; exact ⟨rfl, (lookupVal_noLit hl hΓ).1, (lookupVal_noLit hl hΓ).2⟩
  | letDF _ _ _ _ ihA ihv ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hv, hv', _⟩ := ihv hΓ
      obtain ⟨hb, hb', hB⟩ := ihb (by simp [List.all_cons, LocalDecl.noLit, hA, hv, hΓ])
      exact ⟨by simp [Expr.noLit, hA, hv, hb], by simp [Expr.noLit, hA', hv', hb'],
        Expr.noLit_inst hv _ 0 hB⟩
  | zeta _ _ _ ihv ihb =>
      intro hΓ
      obtain ⟨hv, _, hA⟩ := ihv hΓ
      obtain ⟨hb, _, hB⟩ := ihb (by simp [List.all_cons, LocalDecl.noLit, hA, hv, hΓ])
      exact ⟨by simp [Expr.noLit, hA, hv, hb], Expr.noLit_inst hv _ 0 hb, Expr.noLit_inst hv _ 0 hB⟩
  | natLitDF _ hnat =>
      intro _
      have := (natEnv_lookup hnat).2
      cases this
  | strLitDF _ hstr =>
      intro _
      obtain ⟨_, hci, _⟩ := hstr
      have := (natEnv_lookup hci).1
      simp [stringName, natName] at this
  | projDF _ hl =>
      intro _
      have := (natEnv_lookup hl).2
      cases this
  | projBeta _ hl =>
      intro _
      have := (natEnv_lookup hl).2
      cases this
  | structEta _ hl =>
      intro _
      have := (natEnv_lookup hl).2
      cases this

/-! ## 4. The core judgment introduces no literal -/

/-- No literal occurs in the record's type, nor in the value `delta` unfolds. -/
def ConstInfo.noLit (ci : ConstInfo) : Bool :=
  ci.type.noLit && match ci.deltaValue? with
    | some v => v.noLit
    | none => true

/-- No literal occurs in the equation. -/
def Equation.noLit (df : Equation) : Bool := df.lhs.noLit && df.rhs.noLit && df.type.noLit

/-- **The core judgment introduces no literal.** Without Lean's extensions, when no record of the
environment, no equation and no local declaration holds a literal, no derivable judgment does:
only the extension rules `natLitDF` and `strLitDF` introduce one. -/
theorem TypedDefEq.noLit_core {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
    {safety : DefinitionSafety} {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (hE : ∀ c ci, E.lookup c = some ci → ci.noLit = true)
    (heqs : ∀ df, eqs df → df.noLit = true)
    (H : TypedDefEq false pg E eqs U safety Γ e₁ e₂ A) :
    Γ.all LocalDecl.noLit = true → e₁.noLit = true ∧ e₂.noLit = true ∧ A.noLit = true := by
  induction H with
  | bvar hl => intro hΓ; exact ⟨rfl, rfl, lookupTy_noLit hl hΓ⟩
  | symm _ ih => intro hΓ; obtain ⟨a, b, c⟩ := ih hΓ; exact ⟨b, a, c⟩
  | trans _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).2.1, (ih1 hΓ).2.2⟩
  | sortDF => intro _; exact ⟨rfl, rfl, rfl⟩
  | constDF hc =>
      intro _
      have h := hE _ _ hc
      simp only [ConstInfo.noLit, Bool.and_eq_true] at h
      exact ⟨rfl, rfl, by rw [Expr.noLit_instL]; exact h.1⟩
  | appDF _ _ ihf iha =>
      intro hΓ
      obtain ⟨hf, hf', hfa⟩ := ihf hΓ
      obtain ⟨ha, ha', _⟩ := iha hΓ
      simp only [Expr.noLit, Bool.and_eq_true] at hfa
      exact ⟨by simp [Expr.noLit, hf, ha], by simp [Expr.noLit, hf', ha'], Expr.noLit_inst ha _ 0
          hfa.2⟩
  | lamDF _ _ ihA ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hb, hb', hB⟩ := ihb (by simp [List.all_cons, LocalDecl.noLit, hA, hΓ])
      exact ⟨by simp [Expr.noLit, hA, hb], by simp [Expr.noLit, hA', hb'], by simp [Expr.noLit,
          hA, hB]⟩
  | forallEDF _ _ ihA ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hb, hb', _⟩ := ihb (by simp [List.all_cons, LocalDecl.noLit, hA, hΓ])
      exact ⟨by simp [Expr.noLit, hA, hb], by simp [Expr.noLit, hA', hb'], rfl⟩
  | defeqDF _ _ ihAB ihe => intro hΓ; exact ⟨(ihe hΓ).1, (ihe hΓ).2.1, (ihAB hΓ).2.1⟩
  | beta _ _ ihe iha =>
      intro hΓ
      obtain ⟨ha, _, hA⟩ := iha hΓ
      obtain ⟨he, _, hB⟩ := ihe (by simp [List.all_cons, LocalDecl.noLit, hA, hΓ])
      exact ⟨by simp [Expr.noLit, hA, he, ha], Expr.noLit_inst ha _ 0 he, Expr.noLit_inst ha _ 0 hB⟩
  | eta _ ih =>
      intro hΓ
      obtain ⟨he, _, hP⟩ := ih hΓ
      simp only [Expr.noLit, Bool.and_eq_true] at hP
      exact ⟨by simp [Expr.noLit, Expr.noLit_liftN, hP.1, he], he, by simp [Expr.noLit, hP.1, hP.2]⟩
  | proofIrrel _ _ _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).1, (ih1 hΓ).2.2⟩
  | delta hc _ hdv =>
      intro _
      have h := hE _ _ hc
      simp only [ConstInfo.noLit, hdv, Bool.and_eq_true] at h
      exact ⟨rfl, by rw [Expr.noLit_instL]; exact h.2, by rw [Expr.noLit_instL]; exact h.1⟩
  | extra hdf =>
      intro _
      have h := heqs _ hdf
      simp only [Equation.noLit, Bool.and_eq_true] at h
      exact ⟨by rw [Expr.noLit_instL]; exact h.1.1, by rw [Expr.noLit_instL]; exact h.1.2,
        by rw [Expr.noLit_instL]; exact h.2⟩
  | bvarZeta h | letDF h | zeta h | natLitDF h | strLitDF h | projDF h | projBeta h
  | structEta h => cases h

/-- **Without the Prelude's `Nat`, no literal is typed.** -/
theorem natLit_needs_prelude {ext : Bool} {pg : ProjGuardPolicy} {U : Nat}
    {safety : DefinitionSafety} (n : Nat) (A : Expr) :
    ¬ TypedHasType ext pg natEnv (fun _ => False) U safety [] (.lit (.natVal n)) A := fun h => by
  have := (natEnv_noLit h rfl).1
  simp [Expr.noLit] at this

end Mettapedia.Languages.Lean.Spec
