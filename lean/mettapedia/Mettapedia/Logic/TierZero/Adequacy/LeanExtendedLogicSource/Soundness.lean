module

public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Environment

/-!
# What the page derives is typed equality

A context `Γ` of the specification gives the hypotheses `hyps Γ`: `x ∈ A` for each variable, and `vlookup(x, v, A)` for
each variable of a `let`. `Means Γ j` is what the judgment `j` says about `Γ`, by the specification: typed equality for
`≡`, the type and the value of a variable for `∈` and `vlookup`, equal levels for `≈`.

Whatever the inferences of the page and of the environment derive from `hyps Γ` holds in `Γ` (`means_of_derivable`).

No condition on the environment is needed here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource

open Lean (DefinitionSafety)
open Lean4Lean (VLevel)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open Mettapedia.Languages.Lean.Spec
open Mettapedia.TypeTheory.TelescopeJudgment

/-! ## The hypotheses of a context -/

/-- **The hypotheses of a context**, the most recent variable first. -/
def hyps : List LocalDecl → List J
  | [] => []
  | .cdecl A :: Γ => lookupJ (.bvar 0) A.lift :: past 1 (hyps Γ)
  | .ldecl A v :: Γ => vlookupJ (.bvar 0) v.lift A.lift :: lookupJ (.bvar 0) A.lift :: past 1 (hyps Γ)

theorem lookup_past (i : ℕ) (A : Expr) :
    actJ (model Expr) extendedDecls (· + 1) (lookupJ (.bvar i) A) = lookupJ (.bvar (i + 1)) A.lift := by
  rw [lift_eq]
  rfl

theorem vlookup_past (i : ℕ) (v A : Expr) : actJ (model Expr) extendedDecls (· + 1) (vlookupJ (.bvar i) v A) =
    vlookupJ (.bvar (i + 1)) v.lift A.lift := by
  rw [lift_eq, lift_eq]
  rfl

theorem lookup_mem {Γ : List LocalDecl} {i : ℕ} {A : Expr} (h : LocalTyLookup Γ i A) :
    lookupJ (.bvar i) A ∈ hyps Γ := by
  induction h with
  | zeroC => exact .head _
  | zeroL => exact .tail _ (.head _)
  | @succ d Γ i A _ ih =>
    have older : lookupJ (.bvar (i + 1)) A.lift ∈ past 1 (hyps Γ) :=
      List.mem_map.mpr ⟨_, ih, lookup_past i A⟩
    cases d with
    | cdecl => exact .tail _ older
    | ldecl => exact .tail _ (.tail _ older)

theorem vlookup_mem {Γ : List LocalDecl} {i : ℕ} {v A : Expr} (h : LocalValLookup Γ i v A) :
    vlookupJ (.bvar i) v A ∈ hyps Γ := by
  induction h with
  | zero => exact .head _
  | @succ d Γ i v A _ ih =>
    have older : vlookupJ (.bvar (i + 1)) v.lift A.lift ∈ past 1 (hyps Γ) :=
      List.mem_map.mpr ⟨_, ih, vlookup_past i v A⟩
    cases d with
    | cdecl => exact .tail _ older
    | ldecl => exact .tail _ (.tail _ older)

/-- Each hypothesis of a context is a lookup of the specification. -/
theorem of_mem_hyps : ∀ {Γ : List LocalDecl} {j : J}, j ∈ hyps Γ →
    (∃ i A, j = lookupJ (.bvar i) A ∧ LocalTyLookup Γ i A) ∨
      ∃ i v A, j = vlookupJ (.bvar i) v A ∧ LocalValLookup Γ i v A
  | d :: Γ, j, h => by
    have older (h : j ∈ past 1 (hyps Γ)) : (∃ i A, j = lookupJ (.bvar i) A ∧ LocalTyLookup (d :: Γ) i A) ∨
        ∃ i v A, j = vlookupJ (.bvar i) v A ∧ LocalValLookup (d :: Γ) i v A := by
      obtain ⟨k, member, rfl⟩ := List.mem_map.mp h
      rcases of_mem_hyps member with ⟨i, A, rfl, found⟩ | ⟨i, v, A, rfl, found⟩
      · exact .inl ⟨i + 1, A.lift, lookup_past i A, .succ found⟩
      · exact .inr ⟨i + 1, v.lift, A.lift, vlookup_past i v A, .succ found⟩
    cases d with
    | cdecl A =>
      rcases List.mem_cons.mp h with rfl | h
      · exact .inl ⟨0, A.lift, rfl, .zeroC⟩
      · exact older h
    | ldecl A v =>
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr ⟨0, v.lift, A.lift, rfl, .zero⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl ⟨0, A.lift, rfl, .zeroL⟩
        · exact older h

/-! ## The meaning of the judgments -/

variable (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) (U : ℕ) (safety : DefinitionSafety)

/-- **What a judgment of the page says about a context**, by the specification. -/
def Means (Γ : List LocalDecl) : J → Prop
  | (⟨0, _⟩, [.term e, .term e', .term A]) => TypedDefEq true pg E eqs U safety Γ e e' A
  | (⟨1, _⟩, [.term x, .term A]) => ∃ i, x = .bvar i ∧ LocalTyLookup Γ i A
  | (⟨2, _⟩, [.level l, .level m]) => l.WF U ∧ m.WF U ∧ l ≈ m
  | (⟨3, _⟩, [.term x, .term v, .term A]) => ∃ i, x = .bvar i ∧ LocalValLookup Γ i v A
  | _ => False

variable {pg E eqs U safety} {Γ : List LocalDecl}

/-- The levels of the premises of a constant. -/
theorem levels_mean : ∀ {ls ms : List VLevel}, ls.length = ms.length →
    (∀ p ∈ (List.zipWith levelJ ls ms : List J), Means pg E eqs U safety Γ p) →
      (∀ l ∈ ls, l.WF U) ∧ (∀ m ∈ ms, m.WF U) ∧ List.Forall₂ (· ≈ ·) ls ms
  | [], [], _, _ => ⟨nofun, nofun, .nil⟩
  | l :: ls, m :: ms, length, h => by
    obtain ⟨wf, wf', same⟩ : l.WF U ∧ m.WF U ∧ l ≈ m := h _ (.head _)
    obtain ⟨wfs, wfs', sames⟩ := levels_mean (by simpa using length) fun p member => h p (.tail _ member)
    exact ⟨List.forall_mem_cons.mpr ⟨wf, wfs⟩, List.forall_mem_cons.mpr ⟨wf', wfs'⟩, .cons same sames⟩

theorem levels_wf {ls : List VLevel}
    (h : ∀ p ∈ (ls.map fun l => levelJ l l : List J), Means pg E eqs U safety Γ p) : ∀ l ∈ ls, l.WF U :=
  fun l member => (h _ (List.mem_map_of_mem member) : l.WF U ∧ l.WF U ∧ l ≈ l).1

/-! ## The inferences hold -/

/-- **A field has its declared type** with the parameters and the projections put in: the specification's walk to it
exists. -/
theorem field_mean {S : StructureDecl} {ls : List VLevel} {params indices : List Expr} {e e' : Expr} {i : ℕ}
    {l v : VLevel} (declared : S.DeclaredIn E) (stands : S.Stands) (wf : S.ctorType.LevelWF S.ctorLevels)
    (inside : i < S.fields)
    (hp : params.length = S.params) (hi : indices.length = S.indices) (hl : ls.length = S.levels)
    (hl' : ls.length = S.ctorLevels) (wf' : ∀ l ∈ ls, l.WF U)
    (type : TypedDefEq true pg E eqs U safety Γ (S.app ls (params ++ indices)) (S.app ls (params ++ indices))
      (.sort (S.sort.inst ls)))
    (element : TypedDefEq true pg E eqs U safety Γ e e' (S.app ls (params ++ indices)))
    (field : TypedDefEq true pg E eqs U safety Γ (S.fieldType ls params e i) (S.fieldType ls params e i) (.sort l))
    (unfolded : ∀ p ∈ S.unfolded ls v, Means pg E eqs U safety Γ p)
    (allowed : projFieldAllowed pg (S.sort.inst ls) l)
    (earlier : ¬ projStructNeverProp pg (S.sort.inst ls) → ∀ k ∈ S.mentionedBefore i,
      TypedDefEq true pg E eqs U safety Γ (S.fieldType ls params e k) (S.fieldType ls params e k) (.sort .zero)) :
    TypedDefEq true pg E eqs U safety Γ (.proj S.name i e) (.proj S.name i e') (S.fieldType ls params e i) := by
  obtain ⟨_, _, _, _, former⟩ := declared.type
  obtain ⟨_, ctor⟩ := declared.ctor
  have inΔ : S.params + i < S.telescope.length := by rw [declared.telescope_length]; omega
  have inArgs : S.params + i ≤ (params ++ S.projections e i).length := by
    rw [List.length_append, StructureDecl.length_projections, hp]
  have walk := walk_exists (ls := ls) (B := S.result) inΔ.le inArgs
  have parts {k : ℕ} (small : k < S.params + i) := walk.parts inΔ.le inArgs small
  have last := walk.type inΔ.le inArgs _ le_rfl
  rw [typeAt_step inΔ, ← StructureDecl.fieldType_eq hp le_rfl] at last
  refine .projDF rfl former ctor stands (fun hidden => unfolded _ (StructureDecl.mem_unfolded.mpr ⟨hidden, rfl⟩))
    declared.telescope_length inside hp hi hl hl' wf' wf type element walk.types_length walk.domains_length
    walk.bodies_length walk.start walk.step walk.next ?_ last field allowed
  intro k above maybe mentioned
  have position : S.params + (k.val - S.params) = k.val := by omega
  have small : k.val - S.params < i := by omega
  rw [(parts k.isLt).2, bodyAt_depends] at mentioned
  rw [(parts k.isLt).1, ← position, ← StructureDecl.fieldType_eq hp small.le]
  exact earlier maybe _ (StructureDecl.mem_mentionedBefore.mpr ⟨small, by rw [position]; exact mentioned⟩)

/-- **The inferences of the environment hold.** -/
theorem added_mean {ps : List J} {j : J} (h : Added pg E eqs U safety ps j)
    (premises : ∀ p ∈ ps, Means pg E eqs U safety Γ p) : Means pg E eqs U safety Γ j := by
  cases h with
  | level wf wf' same => exact ⟨wf, wf', same⟩
  | constant found allowed closed wf length length' =>
    obtain ⟨wfs, wfs', same⟩ := levels_mean (length.trans length'.symm) premises
    exact .constDF found allowed wf wfs wfs' length same
  | unfolding found allowed value closed closed' wf wf' length =>
    exact .delta found allowed value wf wf' (levels_wf premises) length
  | equation holds allowed closed₁ closed₂ closed₃ wf₁ wf₂ wf₃ length =>
    exact .extra holds allowed wf₁ wf₂ wf₃ (levels_wf premises) length
  | natLiteral found => exact .natLitDF rfl found (premises _ (.head _))
  | strLiteral found allowed => exact .strLitDF rfl ⟨_, found, allowed⟩ (premises _ (.head _))
  | field declared stands wf inside hp hi hl hl' wf' never =>
    exact field_mean declared stands wf inside hp hi hl hl' wf' (premises _ (.head _)) (premises _ (.tail _ (.head _)))
      (premises _ (.tail _ (.tail _ (.head _)))) (fun p member => premises p (List.mem_append_right _ member))
      (.inl never) fun maybe => absurd never maybe
  | proofField declared stands wf inside hp hi hl hl' wf' zero =>
    exact field_mean declared stands wf inside hp hi hl hl' wf' (premises _ (.head _)) (premises _ (.tail _ (.head _)))
      (premises _ (.tail _ (.tail _ (.head _))))
      (fun p member => premises p (List.mem_append_left _ (List.mem_append_right _ member))) (.inr zero)
      fun _ k member => premises _ (List.mem_append_right _ (List.mem_map_of_mem member))
  | @constructed S ls args a A i declared inside length here hl =>
    obtain ⟨_, _, _, _, former⟩ := declared.type
    obtain ⟨_, ctor⟩ := declared.ctor
    have inΔ : S.params + S.fields ≤ S.telescope.length := declared.telescope_length.ge
    have walk := walk_exists (ls := ls) (B := S.result) inΔ length.ge
    refine .projBeta rfl former ctor declared.telescope_length hl inside length here
      walk.types_length walk.domains_length walk.bodies_length walk.start walk.step walk.next (fun k => ?_)
      (premises _ (.head _)) (premises _ (.tail _ (.head _)))
    have small : k.val < args.length := by omega
    have argument := premises (typed args[k.val] (S.argType ls (args.take k.val)))
      (.tail _ (.tail _ (List.mem_mapIdx.mpr ⟨k.val, small, rfl⟩)))
    rw [(walk.parts inΔ length.ge k.isLt).1, ← StructureDecl.argType_eq small.le,
      show args.getD k.val (.sort .zero) = args[k.val] by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem small, Option.getD_some]]
    exact argument
  | @eta S ls params e declared none same hp hl =>
    obtain ⟨_, _, _, _, former⟩ := declared.type
    obtain ⟨_, ctor⟩ := declared.ctor
    rw [none, same] at former
    exact .structEta rfl former ctor declared.telescope_length hl hp (premises _ (.head _))
      (premises _ (.tail _ (.head _)))

variable (pg E eqs U safety)

/-- The sequents that hold: every context with these hypotheses makes the judgment true. -/
def Holding : Sequents (model Expr) extendedDecls := fun n H j =>
  ∀ Γ : List LocalDecl, Γ.length = n → hyps Γ = H → Means pg E eqs U safety Γ j

theorem holding_core : SaysCore (Holding pg E eqs U safety) where
  var h Γ length same := by
    obtain ⟨i, rfl, found⟩ := h Γ length same
    exact .bvar found
  symm h Γ length same := .symm (h Γ length same)
  trans h h' Γ length same := .trans (h Γ length same) (h' Γ length same)
  sortEq h Γ length same := by
    obtain ⟨wf, wf', equal⟩ := h Γ length same
    exact .sortDF wf wf' equal
  app h h' Γ length same := .appDF (h Γ length same) (h' Γ length same)
  lam {n H A C u b d B} h h' Γ length same :=
    .lamDF (h Γ length same) (h' (.cdecl A :: Γ) (by simp [length]) (by rw [hyps, same, lift_eq]; rfl))
  pi {n H A C u v b d} h h' Γ length same :=
    .forallEDF (h Γ length same) (h' (.cdecl A :: Γ) (by simp [length]) (by rw [hyps, same, lift_eq]; rfl))
  conv h h' Γ length same := .defeqDF (h Γ length same) (h' Γ length same)
  beta {n H A e B a} h h' Γ length same :=
    .beta (h (.cdecl A :: Γ) (by simp [length]) (by rw [hyps, same, lift_eq]; rfl)) (h' Γ length same)
  eta {n H e A B} h Γ length same := by
    show TypedDefEq true pg E eqs U safety Γ (.lam A (.app (renameExpr (· + 1) e) (.bvar 0))) e (.forallE A B)
    rw [← lift_eq]
    exact .eta (h Γ length same)
  proofIrrel h h' h'' Γ length same := .proofIrrel (h Γ length same) (h' Γ length same) (h'' Γ length same)

theorem holding_extended : SaysExtended (Holding pg E eqs U safety) where
  varZeta h Γ length same := by
    obtain ⟨i, rfl, found⟩ := h Γ length same
    exact .bvarZeta rfl found
  letE {n H A C u v w b d B} h h' h'' Γ length same := .letDF rfl (h Γ length same) (h' Γ length same)
    (h'' (.ldecl A v :: Γ) (by simp [length]) (by rw [hyps, same]))
  zeta {n H v A b B} h h' Γ length same := .zeta rfl (h Γ length same)
    (h' (.ldecl A v :: Γ) (by simp [length]) (by rw [hyps, same]))

variable {pg E eqs U safety}

/-- **What the page and the environment derive from the hypotheses of a context holds in it.** -/
theorem means_of_derivable {j : J} (h : Derivable (sum (signature (model Expr) extendedDecls extendedRows)
    (environment pg E eqs U safety)) Γ.length (hyps Γ) j) : Means pg E eqs U safety Γ j := by
  refine derivable_iff_forall.mp h (Holding pg E eqs U safety) ?_ (respects_sum.mpr ⟨?_, ?_⟩) Γ rfl rfl
  · rintro n H j member Γ - rfl
    rcases of_mem_hyps member with ⟨i, A, rfl, found⟩ | ⟨i, v, A, rfl, found⟩
    · exact ⟨i, rfl, found⟩
    · exact ⟨i, rfl, found⟩
  · exact respects_signature.mpr
      (obeys_extended_iff.mpr ⟨holding_core pg E eqs U safety, holding_extended pg E eqs U safety⟩)
  · exact respects_environment.mpr fun n H ps j added premises Γ length same =>
      added_mean added fun p member => premises p member Γ length same

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource
