module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Symbols
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Sorts

/-!
# The terms that one writes on the page

`Plain` are the terms written with the operations of the page and with names, at the sorts `Prop`, `Set`, type variables
and functions between such sorts. The other terms contain operations that every definition language has, such as an
explicit substitution, for which the page has no equation.

A term is plain when its first operation is one of the page at plain sorts, or a name, and its arguments are plain
(`plain_op`); `plain_Ap`, `plain_Lam`, `plain_Imp` and `plain_All` say this for the operations of the core.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor Parameter Ty)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)

variable {ks : List (Parametric.Scheme H Constructor)} {d : Nat} {Γ : List (Srt d)} {a b s : Srt d}

/-! ## Plain sorts of functions -/

theorem plain_fnB : ∀ {bs : List (Srt d)} {s : Srt d}, PlainSort (fnB bs s) → (∀ b ∈ bs, PlainSort b) ∧ PlainSort s
  | [], _, h => ⟨by simp, h⟩
  | b :: bs, s, h => by
    obtain ⟨rest, last⟩ := plain_fnB (bs := bs) (s := fn b s) h
    exact ⟨List.forall_mem_cons.mpr ⟨(plain_fn last).1, rest⟩, (plain_fn last).2⟩

theorem plain_funs : ∀ {places : List (List (Srt d) × Srt d)} {b : Srt d}, PlainSort (funs id places b) →
    (∀ p ∈ places, PlainSort (fnB p.1 p.2)) ∧ PlainSort b
  | [], _, h => ⟨by simp, h⟩
  | _ :: places, b, h => by
    obtain ⟨rest, last⟩ := plain_funs (places := places) (b := b) (plain_fn h).2
    exact ⟨List.forall_mem_cons.mpr ⟨(plain_fn h).1, rest⟩, last⟩

/-! ## The sorts in a term -/

section
variable {U : Type} {F : Frame (Constructor.signature (Terms ks) U)}

/-- The sorts that are chosen for parameters, in the order of these. -/
def chosen {names : List String} (τ : Parameter names → Ty H U) : List (Ty H U) := names.attach.map τ

/-- The sorts for the parameters of a symbol. -/
def Symbol.sorts : Symbol F → List (Ty H U)
  | .operation _ τ => chosen τ
  | .name _ => []

/-- The sorts at which an operation of the page is used. The operations of the framework have none. -/
def sortsOf : {s : Ty H U} → (Ops F).Op s → Option (List (Ty H U))
  | _, .inr _ => some []
  | _, .inl ⟨.declared ⟨.inl i, τ⟩, _⟩ => some (chosen (names := ((constructors ++ ks).get i).names) (kernel! τ))
  | _, .inl _ => none

mutual
/-- The sorts at which the operations in a term are used, if all of these are operations of the page or names. -/
def sortsIn : {Γ : List (Ty H U)} → {s : Ty H U} → T F Γ s → Option (List (Ty H U))
  | _, _, .var _ => some []
  | _, _, .op o xs => (sortsOf o).bind fun as => (sortsInArgs xs).map (as ++ ·)

def sortsInArgs : {places : List (List (Ty H U) × Ty H U)} → {Γ : List (Ty H U)} → Args (Ops F) places Γ →
    Option (List (Ty H U))
  | _, _, .nil => some []
  | _, _, .cons x xs => (sortsIn x).bind fun as => (sortsInArgs xs).map (as ++ ·)
end
end

/-! ## Plain terms -/

variable {B : Frame (Constructor.signature (Terms ks) (Params d))}

/-- **The terms that are written with the operations of the page and with names**, at the sorts `Prop`, `Set`, type
variables, and functions between such sorts. -/
def Plain (t : T B Γ s) : Prop := ∃ as, sortsIn t = some as ∧ ∀ a ∈ as, PlainSort a

/-- The same for the arguments of an operation. -/
def PlainArgs {places : List (List (Srt d) × Srt d)} (xs : Args (Ops B) places Γ) : Prop :=
  ∃ as, sortsInArgs xs = some as ∧ ∀ a ∈ as, PlainSort a

/-- Two parts whose sorts are collected one after the other. -/
theorem plain_append {x y : Option (List (Srt d))} :
    (∃ as, (x.bind fun as => y.map (as ++ ·)) = some as ∧ ∀ a ∈ as, PlainSort a) ↔
      (∃ as, x = some as ∧ ∀ a ∈ as, PlainSort a) ∧ ∃ as, y = some as ∧ ∀ a ∈ as, PlainSort a := by
  constructor
  · rintro ⟨cs, found, plain⟩
    obtain ⟨as, one, rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨bs, two, rfl⟩ := Option.map_eq_some_iff.mp rest
    exact ⟨⟨as, one, fun a mem => plain a (List.mem_append_left _ mem)⟩,
      ⟨bs, two, fun a mem => plain a (List.mem_append_right _ mem)⟩⟩
  · rintro ⟨⟨as, one, plain⟩, ⟨bs, two, plains⟩⟩
    refine ⟨as ++ bs, Option.bind_eq_some_iff.mpr ⟨as, one, Option.map_eq_some_iff.mpr ⟨bs, two, rfl⟩⟩, ?_⟩
    exact List.forall_mem_append.mpr ⟨plain, plains⟩

/-- A term is plain when its first operation is one of the page at plain sorts, or a name, and its arguments are
plain. -/
theorem plain_op {o : (Ops B).Op s} {xs : Args (Ops B) ((Ops B).arity o) Γ} :
    Plain (.op o xs : T B Γ s) ↔ (∃ as, sortsOf o = some as ∧ ∀ a ∈ as, PlainSort a) ∧ PlainArgs xs := plain_append

theorem plain_cons {bs : List (Srt d)} {places : List (List (Srt d) × Srt d)} {x : T B (bs ++ Γ) s}
    {xs : Args (Ops B) places Γ} : PlainArgs (.cons x xs) ↔ Plain x ∧ PlainArgs xs := plain_append

theorem plain_nil : PlainArgs (.nil : Args (Ops B) [] Γ) := ⟨[], rfl, by simp⟩

/-- The sorts at which the first operation of a term is used. -/
theorem plain_sortsOf {o : (Ops B).Op s} {as : List (Srt d)} (sorts : sortsOf o = some as) :
    (∃ as, sortsOf o = some as ∧ ∀ a ∈ as, PlainSort a) ↔ ∀ a ∈ as, PlainSort a :=
  ⟨fun ⟨_, found, plain⟩ => Option.some.inj (sorts.symm.trans found) ▸ plain, fun plain => ⟨as, sorts, plain⟩⟩

theorem plain_chosen {params : List String} {τ : Parameter params → Srt d} :
    (∀ x, PlainSort (τ x)) ↔ ∀ a ∈ chosen τ, PlainSort a := by
  refine ⟨fun plain a mem => ?_, fun plain x => plain _ (List.mem_map_of_mem (List.mem_attach _ x))⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp mem
  exact plain x

/-- The sorts of an operation of the page are plain. -/
theorem plain_sorts {i : Fin (constructors ++ ks).length} {τ : Parameter ((constructors ++ ks).get i).names → Srt d}
    (h : ∃ as, sortsOf (F := B) (.inl ⟨.declared ⟨.inl i, kernel! τ⟩, rfl⟩) = some as ∧ ∀ a ∈ as, PlainSort a)
    (x : Parameter ((constructors ++ ks).get i).names) : PlainSort (τ x) := by
  obtain ⟨as, found, plain⟩ := h
  obtain rfl := Option.some.inj found
  exact plain_chosen.mpr plain x

/-! ## The operations of the page -/

/-- `f x` is plain. -/
theorem plain_Ap {f : T B Γ (fn a b)} {x : T B Γ a} :
    Plain (Ap f x) ↔ (PlainSort a ∧ PlainSort b) ∧ Plain f ∧ Plain x := by
  refine (plain_op.trans (and_congr (plain_sortsOf (as := [a, b]) (by kernel_rfl)) plain_cons)).trans ?_
  refine and_congr (by simp) (and_congr .rfl (plain_cons.trans (and_iff_left plain_nil)))

/-- `fun x => t` is plain. -/
theorem plain_Lam {t : T B (a :: Γ) b} : Plain (Lam t) ↔ (PlainSort a ∧ PlainSort b) ∧ Plain t := by
  refine (plain_op.trans (and_congr (plain_sortsOf (as := [a, b]) (by kernel_rfl)) plain_cons)).trans ?_
  exact and_congr (by simp) (and_iff_left plain_nil)

/-- `p -> q` is plain. -/
theorem plain_Imp {p q : T B Γ prop} : Plain (Imp p q) ↔ Plain p ∧ Plain q := by
  refine (plain_op.trans (and_congr (plain_sortsOf (as := []) (by kernel_rfl)) plain_cons)).trans ?_
  exact (and_iff_right (by simp)).trans (and_congr .rfl (plain_cons.trans (and_iff_left plain_nil)))

/-- `forall x, p` is plain. -/
theorem plain_All {p : T B (a :: Γ) prop} : Plain (All p) ↔ PlainSort a ∧ Plain p := by
  refine (plain_op.trans (and_congr (plain_sortsOf (as := [a]) (by kernel_rfl)) plain_cons)).trans ?_
  exact and_congr (by simp) (and_iff_left plain_nil)

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
