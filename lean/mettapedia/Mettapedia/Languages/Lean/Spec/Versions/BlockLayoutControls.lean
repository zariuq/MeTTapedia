module

public import Mettapedia.Languages.Lean.Spec.Versions.ReplayControls
import all Init.Meta.Defs
import all Init.Data.Repr

/-!
# How a block is laid out: accepted and refused declarations

`Block.LaidOut` asks two things of a declaration that no typing judgment asks.

**Types declared together are copied together.** `A` and `B` are declared in one declaration, and
`T.node` takes an argument of the type `A T`. Lean's kernel adds copies of `A T` and of `B T` to the
declaration of `T`, although `T` does not mention `B`, so `T.rec` has three motives.

* `whole_admitted`: with both copies, in the order in which `A` and `B` are declared, the block is
  admitted.
* `part_refused`: with `A T` alone, or with the copies in the other order, it is refused. All terms
  of the block with `A T` alone pass their check (`part_typed`), and no family can be admitted with
  it, whatever else is declared with it (`no_part`).

**The parameters are written in the first type.** `Arrow` stands for `Type → Type`.

* `written_admitted`: `E : Type → Type` and `F : Arrow`, declared together with one parameter, are
  admitted: the binder of the parameter stands in the type of `E`. `I : Arrow` without parameters
  and with one index is admitted as well.
* `hidden_refused`: with `F` before `E` the declaration is refused, and so is `F : Arrow` with one
  parameter alone. No family can be admitted with such a block (`no_hidden`).

**The sort may be hidden.** `S : Data`, where `Data` stands for `Type`, is admitted with projections
(`hidden_sort`), and `s.1` has a type for `s : S` (`hidden_projection`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.BlockLayoutControls

open Core Layout Controls HistoryControls ReplayControls Block Theory
open Lean4Lean Expr
open _root_.Lean (Name)

/-! ## Declarations -/

def type : Expr := .sort (.succ .zero)
def arrow : Expr := .forallE type type

/-- A field of the type `A`. -/
def field (A : Expr) (kind : FieldKind := .nonrecursive) : Field := ⟨A, A, .succ .zero, kind⟩

/-- A declared type former with one parameter, one constructor and one field. -/
def former (name ctor : Name) (declared : Expr) (f : Field) : InductiveType :=
  ⟨name, declared, [], .succ .zero, [⟨ctor, [type], [f], []⟩], none⟩

/-- A declaration with the permissions `fs`, one for each type former of its block. -/
def family (d : InductDecl) (fs : List Features) : Request :=
  ⟨d, false, some fs, data d false,
    (List.range d.ntypes).map ((Recursors.declared (fs.headD plain)).record d false)⟩

/-! ## Two types declared together -/

/-- `A (α : Type)` with `mk : α → A α`, and `B (α : Type)` with `mk : A α → B α`. -/
def pair : InductDecl := ⟨0, [type],
  [former `A `A.mk arrow (field (.bvar 0)),
   former `B `B.mk arrow (field (.app (.const `A []) (.bvar 0)) (.recursive [] 0 []))]⟩

def twin : Features := { dataRecord with eta := false }
def pairNew : Request := family pair [twin, twin]

def tree : Expr := .const `T []

/-- `A T` or `B T`, for the name of `A` or of `B`. -/
def copy (h : Name) : Container := ⟨h, [], [tree]⟩
def applied (h : Name) : Expr := .app (.const h []) tree

/-- `T` with `leaf : T` and `node : A T → T`, where the copy of `A` is the `a`-th type former. -/
def outer (a : Nat) : InductiveType := ⟨`T, type, [], .succ .zero,
  [⟨`T.leaf, [], [], []⟩, ⟨`T.node, [], [field (applied `A) (.recursive [] a [])], []⟩], none⟩
def innerA : InductiveType := ⟨`T.ofA, type, [], .succ .zero,
  [⟨`A.mk, [], [field tree (.recursive [] 0 [])], []⟩], some (copy `A)⟩
def innerB (a : Nat) : InductiveType := ⟨`T.ofB, type, [], .succ .zero,
  [⟨`B.mk, [], [field (applied `A) (.recursive [] a [])], []⟩], some (copy `B)⟩

def whole : InductDecl := ⟨0, [], [outer 1, innerA, innerB 1]⟩
def part : InductDecl := ⟨0, [], [outer 1, innerA]⟩
def swapped : InductDecl := ⟨0, [], [outer 2, innerB 2, innerA]⟩

def head : Features := { plain with large := true }

/-- `T` after the declaration of `A` and `B`. -/
def nesting (d : InductDecl) : List Event :=
  [.family pairNew,
    .family (family d (head :: d.types.tail.map fun _ => Features.auxiliary head twin))]

-- The kernel replays both declarations in one computation.
theorem whole_admitted : test (nesting whole) = true := by decide +kernel

theorem part_refused : test (nesting part) = false ∧ test (nesting swapped) = false := by
  decide +kernel

theorem whole_history : History AxiomPolicy.standard (result Theory.empty (nesting whole)) :=
  (from_empty whole_admitted).1

/-- The environment with `A` and `B`. -/
def before : Theory := result Theory.empty [.family pairNew]

/-- Only the layout refuses the block with `A T` alone: its terms pass the check. -/
theorem part_typed :
    stages before (insert before (typeInfos part false)) pairNew.computations .safe [pairNew] 60
      part = true ∧
    laidOutB (present before pairNew.computations .safe [pairNew]) [pair] part = false := by
  decide +kernel

theorem a_installed : before.visible.lookup `A =
    some (typeInfo pair false (former `A `A.mk arrow (field (.bvar 0)))) := by
  change (Event.next Theory.empty (.family pairNew)).visible.lookup _ = _
  rw [Event.next_eq]
  change (pairNew.after Env.empty).hideProofs.lookup _ = _
  rw [Request.after, ← Check.extendN_eq]
  rfl

/-- **No family is admitted with `A T` alone**: `A` is installed as one of two types. -/
theorem no_part {policy : AxiomPolicy} {r : Request} (is : r.d = part) :
    ¬ Family policy before r := by
  intro admitted
  have laid := admitted.laid
  rw [is] at laid
  obtain ⟨c, ⟨q, rfl, shape, records, _⟩, named, all⟩ :=
    laid.together (C := copy `A) (List.mem_singleton.mpr rfl)
  obtain ⟨t, ht, name⟩ := List.mem_map.mp named
  have stands : typeInfo q.d q.isUnsafe t ∈ q.records := by
    rw [Request.records, shape.1]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ht))
  have found := (records _ stands).1
  change before.visible.lookup t.name = _ at found
  rw [name] at found
  have same := Option.some.inj (a_installed.symm.trans found)
  have names := (ConstInfo.inductInfo.inj same).2.2.2.2.2.2.1
  have missing := all `B (by rw [← names]; decide +kernel)
  have container := Option.some.inj (List.mem_singleton.mp missing)
  exact absurd (congrArg Container.name container) (by decide +kernel)

/-! ## Parameters behind a definition -/

/-- `Arrow := Type → Type`. -/
def arrowIs : Event := .constant (.defnInfo `Arrow 0 (.sort (.succ (.succ .zero))) arrow .safe)

def formerE : InductiveType := former `E `E.mk arrow (field (.bvar 0))
def formerF : InductiveType := former `F `F.mk (.const `Arrow []) (field (.bvar 0))

/-- `E : Type → Type` and `F : Arrow`, declared together with one parameter. -/
def second : InductDecl := ⟨0, [type], [formerE, formerF]⟩
def first : InductDecl := ⟨0, [type], [formerF, formerE]⟩
def alone : InductDecl := ⟨0, [type], [formerF]⟩

/-- `I : Arrow` with `mk : I Prop`: here the binder of `Arrow` is an index. -/
def indexed : InductDecl := ⟨0, [],
  [⟨`I, .const `Arrow [], [type], .succ .zero, [⟨`I.mk, [], [], [.sort .zero]⟩], none⟩]⟩

theorem written_admitted :
    test [arrowIs, .family (family second [dataRecord, dataRecord])] = true ∧
    test [arrowIs, .family (family indexed [head])] = true := by decide +kernel

theorem hidden_refused :
    test [arrowIs, .family (family first [dataRecord, dataRecord])] = false ∧
    test [arrowIs, .family (family alone [dataRecord])] = false := by decide +kernel

/-- **No family is admitted with the parameters behind a definition in its first type.** -/
theorem no_hidden {policy : AxiomPolicy} {t : Theory} {r : Request} (is : r.d = first ∨ r.d = alone) :
    ¬ Family policy t r := by
  intro admitted
  have written := parametersB_iff.mpr admitted.laid.parameters
  rcases is with is | is <;> rw [is] at written <;>
    exact absurd written (by decide +kernel)

/-! ## A sort behind a definition -/

/-- `Data := Type`. -/
def dataIs : Event := .constant (.defnInfo `Data 0 (.sort (.succ (.succ .zero))) type .safe)

/-- `S : Data` with `mk : Prop → S`. -/
def record : InductDecl := ⟨0, [],
  [⟨`S, .const `Data [], [], .succ .zero, [⟨`S.mk, [], [field (.sort .zero)], []⟩], none⟩]⟩

def hiddenSort : List Event := [dataIs, .family (family record [dataRecord])]

theorem hidden_sort : test hiddenSort = true := by decide +kernel

/-- The environment with `Data` and `S`. -/
def after : Theory := result Theory.empty hiddenSort

theorem s_installed : after.visible.lookup `S =
    some (.inductInfo `S 0 (.const `Data []) 0 0 0 [`S] [`S.mk] false false false) := rfl

theorem mk_installed : after.visible.lookup `S.mk =
    some (.ctorInfo `S.mk 0 (.forallE (.sort .zero) (.const `S [])) `S 0 0 1 false) := rfl

theorem data_unfolds (Γ : List LocalDecl) :
    Derives after 0 .safe Γ (.const `Data []) type (.sort (.succ (.succ .zero))) :=
  .delta (ls := []) (ci := .defnInfo `Data 0 (.sort (.succ (.succ .zero))) type .safe)
    rfl (by decide) rfl (by decide) (by decide) (fun _ h => nomatch h) rfl

/-- `s.1 : Prop` for `s : S`. The type of `S` is not written as a sort, and it is equal to `Type`. -/
theorem hidden_projection :
    Derives after 0 .safe [.cdecl (.const `S [])] (.proj `S 0 (.bvar 0)) (.proj `S 0 (.bvar 0))
      (.sort .zero) := by
  have typed (Γ : List LocalDecl) : Derives after 0 .safe Γ (.const `S []) (.const `S []) type :=
    .defeqDF (data_unfolds Γ) (.constDF (ls := []) (ls' := []) s_installed (by decide) (by decide)
      (fun _ h => nomatch h) (fun _ h => nomatch h) rfl .nil)
  exact .projDF (tn := `S) (ls := []) (params := []) (indices := []) (ΓT := []) (lT := .succ .zero)
    (vT := .succ (.succ .zero)) (ΔC := [.sort .zero]) (BC := .const `S []) (fieldLvl := .succ .zero)
    (rTys := [.forallE (.sort .zero) (.const `S [])]) (stepDoms := []) (stepBodies := [])
    (finalBody := .const `S [])
    rfl s_installed mk_installed ⟨rfl, .inr ⟨rfl, trivial, trivial⟩⟩ (fun _ => data_unfolds _) rfl
    (by decide) rfl rfl rfl rfl (fun _ h => nomatch h) (by decide) (typed _) (.bvar .zeroC)
    rfl rfl rfl rfl (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) rfl
    (.sortDF trivial trivial rfl) (fun _ h => h)

end Mettapedia.Languages.Lean.Spec.Revision.BlockLayoutControls
