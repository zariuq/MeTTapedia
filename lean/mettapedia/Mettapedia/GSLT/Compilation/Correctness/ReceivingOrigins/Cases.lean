module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Templates
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands

/-!
# The decisive cases, computed from their declarations

The module files in `Modules/` are byte-identical copies of the pilot modules and of CeTTa's
`argument_partitions.module`. The tree's reader for modules with judgment blocks
(`#judgment_module_file`) reads each whole, its `Judgments` and `Inferences` included. Every
reception is read from the elaborated theory along the route of replacement layers it actually
applies (`routeOf`), every template from the rules of the source theory, every inference from the
judgment blocks, and every word is computed by the kernel from the subject and the rule's
position (`ruleWordAt`), after checking that the rule matches. Comparison data recorded from the
CeTTa pilot are quoted in the docstrings; they are not inputs.

* Receptions. `BagACURich`, `VecAURich`, `SetACIURich`, `DualSharedUnit` and `ArgumentPartitions`
  declare their algebras. `VecNonFlatComm` states a unit on one side of a vector, so it has none;
  `BagWrapped` and `SetWrapped` keep their labels, and so does `BagWrappedShared`, whose carrier is
  shared with `Hold`.
* `bag_inP0_cut`: `InP0` on `P(P(B,A),C)` selects `{A,B}` from the pool `A, B, C`: `[1,1,0,1]`;
  its premise `Root` on `P(B,A)` selects `B`: `[0,1,1]`.
* `bag_typed_PBZ_A`: `[0,1,1]`. The typing of `P(B,Z)` by `OkP`, read from the inference
  blocks, is addressed by its instance: both premises, `ok(B)` and `ok(Z)`, remain.
* `vec_typed_PAB_C`: `[2,1]`.
* Nested sites: `Trees`, `NestedDiff`. Fields: `Tag(x)` and `B()` match one member each; a
  forced choice records nothing.
* Members are target normal forms, compared by their keys; bound variables of the binders
  around the collection come first, outermost first.
* A rule that does not match its subject has no word.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Cases

open Mettapedia.OSLF.MeTTaIL.Syntax

section Declarations

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments

#judgment_module_file "Modules/bag_acu.module"
#judgment_module_file "Modules/vec_au.module"
#judgment_module_file "Modules/set_aciu.module"
#judgment_module_file "Modules/vec_nonflat_comm.module"
#judgment_module_file "Modules/bag_wrapped.module"
#judgment_module_file "Modules/set_wrapped.module"
#judgment_module_file "Modules/bag_wrapped_shared.module"
#judgment_module_file "Modules/dual_shared.module"
#judgment_module_file "Modules/dual_distinct.module"
#judgment_module_file "Modules/argument_partitions.module"

end Declarations

section Route

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

/- A control for routes: two packing theories, of which `After` applies only `PackMulti`. -/
Module TwoPacks {
  Theory Ordered() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      Z . |- "z" : T;
      P . a:T, b:T |- "pair" a b : T;
      Use . x:T |- "use" x : T;
      Out . x:T, y:T |- "out" x y : T;
    }
    Equations {
      Assoc . x:T, y:T, z:T |- "P"("P"(x, y), z) = "P"(x, "P"(y, z));
      Unit . x:T |- "P"(x, "Z"()) = x;
      Exchange . x:T, y:T |- "P"(x, y) = "P"(y, x);
    }
    Rewrites {
      See . x:T, y:T |- "Use"("P"(x, y)) ~> "Out"(x, y);
    }
  }
  Theory PackBag(src:Ordered) {
    src
    Replacements { P => Bag . xs:HashBag(T) |- "items" xs : T; }
  }
  Theory PackMulti(src:Ordered) {
    src
    Replacements { P => Multi . xs:HashBag(T) |- "multi" xs : T; }
  }
  Theory After() { PackMulti(Ordered()) }
  theory Ordered()
}

end Route

/-! ## Reading the declarations -/

abbrev Library := List (String × Mettapedia.GSLT.LanguageDef.ModuleSource.Module)

/-- The elaborated language of a theory of a module, with the algebras it declares. -/
def stage (library : Library) (m : Mettapedia.GSLT.LanguageDef.ModuleSource.Module)
    (thy : String) : Option LanguageDef :=
  (Mettapedia.GSLT.LanguageDef.ModuleSource.applyTheory library m [thy] []).toOption.map
    fun p => Mettapedia.GSLT.LanguageDef.ModuleSource.presented p.1 p.2

/-- The receptions of the replacements along the route of the theory `thy`. -/
def tableOf (library : Library) (m : Mettapedia.GSLT.LanguageDef.ModuleSource.Module)
    (thy : String) : Table :=
  match stage library m thy with
  | some target => table (routeOf m thy).flatten target
  | none => fun _ => none

/-- A rule template of the theory `thy`. -/
def ruleOf (library : Library) (m : Mettapedia.GSLT.LanguageDef.ModuleSource.Module)
    (thy label : String) : Pattern :=
  ((stage library m thy).bind fun l => templateOf l label).getD (.fvar "")

/-- The pilot modules carry from their source theory `Ordered` to their target theory `After`. -/
def bag : Table := tableOf BagACURich.library BagACURich.module "After"
def bagRule (label : String) : Pattern :=
  ruleOf BagACURich.library BagACURich.module "Ordered" label
def vec : Table := tableOf VecAURich.library VecAURich.module "After"
def vecRule (label : String) : Pattern := ruleOf VecAURich.library VecAURich.module "Ordered" label
def sets : Table := tableOf SetACIURich.library SetACIURich.module "After"
def setsRule (label : String) : Pattern :=
  ruleOf SetACIURich.library SetACIURich.module "Ordered" label
def nonflat : Table := tableOf VecNonFlatComm.library VecNonFlatComm.module "After"
def nonflatRule (label : String) : Pattern :=
  ruleOf VecNonFlatComm.library VecNonFlatComm.module "Ordered" label
def wrappedBag : Table := tableOf BagWrapped.library BagWrapped.module "After"
def wrappedBagRule (label : String) : Pattern :=
  ruleOf BagWrapped.library BagWrapped.module "Ordered" label
def wrappedSet : Table := tableOf SetWrapped.library SetWrapped.module "After"
def wrappedSetRule (label : String) : Pattern :=
  ruleOf SetWrapped.library SetWrapped.module "Ordered" label
def shared : Table := tableOf BagWrappedShared.library BagWrappedShared.module "After"
def sharedRule (label : String) : Pattern :=
  ruleOf BagWrappedShared.library BagWrappedShared.module "Ordered" label
def dual : Table := tableOf DualSharedUnit.library DualSharedUnit.module "After"
def dualRule (label : String) : Pattern :=
  ruleOf DualSharedUnit.library DualSharedUnit.module "Ordered" label
def dualDistinct : Table := tableOf DualDistinctUnit.library DualDistinctUnit.module "After"
def dualDistinctRule (label : String) : Pattern :=
  ruleOf DualDistinctUnit.library DualDistinctUnit.module "Ordered" label

/-! ## Subjects -/

def c (label : String) : Pattern := .apply label []
def use (t : Pattern) : Pattern := .apply "Use" [t]
def wrap (t : Pattern) : Pattern := .apply "Wrap" [t]
def p (x y : Pattern) : Pattern := .apply "P" [x, y]
def q (x y : Pattern) : Pattern := .apply "Q" [x, y]
def tag (t : Pattern) : Pattern := .apply "Tag" [t]
def box (v : String) (t : Pattern) : Pattern := .apply "Box" [.lambda (some v) t]
def lam (v : String) (t : Pattern) : Pattern := .apply "Lam" [.lambda (some v) t]

/-! ## Receptions and routes -/

/-- **The receptions read from the declarations.** -/
theorem receptions :
    bag "P" = some ⟨"Bag", .hashBag, some { flatten := true, unit := some "Z" }⟩ ∧
      vec "P" = some ⟨"Seq", .vec, some { flatten := true, unit := some "Z" }⟩ ∧
      sets "P" = some ⟨"Set", .hashSet, some { flatten := true, unit := some "Z" }⟩ ∧
      dual "P" = some ⟨"Bag", .hashBag, some { flatten := true, unit := some "Z" }⟩ ∧
      dual "Q" = some ⟨"Set", .hashSet, some { flatten := true, unit := some "Z" }⟩ := by
  decide +kernel

/-- **No algebra without its laws.** A unit stated on one side of a vector, a label kept by
`![wrapped]`, and a carrier shared with another constructor each leave the constructor without
an algebra. -/
theorem no_algebra :
    nonflat "P" = some ⟨"Seq", .vec, none⟩ ∧ wrappedBag "P" = some ⟨"Bag", .hashBag, none⟩ ∧
      wrappedSet "P" = some ⟨"Set", .hashSet, none⟩ ∧ shared "P" = some ⟨"Bag", .hashBag, none⟩ := by
  decide +kernel

/-- **The route of a theory is read from its applications.** `Renamed` applies `Multiset` to
`Commutative`, then `Reordered`: packing `Pair` into `Items`, then renaming `A` and `B`. -/
theorem argument_partitions_route :
    routeOf ArgumentPartitions.module "Renamed" =
        [[("Pair", "Items")], [("A", "Last"), ("B", "First")]] ∧
      routeOf ArgumentPartitions.module "BagEntry" = [[("Pair", "Items")]] ∧
      tableOf ArgumentPartitions.library ArgumentPartitions.module "Renamed" "Pair" =
        some ⟨"Items", .hashBag, some { flatten := true, unit := some "Unit" }⟩ := by
  decide +kernel

/-- **Only the applied theories count.** `TwoPacks` writes `PackBag` and `PackMulti`; its theory
`After` applies `PackMulti`, so `P` is received by `Multi`. -/
theorem applied_route :
    routeOf TwoPacks.module "After" = [[("P", "Multi")]] ∧
      tableOf TwoPacks.library TwoPacks.module "After" "P" =
        some ⟨"Multi", .hashBag, some { flatten := true, unit := some "Z" }⟩ ∧
      ruleWordAt (tableOf TwoPacks.library TwoPacks.module "After")
        (ruleOf TwoPacks.library TwoPacks.module "Ordered" "See") (use (p (c "B") (c "A"))) [] =
        some [0, 1, 1] := by
  decide +kernel

/-! ## The three decisive cases -/

/-- **`bag_inP0_cut`.** `InP0` on `P(P(B,A),C)` selects `{A,B}` from the pool `A, B, C`; its
premise `Root` on `P(B,A)` selects `B` from `A, B`. -/
theorem cut_words :
    ruleWordAt bag (bagRule "InP0") (p (p (c "B") (c "A")) (c "C")) [] = some [1, 1, 0, 1] ∧
      ruleWordAt bag (bagRule "Root") (p (c "B") (c "A")) [] = some [0, 1, 1] := by
  decide +kernel

/-- The occurrence of the cut: which source occurrence produced each receiving position. -/
def cutOccurrence : Occurrence := ofVariables
  ⟨"Bag", .hashBag, some { flatten := true, unit := some "Z" }⟩ 0 [p (c "B") (c "A"), c "C"]

/-- **Sources of the cut's positions.** Position `0` holds `A` from address `[0,1]`, position
`1` holds `B` from `[0,0]`, position `2` holds `C` from `[1]`. -/
theorem cut_sources :
    (cutOccurrence.all bag).map Prod.fst = [[0, 0], [0, 1], [1]] ∧
      cutOccurrence.members bag = [c "B", c "A", c "C"] ∧
      (List.range 3).map (cutOccurrence.sources bag) = [[1], [0], [2]] := by
  decide +kernel

/-- **`bag_typed_PBZ_A` and `vec_typed_PAB_C`.** -/
theorem typed_words :
    ruleWordAt bag (bagRule "TypedFlip") (wrap (p (p (c "B") (c "Z")) (c "A"))) [] =
        some [0, 1, 1] ∧
      ruleWordAt vec (vecRule "TypedFlip") (wrap (p (p (c "A") (c "B")) (c "C"))) [] =
        some [2, 1] := by
  decide +kernel

/-- The inference `OkP` of `BagACURich`, read from its inference blocks. -/
def okP : Option Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Inference :=
  (BagACURich.judgments.lookup "Ordered").bind fun blocks =>
    blocks.inferences.find? (·.name == "OkP")

/-- The instance of a premise that cites a judgment. -/
def premiseInstance (b : List (String × Pattern)) :
    Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Premise → Option (String × List Pattern)
  | .call j => some (j.head, j.args.map (instantiate b))
  | _ => none

/-- **The typing of `P(B,Z)` by `OkP`, as CeTTa addresses it: by its instance.** Read from the
inference blocks, `OkP` concludes `ok(P(x,y))` from `ok(x)` and `ok(y)`. At `x = B`, `y = Z` its
conclusion is `ok(Bag(B,Z))`, whose target normal form is `ok(B)`, and both premises remain:
`ok(B)` and `ok(Z)`, the unit's typing included. Its template has a site, but an inference is
addressed by its instance and records no word. -/
theorem typed_inner :
    (okP.map fun i => (i.conclusion.head, i.conclusion.args, i.premises.length)) =
        some ("ok", [p (.fvar "x") (.fvar "y")], 2) ∧
      (okP.map fun i => i.premises.map (premiseInstance [("x", c "B"), ("y", c "Z")])) =
        some [some ("ok", [c "B"]), some ("ok", [c "Z"])] ∧
      image bag (instantiate [("x", c "B"), ("y", c "Z")] (p (.fvar "x") (.fvar "y"))) =
        c "B" := by
  decide +kernel

/-! ## Flattening, units and source order -/

/-- Pilot words: `bag_flip_AB` `[1,0,1]`, `bag_flip_BA` `[0,1,1]`, `bag_flip_PAB_PAC`
`[1,0,1,0,1,1]`, `bag_flip_ZA` `[0,1]`, `bag_flip_AZ` `[1]`, `bag_flip_ZZ` `[]`,
`bag_flip_Z_PBA` `[0,0,1,1]`. -/
theorem bag_words :
    ruleWordAt bag (bagRule "Flip") (use (p (c "A") (c "B"))) [] = some [1, 0, 1] ∧
      ruleWordAt bag (bagRule "Flip") (use (p (c "B") (c "A"))) [] = some [0, 1, 1] ∧
      ruleWordAt bag (bagRule "Flip") (use (p (p (c "A") (c "B")) (p (c "A") (c "C")))) [] =
        some [1, 0, 1, 0, 1, 1] ∧
      ruleWordAt bag (bagRule "Flip") (use (p (c "Z") (c "A"))) [] = some [0, 1] ∧
      ruleWordAt bag (bagRule "Flip") (use (p (c "A") (c "Z"))) [] = some [1] ∧
      ruleWordAt bag (bagRule "Flip") (use (p (c "Z") (c "Z"))) [] = some [] ∧
      ruleWordAt bag (bagRule "Flip") (use (p (c "Z") (p (c "B") (c "A")))) [] =
        some [0, 0, 1, 1] := by
  decide +kernel

/-- Pilot words: `vec_flip_A_PBC` `[1,2]`, `vec_flip_ZA` `[0,1]`, `vec_flip_PBA_Z` `[2]`. -/
theorem vector_words :
    ruleWordAt vec (vecRule "Flip") (use (p (c "A") (p (c "B") (c "C")))) [] = some [1, 2] ∧
      ruleWordAt vec (vecRule "Flip") (use (p (c "Z") (c "A"))) [] = some [0, 1] ∧
      ruleWordAt vec (vecRule "Flip") (use (p (p (c "B") (c "A")) (c "Z"))) [] = some [2] := by
  decide +kernel

/-- **A set identifies equal members.** Pilot words: `set_flip_AA_retain` `[2,1]`,
`set_flip_A_PAB_retain` `[2,0,1,1]`, `set_flip_PAA_B_no_share` `[1,0,1]`, `set_box_vv` `[2,1]`. -/
theorem set_words :
    ruleWordAt sets (setsRule "Flip") (use (p (c "A") (c "A"))) [] = some [2, 1] ∧
      ruleWordAt sets (setsRule "Flip") (use (p (c "A") (p (c "A") (c "B")))) [] =
        some [2, 0, 1, 1] ∧
      ruleWordAt sets (setsRule "Flip") (use (p (p (c "A") (c "A")) (c "B"))) [] =
        some [1, 0, 1] ∧
      ruleWordAt sets (setsRule "Flip") (box "v" (use (p (.bvar 0) (.bvar 0)))) [0, 0] =
        some [2, 1] := by
  decide +kernel

/-! ## Templates with nested sites and fields -/

/-- **`Trees`.** The nested site `P(x,y)` is a group field of the outer collection and has its own
word. Pilot words: `bag_trees_CAB` `[1,0,1,1,0,1,1]`, `bag_trees_PAZ_B` `[1,0,1,1]`,
`bag_trees_PZZ_B` `[0,1]`, `bag_trees_PAA_A` `[1,1,0,1,1,0,1]`, `vec_trees_PAB_C` `[2,1,1,1]`,
`set_trees_PAB_A` `[2,1,1,1,0,1]`. -/
theorem trees_words :
    ruleWordAt bag (bagRule "Trees") (use (p (p (c "C") (c "A")) (c "B"))) [] =
        some [1, 0, 1, 1, 0, 1, 1] ∧
      ruleWordAt bag (bagRule "Trees") (use (p (p (c "A") (c "Z")) (c "B"))) [] =
        some [1, 0, 1, 1] ∧
      ruleWordAt bag (bagRule "Trees") (use (p (p (c "Z") (c "Z")) (c "B"))) [] = some [0, 1] ∧
      ruleWordAt bag (bagRule "Trees") (use (p (p (c "A") (c "A")) (c "A"))) [] =
        some [1, 1, 0, 1, 1, 0, 1] ∧
      ruleWordAt vec (vecRule "Trees") (use (p (p (c "A") (c "B")) (c "C"))) [] =
        some [2, 1, 1, 1] ∧
      ruleWordAt sets (setsRule "Trees") (use (p (p (c "A") (c "B")) (c "A"))) [] =
        some [2, 1, 1, 1, 0, 1] := by
  decide +kernel

/-- **`NestedDiff`.** The inner site `Q(x,y)` is received by a set: a nested field of the bag,
then its own word. Pilot words: `dual_shared_PQ_BA_C` `[1,1,0,1,1]`, `dual_shared_PQ_ZZ_C` `[0,1]`
(`Q(Z,Z)` is the set's unit `Z`, which the bag removes too), `dual_dist_PQ_BA_C` `[1,1,0,1,1]`,
`dual_dist_PQ_AA_C` `[0,1,2,1]`, `dual_dist_PQ_Z2Z2_C` `[1,1]`. -/
theorem nested_diff_words :
    ruleWordAt dual (dualRule "NestedDiff") (use (p (q (c "B") (c "A")) (c "C"))) [] =
        some [1, 1, 0, 1, 1] ∧
      ruleWordAt dual (dualRule "NestedDiff") (use (p (q (c "Z") (c "Z")) (c "C"))) [] =
        some [0, 1] ∧
      ruleWordAt dualDistinct (dualDistinctRule "NestedDiff")
        (use (p (q (c "B") (c "A")) (c "C"))) [] = some [1, 1, 0, 1, 1] ∧
      ruleWordAt dualDistinct (dualDistinctRule "NestedDiff")
        (use (p (q (c "A") (c "A")) (c "C"))) [] = some [0, 1, 2, 1] ∧
      ruleWordAt dualDistinct (dualDistinctRule "NestedDiff")
        (use (p (q (c "Z2") (c "Z2")) (c "C"))) [] = some [1, 1] := by
  decide +kernel

/-- **Fields that match one member.** Pilot words: `bag_tagged_BA` `[1,1]`, `bag_twotags_BA` `[1]`,
`bag_withconst_BA` `[1,1]`. -/
theorem member_field_words :
    ruleWordAt bag (bagRule "Tagged") (use (p (tag (c "B")) (tag (c "A")))) [] = some [1, 1] ∧
      ruleWordAt bag (bagRule "TwoTags") (use (p (tag (c "B")) (tag (c "A")))) [] = some [1] ∧
      ruleWordAt bag (bagRule "WithConst") (use (p (c "B") (c "A"))) [] = some [1, 1] := by
  decide +kernel

/-- **Forced choices record nothing.** `Use(P(Tag(A),Z))` has the single member `Tag(A)`: for
`Tagged` the field `Tag(x)` must take it and `y` gets none, so the word is empty; for `WithUnit`
the pattern `P(Tag(x), Z)` is `Tag(x)` in the target and has no site. The compiled target accepts
only the empty word for both. For `Flip` on `Use(P(A,Z))` the choice is real: `[1]` gives `A` to
`x`. -/
theorem forced_words :
    ruleWordAt bag (bagRule "Tagged") (use (p (tag (c "A")) (c "Z"))) [] = some [] ∧
      ruleWordAt bag (bagRule "WithUnit") (use (p (tag (c "A")) (c "Z"))) [] = some [] ∧
      ruleWordAt bag (bagRule "Flip") (use (p (c "A") (c "Z"))) [] = some [1] := by
  decide +kernel

/-- **A rule that does not match has no word.** `See` does not match `Use(Out(B,A))`, and `Trees`
does not match `Use(P(C,P(A,B)))`. -/
theorem unmatched :
    ruleWordAt bag (bagRule "See") (use (.apply "Out" [c "B", c "A"])) [] = none ∧
      ruleWordAt bag (bagRule "Trees") (use (p (c "C") (p (c "A") (c "B")))) [] = none := by
  decide +kernel

/-! ## Members are target normal forms -/

/-- **A member containing a replaced operation** is compared as its target normal form:
`Tag(P(B,A))` is `Tag(Bag(A,B))`, which precedes `Tag(D)`. CeTTa carries `(choose 1 0 1)`. -/
theorem nested_member :
    ruleWordAt bag (bagRule "See") (use (p (tag (p (c "B") (c "A"))) (tag (c "D")))) [] =
      some [1, 0, 1] := by
  decide +kernel

/-- **Laws act per constructor.** In `DualSharedUnit`, `Q(A,Z)` is the set `{A}`, hence `A`, which
precedes `B`; `Q(C,Z)` is `C`, which follows it; `Q(A,C)` is a set, one member of the bag, not
spliced although both constructors have the unit `Z`. CeTTa carries `(choose 1 0 1)`,
`(choose 0 1 1)`, `(choose 0 1 1)` and `(choose 1 0 1)`. -/
theorem per_constructor :
    ruleWordAt dual (dualRule "SeeP") (use (p (q (c "A") (c "Z")) (c "B"))) [] = some [1, 0, 1] ∧
      ruleWordAt dual (dualRule "SeeP") (use (p (q (c "C") (c "Z")) (c "B"))) [] =
        some [0, 1, 1] ∧
      ruleWordAt dual (dualRule "SeeP") (use (p (q (c "A") (c "C")) (c "B"))) [] =
        some [0, 1, 1] ∧
      ruleWordAt dual (dualRule "SeeP") (use (p (c "B") (q (c "A") (c "C")))) [] =
        some [1, 0, 1] := by
  decide +kernel

/-! ## Binders -/

/-- **Bound variables of the binders around the collection come first**, outermost first.
Pilot words: `bag_box_v_B` `[1,0,1]`, `bag_box_B_v` `[0,1,1]`, `bag_box_v_Z` `[1]`,
`bag_box2_uv` `[1,0,1]`, `bag_box2_vu` `[0,1,1]`, `bag_box_Tagv_B` `[0,1,1]`,
`bag_box_mixed_lam` `[0,1,1]`, `bag_box_trees_vBA` `[1,0,1,1,1,0,1]`, `bag_lam_vs_A` `[0,1,1]`. -/
theorem binder_words :
    ruleWordAt bag (bagRule "Flip") (box "v" (use (p (.bvar 0) (c "B")))) [0, 0] =
        some [1, 0, 1] ∧
      ruleWordAt bag (bagRule "Flip") (box "v" (use (p (c "B") (.bvar 0)))) [0, 0] =
        some [0, 1, 1] ∧
      ruleWordAt bag (bagRule "Flip") (box "v" (use (p (.bvar 0) (c "Z")))) [0, 0] = some [1] ∧
      ruleWordAt bag (bagRule "Flip")
          (box "u" (box "v" (use (p (.bvar 1) (.bvar 0))))) [0, 0, 0, 0] = some [1, 0, 1] ∧
      ruleWordAt bag (bagRule "Flip")
          (box "u" (box "v" (use (p (.bvar 0) (.bvar 1))))) [0, 0, 0, 0] = some [0, 1, 1] ∧
      ruleWordAt bag (bagRule "Flip") (box "v" (use (p (tag (.bvar 0)) (c "B")))) [0, 0] =
        some [0, 1, 1] ∧
      ruleWordAt bag (bagRule "Flip")
          (box "v" (use (p (box "x" (.bvar 0)) (box "x" (.bvar 1))))) [0, 0] = some [0, 1, 1] ∧
      ruleWordAt bag (bagRule "Trees") (box "v" (use (p (p (.bvar 0) (c "B")) (c "A")))) [0, 0] =
        some [1, 0, 1, 1, 1, 0, 1] ∧
      ruleWordAt bag (bagRule "Flip") (use (p (lam "x" (tag (.bvar 0))) (c "A"))) [] =
        some [0, 1, 1] := by
  decide +kernel

/-- **α-variants receive the same word.** `Box(u. Box(v. Use(P(v,u))))` and
`Box(v. Box(u. Use(P(u,v))))` differ only in binder display names; CeTTa carries `(choose 0 1 1)`
for both. So do `Lam(x. Tag(x))` and `Lam(y. Tag(y))`, equal members kept in source order. -/
theorem alpha_variants :
    ruleWordAt bag (bagRule "Flip")
        (box "u" (box "v" (use (p (.bvar 0) (.bvar 1))))) [0, 0, 0, 0] = some [0, 1, 1] ∧
      ruleWordAt bag (bagRule "Flip")
        (box "v" (box "u" (use (p (.bvar 0) (.bvar 1))))) [0, 0, 0, 0] = some [0, 1, 1] ∧
      ruleWordAt bag (bagRule "Flip")
        (use (p (lam "x" (tag (.bvar 0))) (lam "y" (tag (.bvar 0))))) [] = some [1, 0, 1] := by
  decide +kernel

/-- **A binding used twice below a binder.** `Dup` binds `x` to both arguments; below `Box(v. …)`
both receive `Tag(v)`. Pilot words: `bag_dup_AA` `[1,0,1]`, `bag_dup_PAB_PAB` `[1,0,1,0,1,1]`. A
subject whose arguments differ does not match `Dup`. -/
theorem repeated_binding :
    ruleWordAt bag (bagRule "Dup") (box "v" (use (p (tag (.bvar 0)) (tag (.bvar 0))))) [0, 0] =
        some [1, 0, 1] ∧
      ruleWordAt bag (bagRule "Dup") (use (p (c "A") (c "A"))) [] = some [1, 0, 1] ∧
      ruleWordAt bag (bagRule "Dup") (use (p (p (c "A") (c "B")) (p (c "A") (c "B")))) [] =
        some [1, 0, 1, 0, 1, 1] ∧
      ruleWordAt bag (bagRule "Dup") (use (p (c "A") (c "B"))) [] = none := by
  decide +kernel

/-- **Treating an open member as closed changes the word.** Below `Box(v. …)` the bound variable
precedes `B`; the closed constant named `v` follows it. Distinct indices keep distinct keys at
any depth, including indices beyond the binders counted. -/
theorem open_member :
    ruleWordAt bag (bagRule "Flip") (box "v" (use (p (.bvar 0) (c "B")))) [0, 0] =
        some [1, 0, 1] ∧
      ruleWordAt bag (bagRule "Flip") (use (p (c "v") (c "B"))) [] = some [0, 1, 1] ∧
      ckey 1 0 (.bvar 0) ≠ ckey 1 0 (.bvar 1) := by
  decide +kernel

/-! ## Constructors without an algebra -/

/-- **A vector without an algebra** keeps its two arguments as members, the unit included, and its
member fields leave no choice to record: CeTTa emits no word for `Use(P(P(A,B),C))` and keeps `Z`
in `Use(P(A,Z))`. -/
theorem nonflat_words :
    ruleWordAt nonflat (nonflatRule "See") (use (p (p (c "A") (c "B")) (c "C"))) [] = some [] ∧
      ruleWordAt nonflat (nonflatRule "See") (use (p (c "A") (c "Z"))) [] = some [] ∧
      ((siteOccurrence nonflat (nonflatRule "See") (use (p (c "A") (c "Z"))) 0 [0]).map
        (·.members nonflat)) = some [c "A", c "Z"] := by
  decide +kernel

/-- **Wrapped and shared carriers** record the rank of each selected member. Pilot words:
`bag_wrap_AB` `[0]`, `bag_wrap_BA` `[1]`, `bag_wrap_AA` `[0]`, `bag_wrap_PZA_B` `[1]`,
`bag_wrap_box_Tagv_B` `[1]`, `bag_wrap_shared_BA` `[1]`, `set_wrap_AB` `[0,0]`, `set_wrap_BA`
`[2,0]`, `set_wrap_AA` `[1,0]`; CeTTa carries `(choose 0)` for `Use(P(P(B,A),C))` with the shared
carrier. -/
theorem member_words :
    ruleWordAt wrappedBag (wrappedBagRule "Flip") (use (p (c "A") (c "B"))) [] = some [0] ∧
      ruleWordAt wrappedBag (wrappedBagRule "Flip") (use (p (c "B") (c "A"))) [] = some [1] ∧
      ruleWordAt wrappedBag (wrappedBagRule "Flip") (use (p (c "A") (c "A"))) [] = some [0] ∧
      ruleWordAt wrappedBag (wrappedBagRule "Flip") (use (p (p (c "Z") (c "A")) (c "B"))) [] =
        some [1] ∧
      ruleWordAt wrappedBag (wrappedBagRule "Flip")
          (box "v" (use (p (tag (.bvar 0)) (c "B")))) [0, 0] = some [1] ∧
      ruleWordAt shared (sharedRule "Flip") (use (p (c "B") (c "A"))) [] = some [1] ∧
      ruleWordAt shared (sharedRule "See") (use (p (p (c "B") (c "A")) (c "C"))) [] = some [0] ∧
      ruleWordAt wrappedSet (wrappedSetRule "Flip") (use (p (c "A") (c "B"))) [] = some [0, 0] ∧
      ruleWordAt wrappedSet (wrappedSetRule "Flip") (use (p (c "B") (c "A"))) [] = some [2, 0] ∧
      ruleWordAt wrappedSet (wrappedSetRule "Flip") (use (p (c "A") (c "A"))) [] =
        some [1, 0] := by
  decide +kernel

/-! ## The route of `argument_partitions`'s `Renamed`, as data -/

/-- The receiving bag `Items` of `argument_partitions`. -/
def itemsReception : Reception :=
  ⟨"Items", .hashBag, some { flatten := true, unit := some "Unit" }⟩

/-- `Pair` is received by `Items`. -/
def itemsTable : Table := fun h => if h = "Pair" then some itemsReception else none

/-- `A => Last`, `B => First`. -/
def reorderNames (h : String) : String :=
  if h = "A" then "Last" else if h = "B" then "First" else h

/-- The labels of `argument_partitions` along the route to `Renamed`. -/
def partitionLabels : List String :=
  ["A", "B", "Unit", "Pair", "Tag", "Use", "Nested", "Return", "Call", "View", "Expose", "Same",
    "Done", "Box", "Items", "Last", "First"]

/-- The renaming that the route to `Renamed` applies, read from its replacement layers. -/
def readRenaming (h : String) : String :=
  match stage ArgumentPartitions.library ArgumentPartitions.module "Renamed" with
  | some target => renameOf (routeOf ArgumentPartitions.module "Renamed").flatten target h
  | none => h

/-- **The data agree with the declarations** on every label of the module: `BagEntry` receives
`Pair` by `Items`, and `Renamed` renames `A` and `B`. -/
theorem partitions_read :
    (∀ h ∈ partitionLabels,
        tableOf ArgumentPartitions.library ArgumentPartitions.module "BagEntry" h = itemsTable h) ∧
      ∀ h ∈ partitionLabels, readRenaming h = reorderNames h := by
  decide +kernel

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Cases
