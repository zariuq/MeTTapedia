module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Descent
public import Mettapedia.GSLT.Compilation.Correctness.ReceivingWords
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
public import Mettapedia.OSLF.MeTTaIL.Match
public import Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation

/-!
# The decisive cases, computed from their declarations

The module files in `Modules/` are byte-identical copies of the pilot modules and of CeTTa's
`argument_partitions.module`. The tree's reader for modules with judgment blocks
(`#judgment_module_file`) reads each whole, its `Judgments` and `Inferences` included. Every
reception is read from the elaborated theory along the route of replacement layers it actually
applies (`routeOf`), every rule from the rules of the source theory, every inference from the
judgment blocks. Comparison data recorded from the CeTTa pilot are quoted in the docstrings; they
are not inputs.

**A rule application, carried.** The occurrences of a site are the leaves of its spine of
applications of the replaced operation (`spine`). A rule applied there selects, for each of its
variables, the occurrences below the address where its left side has that variable
(`ruleSelection`); the matcher of the language confirms that the rule applies
(`Match.matchPattern`). The replacement packs the operation into its receiving collection, a
template action (`Descent.packing`), and the receiving selection is the descendant of the source
selection along the occurrence map of that action at the site (`siteMap`, `Descent.ofAction`).
Each word below is the one that reads that descendant (`Packing.receives`); a word is determined
by the selection it reads (`ReceivingWords.carried_word_unique`).

* `cut_words`: `bag_inP0_cut`. The whole derivation of `InP0` on `P(P(B,A),C)` with its premise
  `Root` on `P(B,A)`, which cites the group of `S`, is carried along the packing into `Bag`: the
  parent reads `[1,1,0,1]`, the premise `[0,1,1]`, and the carried derivation is valid. The source
  derivation, its citation included, is read from the declarations (`cut_source`,
  `cut_computed`).
* `typed_words`: `bag_typed_PBZ_A` reads `[0,1,1]`: the unit `Z` contributes no member. Its
  premise `pair_ok(x, y)` cites both fields, and the carried derivation is valid.
  `vec_typed_PAB_C` reads `[2,1]`.
* `typed_inner`: the typing of `P(B,Z)` by `OkP`, read from the inference blocks, keeps both
  premises, `ok(B)` and `ok(Z)`; the receiving collection of `P(B,Z)` has the single member `B`.
* `entry_expansion`: the receptions of `argument_partitions`'s entries are those of the
  identification and expansion of `Descent`, whose descendants they give.
* `entry_items`, `observe_entries`: the entries declare `Items` with the unit `Unit`; the
  declared `Observe` reads two groups there, and each of its source derivations is carried to a
  valid derivation along the expansion and the identification. `observe_descends`: its only
  possible descendant is the derivation carried by the selection the receiving reader reads
  (`Descent.readImage`, `Descent.image_read`), which descends in the bag and the vector for every
  source and in the set for the three that give `A` and `B` one disposition; along the empty map
  no source descends to it.
* `declared_premises`, `premises_carried`, `premises_descend`: premises and their citations are
  read from the declarations (`premisesOf`, `citations`). `Ask`'s step premise cites no field, so
  its subject is the whole pool; `UsingBoth`'s `pair_ok(x, y)` cites both fields. Both are carried
  with the subjects of their premises, and descend as `Observe` does.
* `usingBoth_behind`: `UsingBoth` with its premise derived by `Both` from `ok` premises, each
  derived by `OkPair` or by a declared fact (read from the inference blocks: `frames_read`). Every
  source derivation is valid; along the identification it descends to the read derivation, which
  is valid and whose premises still hold; along the expansion it descends to a valid read
  derivation, but no two groups that cover the expanded bag derive `pair_ok` in the model
  `OkGroup`, since no declared inference concludes `ok(Done)`.
* `descent_controls`, `usingBoth_controls`, `controls_fail`: on the single steps (`stepParts`:
  `Observe`, `Ask`, `UsingBoth`) the read derivation descends from no source derivation along the
  empty map, and along the rival placement and the originless map only from those whose fields
  do not separate `A` from `B`; on `UsingBoth` with its premises behind it, from none along any of
  the three. With any of the three in place of the expansion, the descent statements above are
  false on every bag part (`bagParts`).
* `prem_words`: `Prem`'s site lies in the reduct `P(x, y)` of its premise. On `Call(P(B, A))` it
  is carried along the packing into `Bag` and read by `[0,1,1]`.
* `nested_words`: `NestedDiff` from its declarations in `dual_shared` and `dual_distinct`. The
  relation of origins is read from the composite template of the rule (`jointTemplate`,
  `jointLeaves`), and the outer members are normal forms under both declared receptions
  (`ofActionUnder`). The member `Set(A, B)` of the outer bag comes from two leaves, so the outer
  selection descends through the relation (`imageThrough`) and reads `[1,1]`; the inner set site
  reads `[0,1,1]`; together the pilot word `[1,1,0,1,1]`. The five pilot words are computed this
  way.
* Cases under a binder. `binder_order`: below two binders the outer variable sorts before the
  inner one. `open_member`: in `Box(v. Use(P(v, B)))` the bound `v` sorts before `B`, so the site
  reads `[1,0,1]`, where the closed constant `v` would read `[0,1,1]`; below one binder the bound
  variable and one bound further out have different keys. `equal_members`: two equal members
  `Tag(v)` replay each other's selection without sharing an origin.
* `square_words`: the two words, `[0,1,1]` and `[1,0,1]`, of the bag square's routes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Cases

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections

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
    (thy : String) : Option LanguageDef.Source :=
  (Mettapedia.GSLT.LanguageDef.ModuleSource.applyTheory library m [thy] []).toOption.map
    fun p => Mettapedia.GSLT.LanguageDef.ModuleSource.presented p.1 p.2

/-- The receptions of the replacements along the route of the theory `thy`. -/
def tableOf (library : Library) (m : Mettapedia.GSLT.LanguageDef.ModuleSource.Module)
    (thy : String) : Table :=
  match stage library m thy with
  | some target => table (routeOf m thy).flatten target
  | none => fun _ => none

/-- The left side of the rewrite of a language with the given name. -/
def templateOf (language : LanguageDef.Source) (name : String) : Option Pattern :=
  (language.rewrites.find? (·.name == name)).map (·.left)

/-- The left side of a rule of the theory `thy`. -/
def ruleOf (library : Library) (m : Mettapedia.GSLT.LanguageDef.ModuleSource.Module)
    (thy label : String) : Pattern :=
  ((stage library m thy).bind fun l => templateOf l label).getD (.fvar "")

/-- The reception of a label in a table, or a vector without an algebra when it has none. -/
def reception (T : Table) (label : String) : Reception := (T label).getD ⟨label, .vec, none⟩

/-- A rule of the theory `thy`, read from its declarations. -/
def ruleAt (library : Library) (m : Mettapedia.GSLT.LanguageDef.ModuleSource.Module)
    (thy label : String) : Option RewriteRule :=
  (stage library m thy).bind fun l => l.rewrites.find? (·.name == label)

/-- The premises of a rule of the theory `thy`, read from its declarations. -/
def premisesOf (library : Library) (m : Mettapedia.GSLT.LanguageDef.ModuleSource.Module)
    (thy label : String) : List Premise :=
  ((ruleAt library m thy label).map (·.premises)).getD []

/-- **The citations of a premise, read from its declaration.** A judgment premise cites, for each
argument that is a variable of the rule's site, that variable's field. A step premise whose source
is a variable of the site, such as `InP0`'s `S ~> U`, cites that variable's field; a step premise
of another source, such as `Ask`'s `Return(t) ~> Pair(x, y)`, cites no field, so its subject is
the whole pool of the step. -/
def citations (vars : List String) : Premise → List (ℕ × ℕ)
  | .relationQuery _ args => args.filterMap fun a =>
      match a with
      | .fvar x => (vars.idxOf? x).map ((0 : ℕ), ·)
      | _ => none
  | .congruence (.fvar x) _ => ((vars.idxOf? x).map ((0 : ℕ), ·)).toList
  | _ => []

/-- **Where a step premise finds its subject**: the address, in the rule's left side, of the
variable that its source is. -/
def premiseAddress (lhs : Pattern) : Premise → Option (List ℕ)
  | .congruence (.fvar x) _ => Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation.firstOccurrence? x lhs
  | _ => none

/-- The collection pattern of a step premise: its reduct, where a rule such as `Prem` finds its
site. -/
def premiseReduct : Premise → Option Pattern
  | .congruence _ reduct => some reduct
  | _ => none

/-- **The field kinds of a rule's site**, read from its declaration: the arguments of the
collection pattern at `site` of the rule's left side, each read by `templateField`. -/
def declaredFields (T : Table) (r : Reception) (lhs : Pattern) (site : List ℕ) : List Field :=
  match Mettapedia.GSLT.Control.SyntaxAction.Occurrences.focus site lhs with
  | some (_, .apply _ args) => args.map (templateField T r)
  | _ => []

/-- The pilot modules carry from their source theory `Ordered` to their target theory `After`. -/
def bag : Table := tableOf BagACURich.library BagACURich.module "After"
def bagRule (label : String) : Pattern :=
  ruleOf BagACURich.library BagACURich.module "Ordered" label
def vec : Table := tableOf VecAURich.library VecAURich.module "After"
def vecRule (label : String) : Pattern := ruleOf VecAURich.library VecAURich.module "Ordered" label
def sets : Table := tableOf SetACIURich.library SetACIURich.module "After"
def nonflat : Table := tableOf VecNonFlatComm.library VecNonFlatComm.module "After"
def wrappedBag : Table := tableOf BagWrapped.library BagWrapped.module "After"
def wrappedSet : Table := tableOf SetWrapped.library SetWrapped.module "After"
def shared : Table := tableOf BagWrappedShared.library BagWrappedShared.module "After"
def dual : Table := tableOf DualSharedUnit.library DualSharedUnit.module "After"
def dualDistinct : Table := tableOf DualDistinctUnit.library DualDistinctUnit.module "After"

/-! ## Subjects -/

def c (label : String) : Pattern := .apply label []
def use (t : Pattern) : Pattern := .apply "Use" [t]
def wrap (t : Pattern) : Pattern := .apply "Wrap" [t]
def p (x y : Pattern) : Pattern := .apply "P" [x, y]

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

/-! ## Rule applications at a site -/

section Sites

open Mettapedia.GSLT.Control (SyntaxAction)
open Mettapedia.GSLT.Control.SyntaxAction.Occurrences (live focus)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (firstOccurrence?)
open Descent

mutual

/-- **The occurrences of a site**: its spine of applications of the replaced operation `src`,
each maximal subterm off the spine a leaf, numbered from `n` in order. The result is the site
template and the members at its leaves. -/
def spine (src : String) : ℕ → Pattern → Pattern × List Pattern
  | n, .apply h xs =>
    if h = src ∧ xs.length = 2 then
      ((.apply h (spineAll src n xs).1), (spineAll src n xs).2)
    else (.bvar n, [.apply h xs])
  | n, t => (.bvar n, [t])
termination_by structural _ t => t

/-- The spines of the arguments of an application, numbered on from `n`. -/
def spineAll (src : String) : ℕ → List Pattern → List Pattern × List Pattern
  | _, [] => ([], [])
  | n, x :: xs =>
    ((spine src n x).1 :: (spineAll src (n + (spine src n x).2.length) xs).1,
      (spine src n x).2 ++ (spineAll src (n + (spine src n x).2.length) xs).2)
termination_by structural _ xs => xs

end

/-- The occurrences of a site template below an address. -/
def below (t : Pattern) (a : List ℕ) : Pool :=
  ((List.range (live t).length).filter fun k => a.isPrefixOf ((live t).getD k [])).toFinset

/-- The selection that gives each field, in turn, its occurrences: each part is a field, and the
rest is what the later fields hold. -/
def inTurn : List Pool → List Split
  | [] => []
  | g :: gs => ⟨g, gs.foldr (· ∪ ·) ∅⟩ :: inTurn gs

/-- **The source selection of a rule** at a site with template `t`: each variable holds the
occurrences below the address where the rule's left side has it, taken relative to the site at
`site` of the left side and placed at `base` of the template. -/
def ruleSelection (lhs t : Pattern) (base site : List ℕ) (vars : List String) : List Split :=
  inTurn (vars.map fun x =>
    ((firstOccurrence? x lhs).map fun a => below t (base ++ a.drop site.length)).getD ∅)

/-- The site template of `subject` at `here`. -/
def siteTemplate (src : String) (subject : Pattern) (here : List ℕ) : Pattern :=
  ((focus here subject).map fun s => (spine src 0 s.2).1).getD (.bvar 0)

/-- **The occurrence map of a site** of `subject` at `here`, for the packing of `src` into `r`:
the site template is its spine, below the binders crossed to reach it. -/
def siteMap (src : String) (r : Reception) (subject : Pattern) (here : List ℕ) : OccurrenceMap :=
  match focus here subject with
  | some (d, s) =>
    ofAction (SyntaxAction.templates (packing src r)) (spine src 0 s).1 (spine src 0 s).2 r d
  | none => ⟨∅, id, id⟩

/-- **The receiving selection of a rule** applied at `here` of `subject`, whose site is at `site`
of its left side: the source selection, carried along the occurrence map of the site. -/
def received (src : String) (r : Reception) (lhs subject : Pattern) (here site : List ℕ)
    (vars : List String) : List Split :=
  (ruleSelection lhs (siteTemplate src subject (here ++ site)) [] site vars).map
    (siteMap src r subject (here ++ site)).descend

/-- The spine follows the replaced operation only: `Tag(P(B,A))` is one leaf, and a term that is
not an application of `P` is a single leaf. -/
theorem spines :
    spine "P" 0 (p (p (c "B") (c "A")) (c "C")) =
        (p (p (.bvar 0) (.bvar 1)) (.bvar 2), [c "B", c "A", c "C"]) ∧
      spine "P" 0 (p (.apply "Tag" [p (c "B") (c "A")]) (c "C")) =
        (p (.bvar 0) (.bvar 1), [.apply "Tag" [p (c "B") (c "A")], c "C"]) ∧
      spine "P" 0 (c "C") = (.bvar 0, [c "C"]) := by
  decide +kernel

/-- A variable holds the occurrences below it: `S` of `P(S, y)` holds the two below `[0]` of
`P(P(B,A),C)`, and a name the left side does not have holds none. -/
theorem selections :
    ruleSelection (p (.fvar "S") (.fvar "y")) (p (p (.bvar 0) (.bvar 1)) (.bvar 2)) [] []
        ["S", "y"] = [⟨{0, 1}, {2}⟩, ⟨{2}, ∅⟩] ∧
      ruleSelection (p (.fvar "S") (.fvar "y")) (p (p (.bvar 0) (.bvar 1)) (.bvar 2)) [] []
        ["U"] = [⟨∅, ∅⟩] := by
  decide +kernel

/-! ## The three decisive cases -/

/-- The reception of `P` in the bag and vector pilots. -/
def bagP : Reception := reception bag "P"
def vecP : Reception := reception vec "P"

def cutSubject : Pattern := p (p (c "B") (c "A")) (c "C")
def cutTemplate : Pattern := siteTemplate "P" cutSubject []
def cutMap : OccurrenceMap := siteMap "P" bagP cutSubject []

/-- The site of `InP0` at the root of `P(P(B,A),C)`, with the field kinds of its declaration. -/
def inP0Site : Site :=
  ⟨.hashBag, below cutTemplate [], [], declaredFields bag bagP (bagRule "InP0") [],
    ruleSelection (bagRule "InP0") cutTemplate [] [] ["S", "y"]⟩

/-- The site of `Root` at the address `a` of the template, with the field kinds of its
declaration. -/
def rootSite (a : List ℕ) : Site :=
  ⟨.hashBag, below cutTemplate a, [], declaredFields bag bagP (bagRule "Root") [],
    ruleSelection (bagRule "Root") cutTemplate a [] ["x", "y"]⟩

/-- **The cut as a source derivation**, read from the declarations: `InP0` selects `S` and `y` at
the root. Its premise `S ~> U` cites the field of `S`, so its subject is the group of `S`, and it
is derived by `Root` at the address of `S` in `InP0`'s left side. -/
def cutSource : Derivation :=
  .step [] (below cutTemplate []) [inP0Site]
    ((premisesOf BagACURich.library BagACURich.module "Ordered" "InP0").map fun prem =>
      .step (citations ["S", "y"] prem)
        (Derivation.part (below cutTemplate []) [inP0Site] (citations ["S", "y"] prem))
        ((premiseAddress (bagRule "InP0") prem).toList.map rootSite) [])

/-- **`InP0`'s premise, read from its declaration**: the step premise `S ~> U` cites the field of
`S`, the first, and finds its subject at the address `[0]` of `S` in `P(S, y)`. The derivation
built from these readings selects `{A, B} | C` at the root and, by `Root` below `S`,
`B | A`. -/
theorem cut_source :
    premisesOf BagACURich.library BagACURich.module "Ordered" "InP0" =
        [.congruence (.fvar "S") (.fvar "U")] ∧
      (premisesOf BagACURich.library BagACURich.module "Ordered" "InP0").map
        (citations ["S", "y"]) = [[(0, 0)]] ∧
      (premisesOf BagACURich.library BagACURich.module "Ordered" "InP0").map
        (premiseAddress (bagRule "InP0")) = [some [0]] ∧
      cutSource = .step [] {0, 1, 2} [⟨.hashBag, {0, 1, 2}, [], [.group, .group],
          [⟨{0, 1}, {2}⟩, ⟨{2}, ∅⟩]⟩]
        [.step [(0, 0)] {0, 1} [⟨.hashBag, {0, 1}, [], [.group, .group], [⟨{0}, {1}⟩, ⟨{1}, ∅⟩]⟩]
          []] := by
  decide +kernel

/-- The cut, as computed. -/
theorem cut_computed : cutSource = .step [] {0, 1, 2} [⟨.hashBag, {0, 1, 2}, [], [.group, .group],
    [⟨{0, 1}, {2}⟩, ⟨{2}, ∅⟩]⟩]
      [.step [(0, 0)] {0, 1} [⟨.hashBag, {0, 1}, [], [.group, .group], [⟨{0}, {1}⟩, ⟨{1}, ∅⟩]⟩]
        []] :=
  cut_source.2.2.2

/-- **`bag_inP0_cut`.** Both rules apply. The source derivation is valid; carried along the
packing of `P` into the declared `Bag`, its parent selects `{A, B}` and `C` from the pool
`A, B, C`, read by `[1,1,0,1]`, and its premise, whose subject is the image of the group it
cites, selects `B` and `A`, read by `[0,1,1]`; the carried derivation is valid. -/
theorem cut_words :
    Mettapedia.OSLF.MeTTaIL.Match.matchPattern (bagRule "InP0") cutSubject ≠ [] ∧
      Mettapedia.OSLF.MeTTaIL.Match.matchPattern (bagRule "Root") (p (c "B") (c "A")) ≠ [] ∧
      cutSource.Valid ∧
      cutSource.along cutMap.image =
        .step [] {0, 1, 2} [⟨.hashBag, {0, 1, 2}, [], [.group, .group],
            [⟨{0, 1}, {2}⟩, ⟨{2}, ∅⟩]⟩]
          [.step [(0, 0)] {0, 1} [⟨.hashBag, {0, 1}, [], [.group, .group],
            [⟨{1}, {0}⟩, ⟨{0}, ∅⟩]⟩] []] ∧
      (cutSource.along cutMap.image).Valid ∧
      Packing.receives .hashBag [.group, .group] {0, 1, 2} [1, 1, 0, 1] = some [{0, 1}, {2}] ∧
      Packing.receives .hashBag [.group, .group] {0, 1} [0, 1, 1] = some [{1}, {0}] := by
  have valid : cutSource.Valid := by
    rw [cut_computed]
    refine .step (fun s hs => ?_) (.cons rfl (.step (fun s hs => ?_) .nil) .nil)
    · rw [List.mem_singleton.mp hs]
      simp [Derivation.part, Aligns, allGroups, groups, Split.covers]
    · rw [List.mem_singleton.mp hs]
      simp [Derivation.part, Aligns, allGroups, groups, Split.covers]
  have apart : Set.InjOn cutMap.position cutMap.live := injOn_of (by decide +kernel)
  have placed : cutMap.Placed cutSource :=
    OccurrenceMap.placed_of_places fun k hk => by
      have : k = .hashBag := by
        rw [cut_computed] at hk
        simpa [Derivation.kinds, Derivation.kindsAll] using hk
      subst this
      exact ⟨fun _ => apart, fun h => absurd h (by decide)⟩
  have single (x : ℕ) : positions {x} = [x] := by simp [positions]
  have p01 : positions ({0, 1} : Pool) = [0, 1] := by simp [positions, Finset.sort_insert]
  have carried : cutSource.along cutMap.image =
      .step [] {0, 1, 2} [⟨.hashBag, {0, 1, 2}, [], [.group, .group],
          [⟨{0, 1}, {2}⟩, ⟨{2}, ∅⟩]⟩]
        [.step [(0, 0)] {0, 1} [⟨.hashBag, {0, 1}, [], [.group, .group],
          [⟨{1}, {0}⟩, ⟨{0}, ∅⟩]⟩] []] := by
    have i012 : cutMap.image {0, 1, 2} = {0, 1, 2} := by decide +kernel
    have i01 : cutMap.image {0, 1} = {0, 1} := by decide +kernel
    have i2 : cutMap.image {2} = {2} := by decide +kernel
    have i0 : cutMap.image {0} = {1} := by decide +kernel
    have i1 : cutMap.image {1} = {0} := by decide +kernel
    rw [cut_computed]
    simp only [Derivation.along, Derivation.alongAll, Site.along, carrySplit, List.map_cons,
      List.map_nil, i012, i01, i2, i0, i1, OccurrenceMap.image_empty]
  have fits : cutMap.Fits cutSource := by
    rw [cut_computed]
    exact .step (fun s hs => by
        rw [List.mem_singleton.mp hs]; exact Site.fits_of_groups (by decide) rfl _)
      (.cons (.step (fun s hs => by
        rw [List.mem_singleton.mp hs]; exact Site.fits_of_groups (by decide) rfl _) .nil) .nil)
  refine ⟨by decide +kernel, by decide +kernel, valid, carried,
    OccurrenceMap.along_valid placed fits valid, ?_, ?_⟩
  · simp [Packing.receives, Search.finish, align, Search.cons, Search.followedBy, Search.stop,
      atField, field, allGroups, groups, assign, sorted_three, single, Split.choices,
      Split.add, guard]
  · simp [Packing.receives, Search.finish, align, Search.cons, Search.followedBy, Search.stop,
      atField, field, allGroups, groups, assign, p01, single, Split.choices, Split.add, guard]

def typedSubject : Pattern := wrap (p (p (c "B") (c "Z")) (c "A"))
def typedTemplate : Pattern := siteTemplate "P" typedSubject [0]
def typedMap : OccurrenceMap := siteMap "P" bagP typedSubject [0]

/-- The site of `TypedFlip`, with the field kinds of its declaration. -/
def typedSite : Site :=
  ⟨.hashBag, below typedTemplate [], [], declaredFields bag bagP (bagRule "TypedFlip") [0],
    ruleSelection (bagRule "TypedFlip") typedTemplate [] [0] ["x", "y"]⟩

/-- **`TypedFlip` with its declared premise** `pair_ok(x, y)`: the citations are read from the
premise, and its subject is the part it cites. -/
def typedSource : Derivation :=
  .step [] (below typedTemplate []) [typedSite]
    ((premisesOf BagACURich.library BagACURich.module "Ordered" "TypedFlip").map fun prem =>
      .step (citations ["x", "y"] prem)
        (Derivation.part (below typedTemplate []) [typedSite] (citations ["x", "y"] prem)) [] [])

theorem typed_source :
    typedSource = .step [] {0, 1, 2} [⟨.hashBag, {0, 1, 2}, [], [.group, .group],
        [⟨{0, 1}, {2}⟩, ⟨{2}, ∅⟩]⟩] [.step [(0, 0), (0, 1)] {0, 1, 2} [] []] := by
  decide +kernel

/-- **`bag_typed_PBZ_A` and `vec_typed_PAB_C`.** `TypedFlip` applies to both subjects. In the
bag, `x` holds `B` and the unit `Z`, which contributes no member: the receiving pool is `A, B`,
the selection is `{B} | {A}`, read by `[0,1,1]`, and the premise `pair_ok(x, y)`, which cites
both fields, has the whole receiving pool as its subject; the carried derivation is valid. In the
vector, flattening keeps three members in order, and the prefix `{A, B}` is read by `[2,1]`. -/
theorem typed_words :
    Mettapedia.OSLF.MeTTaIL.Match.matchPattern (bagRule "TypedFlip") typedSubject ≠ [] ∧
      typedMap.pool = {0, 1} ∧
      (received "P" bagP (bagRule "TypedFlip") typedSubject [] [0] ["x", "y"]).map
        Split.picked = [{1}, {0}] ∧
      Packing.receives .hashBag [.group, .group] {0, 1} [0, 1, 1] = some [{1}, {0}] ∧
      typedSource.Valid ∧
      typedSource.along typedMap.image =
        .step [] {0, 1} [⟨.hashBag, {0, 1}, [], [.group, .group], [⟨{1}, {0}⟩, ⟨{0}, ∅⟩]⟩]
          [.step [(0, 0), (0, 1)] {0, 1} [] []] ∧
      (typedSource.along typedMap.image).Valid ∧
      Mettapedia.OSLF.MeTTaIL.Match.matchPattern (vecRule "TypedFlip")
        (wrap (p (p (c "A") (c "B")) (c "C"))) ≠ [] ∧
      (siteMap "P" vecP (wrap (p (p (c "A") (c "B")) (c "C"))) [0]).pool = {0, 1, 2} ∧
      (received "P" vecP (vecRule "TypedFlip") (wrap (p (p (c "A") (c "B")) (c "C"))) [] [0]
        ["x", "y"]).map Split.picked = [{0, 1}, {2}] ∧
      Packing.receives .vec [.group, .group] {0, 1, 2} [2, 1] = some [{0, 1}, {2}] := by
  have valid : typedSource.Valid := by
    rw [typed_source]
    refine .step (fun s hs => ?_) (.cons (by decide) (.step (fun _ h => absurd h
      List.not_mem_nil) .nil) .nil)
    rw [List.mem_singleton.mp hs]
    simp [Derivation.part, Aligns, allGroups, groups, Split.covers]
  have apart : Set.InjOn typedMap.position typedMap.live := injOn_of (by decide +kernel)
  have placed : typedMap.Placed typedSource :=
    OccurrenceMap.placed_of_places fun k hk => by
      have : k = .hashBag := by
        rw [typed_source] at hk
        simpa [Derivation.kinds, Derivation.kindsAll] using hk
      subst this
      exact ⟨fun _ => apart, fun h => absurd h (by decide)⟩
  have single (x : ℕ) : positions {x} = [x] := by simp [positions]
  have p01 : positions ({0, 1} : Pool) = [0, 1] := by simp [positions, Finset.sort_insert]
  have first : CollectionSelections.segment {0, 1, 2} 2 = ⟨{0, 1}, {2}⟩ := by
    simp [CollectionSelections.segment, sorted_three]
  have second : CollectionSelections.segment {2} 1 = ⟨{2}, ∅⟩ := by
    simp [CollectionSelections.segment, positions]
  have carried : typedSource.along typedMap.image =
      .step [] {0, 1} [⟨.hashBag, {0, 1}, [], [.group, .group], [⟨{1}, {0}⟩, ⟨{0}, ∅⟩]⟩]
        [.step [(0, 0), (0, 1)] {0, 1} [] []] := by
    have i012 : typedMap.image {0, 1, 2} = {0, 1} := by decide +kernel
    have i01 : typedMap.image {0, 1} = {1} := by decide +kernel
    have i2 : typedMap.image {2} = {0} := by decide +kernel
    rw [typed_source]
    simp only [Derivation.along, Derivation.alongAll, Site.along, carrySplit, List.map_cons,
      List.map_nil, i012, i01, i2, OccurrenceMap.image_empty]
  have fits : typedMap.Fits typedSource := by
    rw [typed_source]
    exact .step (fun s hs => by
        rw [List.mem_singleton.mp hs]; exact Site.fits_of_groups (by decide) rfl _)
      (.cons (.step (fun _ h => absurd h List.not_mem_nil) .nil) .nil)
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, valid, carried,
    OccurrenceMap.along_valid placed fits valid, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  · simp [Packing.receives, Search.finish, align, Search.cons, Search.followedBy, Search.stop,
      atField, field, allGroups, groups, assign, p01, single, Split.choices, Split.add, guard]
  · simp [Packing.receives, Search.finish, align, Search.cons, Search.followedBy, Search.stop,
      atField, field, allGroups, segments, Search.index, first, second]

end Sites

/-- The inference `OkP` of `BagACURich`, read from its inference blocks. -/
def okP : Option Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Inference :=
  (BagACURich.judgments.lookup "Ordered").bind fun blocks =>
    blocks.inferences.find? (·.name == "OkP")

/-- The instance of a premise that cites a judgment, by the matcher's binding application. -/
def premiseInstance (b : List (String × Pattern)) :
    Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Premise → Option (String × List Pattern)
  | .call j => some (j.head, j.args.map (Mettapedia.OSLF.MeTTaIL.Match.applyBindings b))
  | _ => none

/-- **The typing of `P(B,Z)` by `OkP`, as CeTTa addresses it: by its instance.** Read from the
inference blocks, `OkP` concludes `ok(P(x,y))` from `ok(x)` and `ok(y)`. At `x = B`, `y = Z` both
premises remain: `ok(B)` and `ok(Z)`, the unit's typing included. Packed into the declared `Bag`,
`P(B,Z)` has the single member `B` and is `B`. -/
theorem typed_inner :
    (okP.map fun i => (i.conclusion.head, i.conclusion.args, i.premises.length)) =
        some ("ok", [p (.fvar "x") (.fvar "y")], 2) ∧
      (okP.map fun i => i.premises.map (premiseInstance [("x", c "B"), ("y", c "Z")])) =
        some [some ("ok", [c "B"]), some ("ok", [c "Z"])] ∧
      contribute bagP (Mettapedia.GSLT.Control.OperatorTemplates.term (Descent.packing "P" bagP)
        (p (c "B") (c "Z"))) = [c "B"] ∧
      collapse bagP (contribute bagP (Mettapedia.GSLT.Control.OperatorTemplates.term
        (Descent.packing "P" bagP) (p (c "B") (c "Z")))) = c "B" := by
  decide +kernel

/-- **Only the applied theories count.** `TwoPacks` writes `PackBag` and `PackMulti`; its theory
`After` applies `PackMulti`, so `P` is received by `Multi`, and `See` on `Use(P(B,A))` selects
`{B} | {A}`, read by `[0,1,1]`. -/
theorem applied_route :
    routeOf TwoPacks.module "After" = [[("P", "Multi")]] ∧
      tableOf TwoPacks.library TwoPacks.module "After" "P" =
        some ⟨"Multi", .hashBag, some { flatten := true, unit := some "Z" }⟩ ∧
      (received "P" (reception (tableOf TwoPacks.library TwoPacks.module "After") "P")
        (ruleOf TwoPacks.library TwoPacks.module "Ordered" "See") (use (p (c "B") (c "A"))) []
        [0] ["x", "y"]).map Split.picked = [{1}, {0}] := by
  decide +kernel

/-! ## The entries of `argument_partitions` -/

/-- The reception of `Pair` in an entry theory of `argument_partitions`. -/
def entry (thy : String) : Reception :=
  reception (tableOf ArgumentPartitions.library ArgumentPartitions.module thy) "Pair"

/-- **The entries receive `Pair` by `Items`** of their kinds, folding with the unit `Unit`; with
these receptions the expansion `B ↦ Items(A, Done)` of `Expose(Items(A, B))` has the descendants
of `Descent.expansion_descendants`, and the identification `B ↦ A` those of
`Descent.identification_count`. -/
theorem entry_expansion :
    entry "BagEntry" = ⟨"Items", .hashBag, some { flatten := true, unit := some "Unit" }⟩ ∧
      entry "SetEntry" = ⟨"Items", .hashSet, some { flatten := true, unit := some "Unit" }⟩ ∧
      entry "VectorEntry" = ⟨"Items", .vec, some { flatten := true, unit := some "Unit" }⟩ ∧
      (Descent.forward.map (Descent.ofAction
          (Mettapedia.GSLT.Control.SyntaxAction.templates (Descent.expandAs .hashBag))
          (Descent.two .hashBag) [Descent.constant "A", Descent.constant "B"]
          (entry "BagEntry")).descend).map Split.picked = [{0}, {1, 2}] ∧
      (Descent.forward.map (Descent.ofAction
          (Mettapedia.GSLT.Control.SyntaxAction.templates (Descent.expandAs .hashSet))
          (Descent.two .hashSet) [Descent.constant "A", Descent.constant "B"]
          (entry "SetEntry")).descend).map Split.picked = [{0}, {0, 1}] ∧
      (Descent.forward.map (Descent.ofAction
          (Mettapedia.GSLT.Control.SyntaxAction.templates (Descent.expandAs .vec))
          (Descent.two .vec) [Descent.constant "A", Descent.constant "B"]
          (entry "VectorEntry")).descend).map Split.picked = [{0}, {1, 2}] ∧
      (Descent.forward.map (Descent.ofAction
          (Mettapedia.GSLT.Control.SyntaxAction.templates Descent.identify)
          (Descent.two .hashSet) [Descent.constant "A", Descent.constant "B"]
          (entry "SetEntry")).descend).map Split.picked = [{0}, {0}] := by
  decide +kernel

/-- The rule `Observe` of `argument_partitions`, read from its declarations. -/
def observeRule : Pattern :=
  ruleOf ArgumentPartitions.library ArgumentPartitions.module "Ordered" "Observe"

/-- The field kinds of `Observe`'s site in a theory of `argument_partitions`. -/
def observeFields (thy : String) : List Field :=
  declaredFields (tableOf ArgumentPartitions.library ArgumentPartitions.module thy) (entry thy)
    observeRule [0]

/-- **The entries declare `Items` as `Descent.items`**, folding with the unit `Unit`, and
`Observe`, read from its declaration, reads two groups there. In `Wrapped`, whose `Items` keeps
its label and has no algebra, it reads two members. -/
theorem entry_items :
    entry "BagEntry" = Descent.items .hashBag ∧ entry "SetEntry" = Descent.items .hashSet ∧
      entry "VectorEntry" = Descent.items .vec ∧ entry "Wrapped" = ⟨"Items", .hashBag, none⟩ ∧
      observeRule = .apply "Expose" [.apply "Pair" [.fvar "x", .fvar "y"]] ∧
      observeFields "BagEntry" = [.group, .group] ∧ observeFields "SetEntry" = [.group, .group] ∧
      observeFields "VectorEntry" = [.group, .group] ∧
      observeFields "Wrapped" = [.member, .member] := by
  decide +kernel

/-- The entry theories with the kinds of their `Items`. -/
def entries : List (String × CollType) :=
  [("BagEntry", .hashBag), ("SetEntry", .hashSet), ("VectorEntry", .vec)]

/-- **The declared `Observe`, carried.** In each entry, every source derivation of `Observe` on
`Expose(Items(A, B))`, with the field kinds read from its declaration, is valid, and it is carried
to a valid derivation along `B ↦ Items(A, Done)` and along `B ↦ A`, received by the declared
`Items`. Its descendants are those of `Descent.observe_expanded` and
`Descent.observe_identified`. -/
theorem observe_entries : ∀ e ∈ entries, ∀ gh ∈ Descent.sources e.2,
    (Descent.observe e.2 (observeFields e.1) (Descent.choiceOf gh.1 gh.2)).Valid ∧
      ((Descent.observe e.2 (observeFields e.1) (Descent.choiceOf gh.1 gh.2)).along
        (Descent.ofAction (Mettapedia.GSLT.Control.SyntaxAction.templates
          (Descent.expandAs e.2)) (Descent.two e.2) [Descent.constant "A", Descent.constant "B"]
          (entry e.1)).image).Valid ∧
      ((Descent.observe e.2 (observeFields e.1) (Descent.choiceOf gh.1 gh.2)).along
        (Descent.ofAction (Mettapedia.GSLT.Control.SyntaxAction.templates Descent.identify)
          (Descent.two e.2) [Descent.constant "A", Descent.constant "B"]
          (entry e.1)).image).Valid := by
  obtain ⟨bag, set, vec, -, -, fbag, fset, fvec, -⟩ := entry_items
  have subsets (kind : CollType) : ∀ gh ∈ Descent.sources kind,
      gh.1 ∈ ({0, 1} : Pool).powerset ∧ gh.2 ∈ ({0, 1} : Pool).powerset := by
    cases kind <;> decide
  have carried (kind : CollType) (gh : Pool × Pool) (hgh : gh ∈ Descent.sources kind) :
      (Descent.observe kind [.group, .group] (Descent.choiceOf gh.1 gh.2)).Valid ∧
        ((Descent.observe kind [.group, .group] (Descent.choiceOf gh.1 gh.2)).along
          (Descent.expansion kind).image).Valid ∧
        ((Descent.observe kind [.group, .group] (Descent.choiceOf gh.1 gh.2)).along
          (Descent.identification kind).image).Valid := by
    have valid := (Descent.observe_sources kind gh.1 (subsets kind gh hgh).1 gh.2
      (subsets kind gh hgh).2).mpr hgh
    exact ⟨valid, Descent.observe_carried (Descent.places_decisive kind).1 valid,
      Descent.observe_carried (Descent.places_decisive kind).2 valid⟩
  intro e he gh hgh
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · rw [fbag, bag]; exact carried .hashBag gh hgh
  · rw [fset, set]; exact carried .hashSet gh hgh
  · rw [fvec, vec]; exact carried .vec gh hgh

/-! ## Declared premises, carried along the decisive maps -/

/-- `Ask` of `argument_partitions`: its site is the reduct `Pair(x, y)` of its step premise
`Return(t) ~> Pair(x, y)`, which cites no field. -/
def askPremises : List Premise :=
  premisesOf ArgumentPartitions.library ArgumentPartitions.module "Ordered" "Ask"

/-- `UsingBoth` of `Frames`: its site is `Pair(x, y)` below `Tag`, and its judgment premise
`pair_ok(x, y)` cites both fields. -/
def usingBothPremises : List Premise :=
  premisesOf ArgumentPartitions.library ArgumentPartitions.module "Frames" "UsingBoth"

/-- The field kinds of `Ask`'s site, read from the reduct of its premise. -/
def askFields (thy : String) : List Field :=
  match askPremises.head?.bind premiseReduct with
  | some reduct =>
    declaredFields (tableOf ArgumentPartitions.library ArgumentPartitions.module thy) (entry thy)
      reduct []
  | none => []

/-- The field kinds of `UsingBoth`'s site in `Flat`, which packs `Frames` into a bag. -/
def usingBothFields : List Field :=
  declaredFields (tableOf ArgumentPartitions.library ArgumentPartitions.module "Flat")
    (entry "Flat") (ruleOf ArgumentPartitions.library ArgumentPartitions.module "Frames" "UsingBoth")
    [0]

/-- **The premises read from the declarations.** `Ask`'s step premise has the reduct
`Pair(x, y)` and cites no field, so its subject is the whole pool; `UsingBoth`'s premise
`pair_ok(x, y)` cites both fields. Both sites read two groups, and `Flat` receives `Pair` by the
bag `Items` of the decisive maps. -/
theorem declared_premises :
    askPremises.map (citations ["x", "y"]) = [[]] ∧
      askPremises.map premiseReduct = [some (.apply "Pair" [.fvar "x", .fvar "y"])] ∧
      usingBothPremises.map (citations ["x", "y"]) = [[(0, 0), (0, 1)]] ∧
      ruleOf ArgumentPartitions.library ArgumentPartitions.module "Frames" "UsingBoth" =
        .apply "Tag" [.apply "Pair" [.fvar "x", .fvar "y"]] ∧
      askFields "BagEntry" = [.group, .group] ∧ askFields "SetEntry" = [.group, .group] ∧
      askFields "VectorEntry" = [.group, .group] ∧ usingBothFields = [.group, .group] ∧
      entry "Flat" = Descent.items .hashBag := by
  decide +kernel

/-- **The declared `Ask` and `UsingBoth`, carried.** In each entry, every source derivation of
`Ask` on `Call(t)` with `t ⇝ Items(A, B)`, its premise included, is valid and is carried to a
valid derivation along `B ↦ Items(A, Done)` and along `B ↦ A`; so is every source derivation of
`UsingBoth` on `Tag(Items(A, B))` in `Flat`, whose premise `pair_ok(x, y)` then has as subject the
image of the two groups it cites. -/
theorem premises_carried :
    (∀ e ∈ entries, ∀ gh ∈ Descent.sources e.2,
      let t := Descent.applied e.2 (askFields e.1) (Descent.choiceOf gh.1 gh.2)
        (askPremises.map (citations ["x", "y"]))
      t.Valid ∧ (t.along (Descent.expansion e.2).image).Valid ∧
        (t.along (Descent.identification e.2).image).Valid) ∧
    ∀ gh ∈ Descent.sources .hashBag,
      let t := Descent.applied .hashBag usingBothFields (Descent.choiceOf gh.1 gh.2)
        (usingBothPremises.map (citations ["x", "y"]))
      t.Valid ∧ (t.along (Descent.expansion .hashBag).image).Valid ∧
        (t.along (Descent.identification .hashBag).image).Valid := by
  obtain ⟨ask, -, both, -, fbag, fset, fvec, fboth, -⟩ := declared_premises
  have subsets (kind : CollType) : ∀ gh ∈ Descent.sources kind,
      gh.1 ∈ ({0, 1} : Pool).powerset ∧ gh.2 ∈ ({0, 1} : Pool).powerset := by
    cases kind <;> decide
  have carried (kind : CollType) (cites : List (List (ℕ × ℕ))) (gh : Pool × Pool)
      (hgh : gh ∈ Descent.sources kind) :
      (Descent.applied kind [.group, .group] (Descent.choiceOf gh.1 gh.2) cites).Valid ∧
        ((Descent.applied kind [.group, .group] (Descent.choiceOf gh.1 gh.2) cites).along
          (Descent.expansion kind).image).Valid ∧
        ((Descent.applied kind [.group, .group] (Descent.choiceOf gh.1 gh.2) cites).along
          (Descent.identification kind).image).Valid := by
    have valid : (Descent.applied kind [.group, .group] (Descent.choiceOf gh.1 gh.2)
        cites).Valid :=
      Descent.applied_valid_iff.mpr (Descent.observe_valid_iff.mp
        ((Descent.observe_sources kind gh.1 (subsets kind gh hgh).1 gh.2
          (subsets kind gh hgh).2).mpr hgh))
    exact ⟨valid, Descent.applied_carried (Descent.places_decisive kind).1 valid,
      Descent.applied_carried (Descent.places_decisive kind).2 valid⟩
  refine ⟨fun e he gh hgh => ?_, fun gh hgh => ?_⟩
  · simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · simp only [fbag, ask]; exact carried .hashBag _ gh hgh
    · simp only [fset, ask]; exact carried .hashSet _ gh hgh
    · simp only [fvec, ask]; exact carried .vec _ gh hgh
  · simp only [fboth, both]; exact carried .hashBag _ gh hgh

/-! ## Descent of the declared rules -/

/-- The source selections that give `A` and `B` one disposition. -/
def alike : List (Pool × Pool) := [(∅, {0, 1}), ({0, 1}, ∅), ({0, 1}, {0, 1})]

/-- **Which source selections keep their origins** along the decisive maps: every one where the
collection keeps contributions apart, and in the set the three that give `A` and `B` one
disposition, since the set puts `A` and the copy of `A` that comes from `B` at one position. -/
theorem decisive_keeps (kind : CollType) : ∀ gh ∈ Descent.sources kind,
    ((∀ a ∈ Descent.choiceOf gh.1 gh.2,
        (Descent.expansion kind).Keeps a ((Descent.expansion kind).descend a)) ↔
      kind ≠ .hashSet ∨ gh ∈ alike) ∧
    ((∀ a ∈ Descent.choiceOf gh.1 gh.2,
        (Descent.identification kind).Keeps a ((Descent.identification kind).descend a)) ↔
      kind ≠ .hashSet ∨ gh ∈ alike) := by
  cases kind <;> decide +kernel

/-- **The declared `Observe`, by descent.** In each entry, along `B ↦ Items(A, Done)` and along
`B ↦ A` with the declared reception, a source derivation of `Observe` has at most one descendant:
the derivation carried by the selection the receiving reader reads (`Descent.expandedSelection`,
`Descent.identifiedSelection`), which is valid. In the bag and the vector entry every source
derivation has it; in the set entry exactly the three that give `A` and `B` one disposition have
it (`alike`). The read selection names no occurrence map: along the empty map no source
derivation descends to it, and along the rival placement and the originless map only those whose
fields do not separate `A` from `B` do (`descent_controls`). -/
theorem observe_descends : ∀ e ∈ entries, ∀ gh ∈ Descent.sources e.2, ∀ t' : Descent.Derivation,
    (Descent.observe e.2 (observeFields e.1) (Descent.choiceOf gh.1 gh.2)).Valid ∧
      ((Descent.ofAction (Mettapedia.GSLT.Control.SyntaxAction.templates (Descent.expandAs e.2))
          (Descent.two e.2) [Descent.constant "A", Descent.constant "B"] (entry e.1)).Descends
        (Descent.observe e.2 (observeFields e.1) (Descent.choiceOf gh.1 gh.2)) t' ↔
        t' = (Descent.observe e.2 (observeFields e.1) (Descent.choiceOf gh.1 gh.2)).along
          (Descent.readImage (Descent.expandedSelection e.2)) ∧ (e.2 ≠ .hashSet ∨ gh ∈ alike)) ∧
      ((Descent.ofAction (Mettapedia.GSLT.Control.SyntaxAction.templates Descent.identify)
          (Descent.two e.2) [Descent.constant "A", Descent.constant "B"] (entry e.1)).Descends
        (Descent.observe e.2 (observeFields e.1) (Descent.choiceOf gh.1 gh.2)) t' ↔
        t' = (Descent.observe e.2 (observeFields e.1) (Descent.choiceOf gh.1 gh.2)).along
          (Descent.readImage (Descent.identifiedSelection e.2)) ∧
          (e.2 ≠ .hashSet ∨ gh ∈ alike)) ∧
      ¬ Descent.empty.Descends (Descent.observe e.2 (observeFields e.1)
          (Descent.choiceOf gh.1 gh.2))
        ((Descent.observe e.2 (observeFields e.1) (Descent.choiceOf gh.1 gh.2)).along
          (Descent.readImage (Descent.expandedSelection e.2))) := by
  obtain ⟨bag, set, vec, -, -, fbag, fset, fvec, -⟩ := entry_items
  have go (kind : CollType) (gh : Pool × Pool) (hgh : gh ∈ Descent.sources kind)
      (t' : Descent.Derivation) :
      (Descent.observe kind [.group, .group] (Descent.choiceOf gh.1 gh.2)).Valid ∧
        ((Descent.expansion kind).Descends
            (Descent.observe kind [.group, .group] (Descent.choiceOf gh.1 gh.2)) t' ↔
          t' = (Descent.observe kind [.group, .group] (Descent.choiceOf gh.1 gh.2)).along
            (Descent.readImage (Descent.expandedSelection kind)) ∧
            (kind ≠ .hashSet ∨ gh ∈ alike)) ∧
        ((Descent.identification kind).Descends
            (Descent.observe kind [.group, .group] (Descent.choiceOf gh.1 gh.2)) t' ↔
          t' = (Descent.observe kind [.group, .group] (Descent.choiceOf gh.1 gh.2)).along
            (Descent.readImage (Descent.identifiedSelection kind)) ∧
            (kind ≠ .hashSet ∨ gh ∈ alike)) ∧
        ¬ Descent.empty.Descends
            (Descent.observe kind [.group, .group] (Descent.choiceOf gh.1 gh.2))
          ((Descent.observe kind [.group, .group] (Descent.choiceOf gh.1 gh.2)).along
            (Descent.readImage (Descent.expandedSelection kind))) := by
    have subsets : gh.1 ∈ ({0, 1} : Pool).powerset ∧ gh.2 ∈ ({0, 1} : Pool).powerset := by
      revert gh
      cases kind <;> decide
    obtain ⟨expanded, identified⟩ := Descent.image_read kind
    refine ⟨(Descent.observe_sources kind gh.1 subsets.1 gh.2 subsets.2).mpr hgh, ?_, ?_, fun h => ?_⟩
    · rw [Descent.observe_descends_iff, (decisive_keeps kind gh hgh).1, expanded]
    · rw [Descent.observe_descends_iff, (decisive_keeps kind gh hgh).2, identified]
    · have e := h.pool_eq
      rw [Descent.Derivation.pool_along] at e
      change Descent.readImage (Descent.expandedSelection kind) {0, 1} =
        Descent.empty.image {0, 1} at e
      revert e
      cases kind <;> decide +kernel
  intro e he gh hgh t'
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · rw [fbag, bag]; exact go .hashBag gh hgh t'
  · rw [fset, set]; exact go .hashSet gh hgh t'
  · rw [fvec, vec]; exact go .vec gh hgh t'

/-- **The declared `Ask` and `UsingBoth`, by descent, premises included.** Along the decisive maps
a source derivation of `Ask` in an entry, or of `UsingBoth` in `Flat`, its premise included, has at
most one descendant: the derivation carried by the selection the receiving reader reads. It has
one in the bag and the vector, and in the set exactly for the three selections that give `A` and
`B` one disposition. Along the empty map no source derivation of `Ask` descends to it; the bag
parts fail along the rival placement and the originless map as well (`descent_controls`,
`usingBoth_controls`). -/
theorem premises_descend :
    (∀ e ∈ entries, ∀ gh ∈ Descent.sources e.2, ∀ t' : Descent.Derivation,
      ((Descent.expansion e.2).Descends (Descent.applied e.2 (askFields e.1)
          (Descent.choiceOf gh.1 gh.2) (askPremises.map (citations ["x", "y"]))) t' ↔
        t' = (Descent.applied e.2 (askFields e.1) (Descent.choiceOf gh.1 gh.2)
          (askPremises.map (citations ["x", "y"]))).along
            (Descent.readImage (Descent.expandedSelection e.2)) ∧
          (e.2 ≠ .hashSet ∨ gh ∈ alike)) ∧
      ((Descent.identification e.2).Descends (Descent.applied e.2 (askFields e.1)
          (Descent.choiceOf gh.1 gh.2) (askPremises.map (citations ["x", "y"]))) t' ↔
        t' = (Descent.applied e.2 (askFields e.1) (Descent.choiceOf gh.1 gh.2)
          (askPremises.map (citations ["x", "y"]))).along
            (Descent.readImage (Descent.identifiedSelection e.2)) ∧
          (e.2 ≠ .hashSet ∨ gh ∈ alike)) ∧
      ¬ Descent.empty.Descends (Descent.applied e.2 (askFields e.1) (Descent.choiceOf gh.1 gh.2)
          (askPremises.map (citations ["x", "y"])))
        ((Descent.applied e.2 (askFields e.1) (Descent.choiceOf gh.1 gh.2)
          (askPremises.map (citations ["x", "y"]))).along
            (Descent.readImage (Descent.expandedSelection e.2)))) ∧
    ∀ gh ∈ Descent.sources .hashBag, ∀ t' : Descent.Derivation,
      ((Descent.expansion .hashBag).Descends (Descent.applied .hashBag usingBothFields
          (Descent.choiceOf gh.1 gh.2) (usingBothPremises.map (citations ["x", "y"]))) t' ↔
        t' = (Descent.applied .hashBag usingBothFields (Descent.choiceOf gh.1 gh.2)
          (usingBothPremises.map (citations ["x", "y"]))).along
            (Descent.readImage (Descent.expandedSelection .hashBag))) ∧
      ((Descent.identification .hashBag).Descends (Descent.applied .hashBag usingBothFields
          (Descent.choiceOf gh.1 gh.2) (usingBothPremises.map (citations ["x", "y"]))) t' ↔
        t' = (Descent.applied .hashBag usingBothFields (Descent.choiceOf gh.1 gh.2)
          (usingBothPremises.map (citations ["x", "y"]))).along
            (Descent.readImage (Descent.identifiedSelection .hashBag))) := by
  refine ⟨fun ⟨name, kind⟩ _ gh hgh t' => ?_, fun gh hgh t' => ?_⟩
  · dsimp only at hgh ⊢
    obtain ⟨expanded, identified⟩ := Descent.image_read kind
    rw [Descent.applied_descends_iff, Descent.applied_descends_iff,
      (decisive_keeps kind gh hgh).1, (decisive_keeps kind gh hgh).2, expanded, identified]
    refine ⟨Iff.rfl, Iff.rfl, fun h => ?_⟩
    have pools := h.pool_eq
    rw [Descent.Derivation.pool_along] at pools
    change Descent.readImage (Descent.expandedSelection kind) {0, 1} =
      Descent.empty.image {0, 1} at pools
    revert pools
    cases kind <;> decide +kernel
  · obtain ⟨expanded, identified⟩ := Descent.image_read .hashBag
    rw [Descent.applied_descends_iff, Descent.applied_descends_iff,
      (decisive_keeps .hashBag gh hgh).1, (decisive_keeps .hashBag gh hgh).2, expanded, identified]
    simp

/-! ## `UsingBoth`, premises behind premises -/

section Behind

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments (Inference)

/-- The inferences of `Frames`, read from its inference blocks. -/
def framesInferences : List Inference :=
  ((ArgumentPartitions.judgments.lookup "Frames").map (·.inferences)).getD []

/-- **A declared fact of `Frames`**: an inference without premises that concludes `ok(v)`. -/
def OkFact (v : Pattern) : Prop :=
  ∃ i ∈ framesInferences, i.premises = [] ∧ i.conclusion = ⟨"ok", [v]⟩

instance (v : Pattern) : Decidable (OkFact v) := by
  unfold OkFact
  infer_instance

/-- The premises `ok(x)` and `ok(y)`. -/
def okBoth : List Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Premise :=
  [.call ⟨"ok", [.fvar "x"]⟩, .call ⟨"ok", [.fvar "y"]⟩]

/-- **`OkPair`, as `Frames` declares it**: `ok(Pair(x, y))` from `ok(x)` and `ok(y)`. -/
def PairDeclared : Prop :=
  ∃ i ∈ framesInferences, i.premises = okBoth ∧
    i.conclusion = ⟨"ok", [.apply "Pair" [.fvar "x", .fvar "y"]]⟩

/-- **`Both`, as `Frames` declares it**: `pair_ok(x, y)` from `ok(x)` and `ok(y)`. -/
def BothDeclared : Prop :=
  ∃ i ∈ framesInferences, i.premises = okBoth ∧ i.conclusion = ⟨"pair_ok", [.fvar "x", .fvar "y"]⟩

instance : Decidable PairDeclared := by
  unfold PairDeclared
  infer_instance

instance : Decidable BothDeclared := by
  unfold BothDeclared
  infer_instance

/-- **The inferences of `Frames`, read from its declarations**: the facts `ok(A)`, `ok(B)` and
`ok(Unit)`, `OkPair` and `Both`; no inference concludes `ok(Done)`. -/
theorem frames_read :
    OkFact (c "A") ∧ OkFact (c "B") ∧ OkFact (c "Unit") ∧ PairDeclared ∧ BothDeclared ∧
      ∀ i ∈ framesInferences, i.conclusion ≠ ⟨"ok", [c "Done"]⟩ := by
  decide +kernel

/-- **`ok` of a group of the packed bag, derived from the declared inferences.** `Flat` packs
`Pair` into the bag `Items`, which flattens and has the unit `Unit`: the empty group is `Unit`, a
group of one member is that member, and a larger group is the packed `Pair` of two nonempty
groups, derived by `OkPair`. -/
inductive OkGroup (val : ℕ → Pattern) : Pool → Prop
  | unit : OkFact (c "Unit") → OkGroup val ∅
  | single (q : ℕ) : OkFact (val q) → OkGroup val {q}
  | pair {g h : Pool} : PairDeclared → Disjoint g h → g.Nonempty → h.Nonempty →
      OkGroup val g → OkGroup val h → OkGroup val (g ∪ h)

/-- **Every member of a derived group has a declared fact.** -/
theorem OkGroup.members {val : ℕ → Pattern} {g : Pool} (h : OkGroup val g) :
    ∀ q ∈ g, OkFact (val q) := by
  induction h with
  | unit _ => intro q hq; simp at hq
  | single q fact => intro q' hq'; rw [Finset.mem_singleton.mp hq']; exact fact
  | pair _ _ _ _ _ _ ihg ihh =>
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact ihg q hq
    · exact ihh q hq

/-- `pair_ok` of two groups, derived by `Both` from `ok` of each. -/
def PairOk (val : ℕ → Pattern) (g h : Pool) : Prop :=
  BothDeclared ∧ OkGroup val g ∧ OkGroup val h

/-- The members of `Items(A, B)`. -/
def sourceMembers : List Pattern := [c "A", c "B"]

/-- **Every group of members with declared facts is derived**, for the groups of `{0, 1}`. -/
theorem okGroup_pairs {val : ℕ → Pattern} (a0 : OkFact (val 0)) (a1 : OkFact (val 1)) :
    ∀ g ∈ ({0, 1} : Pool).powerset, OkGroup val g := by
  obtain ⟨-, -, unit, pair, -⟩ := frames_read
  have both : OkGroup val ({0} ∪ {1}) :=
    .pair pair (by decide) (by decide) (by decide) (.single 0 a0) (.single 1 a1)
  have whole : ({0} ∪ {1} : Pool) = {0, 1} := by decide
  intro g hg
  have four : g = ∅ ∨ g = {0} ∨ g = {1} ∨ g = {0, 1} := by revert g; decide
  rcases four with rfl | rfl | rfl | rfl
  · exact .unit unit
  · exact .single 0 a0
  · exact .single 1 a1
  · exact whole ▸ both

/-! ### The whole derivation -/

/-- A site of the bag reading two groups: `x` takes `g`, and `y` takes `h`. -/
def bagSite (root g h : Pool) : Descent.Site :=
  ⟨.hashBag, root, [], [.group, .group], Descent.choiceOf g h⟩

/-- A step without sites and premises, a declared fact. -/
def factStep (cite : List (ℕ × ℕ)) (g : Pool) : Descent.Derivation := .step cite g [] []

/-- **The derivation of `ok` of a group** of `{0, 1}`: the whole pool is the packed `Pair` of its
two members, derived by `OkPair` with a fact behind each premise; a group of at most one member is
derived by a fact. -/
def okTree (cite : List (ℕ × ℕ)) (g : Pool) : Descent.Derivation :=
  if g = {0, 1} then
    .step cite {0, 1} [bagSite {0, 1} {0} {1}] [factStep [(0, 0)] {0}, factStep [(0, 1)] {1}]
  else factStep cite g

/-- **A whole derivation of `UsingBoth`** on `Tag(Items(A, B))` in `Flat`: its site; behind its
premise `pair_ok(x, y)` the derivation by `Both`, whose site binds `x` and `y` to the two groups it
cites; and behind each premise `ok(x)`, `ok(y)` of `Both` its own derivation. -/
def usingBothTree (g h : Pool) : Descent.Derivation :=
  .step [] {0, 1} [bagSite {0, 1} g h]
    [.step [(0, 0), (0, 1)] (h ∪ g) [bagSite (h ∪ g) g h] [okTree [(0, 0)] g, okTree [(0, 1)] h]]

theorem factStep_valid (cite : List (ℕ × ℕ)) (g : Pool) : (factStep cite g).Valid :=
  .step (fun _ hs => absurd hs List.not_mem_nil) .nil

theorem okTree_cite (cite : List (ℕ × ℕ)) (g : Pool) : (okTree cite g).cite = cite := by
  unfold okTree
  split <;> rfl

theorem okTree_kinds (cite : List (ℕ × ℕ)) (g : Pool) :
    ∀ k ∈ (okTree cite g).kinds, k = .hashBag := by
  unfold okTree
  split <;> simp [factStep, bagSite, Descent.Derivation.kinds, Descent.Derivation.kindsAll]

theorem bagSite_fits (F : Pool → Pool) (root g h : Pool) : (bagSite root g h).Fits F :=
  Descent.Site.fits_of_groups (by simp [bagSite]) rfl F

theorem factStep_fits (φ : Descent.OccurrenceMap) (cite : List (ℕ × ℕ)) (g : Pool) :
    φ.Fits (factStep cite g) :=
  .step (fun _ hs => absurd hs List.not_mem_nil) .nil

theorem okTree_fits (φ : Descent.OccurrenceMap) (cite : List (ℕ × ℕ)) (g : Pool) :
    φ.Fits (okTree cite g) := by
  unfold okTree
  split
  · exact .step (fun s hs => by rw [List.mem_singleton.mp hs]; exact bagSite_fits _ _ _ _)
      (.cons (factStep_fits _ _ _) (.cons (factStep_fits _ _ _) .nil))
  · exact factStep_fits _ _ _

/-- **The whole derivation is carried**: along an occurrence map that the bag places, every
selection and every premise behind a premise is carried to a valid derivation. -/
theorem usingBoth_carried {φ : Descent.OccurrenceMap} (places : φ.Places .hashBag) {g h : Pool}
    (valid : (usingBothTree g h).Valid) : ((usingBothTree g h).along φ.image).Valid := by
  refine Descent.OccurrenceMap.along_valid
    (Descent.OccurrenceMap.placed_of_places fun k hk => ?_) ?_ valid
  · have kinds : k = .hashBag := by
      simp only [usingBothTree, bagSite, Descent.Derivation.kinds, Descent.Derivation.kindsAll,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
        List.mem_cons, List.mem_append] at hk
      rcases hk with hk | hk | hk | hk
      · exact hk
      · exact hk
      · exact okTree_kinds _ _ k hk
      · exact okTree_kinds _ _ k hk
    exact kinds ▸ places
  · exact .step (fun s hs => by rw [List.mem_singleton.mp hs]; exact bagSite_fits _ _ _ _)
      (.cons (.step (fun s hs => by rw [List.mem_singleton.mp hs]; exact bagSite_fits _ _ _ _)
        (.cons (okTree_fits _ _ _) (.cons (okTree_fits _ _ _) .nil))) .nil)

theorem okTree_pool (cite : List (ℕ × ℕ)) (g : Pool) : (okTree cite g).pool = g := by
  unfold okTree
  split
  · next h => exact h.symm
  · rfl

theorem okTree_valid (cite : List (ℕ × ℕ)) (g : Pool) : (okTree cite g).Valid := by
  have pair : Aligns .hashBag true [.group, .group] {0, 1} (Descent.choiceOf {0} {1}) :=
    Descent.observe_valid_iff.mp ((Descent.observe_sources .hashBag {0} (by decide) {1}
      (by decide)).mpr (by decide))
  unfold okTree
  split
  · exact .step (fun s hs => by rw [List.mem_singleton.mp hs]; exact pair)
      (.cons rfl (factStep_valid _ _) (.cons rfl (factStep_valid _ _) .nil))
  · exact factStep_valid cite g

/-- The site of `Both` aligns on the two groups its premise cites. -/
theorem both_aligns : ∀ gh ∈ Descent.sources .hashBag,
    Aligns .hashBag true [.group, .group] (gh.2 ∪ gh.1) (Descent.choiceOf gh.1 gh.2) := by
  simp only [Descent.choiceOf, Aligns, allGroups, groups, Split.covers, reduceCtorEq,
    false_implies, and_true, true_implies]
  decide +kernel

/-- **The whole derivation is valid** for every source selection of the bag. -/
theorem usingBoth_valid : ∀ gh ∈ Descent.sources .hashBag, (usingBothTree gh.1 gh.2).Valid := by
  intro gh hgh
  have subsets : gh.1 ∈ ({0, 1} : Pool).powerset ∧ gh.2 ∈ ({0, 1} : Pool).powerset := by
    revert gh
    decide
  have root := Descent.observe_valid_iff.mp
    ((Descent.observe_sources .hashBag gh.1 subsets.1 gh.2 subsets.2).mpr hgh)
  have left : (okTree [(0, 0)] gh.1).pool = Descent.Derivation.part (gh.2 ∪ gh.1)
      [bagSite (gh.2 ∪ gh.1) gh.1 gh.2] (okTree [(0, 0)] gh.1).cite := by
    simp only [okTree_pool, okTree_cite]
    rfl
  have right : (okTree [(0, 1)] gh.2).pool = Descent.Derivation.part (gh.2 ∪ gh.1)
      [bagSite (gh.2 ∪ gh.1) gh.1 gh.2] (okTree [(0, 1)] gh.2).cite := by
    simp only [okTree_pool, okTree_cite]
    rfl
  exact .step (fun s hs => by rw [List.mem_singleton.mp hs]; exact root)
    (.cons rfl (.step (fun s hs => by rw [List.mem_singleton.mp hs]; exact both_aligns gh hgh)
      (.cons left (okTree_valid _ _) (.cons right (okTree_valid _ _) .nil))) .nil)

/-- The members of `Items(A, B)` after `B ↦ Items(A, Done)` and after `B ↦ A`, by position. -/
def valueOf (members : List Pattern) (q : ℕ) : Pattern := members.getD q (c "")

/-- **`UsingBoth`, premises behind premises, along the decisive maps.** For every source selection
of the bag, the whole derivation is valid and `pair_ok` of its two groups is derived. Along
`B ↦ A` and along `B ↦ Items(A, Done)` it has exactly one descendant, the derivation carried by the
selection the receiving reader reads, which is valid. Along `B ↦ Items(A, Done)` the image of the
occurrences is `{0, 1, 2}`, and no two groups that cover it derive `pair_ok` in the model `OkGroup`
of the facts and inferences of `Frames`: position `2`, a contribution of `B`, holds `Done`, and no
declared inference concludes `ok(Done)`. So on the image the premise of `UsingBoth` is derived for
no selection, although the selections and premises descend. Along `B ↦ A` the carried groups are
again derived. -/
theorem usingBoth_behind :
    (∀ gh ∈ Descent.sources .hashBag, (usingBothTree gh.1 gh.2).Valid ∧
        PairOk (valueOf sourceMembers) gh.1 gh.2) ∧
    (∀ gh ∈ Descent.sources .hashBag, ∀ t' : Descent.Derivation,
      ((Descent.identification .hashBag).Descends (usingBothTree gh.1 gh.2) t' ↔
          t' = (usingBothTree gh.1 gh.2).along
            (Descent.readImage (Descent.identifiedSelection .hashBag))) ∧
        ((usingBothTree gh.1 gh.2).along
          (Descent.readImage (Descent.identifiedSelection .hashBag))).Valid ∧
        PairOk (valueOf Descent.identifiedMembers)
          (Descent.readImage (Descent.identifiedSelection .hashBag) gh.1)
          (Descent.readImage (Descent.identifiedSelection .hashBag) gh.2)) ∧
    (∀ gh ∈ Descent.sources .hashBag, ∀ t' : Descent.Derivation,
      ((Descent.expansion .hashBag).Descends (usingBothTree gh.1 gh.2) t' ↔
          t' = (usingBothTree gh.1 gh.2).along
            (Descent.readImage (Descent.expandedSelection .hashBag))) ∧
        ((usingBothTree gh.1 gh.2).along
          (Descent.readImage (Descent.expandedSelection .hashBag))).Valid) ∧
    (Descent.expansion .hashBag).image {0, 1} = {0, 1, 2} ∧
    ∀ g h : Pool, g ∪ h = {0, 1, 2} → ¬ PairOk (valueOf Descent.expandedMembers) g h := by
  obtain ⟨expanded, identified⟩ := Descent.image_read .hashBag
  rw [← expanded, ← identified]
  obtain ⟨aA, aB, -, -, both, -⟩ := frames_read
  have subsets : ∀ gh ∈ Descent.sources .hashBag,
      gh.1 ∈ ({0, 1} : Pool).powerset ∧ gh.2 ∈ ({0, 1} : Pool).powerset := by
    decide
  have images : ∀ gh ∈ Descent.sources .hashBag,
      (Descent.identification .hashBag).image gh.1 ∈ ({0, 1} : Pool).powerset ∧
        (Descent.identification .hashBag).image gh.2 ∈ ({0, 1} : Pool).powerset := by
    decide +kernel
  have values : OkFact (valueOf Descent.identifiedMembers 0) ∧
      OkFact (valueOf Descent.identifiedMembers 1) ∧
      ¬ OkFact (valueOf Descent.expandedMembers 2) ∧
      valueOf sourceMembers 0 = c "A" ∧ valueOf sourceMembers 1 = c "B" := by
    decide +kernel
  obtain ⟨i0, i1, done, s0, s1⟩ := values
  have keeps : ∀ gh ∈ Descent.sources .hashBag, ∀ a ∈ (usingBothTree gh.1 gh.2).splits,
      (Descent.identification .hashBag).Keeps a ((Descent.identification .hashBag).descend a) ∧
        (Descent.expansion .hashBag).Keeps a ((Descent.expansion .hashBag).descend a) := by
    decide +kernel
  refine ⟨fun gh hgh => ⟨usingBoth_valid gh hgh, both, ?_⟩, fun gh hgh t' => ⟨?_, ?_, both, ?_⟩,
    fun gh hgh t' => ⟨?_, ?_⟩, by decide +kernel, fun g h cover ok => ?_⟩
  · have ok := okGroup_pairs (val := valueOf sourceMembers) (by rw [s0]; exact aA)
      (by rw [s1]; exact aB)
    exact ⟨ok _ (subsets gh hgh).1, ok _ (subsets gh hgh).2⟩
  · rw [Descent.OccurrenceMap.descends_iff_carried,
      Descent.OccurrenceMap.carried_descends_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, fun a ha => (keeps gh hgh a ha).1⟩⟩
  · exact usingBoth_carried (Descent.places_decisive .hashBag).2 (usingBoth_valid gh hgh)
  · have ok := okGroup_pairs (val := valueOf Descent.identifiedMembers) i0 i1
    exact ⟨ok _ (images gh hgh).1, ok _ (images gh hgh).2⟩
  · rw [Descent.OccurrenceMap.descends_iff_carried,
      Descent.OccurrenceMap.carried_descends_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, fun a ha => (keeps gh hgh a ha).2⟩⟩
  · exact usingBoth_carried (Descent.places_decisive .hashBag).1 (usingBoth_valid gh hgh)
  · obtain ⟨-, okg, okh⟩ := ok
    have two : (2 : ℕ) ∈ g ∪ h := by rw [cover]; decide
    rcases Finset.mem_union.mp two with two | two
    · exact done (okg.members 2 two)
    · exact done (okh.members 2 two)

/-! ### `Ask`, the step premise behind it -/

/-- **`Give`, read from the declarations** of each entry: `Return(x) ~> x`, without premises. Its
left side applies `Return` to a variable, so a step of `Give` has no site. -/
theorem give_read : ∀ e ∈ entries,
    (ruleAt ArgumentPartitions.library ArgumentPartitions.module e.1 "Give").map
        (fun q => (q.left, q.right, q.premises)) =
      some (.apply "Return" [.fvar "x"], .fvar "x", []) := by
  decide +kernel

/-- **`Give` derives the step premise `Return(t) ~> Pair(x, y)` of `Ask`** at a selection exactly
when the reduct is the subject `t`: the groups that `x` and `y` take make up the subject. -/
def GiveDerives (subject g h : Pool) : Prop := g ∪ h = subject

/-- **A whole derivation of `Ask`** on `Call(t)` with `t ⇝ Items(A, B)`: its site at the reduct
`Pair(x, y)` of its step premise, and behind the premise, which cites no field, a step of `Give`
on the whole pool, without sites and premises. -/
def askTree (kind : CollType) (thy : String) (g h : Pool) : Descent.Derivation :=
  .step [] {0, 1} [⟨kind, {0, 1}, [], askFields thy, Descent.choiceOf g h⟩] [.step [] {0, 1} [] []]

/-- The derivation is the declared `Ask` applied at the selection, its premise read from the
declaration (`declared_premises`), so its descent is `premises_descend`. -/
theorem askTree_declared (kind : CollType) (thy : String) (g h : Pool) :
    askTree kind thy g h = Descent.applied kind (askFields thy) (Descent.choiceOf g h)
      (askPremises.map (citations ["x", "y"])) := by
  rw [declared_premises.1]
  rfl

/-- **`Ask`, premise behind premise, along the decisive maps.** In each entry, for every source
selection, the whole derivation of `Ask` is valid and `Give` derives its step premise: `x` and `y`
together take the whole subject. Along `B ↦ Items(A, Done)` and along `B ↦ A` the carried
derivation is valid, and `Give` again derives the premise on the image: the images of the two
groups make up the image of the subject (`image_union`). `Give` does not read the members, so,
unlike `pair_ok` of `UsingBoth` (`usingBoth_behind`), the premise is derived after the expansion
that adds `Done`. -/
theorem ask_behind : ∀ e ∈ entries, ∀ gh ∈ Descent.sources e.2,
    (askTree e.2 e.1 gh.1 gh.2).Valid ∧ GiveDerives {0, 1} gh.1 gh.2 ∧
      ((askTree e.2 e.1 gh.1 gh.2).along (Descent.expansion e.2).image).Valid ∧
      GiveDerives ((Descent.expansion e.2).image {0, 1}) ((Descent.expansion e.2).image gh.1)
        ((Descent.expansion e.2).image gh.2) ∧
      ((askTree e.2 e.1 gh.1 gh.2).along (Descent.identification e.2).image).Valid ∧
      GiveDerives ((Descent.identification e.2).image {0, 1})
        ((Descent.identification e.2).image gh.1) ((Descent.identification e.2).image gh.2) := by
  intro e he gh hgh
  obtain ⟨valid, expanded, identified⟩ := premises_carried.1 e he gh hgh
  have all : ∀ k : CollType, ∀ gh ∈ Descent.sources k, gh.1 ∪ gh.2 = ({0, 1} : Pool) := by
    intro k
    cases k <;> decide
  have covers : gh.1 ∪ gh.2 = {0, 1} := all e.2 gh hgh
  rw [askTree_declared]
  refine ⟨valid, covers, expanded, ?_, identified, ?_⟩
  · unfold GiveDerives
    rw [← Descent.OccurrenceMap.image_union, covers]
  · unfold GiveDerives
    rw [← Descent.OccurrenceMap.image_union, covers]

/-- The single steps of the decisive bag rules at the selection `g | h`: `Observe` and `Ask` in
the bag entry, and `UsingBoth` in `Flat`. -/
def stepParts : List (Pool → Pool → Descent.Derivation) :=
  [fun g h => Descent.observe .hashBag (observeFields "BagEntry") (Descent.choiceOf g h),
    fun g h => Descent.applied .hashBag (askFields "BagEntry") (Descent.choiceOf g h)
      (askPremises.map (citations ["x", "y"])),
    fun g h => Descent.applied .hashBag usingBothFields (Descent.choiceOf g h)
      (usingBothPremises.map (citations ["x", "y"]))]

/-- The bag source derivations of the decisive rules at the selection `g | h`: the single steps,
and `UsingBoth` with its premises behind it. -/
def bagParts : List (Pool → Pool → Descent.Derivation) := stepParts ++ [usingBothTree]

/-- **The controls on the single steps.** The derivation that the receiving reader reads after
`B ↦ Items(A, Done)` descends from no single step along the empty map, which erases every
contribution. Along the rival placement, which exchanges the position of `A` with that of the
copy of `A` that comes from `B`, and along the map whose contributions all come from `A`, it
descends from a step exactly when one field takes both occurrences. -/
theorem descent_controls : ∀ P ∈ stepParts, ∀ gh ∈ Descent.sources .hashBag,
    ¬ Descent.empty.Descends (P gh.1 gh.2)
        ((P gh.1 gh.2).along (Descent.readImage (Descent.expandedSelection .hashBag))) ∧
      (Descent.rival.Descends (P gh.1 gh.2)
          ((P gh.1 gh.2).along (Descent.readImage (Descent.expandedSelection .hashBag))) ↔
        gh.1 = ∅ ∨ gh.2 = ∅) ∧
      (Descent.originless.Descends (P gh.1 gh.2)
          ((P gh.1 gh.2).along (Descent.readImage (Descent.expandedSelection .hashBag))) ↔
        gh.1 = ∅ ∨ gh.2 = ∅) := by
  obtain ⟨-, -, -, -, -, fbag, -⟩ := entry_items
  obtain ⟨ask, -, both, -, askBag, -, -, bothFields, -⟩ := declared_premises
  obtain ⟨erased, exchanged, constant⟩ := Descent.controls_read
  intro P hP
  simp only [stepParts, List.mem_cons, List.not_mem_nil, or_false] at hP
  simp only [Descent.OccurrenceMap.descends_iff Descent.empty_apart,
    Descent.OccurrenceMap.descends_iff Descent.rival_apart,
    Descent.OccurrenceMap.descends_iff Descent.originless_apart, erased, exchanged, constant,
    Descent.Derivation.along_eq_iff]
  rcases hP with rfl | rfl | rfl
  · rw [fbag]
    decide +kernel
  · rw [ask, askBag]
    decide +kernel
  · rw [both, bothFields]
    decide +kernel

/-- **The controls on the whole derivation of `UsingBoth`.** At every selection, the derivation
that the receiving reader reads descends from the source derivation along none of the three
controls. Every source derivation cites `A` and `B` one at a time: either each group holds one of
them, or behind `ok` of the group of both stand the derivations of its two members. The rival
placement exchanges where such a citation lands, and the originless map sends the citation of `A`
to every position and that of `B` to none. -/
theorem usingBoth_controls : ∀ gh ∈ Descent.sources .hashBag,
    ¬ Descent.empty.Descends (usingBothTree gh.1 gh.2) ((usingBothTree gh.1 gh.2).along
        (Descent.readImage (Descent.expandedSelection .hashBag))) ∧
      ¬ Descent.rival.Descends (usingBothTree gh.1 gh.2) ((usingBothTree gh.1 gh.2).along
        (Descent.readImage (Descent.expandedSelection .hashBag))) ∧
      ¬ Descent.originless.Descends (usingBothTree gh.1 gh.2) ((usingBothTree gh.1 gh.2).along
        (Descent.readImage (Descent.expandedSelection .hashBag))) := by
  obtain ⟨erased, exchanged, constant⟩ := Descent.controls_read
  simp only [Descent.OccurrenceMap.descends_iff Descent.empty_apart,
    Descent.OccurrenceMap.descends_iff Descent.rival_apart,
    Descent.OccurrenceMap.descends_iff Descent.originless_apart, erased, exchanged, constant,
    Descent.Derivation.along_eq_iff]
  decide +kernel

/-- **With a control in place of the expansion, the descent statements fail.** For each bag part,
the statement of `observe_descends`, `premises_descend` and `usingBoth_behind` along
`B ↦ Items(A, Done)`, that the descendants are exactly the derivation the receiving reader reads,
is false along the empty map, the rival placement and the originless map: at the selection
`{0} | {1}` the derivation the reader reads descends along none of them. -/
theorem controls_fail : ∀ κ ∈ [Descent.empty, Descent.rival, Descent.originless], ∀ P ∈ bagParts,
    ¬ ∀ gh ∈ Descent.sources .hashBag, ∀ t' : Descent.Derivation,
      (κ.Descends (P gh.1 gh.2) t' ↔
        t' = (P gh.1 gh.2).along (Descent.readImage (Descent.expandedSelection .hashBag))) := by
  intro κ hκ P hP all
  have reads := (all ({0}, {1}) (by decide) _).mpr rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
  rw [bagParts, List.mem_append, List.mem_singleton] at hP
  rcases hP with step | rfl
  · obtain ⟨erased, exchanged, constant⟩ := descent_controls P step ({0}, {1}) (by decide)
    rcases hκ with rfl | rfl | rfl
    · exact erased reads
    · exact absurd (exchanged.mp reads) (by decide)
    · exact absurd (constant.mp reads) (by decide)
  · obtain ⟨erased, exchanged, constant⟩ := usingBoth_controls ({0}, {1}) (by decide)
    rcases hκ with rfl | rfl | rfl
    · exact erased reads
    · exact exchanged reads
    · exact constant reads

end Behind

/-! ## `Prem`: the collection in the reduct of a premise -/

section Prem

open Descent

/-- The subject `Call(P(B, A))`: `Feed` steps `StepSrc(z)` to `z`, whose collection `P(B, A)` is
the reduct that `Prem`'s premise matches with `P(x, y)`. -/
def premSubject : Pattern := .apply "Call" [p (c "B") (c "A")]

def premTemplate : Pattern := siteTemplate "P" premSubject [0]
def premMap : OccurrenceMap := siteMap "P" bagP premSubject [0]

/-- The reduct of `Prem`'s premise, read from its declaration. -/
def premReduct : Pattern :=
  (((premisesOf BagACURich.library BagACURich.module "Ordered" "Prem").head?.bind
    premiseReduct)).getD (.fvar "")

/-- The site of `Prem`, in the reduct of its premise. -/
def premSite : Site :=
  ⟨.hashBag, below premTemplate [], [], declaredFields bag bagP premReduct [],
    ruleSelection premReduct premTemplate [] [] ["x", "y"]⟩

/-- **`Prem` with its declared premise**: the step premise cites no field, so its subject is the
whole collection. -/
def premSource : Derivation :=
  .step [] (below premTemplate []) [premSite]
    ((premisesOf BagACURich.library BagACURich.module "Ordered" "Prem").map fun prem =>
      .step (citations ["x", "y"] prem)
        (Derivation.part (below premTemplate []) [premSite] (citations ["x", "y"] prem)) [] [])

theorem prem_source :
    premSource = .step [] {0, 1} [⟨.hashBag, {0, 1}, [], [.group, .group],
      [⟨{0}, {1}⟩, ⟨{1}, ∅⟩]⟩] [.step [] {0, 1} [] []] := by
  decide +kernel

/-- **`Prem`, carried along the packing.** Read from its declaration, `Prem`'s site is the reduct
`P(x, y)` of its premise, whose fields read groups, and its premise cites no field. On
`Call(P(B, A))` the selection `x = B`, `y = A` is carried along the packing into the declared
`Bag`, where `A` precedes `B`, to `{1} | {0}`, read by `[0,1,1]` (`bag_word_011`); the premise's
subject is the whole receiving collection, and the carried derivation is valid. -/
theorem prem_words :
    premReduct = p (.fvar "x") (.fvar "y") ∧
      premSource.Valid ∧
      premSource.along premMap.image =
        .step [] {0, 1} [⟨.hashBag, {0, 1}, [], [.group, .group], [⟨{1}, {0}⟩, ⟨{0}, ∅⟩]⟩]
          [.step [] {0, 1} [] []] ∧
      (premSource.along premMap.image).Valid ∧
      Packing.receives .hashBag [.group, .group] {0, 1} [0, 1, 1] = some [{1}, {0}] := by
  have valid : premSource.Valid := by
    rw [prem_source]
    refine .step (fun s hs => ?_) (.cons rfl (.step (fun _ h => absurd h List.not_mem_nil) .nil)
      .nil)
    rw [List.mem_singleton.mp hs]
    simp [Derivation.part, Aligns, allGroups, groups, Split.covers]
  have apart : Set.InjOn premMap.position premMap.live := injOn_of (by decide +kernel)
  have placed : premMap.Placed premSource :=
    OccurrenceMap.placed_of_places fun k hk => by
      have : k = .hashBag := by
        rw [prem_source] at hk
        simpa [Derivation.kinds, Derivation.kindsAll] using hk
      subst this
      exact ⟨fun _ => apart, fun h => absurd h (by decide)⟩
  have carried : premSource.along premMap.image =
      .step [] {0, 1} [⟨.hashBag, {0, 1}, [], [.group, .group], [⟨{1}, {0}⟩, ⟨{0}, ∅⟩]⟩]
        [.step [] {0, 1} [] []] := by
    have i01 : premMap.image {0, 1} = {0, 1} := by decide +kernel
    have i0 : premMap.image {0} = {1} := by decide +kernel
    have i1 : premMap.image {1} = {0} := by decide +kernel
    rw [prem_source]
    simp only [Derivation.along, Derivation.alongAll, Site.along, carrySplit, List.map_cons,
      List.map_nil, i01, i0, i1, OccurrenceMap.image_empty]
  have fits : premMap.Fits premSource := by
    rw [prem_source]
    exact .step (fun s hs => by
        rw [List.mem_singleton.mp hs]; exact Site.fits_of_groups (by decide) rfl _)
      (.cons (.step (fun _ h => absurd h List.not_mem_nil) .nil) .nil)
  exact ⟨by decide +kernel, valid, carried, OccurrenceMap.along_valid placed fits valid,
    ReceivingWords.bag_word_011⟩

end Prem

/-! ## `NestedDiff`: a nested site, whose members come from several leaves -/

section Nested

open Descent

def q (x y : Pattern) : Pattern := .apply "Q" [x, y]

/-- `NestedDiff`, read from its declaration: `Use(P(Q(x, y), z))`. -/
def nestedRule : Pattern := ruleOf DualSharedUnit.library DualSharedUnit.module "Ordered" "NestedDiff"

mutual

/-- A pattern with the variables `vars` as the leaves `0, 1, …`, in the order of `vars`. -/
def asTemplate (vars : List String) : Pattern → Pattern
  | .fvar x => .bvar (vars.idxOf x)
  | .apply h xs => .apply h (asTemplateAll vars xs)
  | t => t
termination_by structural t => t

def asTemplateAll (vars : List String) : List Pattern → List Pattern
  | [] => []
  | x :: xs => asTemplate vars x :: asTemplateAll vars xs
termination_by structural xs => xs

end

/-- **The composite template of the nested site**, read from the rule: the left side of
`NestedDiff` at its site, `P(Q(x, y), z)`, with its variables as leaves. -/
def jointTemplate : Pattern :=
  ((Mettapedia.GSLT.Control.SyntaxAction.Occurrences.focus [0] nestedRule).map fun s =>
    asTemplate ["x", "y", "z"] s.2).getD (.bvar 0)

/-- **The relation of origins of the outer members**: the leaves of the composite template below
the outer leaf `o`. The outer leaf `Q(x, y)` stands for the two leaves of the inner site, `z` for
itself, so a member that comes from `Q(x, y)` comes from two leaves. -/
def jointLeaves (o : ℕ) : Pool := below jointTemplate [o]

/-- The declared receptions of a nested site under `T`: those of `P` and of `Q`. -/
def pairs (T : Table) : List Reception := [reception T "P", reception T "Q"]

/-- The receptions that the two modules declare: the bag `Bag` with the unit `Z`, and the set
`Set` with the unit `Z` (`dual_shared`) or `Z2` (`dual_distinct`). -/
def bagZ : Reception := ⟨"Bag", .hashBag, some { flatten := true, unit := some "Z" }⟩
def setZ : Reception := ⟨"Set", .hashSet, some { flatten := true, unit := some "Z" }⟩
def setZ2 : Reception := ⟨"Set", .hashSet, some { flatten := true, unit := some "Z2" }⟩

/-- **The outer occurrence map** of the site `P(Q(x, y), z)`, for the receptions `rP` of `P` and
`rQ` of `Q`. Its leaves are `Q(x, y)` and `z`; the joint packing of `P` and `Q` gives them their
images, and the bag receives their normal forms under both receptions (`ofActionUnder`). -/
def outerWith (rP rQ : Reception) (x y z : Pattern) : OccurrenceMap :=
  ofActionUnder [rP, rQ]
    (Mettapedia.GSLT.Control.SyntaxAction.templates (packing "P" rP ++ packing "Q" rQ))
    (spine "P" 0 (p (q x y) z)).1 (spine "P" 0 (p (q x y) z)).2 rP

/-- The outer occurrence map under the declared receptions of `T`. -/
def outerOf (T : Table) : Pattern → Pattern → Pattern → OccurrenceMap :=
  outerWith (reception T "P") (reception T "Q")

/-- **The inner occurrence map**: the site `Q(x, y)` of `Use(P(Q(x, y), z))`, packed into the
collection of `rQ`. -/
def innerWith (rQ : Reception) (x y z : Pattern) : OccurrenceMap :=
  siteMap "Q" rQ (use (p (q x y) z)) [0, 0]

/-- The inner occurrence map under the declared reception of `Q` in `T`. -/
def innerOf (T : Table) : Pattern → Pattern → Pattern → OccurrenceMap :=
  innerWith (reception T "Q")

/-- The field kinds of the outer site under `T`, read from the declaration. -/
def outerFields (T : Table) : List Field := declaredFields T (reception T "P") nestedRule [0]

/-- **The outer site of `NestedDiff`** under `T`, over the leaves of the composite template: each
field holds the leaves below its argument. -/
def outerSite (T : Table) : Site :=
  ⟨(reception T "P").kind, below jointTemplate [], [], outerFields T,
    inTurn ((List.range (outerFields T).length).map fun i => below jointTemplate [i])⟩

/-- **The inner site of `NestedDiff`** under `T`: it cites the nested field of the outer site, so
its pool is that field's group. -/
def innerSite (T : Table) : Site :=
  ⟨(reception T "Q").kind, below jointTemplate [0], [(0, (outerFields T).idxOf .nested)],
    declaredFields T (reception T "Q") nestedRule [0, 0],
    ruleSelection nestedRule jointTemplate [] [0] ["x", "y"]⟩

/-- **The source derivation of `NestedDiff`** under `T`: the outer site and the inner site. -/
def nestedSource (T : Table) : Derivation :=
  .step [] (below jointTemplate []) [outerSite T, innerSite T] []

/-- **The declarations of the nested pilots.** `NestedDiff` is the same rule in `dual_shared` and
`dual_distinct`; its composite template is `P(Q(#0, #1), #2)`, so the outer leaf `Q(x, y)`
stands for the leaves `{0, 1}`. Both modules receive `P` by a bag and `Q` by a set; in
`dual_shared` both fold with the unit `Z`, in `dual_distinct` the set folds with its own unit
`Z2`. The sites read `[nested, group]` outside and `[group, group]` inside, in both. -/
theorem nested_declared :
    nestedRule = use (p (q (.fvar "x") (.fvar "y")) (.fvar "z")) ∧
      ruleOf DualDistinctUnit.library DualDistinctUnit.module "Ordered" "NestedDiff" = nestedRule ∧
      jointTemplate = p (q (.bvar 0) (.bvar 1)) (.bvar 2) ∧
      jointLeaves 0 = {0, 1} ∧ jointLeaves 1 = {2} ∧
      pairs dual = [bagZ, setZ] ∧ pairs dualDistinct = [bagZ, setZ2] ∧
      nestedSource dual = .step [] {0, 1, 2}
        [⟨.hashBag, {0, 1, 2}, [], [.nested, .group], [⟨{0, 1}, {2}⟩, ⟨{2}, ∅⟩]⟩,
         ⟨.hashSet, {0, 1}, [(0, 0)], [.group, .group], [⟨{0}, {1}⟩, ⟨{1}, ∅⟩]⟩] [] ∧
      nestedSource dualDistinct = nestedSource dual := by
  decide +kernel

/-- The source derivation of `NestedDiff` is valid: each site aligns its declared fields, and the
inner site reads exactly the group of the nested field. -/
theorem nested_valid : (nestedSource dual).Valid ∧ (nestedSource dualDistinct).Valid := by
  have source := nested_declared.2.2.2.2.2.2.2.1
  have valid : (nestedSource dual).Valid := by
    rw [source]
    refine .step (fun s hs => ?_) .nil
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · simp [Derivation.part, Aligns, allGroups, groups, Split.covers]
    · simp [Derivation.part, Derivation.group, Aligns, allGroups, groups, Split.covers]
  refine ⟨valid, ?_⟩
  rw [nested_declared.2.2.2.2.2.2.2.2]
  exact valid

/-- The maps of the nested site under the declared receptions of the two modules. -/
theorem nested_receptions :
    outerOf dual = outerWith bagZ setZ ∧ innerOf dual = innerWith setZ ∧
      outerOf dualDistinct = outerWith bagZ setZ2 ∧ innerOf dualDistinct = innerWith setZ2 := by
  obtain ⟨-, -, -, -, -, hd, hdd, -⟩ := nested_declared
  simp only [pairs, List.cons.injEq, and_true] at hd hdd
  simp only [outerOf, innerOf, hd.1, hd.2, hdd.1, hdd.2, and_self]

/-- The outer site of either module, carried along a map of pools. -/
theorem outer_along (T : Table) (hT : T = dual ∨ T = dualDistinct) (F : Pool → Pool) :
    (outerSite T).along F =
      ⟨.hashBag, F {0, 1, 2}, [], [.nested, .group], [⟨F {0, 1}, F {2}⟩, ⟨F {2}, F ∅⟩]⟩ := by
  have site : outerSite dual =
      ⟨.hashBag, {0, 1, 2}, [], [.nested, .group], [⟨{0, 1}, {2}⟩, ⟨{2}, ∅⟩]⟩ := by
    decide +kernel
  have site' : outerSite dualDistinct =
      ⟨.hashBag, {0, 1, 2}, [], [.nested, .group], [⟨{0, 1}, {2}⟩, ⟨{2}, ∅⟩]⟩ := by
    decide +kernel
  rcases hT with rfl | rfl
  · rw [site]; rfl
  · rw [site']; rfl

/-- The inner site of either module, carried along a map of pools. -/
theorem inner_along (T : Table) (hT : T = dual ∨ T = dualDistinct) (F : Pool → Pool) :
    (innerSite T).along F =
      ⟨.hashSet, F {0, 1}, [(0, 0)], [.group, .group], [⟨F {0}, F {1}⟩, ⟨F {1}, F ∅⟩]⟩ := by
  have site : innerSite dual =
      ⟨.hashSet, {0, 1}, [(0, 0)], [.group, .group], [⟨{0}, {1}⟩, ⟨{1}, ∅⟩]⟩ := by
    decide +kernel
  have site' : innerSite dualDistinct =
      ⟨.hashSet, {0, 1}, [(0, 0)], [.group, .group], [⟨{0}, {1}⟩, ⟨{1}, ∅⟩]⟩ := by
    decide +kernel
  rcases hT with rfl | rfl
  · rw [site]; rfl
  · rw [site']; rfl

/-- **The five `NestedDiff` pilots, carried site by site.** The outer selection, over the leaves
of the composite template, descends through the relation of origins (`imageThrough jointLeaves`);
the members of the outer bag are the normal forms of the outer leaves under both declared
receptions (`ofActionUnder`). The inner selection descends along the inner map. Each pilot word
is the outer word followed by the inner word:

* `dual_shared`, `P(Q(B, A), C)`: the member `Set(A, B)` comes from two leaves and lands after
  `C`; `[1,1]` then `[0,1,1]`, the pilot `[1,1,0,1,1]`. `dual_distinct` gives the same.
* `dual_shared`, `P(Q(Z, Z), C)`: `Set(Z, Z)` is the shared unit `Z`, which the bag drops; the
  nested field holds no member and the inner site is empty: `[0,1]`.
* `dual_distinct`, `P(Q(A, A), C)`: `Set(A, A)` is the member `A`, before `C`; inside, both
  fields read the one position of `A`, which a set may share: `[0,1]` then `[2,1]`, the pilot
  `[0,1,2,1]`.
* `dual_distinct`, `P(Q(Z2, Z2), C)`: `Set(Z2, Z2)` is the set's unit `Z2`, a member of the bag,
  after `C`; the inner site is empty: `[1,1]`. -/
theorem nested_words :
    (outerSite dual).along ((outerOf dual (c "B") (c "A") (c "C")).imageThrough jointLeaves) =
        ⟨.hashBag, {0, 1}, [], [.nested, .group], [⟨{1}, {0}⟩, ⟨{0}, ∅⟩]⟩ ∧
      (innerSite dual).along (innerOf dual (c "B") (c "A") (c "C")).image =
        ⟨.hashSet, {0, 1}, [(0, 0)], [.group, .group], [⟨{1}, {0}⟩, ⟨{0}, ∅⟩]⟩ ∧
      (outerSite dualDistinct).along
          ((outerOf dualDistinct (c "B") (c "A") (c "C")).imageThrough jointLeaves) =
        ⟨.hashBag, {0, 1}, [], [.nested, .group], [⟨{1}, {0}⟩, ⟨{0}, ∅⟩]⟩ ∧
      (innerSite dualDistinct).along (innerOf dualDistinct (c "B") (c "A") (c "C")).image =
        ⟨.hashSet, {0, 1}, [(0, 0)], [.group, .group], [⟨{1}, {0}⟩, ⟨{0}, ∅⟩]⟩ ∧
      Packing.receives .hashBag [.nested, .group] {0, 1} [1, 1] = some [{1}, {0}] ∧
      Packing.receives .hashSet [.group, .group] {0, 1} [0, 1, 1] = some [{1}, {0}] ∧
      (outerSite dual).along ((outerOf dual (c "Z") (c "Z") (c "C")).imageThrough jointLeaves) =
        ⟨.hashBag, {0}, [], [.nested, .group], [⟨∅, {0}⟩, ⟨{0}, ∅⟩]⟩ ∧
      (innerSite dual).along (innerOf dual (c "Z") (c "Z") (c "C")).image =
        ⟨.hashSet, ∅, [(0, 0)], [.group, .group], [⟨∅, ∅⟩, ⟨∅, ∅⟩]⟩ ∧
      Packing.receives .hashBag [.nested, .group] {0} [0, 1] = some [∅, {0}] ∧
      Packing.receives .hashSet [.group, .group] ∅ [] = some [∅, ∅] ∧
      (outerSite dualDistinct).along
          ((outerOf dualDistinct (c "A") (c "A") (c "C")).imageThrough jointLeaves) =
        ⟨.hashBag, {0, 1}, [], [.nested, .group], [⟨{0}, {1}⟩, ⟨{1}, ∅⟩]⟩ ∧
      (innerSite dualDistinct).along (innerOf dualDistinct (c "A") (c "A") (c "C")).image =
        ⟨.hashSet, {0}, [(0, 0)], [.group, .group], [⟨{0}, {0}⟩, ⟨{0}, ∅⟩]⟩ ∧
      Packing.receives .hashBag [.nested, .group] {0, 1} [0, 1] = some [{0}, {1}] ∧
      Packing.receives .hashSet [.group, .group] {0} [2, 1] = some [{0}, {0}] ∧
      (outerSite dualDistinct).along
          ((outerOf dualDistinct (c "Z2") (c "Z2") (c "C")).imageThrough jointLeaves) =
        ⟨.hashBag, {0, 1}, [], [.nested, .group], [⟨{1}, {0}⟩, ⟨{0}, ∅⟩]⟩ ∧
      (innerSite dualDistinct).along (innerOf dualDistinct (c "Z2") (c "Z2") (c "C")).image =
        ⟨.hashSet, ∅, [(0, 0)], [.group, .group], [⟨∅, ∅⟩, ⟨∅, ∅⟩]⟩ := by
  have single (x : ℕ) : positions {x} = [x] := by simp [positions]
  have empty : positions (∅ : Pool) = [] := by simp [positions]
  have p01 : positions ({0, 1} : Pool) = [0, 1] := by simp [positions, Finset.sort_insert]
  have e0 : ({0, 1} : Pool).erase 0 = {1} := by decide
  have e1 : ({0, 1} : Pool).erase 1 = {0} := by decide
  obtain ⟨od, ind, odd, indd⟩ := nested_receptions
  have dualT : dual = dual ∨ dual = dualDistinct := .inl rfl
  have distT : dualDistinct = dual ∨ dualDistinct = dualDistinct := .inr rfl
  -- `P(Q(B, A), C)`, in either module.
  have iA1 : (innerWith setZ (c "B") (c "A") (c "C")).image {0, 1} = {0, 1} := by decide +kernel
  have iB1 : (innerWith setZ2 (c "B") (c "A") (c "C")).image {0, 1} = {0, 1} := by decide +kernel
  have iC1 : (innerWith setZ (c "Z") (c "Z") (c "C")).image {0, 1} = ∅ := by decide +kernel
  have iD1 : (innerWith setZ2 (c "A") (c "A") (c "C")).image {0, 1} = {0} := by decide +kernel
  have iE1 : (innerWith setZ2 (c "Z2") (c "Z2") (c "C")).image {0, 1} = ∅ := by decide +kernel
  have oA1 : (outerWith bagZ setZ (c "B") (c "A") (c "C")).imageThrough jointLeaves {0, 1, 2} =
      {0, 1} := by decide +kernel
  have oA2 : (outerWith bagZ setZ (c "B") (c "A") (c "C")).imageThrough jointLeaves {0, 1} =
      {1} := by decide +kernel
  have oA3 : (outerWith bagZ setZ (c "B") (c "A") (c "C")).imageThrough jointLeaves {2} =
      {0} := by decide +kernel
  have oA4 : (outerWith bagZ setZ (c "B") (c "A") (c "C")).imageThrough jointLeaves ∅ =
      ∅ := by decide +kernel
  have iA2 : (innerWith setZ (c "B") (c "A") (c "C")).image {0} = {1} := by decide +kernel
  have iA3 : (innerWith setZ (c "B") (c "A") (c "C")).image {1} = {0} := by decide +kernel
  have oB1 : (outerWith bagZ setZ2 (c "B") (c "A") (c "C")).imageThrough jointLeaves {0, 1, 2} =
      {0, 1} := by decide +kernel
  have oB2 : (outerWith bagZ setZ2 (c "B") (c "A") (c "C")).imageThrough jointLeaves {0, 1} =
      {1} := by decide +kernel
  have oB3 : (outerWith bagZ setZ2 (c "B") (c "A") (c "C")).imageThrough jointLeaves {2} =
      {0} := by decide +kernel
  have oB4 : (outerWith bagZ setZ2 (c "B") (c "A") (c "C")).imageThrough jointLeaves ∅ =
      ∅ := by decide +kernel
  have iB2 : (innerWith setZ2 (c "B") (c "A") (c "C")).image {0} = {1} := by decide +kernel
  have iB3 : (innerWith setZ2 (c "B") (c "A") (c "C")).image {1} = {0} := by decide +kernel
  -- `P(Q(Z, Z), C)` in `dual_shared`.
  have oC1 : (outerWith bagZ setZ (c "Z") (c "Z") (c "C")).imageThrough jointLeaves {0, 1, 2} =
      {0} := by decide +kernel
  have oC2 : (outerWith bagZ setZ (c "Z") (c "Z") (c "C")).imageThrough jointLeaves {0, 1} =
      ∅ := by decide +kernel
  have oC3 : (outerWith bagZ setZ (c "Z") (c "Z") (c "C")).imageThrough jointLeaves {2} =
      {0} := by decide +kernel
  have oC4 : (outerWith bagZ setZ (c "Z") (c "Z") (c "C")).imageThrough jointLeaves ∅ =
      ∅ := by decide +kernel
  have iC2 : (innerWith setZ (c "Z") (c "Z") (c "C")).image {0} = ∅ := by decide +kernel
  have iC3 : (innerWith setZ (c "Z") (c "Z") (c "C")).image {1} = ∅ := by decide +kernel
  -- `P(Q(A, A), C)` in `dual_distinct`.
  have oD1 : (outerWith bagZ setZ2 (c "A") (c "A") (c "C")).imageThrough jointLeaves {0, 1, 2} =
      {0, 1} := by decide +kernel
  have oD2 : (outerWith bagZ setZ2 (c "A") (c "A") (c "C")).imageThrough jointLeaves {0, 1} =
      {0} := by decide +kernel
  have oD3 : (outerWith bagZ setZ2 (c "A") (c "A") (c "C")).imageThrough jointLeaves {2} =
      {1} := by decide +kernel
  have oD4 : (outerWith bagZ setZ2 (c "A") (c "A") (c "C")).imageThrough jointLeaves ∅ =
      ∅ := by decide +kernel
  have iD2 : (innerWith setZ2 (c "A") (c "A") (c "C")).image {0} = {0} := by decide +kernel
  have iD3 : (innerWith setZ2 (c "A") (c "A") (c "C")).image {1} = {0} := by decide +kernel
  -- `P(Q(Z2, Z2), C)` in `dual_distinct`.
  have oE1 : (outerWith bagZ setZ2 (c "Z2") (c "Z2") (c "C")).imageThrough jointLeaves
      {0, 1, 2} = {0, 1} := by decide +kernel
  have oE2 : (outerWith bagZ setZ2 (c "Z2") (c "Z2") (c "C")).imageThrough jointLeaves {0, 1} =
      {1} := by decide +kernel
  have oE3 : (outerWith bagZ setZ2 (c "Z2") (c "Z2") (c "C")).imageThrough jointLeaves {2} =
      {0} := by decide +kernel
  have oE4 : (outerWith bagZ setZ2 (c "Z2") (c "Z2") (c "C")).imageThrough jointLeaves ∅ =
      ∅ := by decide +kernel
  have iE2 : (innerWith setZ2 (c "Z2") (c "Z2") (c "C")).image {0} = ∅ := by decide +kernel
  have iE3 : (innerWith setZ2 (c "Z2") (c "Z2") (c "C")).image {1} = ∅ := by decide +kernel
  rw [od, ind, odd, indd]
  simp only [outer_along dual dualT, inner_along dual dualT, outer_along dualDistinct distT,
    inner_along dualDistinct distT, OccurrenceMap.image_empty, oA1, oA2, oA3, oA4, iA1, iA2,
    iA3, oB1, oB2, oB3, oB4, iB1, iB2, iB3, oC1, oC2, oC3, oC4, iC1, iC2, iC3, oD1, oD2, oD3, oD4,
    iD1, iD2, iD3, oE1, oE2, oE3, oE4, iE1, iE2, iE3, true_and, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Packing.receives, Search.finish, align, Search.cons, Search.followedBy, Search.stop,
      atField, field, allGroups, groups, p01, single, singles, points, Search.prioritize,
      Search.index, Search.restrict, e0, e1, assign, Split.choices, Split.add, guard]
  · simp [Packing.receives, Search.finish, align, Search.cons, Search.followedBy, Search.stop,
      atField, field, allGroups, groups, p01, single, assign, Split.choices, Split.add, guard]
  · simp [Packing.receives, Search.finish, align, Search.cons, Search.followedBy, Search.stop,
      atField, field, allGroups, groups, single, singles, points, assign, Split.choices,
      Split.add, guard]
  · simp [Packing.receives, Search.finish, align, Search.cons, Search.followedBy, Search.stop,
      atField, field, allGroups, groups, empty, assign]
  · simp [Packing.receives, Search.finish, align, Search.cons, Search.followedBy, Search.stop,
      atField, field, allGroups, groups, p01, single, singles, points, Search.prioritize,
      Search.index, Search.restrict, e0, e1, assign, Split.choices, Split.add, guard]
  · simp [Packing.receives, Search.finish, align, Search.cons, Search.followedBy, Search.stop,
      atField, field, allGroups, groups, single, assign, Split.choices, Split.add, Split.action,
      guard]

/-- **The carried sites of the pilots align in their kinds**: every carried selection is a valid
selection of its declared fields from its pool. -/
theorem nested_carried_valid :
    Aligns .hashBag true [.nested, .group] {0, 1} [⟨{1}, {0}⟩, ⟨{0}, ∅⟩] ∧
      Aligns .hashSet true [.group, .group] {0, 1} [⟨{1}, {0}⟩, ⟨{0}, ∅⟩] ∧
      Aligns .hashBag true [.nested, .group] {0} [⟨∅, {0}⟩, ⟨{0}, ∅⟩] ∧
      Aligns .hashSet true [.group, .group] ∅ [⟨∅, ∅⟩, ⟨∅, ∅⟩] ∧
      Aligns .hashBag true [.nested, .group] {0, 1} [⟨{0}, {1}⟩, ⟨{1}, ∅⟩] ∧
      Aligns .hashSet true [.group, .group] {0} [⟨{0}, {0}⟩, ⟨{0}, ∅⟩] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Aligns, allGroups, groups, Split.covers, Finset.pair_comm]

end Nested

/-! ## Under a binder -/

section Binders

open Descent
open Mettapedia.OSLF.MeTTaIL.PatternLexOrder (lexLe)

def box (v : String) (t : Pattern) : Pattern := .apply "Box" [.lambda (some v) t]
def tag (t : Pattern) : Pattern := .apply "Tag" [t]

/-- **Bound variables come first, outermost first.** Below two binders the outer variable
(index `1`) precedes the inner one (index `0`); keyed as if closed, the order is reversed. -/
theorem binder_order :
    lexLe (ckey 2 0 (.bvar 1)) (ckey 2 0 (.bvar 0)) = true ∧
      lexLe (ckey 2 0 (.bvar 0)) (ckey 2 0 (.bvar 1)) = false ∧
      lexLe (ckey 0 0 (.bvar 0)) (ckey 0 0 (.bvar 1)) = true := by
  decide +kernel

/-- **A case under a binder.** `Inside` steps `Box(v. S)` when `S` steps; with `Flip` inside, the
site `P(v, B)` of `Box(v. Use(P(v, B)))` lies below one binder, and its occurrence map keys the
members at that depth: the bound variable `v` precedes `B`, so `x = v` and `y = B` keep the
positions `0` and `1`, read by `[1,0,1]` (`bag_word_101`). Treated as the closed constant `v`, the
member follows `B`, and `x` moves to position `1`, read by `[0,1,1]` (`bag_word_011`). Below one
binder the bound variable and a variable bound further out have different keys. -/
theorem open_member :
    ruleOf BagACURich.library BagACURich.module "Ordered" "Inside" =
        .apply "Box" [.lambda none (.fvar "S")] ∧
      (received "P" bagP (bagRule "Flip") (box "v" (use (p (.bvar 0) (c "B")))) [0, 0] [0]
        ["x", "y"]).map Split.picked = [{0}, {1}] ∧
      (received "P" bagP (bagRule "Flip") (use (p (c "v") (c "B"))) [] [0]
        ["x", "y"]).map Split.picked = [{1}, {0}] ∧
      Packing.receives .hashBag [.group, .group] {0, 1} [1, 0, 1] = some [{0}, {1}] ∧
      Packing.receives .hashBag [.group, .group] {0, 1} [0, 1, 1] = some [{1}, {0}] ∧
      ckey 1 0 (.bvar 0) ≠ ckey 1 0 (.bvar 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, ReceivingWords.bag_word_101,
    ReceivingWords.bag_word_011, by decide +kernel⟩

/-- The receiving members of `Box(v. Use(P(Tag(v), Tag(v))))`: `Tag(v)` twice. -/
def tagged : List Pattern := [tag (.bvar 0), tag (.bvar 0)]

/-- **Equal members under a binder: replay does not determine provenance.** Below `Box(v. …)` the
two members `Tag(v)` are equal. `Flip` gives `x` the first and `y` the second, carried to
`{0} | {1}`; the exchanged selection `{1} | {0}` replays it, since both parts hold `Tag(v)`, but it
is not its descendant: by `replay_determines_iff` replay determines provenance along this site
only if equal members share an origin, and these come from two occurrences. -/
theorem equal_members :
    (received "P" bagP (bagRule "Flip") (box "v" (use (p (tag (.bvar 0)) (tag (.bvar 0)))))
        [0, 0] [0] ["x", "y"]).map Split.picked = [{0}, {1}] ∧
      OccurrenceMap.Replays (tagged.getD · absent) ⟨{1}, {0}⟩ ⟨{0}, {1}⟩ ∧
      ¬ (∀ a b : Split, a.covers false {0, 1} →
          b.covers false ((siteMap "P" bagP (box "v" (use (p (tag (.bvar 0)) (tag (.bvar 0)))))
            [0, 0, 0]).image {0, 1}) →
          OccurrenceMap.Replays (tagged.getD · absent) b
            ((siteMap "P" bagP (box "v" (use (p (tag (.bvar 0)) (tag (.bvar 0))))) [0, 0, 0]).descend
              a) →
          b = (siteMap "P" bagP (box "v" (use (p (tag (.bvar 0)) (tag (.bvar 0))))) [0, 0, 0]).descend
            a) := by
  refine ⟨by decide +kernel, ?_, fun h => ?_⟩
  · unfold OccurrenceMap.Replays OccurrenceMap.held
    decide +kernel
  · have apart : Set.InjOn (siteMap "P" bagP (box "v" (use (p (tag (.bvar 0)) (tag (.bvar 0)))))
        [0, 0, 0]).position (siteMap "P" bagP (box "v" (use (p (tag (.bvar 0)) (tag (.bvar 0)))))
        [0, 0, 0]).live := injOn_of (by decide +kernel)
    exact absurd ((OccurrenceMap.replay_determines_iff apart {0, 1} (tagged.getD · absent)).mp h
      0 (by decide +kernel) 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) (by decide +kernel)

end Binders

/-! ## The words of the square -/

/-- **The square's two words.** Carried along the two routes of the bag square, `Observe`'s
forward selection reads, in the receiving bag, the selection of `[0,1,1]` (`bag_word_011`) along
packing then identification and that of `[1,0,1]` (`bag_word_101`) along identification then
packing. -/
theorem square_words :
    (Descent.observe .hashBag [.group, .group] Descent.forward).along
        (Descent.packThenIdentify .hashBag) =
      Descent.observe .hashBag [.group, .group] Descent.reverse ∧
    (Descent.observe .hashBag [.group, .group] Descent.forward).along
        (Descent.identifyThenPack .hashBag) =
      Descent.observe .hashBag [.group, .group] Descent.forward ∧
    Packing.receives .hashBag ReceivingWords.binary {0, 1} [0, 1, 1] =
      some (Descent.reverse.map Split.picked) ∧
    Packing.receives .hashBag ReceivingWords.binary {0, 1} [1, 0, 1] =
      some (Descent.forward.map Split.picked) :=
  ⟨by decide +kernel, by decide +kernel, ReceivingWords.bag_word_011,
    ReceivingWords.bag_word_101⟩

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Cases
