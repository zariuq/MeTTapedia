module

public import Mettapedia.GSLT.Control.AddressedFrames
public import Mettapedia.GSLT.Compilation.EvaluationScopedValues

/-!
# Ports, elements and cuts on the addressed step

The value encoding keeps binders and collections as leaves, so no address reaches a binder's body
or a collection's element. The scoped encoding (`EvaluationScopedValues.scope`) makes them nodes,
and the scoped step (`ScopedStep`) reaches them: a port selector opens the binder's bound
variables at distinct names, natively, an occurrence selector consumes an element, or keeps an
element of a set, and a cut selector contracts a part of a flattening carrier and merges the
contractum back.

* A frame set is a permission on scoped values (`scopedPermission`): an argument, port or element
  of an encoded node is allowed when the frame set declares it, and the cuts of an encoded carrier
  when the frame set declares them, under the carrier's encoded unit.
* Reading a part and merging a contractum commute with the encoding (`scope_packPart`,
  `EvaluationScopedValues.mergeTree_scope`).
* **The addressed step under a frame set is the framed step at the same address**
  (`scoped_framedAt_iff`): on the encoding of a pattern, contracting at an address the permission
  allows is exactly a framed step at that address, and the result is the encoding of its result.
* **For name-generic rules and frames it is the framed step** (`scoped_framed_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern CollType)
open Mettapedia.OSLF.MeTTaIL.Substitution (openBVar)
open Mettapedia.GSLT.Control (Declaration TermView FrameSet Framed FramedAt framed_of_framedAt
  framed_iff_framedAt Equivariant exists_fresh exists_fresh_names eq_some_of_isSome lowered_iff_framed
  ofDeclaration_equivariant readyRoot_equivariant binderOf withBody binderOf_eq_some packPart)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames)
open Mettapedia.Logic.Relation.ObservationTransport (ExactEmbedding)
open Mettapedia.GSLT.Compilation.EvaluationMetagraphValues (tag name name_tag)
open Mettapedia.GSLT.Compilation.EvaluationScopedValues
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Selector Address Permission ScopedStep partOf restOf partOf_map restOf_map)

/- A constructor's tag is read through its lemmas, never unfolded: unfolding it walks the name's
characters. -/
attribute [local irreducible] tag

/-- **The permission of a frame set on scoped values**: an argument, port or element of an encoded
node is allowed when the frame set declares it, and so are the cuts of an encoded carrier, under its
encoded unit. A node that encodes no application or collection is not constrained, and has no cuts. -/
def scopedPermission (F : FrameSet) : Permission where
  argument tg xs i := match name tg, unscopeList xs with
    | some c, some args => (F.argument () c args i).isSome
    | _, _ => true
  port tg xs i := match name tg, unscopeList xs with
    | some c, some args => (F.port () c args i).isSome
    | _, _ => true
  element tg xs i := match collOf tg, unscopeList xs with
    | some (ct, rest), some elems => (F.element () ct elems rest i).isSome
    | _, _ => true
  group tg xs := match collOf tg, unscopeList xs with
    | some (ct, rest), some elems => (F.group () ct elems rest).map fun cut => cut.1.map unitTree
    | _, _ => none

@[simp] theorem scopedPermission_argument (F : FrameSet) (c : String) (args : List Pattern) (i : Nat) :
    (scopedPermission F).argument (tag c) (args.map scope) i = (F.argument () c args i).isSome := by
  simp [scopedPermission, unscopeList_map_scope]

@[simp] theorem scopedPermission_port (F : FrameSet) (c : String) (args : List Pattern) (i : Nat) :
    (scopedPermission F).port (tag c) (args.map scope) i = (F.port () c args i).isSome := by
  simp [scopedPermission, unscopeList_map_scope]

@[simp] theorem scopedPermission_element (F : FrameSet) (ct : CollType) (rest : Option String)
    (elems : List Pattern) (i : Nat) :
    (scopedPermission F).element (collTag ct rest) (elems.map scope) i =
      (F.element () ct elems rest i).isSome := by
  simp [scopedPermission, unscopeList_map_scope]

@[simp] theorem scopedPermission_group (F : FrameSet) (ct : CollType) (rest : Option String)
    (elems : List Pattern) :
    (scopedPermission F).group (collTag ct rest) (elems.map scope) =
      (F.group () ct elems rest).map fun cut => cut.1.map unitTree := by
  simp [scopedPermission, unscopeList_map_scope]

/-- **Reading a part commutes with the encoding.** -/
theorem scope_packPart (ct : CollType) (rest unit : Option String) :
    ∀ part : List Pattern,
      scope (packPart ct unit part) = packTree (collTag ct rest) (unit.map unitTree) (part.map scope)
  | [] => by cases unit <;> simp [packPart, packTree, unitTree]
  | [_] => rfl
  | _ :: _ :: _ => by simp [packPart, packTree]

/-- A root contraction on scoped values. -/
def scopedReaction (root : Pattern → Pattern → Prop) (a b : Tree) : Prop :=
  ∃ r u, a = scope r ∧ b = scope u ∧ root r u

/-- **The addressed step of a frame set on scoped values.** -/
abbrev ScopedFramed (F : FrameSet) (root : Pattern → Pattern → Prop) : Tree → Address → Tree → Prop :=
  ScopedStep patternScopes (scopedPermission F) (scopedReaction root)

/-- An addressed step from a scoped value is a framed step at the same address. -/
theorem framedAt_of_scoped (F : FrameSet) (root : Pattern → Pattern → Prop) {t : Tree} {p : Address}
    {z : Tree} (step : ScopedFramed F root t p z) :
    ∀ s : Pattern, t = scope s → ∃ v, FramedAt F root s p v ∧ scope v = z := by
  induction step with
  | root contracts =>
      rintro s rfl
      obtain ⟨r, u, same, rfl, rooted⟩ := contracts
      obtain rfl := scope_injective same
      exact ⟨u, .root rooted, rfl⟩
  | @argument tg xs i a b p application allowed get _ ih =>
      intro s same
      obtain ⟨c, args, rfl, rfl, rfl⟩ := application_of_scope same.symm application
      rw [scopedPermission_argument] at allowed
      rw [List.getElem?_map] at get
      obtain ⟨x, at', rfl⟩ := Option.map_eq_some_iff.mp get
      obtain ⟨y, moved, rfl⟩ := ih x rfl
      exact ⟨.apply c (args.set i y), .argument (eq_some_of_isSome allowed) at' moved,
        by simp [List.map_set]⟩
  | @port tg btag xs i n a b p avoid application allowed get binder _ ih =>
      intro s same
      obtain ⟨c, args, rfl, rfl, rfl⟩ := application_of_scope same.symm application
      rw [scopedPermission_port] at allowed
      obtain ⟨opened, frame⟩ := Option.isSome_iff_exists.mp allowed
      rw [List.getElem?_map] at get
      obtain ⟨x, at', encoded⟩ := Option.map_eq_some_iff.mp get
      obtain ⟨body, binderX, rfl, rebuild⟩ : ∃ body, binderOf x = some (n, body) ∧ a = scope body ∧
          ∀ body', scope (withBody x body') = .node btag [scope body'] := by
        rcases binder_of_scope encoded binder with ⟨h, body, rfl, rfl, rfl, rfl⟩ | ⟨names, body, rfl, rfl, rfl⟩
        · exact ⟨body, rfl, rfl, fun body' => by simp⟩
        · exact ⟨body, rfl, rfl, fun body' => by simp [scope]⟩
      obtain ⟨ys₀, length₀, nodup₀, fresh₀⟩ := exists_fresh_names n avoid
      obtain ⟨v₀, -, opened₀⟩ := ih ys₀ length₀ nodup₀ fresh₀ _ (opening_scope ys₀ body)
      obtain ⟨body', rfl⟩ := scope_of_openNamesAt ys₀ 0 b v₀ opened₀.symm
      refine ⟨.apply c (args.set i (withBody x body')),
        .port avoid frame at' binderX (fun ys length nodup fresh => ?_), by simp [List.map_set, rebuild]⟩
      obtain ⟨v, moved, same⟩ := ih ys length nodup fresh _ (opening_scope ys body)
      rw [opening_scope] at same
      obtain rfl := scope_injective same
      exact moved
  | @consume tg xs i a b p carrier allowed get _ ih =>
      intro s same
      obtain ⟨ct, elems, rest, rfl, rfl, rfl⟩ := carrier_of_scope same.symm carrier
      rw [scopedPermission_element] at allowed
      rw [List.getElem?_map] at get
      obtain ⟨x, at', rfl⟩ := Option.map_eq_some_iff.mp get
      obtain ⟨y, moved, rfl⟩ := ih x rfl
      exact ⟨.collection ct (elems.set i y) rest, .consume (eq_some_of_isSome allowed) at' moved,
        by simp [List.map_set]⟩
  | @keep tg xs i a b p set allowed get _ ih =>
      intro s same
      obtain ⟨ct, elems, rest, rfl, rfl, rfl⟩ :=
        carrier_of_scope same.symm (by
          simp only [patternScopes] at set ⊢
          split at set <;> simp_all)
      cases ct with
      | hashSet =>
          rw [scopedPermission_element] at allowed
          rw [List.getElem?_map] at get
          obtain ⟨x, at', rfl⟩ := Option.map_eq_some_iff.mp get
          obtain ⟨y, moved, rfl⟩ := ih x rfl
          exact ⟨.collection .hashSet (y :: elems) rest, .keep (eq_some_of_isSome allowed) at' moved,
            by simp⟩
      | vec => simp [patternScopes] at set
      | hashBag => simp [patternScopes] at set
  | @group tg xs unit codes b carrier unordered allowed cut contracts =>
      intro s same
      obtain ⟨ct, elems, rest, rfl, rfl, rfl⟩ := carrier_of_scope same.symm carrier
      rw [scopedPermission_group] at allowed
      obtain ⟨⟨u, ⟨⟩⟩, frame, rfl⟩ := Option.map_eq_some_iff.mp allowed
      rw [ordered_collTag] at unordered
      rw [set_collTag_eq, List.length_map] at cut
      obtain ⟨r, y, part, rfl, rooted⟩ := contracts
      have part' : patternScopes.pack (collTag ct rest) (u.map unitTree) (partOf codes (elems.map scope)) =
          scope (packPart ct u (partOf codes elems)) := by
        rw [partOf_map, scope_packPart ct rest]
        rfl
      obtain rfl := scope_injective (part'.symm.trans part)
      refine ⟨_, .group frame (by simpa using unordered) cut rooted, ?_⟩
      have merged : patternScopes.merge (collTag ct rest) (u.map unitTree) (scope y) =
          (Mettapedia.OSLF.MeTTaIL.CollectionLaws.splice ⟨ct, u⟩ y).map scope := mergeTree_scope ct rest u y
      simp [merged, restOf_map]
  | @segment tg xs unit start len b carrier ordered allowed segment contracts =>
      intro s same
      obtain ⟨ct, elems, rest, rfl, rfl, rfl⟩ := carrier_of_scope same.symm carrier
      rw [ordered_collTag] at ordered
      obtain rfl : ct = .vec := by simpa using ordered
      rw [scopedPermission_group] at allowed
      obtain ⟨⟨u, ⟨⟩⟩, frame, rfl⟩ := Option.map_eq_some_iff.mp allowed
      rw [List.length_map] at segment
      obtain ⟨r, y, part, rfl, rooted⟩ := contracts
      have part' : patternScopes.pack (collTag .vec rest) (u.map unitTree)
          (((elems.map scope).drop start).take len) = scope (packPart .vec u ((elems.drop start).take len)) := by
        rw [← List.map_drop, ← List.map_take, scope_packPart .vec rest]
        rfl
      obtain rfl := scope_injective (part'.symm.trans part)
      refine ⟨_, .segment frame segment rooted, ?_⟩
      have merged : patternScopes.merge (collTag .vec rest) (u.map unitTree) (scope y) =
          (Mettapedia.OSLF.MeTTaIL.CollectionLaws.splice ⟨.vec, u⟩ y).map scope := mergeTree_scope .vec rest u y
      simp [merged, List.map_take, List.map_drop]

/-- A framed step at an address is an addressed step of the encodings. -/
theorem scoped_of_framedAt (F : FrameSet) (root : Pattern → Pattern → Prop) {s v : Pattern}
    {p : Address} (step : FramedAt F root s p v) : ScopedFramed F root (scope s) p (scope v) := by
  induction step with
  | root rooted => exact .root ⟨_, _, rfl, rfl, rooted⟩
  | @argument c args i x y p frame at' _ ih =>
      rw [scope_apply, scope_apply, List.map_set]
      exact .argument (application_tag c) (by rw [scopedPermission_argument, frame]; rfl)
        (by rw [List.getElem?_map, at']; rfl) ih
  | @port c args i bnd n body body' p opened avoid frame at' binder _ ih =>
      rcases binderOf_eq_some binder with ⟨h, rfl, rfl⟩ | ⟨names, rfl⟩
      · rw [scope_apply, scope_apply, List.map_set]
        simp only [Mettapedia.GSLT.Control.withBody_lambda, scope_lambda]
        refine .port (btag := lambdaTag h) (a := scope body) avoid (application_tag c)
          (by rw [scopedPermission_port, frame]; rfl) (by rw [List.getElem?_map, at']; simp)
          (binder_lambdaTag h) (fun ys length nodup fresh => ?_)
        rw [opening_scope, opening_scope]
        exact ih ys length nodup fresh
      · rw [scope_apply, scope_apply, List.map_set]
        simp only [Mettapedia.GSLT.Control.withBody_multiLambda]
        refine .port (btag := multiTag n names) (a := scope body) avoid (application_tag c)
          (by rw [scopedPermission_port, frame]; rfl) (by rw [List.getElem?_map, at']; simp [scope])
          (binder_multiTag n names) (fun ys length nodup fresh => ?_)
        · rw [opening_scope, opening_scope]
          exact ih ys length nodup fresh
  | @consume ct elems rest i x y p frame at' _ ih =>
      rw [scope_collection, scope_collection, List.map_set]
      exact .consume (carrier_collTag ct rest) (by rw [scopedPermission_element, frame]; rfl)
        (by rw [List.getElem?_map, at']; rfl) ih
  | @keep elems rest i x y p frame at' _ ih =>
      rw [scope_collection, scope_collection, List.map_cons]
      exact .keep (set_collTag rest) (by rw [scopedPermission_element, frame]; rfl)
        (by rw [List.getElem?_map, at']; rfl) ih
  | @group ct elems rest unit codes y frame unordered cut rooted =>
      have merged : patternScopes.merge (collTag ct rest) (unit.map unitTree) (scope y) =
          (Mettapedia.OSLF.MeTTaIL.CollectionLaws.splice ⟨ct, unit⟩ y).map scope := mergeTree_scope ct rest unit y
      have part : patternScopes.pack (collTag ct rest) (unit.map unitTree) (partOf codes (elems.map scope)) =
          scope (packPart ct unit (partOf codes elems)) := by
        rw [partOf_map, scope_packPart ct rest]
        rfl
      rw [scope_collection, scope_collection, List.map_append, ← merged, ← restOf_map]
      exact .group (carrier_collTag ct rest) (by rw [ordered_collTag]; simpa using unordered)
        (by rw [scopedPermission_group, frame]; rfl) (by rwa [set_collTag_eq, List.length_map])
        ⟨_, _, part, rfl, rooted⟩
  | @segment elems rest unit start len y frame segment rooted =>
      have merged : patternScopes.merge (collTag .vec rest) (unit.map unitTree) (scope y) =
          (Mettapedia.OSLF.MeTTaIL.CollectionLaws.splice ⟨.vec, unit⟩ y).map scope :=
        mergeTree_scope .vec rest unit y
      have part : patternScopes.pack (collTag .vec rest) (unit.map unitTree)
          (((elems.map scope).drop start).take len) = scope (packPart .vec unit ((elems.drop start).take len)) := by
        rw [← List.map_drop, ← List.map_take, scope_packPart .vec rest]
        rfl
      rw [scope_collection, scope_collection, List.map_append, List.map_append, ← merged, List.map_take,
        List.map_drop]
      exact .segment (carrier_collTag .vec rest) (by rw [ordered_collTag]; rfl)
        (by rw [scopedPermission_group, frame]; rfl) (by rwa [List.length_map]) ⟨_, _, part, rfl, rooted⟩

/-- **The addressed step under a frame set is the framed step at the same address**: on the
encoding of a pattern, contracting at an address the frame set allows is exactly a framed step at
that address, and the result is the encoding of its result. -/
theorem scoped_framedAt_iff (F : FrameSet) (root : Pattern → Pattern → Prop) (s : Pattern)
    (p : Address) (z : Tree) :
    ScopedFramed F root (scope s) p z ↔ ∃ v, FramedAt F root s p v ∧ scope v = z :=
  ⟨fun step => framedAt_of_scoped F root step s rfl,
    fun ⟨_, step, same⟩ => same ▸ scoped_of_framedAt F root step⟩

/-- **For name-generic rules and frames, the addressed step is the framed step**: some address
contracts the encoding of a pattern exactly when the framed step does. -/
theorem scoped_framed_iff {F : FrameSet} {root : Pattern → Pattern → Prop} (frames : F.Equivariant)
    (generic : Equivariant root) (s : Pattern) (z : Tree) :
    (∃ p, ScopedFramed F root (scope s) p z) ↔ ∃ v, Framed F root s v ∧ scope v = z := by
  constructor
  · rintro ⟨p, step⟩
    obtain ⟨v, at', same⟩ := (scoped_framedAt_iff F root s p z).mp step
    exact ⟨v, framed_of_framedAt at', same⟩
  · rintro ⟨v, step, same⟩
    obtain ⟨p, at'⟩ := (framed_iff_framedAt frames generic).mp step
    exact ⟨p, (scoped_framedAt_iff F root s p z).mpr ⟨v, at', same⟩⟩

/-! ## Exact embeddings into the addressed step -/

/-- The addressed step of a frame set at some address. -/
abbrev Addressed (F : FrameSet) (root : Pattern → Pattern → Prop) (t z : Tree) : Prop :=
  ∃ p, ScopedFramed F root t p z

/-- **The scoped encoding embeds the framed step exactly into the addressed step**, for name-generic
rules and frames. -/
def scopedEmbedding {F : FrameSet} {root : Pattern → Pattern → Prop} (frames : F.Equivariant)
    (generic : Equivariant root) : ExactEmbedding (Framed F root) (Addressed F root) :=
  ⟨scope, scope_injective, fun s z => scoped_framed_iff frames generic s z⟩

/-- **A declaration's step embeds exactly into the addressed step of its frames**, at its ready
root contractions. -/
def loweredEmbedding (d : Declaration TermView.ofPattern) {root : Pattern → Pattern → Prop}
    (generic : Equivariant root) :
    ExactEmbedding (d.Lowered root) (Addressed (FrameSet.ofDeclaration d) (fun r r' => d.Ready r ∧ root r r')) :=
  ⟨scope, scope_injective, fun s z =>
    (scoped_framed_iff (ofDeclaration_equivariant d) (readyRoot_equivariant d generic) s z).trans
      (exists_congr fun _ => and_congr_left' (lowered_iff_framed d).symm)⟩

/-! ## Axiom audit -/

#print axioms framedAt_of_scoped
#print axioms scoped_of_framedAt
#print axioms scoped_framedAt_iff
#print axioms scoped_framed_iff

end Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts
