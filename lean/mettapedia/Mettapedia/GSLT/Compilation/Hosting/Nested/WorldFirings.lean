module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.WorldInvariants

/-!
# Firings of nested worlds, read back

A firing of the store of nested worlds under the ambient rules, from a state related to a source state, reads back as
nothing or as one source step. Heating (`split`, `clear`, `issue`, `enclose`) is silent: the state shows the same
source state and the potential falls. A reaction (`open`, `enter`, `exit`) is one source step.

* **Arranged positions** (`Arranged`): a firing fires at a world at a position, the world the same up to order as the
  world arranged as the rule takes it. The state then holds the same atoms as the state with the arranged world at the
  position, is sound in the same way, and reads back as an equivalent process.
* **Replacing the arranged world** (`sound_replace`): a world as sound as the arranged one keeps the state sound.
* **Silent and observed replacements** (`silent`, `observed`): a world whose closed process is equivalent to the
  arranged one's keeps the source state; a world whose closed process is a reduct of the arranged one's shows the key of
  a reduct of the whole.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested

universe u v w

/-! ## Maps of worlds and positions -/

namespace World

variable {T : Type u} {U : Type v} {V : Type w}

/-- **Two maps in turn are their composite.** -/
theorem map_comp (f : T → U) (g : U → V) : ∀ world : World T, (world.map f).map g = world.map (g ∘ f)
  | mk boundary atoms worlds => by
      rw [map_mk, map_mk, map_mk, List.map_map, List.map_map, List.map_map, list worlds]
where
  /-- Two maps in turn on a list of worlds. -/
  list : ∀ worlds : List (World T), List.map (map g ∘ map f) worlds = worlds.map (map (g ∘ f))
    | [] => rfl
    | world :: worlds => by rw [List.map_cons, List.map_cons, Function.comp_apply, map_comp f g world, list worlds]

/-- **Maps that agree on every atom of a world**, on every boundary and inside, map it alike. -/
theorem Every.map_eq {f g : T → U} {world : World T}
    (every : Every (fun atom => f atom = g atom) (fun boundary => ∀ atom ∈ boundary, f atom = g atom) world) :
    (∀ atom ∈ world.boundary, f atom = g atom) → world.map f = world.map g := by
  induction every with
  | @mk boundary atoms worlds atomsOk named _ recurse =>
      intro root
      simp only [boundary_mk] at root
      rw [map_mk, map_mk, List.map_congr_left root, List.map_congr_left atomsOk,
        List.map_congr_left fun inside member => recurse inside member (named inside member)]

/-- **Worlds the same up to order are the same up to order at every position.** -/
theorem Equiv.fill : ∀ (context : Context T) {world world' : World T}, Equiv world world' →
    Equiv (context.fill world) (context.fill world')
  | .hole, _, _, same => same
  | .inside _ _ worldsRest context, _, _, same => by
      simp only [Context.fill]
      exact .mk (.refl _) (.refl _) (.refl _)
        (.cons (Equiv.fill context same) (List.forall₂_same.mpr fun world _ => Equiv.refl world))

/-- **What holds of every boundary atom holds at the world at a position**, given it at the root. -/
theorem Every.root_at_fill {atomOk : T → Prop} {good : T → Prop} : ∀ (context : Context T) {world : World T},
    Every atomOk (fun boundary => ∀ atom ∈ boundary, good atom) (context.fill world) →
    (∀ atom ∈ (context.fill world).boundary, good atom) → ∀ atom ∈ world.boundary, good atom
  | .hole, _, _, root => root
  | .inside _ _ _ context, _, every, _ => by
      simp only [Context.fill] at every
      exact Every.root_at_fill context (every.inner _ List.mem_cons_self) (every.named _ List.mem_cons_self)

end World

namespace Context

variable {T : Type u} {U : Type v} {V : Type w}

/-- **Two maps in turn on a position are their composite.** -/
theorem map_comp (f : T → U) (g : U → V) : ∀ context : Context T, (context.map f).map g = context.map (g ∘ f)
  | hole => rfl
  | inside boundary atoms worldsRest context => by
      simp only [map, List.map_map, map_comp f g context]
      congr 1
      exact List.map_congr_left fun world _ => World.map_comp f g world

/-- **Maps that agree on every atom of a filled position** map the position alike. -/
theorem map_congr {f g : T → U} : ∀ (context : Context T) {world : World T},
    (∀ atom ∈ (context.fill world).boundary, f atom = g atom) →
    World.Every (fun atom => f atom = g atom) (fun boundary => ∀ atom ∈ boundary, f atom = g atom)
      (context.fill world) → context.map f = context.map g
  | hole, _, _, _ => rfl
  | inside boundary atoms worldsRest context, world, root, every => by
      simp only [fill, World.boundary_mk] at root every
      simp only [map]
      rw [map_congr context (every.named _ List.mem_cons_self) (every.inner _ List.mem_cons_self),
        List.map_congr_left root, List.map_congr_left every.atoms,
        List.map_congr_left fun inside member =>
          (every.inner inside (List.mem_cons_of_mem _ member)).map_eq (every.named inside (List.mem_cons_of_mem _ member))]

end Context

namespace Ambients

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars instantiateBVar liftBVars liftBVars_eq_self_of_isWellScopedAt
  instantiateBVar_eq_openBVar_of_isWellScoped close_open_id)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType isObjectPattern isObjectPatternList)
open Mettapedia.GSLT.LanguageDef.BagNormalForm (isObjectPatternList_iff)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex ProcEquiv restricts_congr restricts_add labels mem_labelsList
  size sizeList bag_objects mem_labels_instantiateBVarAt extrusion_equivalent)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks.GuardedSums (hasType_instantiateBVar isObject_instantiateBVar)
open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (AmbNuRawStep ambientBlock)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (nameType procType bag_inv amb_inv nu_inv prefix_inv
  name_cases_ambient)
open Mettapedia.Languages.ProcessCalculi.Ambient.Steps (step_typed restricts_step)
open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (canonA canonA_eq_iff)

/-! ## Sound worlds -/

/-- **A world sound under a ledger is typed**: its atoms are processes and its worlds are named by names. -/
theorem typed_of_every {publicNames : Finset String} {issued : Set String} {world : World Pattern}
    (every : World.Every (AtomSound publicNames issued) (BoundarySound publicNames issued) world) : Typed [] world := by
  induction every with
  | mk atomsOk named _ recurse =>
      refine .mk (fun atom member => (atomsOk atom member).1.1) (fun inside member => ?_) recurse
      obtain ⟨name, isName, -⟩ := named inside member
      exact ⟨.fvar name, isName, .fvar rfl⟩

/-- **The facts a sound world reads back with**: typed object atoms, and named worlds inside. -/
theorem facts_of_every {publicNames : Finset String} {issued : Set String} {world : World Pattern}
    (every : World.Every (AtomSound publicNames issued) (BoundarySound publicNames issued) world) :
    (∀ atom ∈ allAtoms world, HasType ambientCoreCalc nameContext [] atom procType ∧ isObjectPattern atom = true) ∧
      ∀ inside ∈ inner world, ∃ name : String, inside.boundary = [.fvar name] := by
  obtain ⟨atomsSound, boundariesSound⟩ := (every_iff world).mp every
  refine ⟨fun atom member => (atomsSound atom member).1, fun inside member => ?_⟩
  obtain ⟨name, isName, -⟩ := boundariesSound inside member
  exact ⟨name, isName⟩

/-! ## Arranged positions -/

/-- **A world arranged at a position of a state**: the state's root holds a world at the position the same up to order
as the arranged world. -/
def Arranged (σ : State) (context : Context Pattern) (arranged : World Pattern) : Prop :=
  ∃ inner : World Pattern, context.Holds inner σ.1 ∧ World.Equiv inner arranged

namespace Arranged

variable {σ : State} {context : Context Pattern} {arranged : World Pattern}

theorem atoms_perm (position : Arranged σ context arranged) :
    (allAtoms σ.1).Perm (allAtoms (context.fill arranged)) := by
  obtain ⟨_, holds, same⟩ := position
  exact (allAtoms_perm (holds_equiv holds)).trans (allAtoms_perm (World.Equiv.fill context same))

theorem boundary_perm (position : Arranged σ context arranged) :
    σ.1.boundary.Perm (context.fill arranged).boundary := by
  obtain ⟨_, holds, same⟩ := position
  exact (holds_equiv holds).boundary_perm.trans (World.Equiv.fill context same).boundary_perm

theorem every {atomOk : Pattern → Prop} {boundaryOk : List Pattern → Prop}
    (perm : ∀ {boundary boundary' : List Pattern}, boundary.Perm boundary' → boundaryOk boundary → boundaryOk boundary')
    (position : Arranged σ context arranged) (every : World.Every atomOk boundaryOk σ.1) :
    World.Every atomOk boundaryOk (context.fill arranged) := by
  obtain ⟨_, holds, same⟩ := position
  exact (every.of_equiv perm (holds_equiv holds)).of_equiv perm (World.Equiv.fill context same)

theorem process {bound : List TypeExpr} {f : Pattern → Pattern} (position : Arranged σ context arranged)
    (typed : Typed bound (σ.1.map f)) :
    ProcEquiv ambientCoreCalc ambientBlock nameContext bound (toProcess (σ.1.map f))
      (toProcess ((context.fill arranged).map f)) := by
  obtain ⟨_, holds, same⟩ := position
  have first := World.Equiv.map f (holds_equiv holds)
  have second := World.Equiv.map f (World.Equiv.fill context same)
  exact Relation.EqvGen.trans _ _ _ (toProcess_equiv typed first) (toProcess_equiv (typed.of_equiv first) second)

/-- **The arranged state is sound** in the same way as the state. -/
theorem sound_every {publicNames : Finset String} (position : Arranged σ context arranged)
    (sound : Sound publicNames σ) :
    World.Every (AtomSound publicNames σ.2) (BoundarySound publicNames σ.2) (context.fill arranged) :=
  position.every BoundarySound.perm (sound_iff.mp sound).2.1

theorem root_unnamed {publicNames : Finset String} (position : Arranged σ context arranged)
    (sound : Sound publicNames σ) : (context.fill arranged).boundary = [] :=
  (sound.rootUnnamed ▸ position.boundary_perm).symm.eq_nil

end Arranged

/-! ## Replacing the arranged world -/

/-- **Replacing the arranged world by one as sound keeps the state sound**, under a ledger with more names, none of
them public. -/
theorem sound_replace {publicNames : Finset String} {σ : State} (sound : Sound publicNames σ)
    {context : Context Pattern} {arranged world' : World Pattern} (position : Arranged σ context arranged)
    {issued : Set String} (more : σ.2 ⊆ issued) (hidden : ∀ name ∈ issued, name ∉ publicNames)
    (boundary : world'.boundary = arranged.boundary)
    (replaced : World.Every (AtomSound publicNames issued) (BoundarySound publicNames issued) arranged →
      World.Every (AtomSound publicNames issued) (BoundarySound publicNames issued) world') :
    Sound publicNames (context.fill world', issued) := by
  have every := ((sound_iff.mp sound).2.1.mono (fun _ atomSound => atomSound.mono more)
    fun _ boundarySound => boundarySound.mono more)
  have filled := position.every BoundarySound.perm every
  refine sound_iff.mpr ⟨?_, World.Every.fill_replace context filled (replaced (World.Every.at_fill context filled))
    fun named => boundary ▸ named, hidden⟩
  exact (fill_boundary context boundary).trans (position.root_unnamed sound)

/-- **A silent replacement**: a world as sound as the arranged one, its closed process equivalent to the arranged
one's, keeps the state related to the same source state. -/
theorem silent {publicNames : Finset String} {a : Pattern} {σ : State} (related : Related publicNames a σ)
    {context : Context Pattern} {arranged world' : World Pattern} (position : Arranged σ context arranged)
    (boundary : world'.boundary = arranged.boundary)
    (replaced : World.Every (AtomSound publicNames σ.2) (BoundarySound publicNames σ.2) arranged →
      World.Every (AtomSound publicNames σ.2) (BoundarySound publicNames σ.2) world')
    (equivalent : ∀ names : List String, Typed [] arranged →
      ProcEquiv ambientCoreCalc ambientBlock nameContext (List.replicate names.length nameType)
        (toProcess (arranged.map (closeNamesAt 0 names))) (toProcess (world'.map (closeNamesAt 0 names)))) :
    Related publicNames a (context.fill world', σ.2) := by
  have sound' := sound_replace related.sound position subset_rfl related.sound.issuedHidden boundary replaced
  obtain ⟨names, distinct, members, shown⟩ := related.shows
  refine ⟨sound', names, distinct, members, ?_⟩
  rw [← shown]
  have filled := position.sound_every related.sound
  have arrangedTyped := typed_of_every (World.Every.at_fill context filled)
  have filledTyped := (typed_of_every filled).close names
  have toArranged := readback_congr (position.process ((typed_of_every (sound_iff.mp related.sound).2.1).close names))
  have toReplaced : ProcEquiv ambientCoreCalc ambientBlock nameContext [] (readback names (context.fill arranged))
      (readback names (context.fill world')) := by
    refine readback_congr ?_
    rw [Context.fill_map, Context.fill_map]
    rw [Context.fill_map] at filledTyped
    exact fill_equiv (context.map _) filledTyped (by rw [World.boundary_map, World.boundary_map, boundary])
      (equivalent names arrangedTyped)
  have before := readback_facts names (sound_iff.mp related.sound |>.2.1 |> facts_of_every).1
    (sound_iff.mp related.sound |>.2.1 |> facts_of_every).2
  have after := readback_facts names (facts_of_every (sound_iff.mp sound').2.1).1 (facts_of_every (sound_iff.mp sound').2.1).2
  exact (canonA_eq_iff nameContext_names after.1 after.2 before.1 before.2).mpr
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ toArranged toReplaced))

/-- **An observed replacement**: a world as sound as the arranged one, its closed process a reduct of the arranged
one's, shows the key of a reduct of a process with the state's key. -/
theorem observed {publicNames : Finset String} {a : Pattern} {σ : State} (related : Related publicNames a σ)
    {context : Context Pattern} {arranged world' : World Pattern} (position : Arranged σ context arranged)
    (boundary : world'.boundary = arranged.boundary)
    (replaced : World.Every (AtomSound publicNames σ.2) (BoundarySound publicNames σ.2) arranged →
      World.Every (AtomSound publicNames σ.2) (BoundarySound publicNames σ.2) world')
    (reacts : ∀ names : List String, Typed [] arranged → ∃ result : Pattern,
      AmbNuRawStep (toProcess (arranged.map (closeNamesAt 0 names))) result ∧
        ProcEquiv ambientCoreCalc ambientBlock nameContext (List.replicate names.length nameType) result
          (toProcess (world'.map (closeNamesAt 0 names)))) :
    ∃ b, SourceStep a b ∧ Related publicNames b (context.fill world', σ.2) := by
  have sound' := sound_replace related.sound position subset_rfl related.sound.issuedHidden boundary replaced
  obtain ⟨names, distinct, members, shown⟩ := related.shows
  have filled := position.sound_every related.sound
  have arrangedTyped := typed_of_every (World.Every.at_fill context filled)
  have replacedTyped := (typed_of_every (sound_iff.mp sound').2.1).close names
  rw [Context.fill_map] at replacedTyped
  obtain ⟨result, step, resultEquivalent⟩ := reacts names arrangedTyped
  obtain ⟨result', step', equivalent'⟩ := fill_step (context.map (closeNamesAt 0 names)) replacedTyped
    (by rw [World.boundary_map, World.boundary_map, boundary]) step resultEquivalent
  have source := readback_facts names (facts_of_every filled).1 (facts_of_every filled).2
  have before := readback_facts names (sound_iff.mp related.sound |>.2.1 |> facts_of_every).1
    (sound_iff.mp related.sound |>.2.1 |> facts_of_every).2
  have after := readback_facts names (facts_of_every (sound_iff.mp sound').2.1).1 (facts_of_every (sound_iff.mp sound').2.1).2
  have reduct : AmbNuRawStep (readback names (context.fill arranged))
      (Prenex.restricts ambientBlock names.length result') := by
    rw [readback_closed, Context.fill_map]
    exact restricts_step names.length step'
  have reductFacts := step_typed reduct source.1 source.2
  have toArranged := readback_congr (position.process ((typed_of_every (sound_iff.mp related.sound).2.1).close names))
  refine ⟨canonA (readback names (context.fill world')), ⟨readback names (context.fill arranged),
    Prenex.restricts ambientBlock names.length result', source.1, source.2, ?_, ?_, reduct⟩,
    sound', names, distinct, members, rfl⟩
  · rw [← shown]
    exact (canonA_eq_iff nameContext_names source.1 source.2 before.1 before.2).mpr (Relation.EqvGen.symm _ _ toArranged)
  · refine (canonA_eq_iff nameContext_names reductFacts.1 reductFacts.2 after.1 after.2).mpr ?_
    rw [readback_closed, Context.fill_map]
    exact restricts_congr names.length (by rw [List.append_nil]; exact equivalent')

/-! ## Sound atoms taken apart -/

namespace AtomSound

variable {publicNames : Finset String} {issued : Set String}

/-- **The members of a sound bag are sound.** -/
theorem of_bag {elements : List Pattern} (sound : AtomSound publicNames issued (.collection .hashBag elements none)) :
    ∀ element ∈ elements, AtomSound publicNames issued element := by
  intro element member
  obtain ⟨⟨typed, object⟩, plain, known⟩ := sound
  refine ⟨⟨bag_inv typed element member, bag_objects object element member⟩, fun inside => plain ?_,
    fun name free => known name ?_⟩
  · rw [labels, mem_labelsList]
    exact ⟨element, member, inside⟩
  · simp only [freeVars, List.mem_flatMap]
    exact ⟨element, member, free⟩

/-- **A typed argument of a sound atom is sound.** -/
theorem of_argument {label : String} {arguments : List Pattern} {argument : Pattern} (member : argument ∈ arguments)
    (typed : HasType ambientCoreCalc nameContext [] argument procType)
    (sound : AtomSound publicNames issued (.apply label arguments)) : AtomSound publicNames issued argument := by
  obtain ⟨⟨-, object⟩, plain, known⟩ := sound
  refine ⟨⟨typed, isObjectPatternList_iff.mp (by simpa only [isObjectPattern] using object) argument member⟩,
    fun inside => plain ?_, fun name free => known name ?_⟩
  · rw [labels, List.mem_cons, mem_labelsList]
    exact .inr ⟨argument, member, inside⟩
  · simp only [freeVars, List.mem_flatMap]
    exact ⟨argument, member, free⟩

/-- **A sound ambient has a sound content and a sound name.** -/
theorem of_amb {name content : Pattern} (sound : AtomSound publicNames issued (.apply "AAmb" [name, content])) :
    AtomSound publicNames issued content ∧ BoundarySound publicNames issued [name] := by
  obtain ⟨nameTyped, contentTyped⟩ := amb_inv sound.1.1
  refine ⟨sound.of_argument (by simp) contentTyped, ?_⟩
  have nameObject := isObjectPatternList_iff.mp (by simpa only [isObjectPattern] using sound.1.2) name (by simp)
  rcases name_cases_ambient nameTyped rfl nameObject with ⟨_, -, lookup⟩ | ⟨other, rfl, -⟩
  · simp at lookup
  · exact ⟨other, rfl, sound.2.2 other (by simp [freeVars])⟩

/-- **A sound capability prefix has a sound continuation.** -/
theorem of_prefix {label : String} {name process : Pattern} (listed : label ∈ ["AIn", "AOut", "AOpen"])
    (sound : AtomSound publicNames issued (.apply label [name, process])) : AtomSound publicNames issued process :=
  sound.of_argument (by simp) (prefix_inv listed sound.1.1).2

/-- **A sound restriction opened at an issued name is sound** under the ledger issuing it. -/
theorem of_nu {issued' : Set String} {binder : Option String} {body : Pattern} {name : String}
    (sound : AtomSound publicNames issued (.apply "ANu" [.lambda binder body])) (more : issued ⊆ issued')
    (fresh : name ∈ issued') : AtomSound publicNames issued' (instantiateBVar (.fvar name) body) := by
  obtain ⟨⟨typed, object⟩, plain, known⟩ := sound
  have bodyTyped := nu_inv typed
  have bodyObject : isObjectPattern body = true := by
    simpa [isObjectPattern, isObjectPatternList] using object
  refine ⟨⟨hasType_instantiateBVar bodyTyped (.fvar rfl), isObject_instantiateBVar bodyObject rfl⟩,
    fun inside => ?_, fun other free => ?_⟩
  · rcases mem_labels_instantiateBVarAt (.fvar name) body 0 inside with inside | inside
    · exact plain (by simp [labels, mem_labelsList, inside])
    · simp [labels] at inside
  · rcases mem_freeVars_instantiateBVarAt_fvar body 0 free with free | rfl
    · exact (known other (by simp [freeVars, free])).imp_right fun old => more old
    · exact .inr fresh

end AtomSound

/-! ## The weight heating takes apart -/

theorem weight_le : ∀ patterns : List Pattern, (patterns.map heatWeight).sum ≤ sizeList patterns
  | [] => by simp [sizeList]
  | pattern :: patterns => by
      rw [List.map_cons, List.sum_cons, sizeList]
      exact Nat.add_le_add (heatWeight_le pattern) (weight_le patterns)

/-! ## Heating -/

/-- **Splitting a bag is silent.** -/
theorem split_silent {publicNames : Finset String} {a : Pattern} {σ : State} (related : Related publicNames a σ)
    {context : Context Pattern} {boundary elements atoms : List Pattern} {worlds : List (World Pattern)}
    (position : Arranged σ context (.mk boundary (.collection .hashBag elements none :: atoms) worlds)) :
    Related publicNames a (context.fill (.mk boundary (elements ++ atoms) worlds), σ.2) ∧
      potential (context.fill (.mk boundary (elements ++ atoms) worlds), σ.2) < potential σ := by
  refine ⟨silent related position rfl (fun every => ?_) (fun names typed => ?_),
    potential_lt position.atoms_perm rfl ?_⟩
  · refine .mk (fun atom member => ?_) every.named every.inner
    rcases List.mem_append.mp member with inElements | inAtoms
    · exact (every.atoms _ List.mem_cons_self).of_bag atom inElements
    · exact every.atoms atom (List.mem_cons_of_mem _ inAtoms)
  · have closed := typed.close names
    simp only [World.map_mk, List.map_cons, List.map_append, closeNamesAt_collection] at closed ⊢
    exact split_equiv closed
  · simp only [allAtoms, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
    have bag : heatWeight (.collection .hashBag elements none) = sizeList elements + 1 :=
      (heatWeight_of_heatable (atom := .collection .hashBag elements none) trivial).trans rfl
    have le := weight_le elements
    omega

/-- **Clearing inaction is silent.** -/
theorem clear_silent {publicNames : Finset String} {a : Pattern} {σ : State} (related : Related publicNames a σ)
    {context : Context Pattern} {boundary atoms : List Pattern} {worlds : List (World Pattern)}
    (position : Arranged σ context (.mk boundary (.apply "AZero" [] :: atoms) worlds)) :
    Related publicNames a (context.fill (.mk boundary atoms worlds), σ.2) ∧
      potential (context.fill (.mk boundary atoms worlds), σ.2) < potential σ := by
  refine ⟨silent related position rfl (fun every => ?_) (fun names typed => ?_),
    potential_lt position.atoms_perm rfl ?_⟩
  · exact .mk (fun atom member => every.atoms atom (List.mem_cons_of_mem _ member)) every.named every.inner
  · have closed := typed.close names
    simp only [World.map_mk, List.map_cons, List.map_nil, closeNamesAt_apply] at closed ⊢
    exact clear_equiv closed
  · simp only [allAtoms, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
    have zero : heatWeight (.apply "AZero" []) = 1 :=
      (heatWeight_of_heatable (atom := .apply "AZero" []) rfl).trans rfl
    omega

/-- **Enclosing an ambient in a world is silent.** -/
theorem enclose_silent {publicNames : Finset String} {a : Pattern} {σ : State} (related : Related publicNames a σ)
    {context : Context Pattern} {boundary atoms : List Pattern} {worlds : List (World Pattern)} {name content : Pattern}
    (position : Arranged σ context (.mk boundary (.apply "AAmb" [name, content] :: atoms) worlds)) :
    Related publicNames a (context.fill (.mk boundary atoms (.mk [name] [content] [] :: worlds)), σ.2) ∧
      potential (context.fill (.mk boundary atoms (.mk [name] [content] [] :: worlds)), σ.2) < potential σ := by
  refine ⟨silent related position rfl (fun every => ?_) (fun names typed => ?_),
    potential_lt position.atoms_perm rfl ?_⟩
  · obtain ⟨contentSound, nameSound⟩ := (every.atoms _ List.mem_cons_self).of_amb
    refine .mk (fun atom member => every.atoms atom (List.mem_cons_of_mem _ member)) (fun inside member => ?_)
      (fun inside member => ?_)
    · rcases List.mem_cons.mp member with rfl | inWorlds
      · exact nameSound
      · exact every.named inside inWorlds
    · rcases List.mem_cons.mp member with rfl | inWorlds
      · exact .mk (fun atom member => by rw [List.mem_singleton.mp member]; exact contentSound)
          (fun _ member => absurd member List.not_mem_nil) (fun _ member => absurd member List.not_mem_nil)
      · exact every.inner inside inWorlds
  · have closed := typed.close names
    simp only [World.map_mk, List.map_cons, List.map_nil, closeNamesAt_apply] at closed ⊢
    exact enclose_equiv closed
  · simp only [allAtoms, allAtoms.allAtomsList, List.map_cons, List.map_append, List.map_nil, List.sum_cons,
      List.sum_append, List.sum_nil, List.append_nil]
    have amb : heatWeight (.apply "AAmb" [name, content]) = size name + size content + 1 := by
      rw [heatWeight_of_heatable (atom := .apply "AAmb" [name, content]) (by cases name <;> rfl)]
      simp [size, sizeList]
    have le := heatWeight_le content
    omega

/-! ## Reactions -/

/-- **Opening a world is a source step.** -/
theorem open_observed {publicNames : Finset String} {a : Pattern} {σ : State} (related : Related publicNames a σ)
    {context : Context Pattern} {boundary atomsRest atoms : List Pattern} {worlds worldsRest : List (World Pattern)}
    {name process : Pattern}
    (position : Arranged σ context
      (.mk boundary (.apply "AOpen" [name, process] :: atomsRest) (.mk [name] atoms worlds :: worldsRest))) :
    ∃ b, SourceStep a b ∧
      Related publicNames b (context.fill (.mk boundary (process :: atoms ++ atomsRest) (worlds ++ worldsRest)), σ.2) := by
  refine observed related position rfl (fun every => ?_) (fun names typed => ?_)
  · have opened := every.inner _ List.mem_cons_self
    have processSound := (every.atoms _ List.mem_cons_self).of_prefix (by simp)
    refine .mk (fun atom member => ?_) (fun inside member => ?_) (fun inside member => ?_)
    · rcases List.mem_cons.mp member with rfl | member
      · exact processSound
      · rcases List.mem_append.mp member with inAtoms | inRest
        · exact opened.atoms atom inAtoms
        · exact every.atoms atom (List.mem_cons_of_mem _ inRest)
    · rcases List.mem_append.mp member with inWorlds | inRest
      · exact opened.named inside inWorlds
      · exact every.named inside (List.mem_cons_of_mem _ inRest)
    · rcases List.mem_append.mp member with inWorlds | inRest
      · exact opened.inner inside inWorlds
      · exact every.inner inside (List.mem_cons_of_mem _ inRest)
  · have closed := typed.close names
    simp only [World.map_mk, List.map_cons, List.map_nil, List.map_append, closeNamesAt_apply] at closed ⊢
    exact open_step closed

/-- **A world entering a world beside it is a source step.** -/
theorem enter_observed {publicNames : Finset String} {a : Pattern} {σ : State} (related : Related publicNames a σ)
    {context : Context Pattern} {boundary atomsRest atoms targetAtoms : List Pattern}
    {worlds targetWorlds worldsRest : List (World Pattern)} {name target process : Pattern}
    (position : Arranged σ context (.mk boundary atomsRest (.mk [name] (.apply "AIn" [target, process] :: atoms) worlds ::
      .mk [target] targetAtoms targetWorlds :: worldsRest))) :
    ∃ b, SourceStep a b ∧ Related publicNames b (context.fill (.mk boundary atomsRest
      (.mk [target] targetAtoms (.mk [name] (process :: atoms) worlds :: targetWorlds) :: worldsRest)), σ.2) := by
  refine observed related position rfl (fun every => ?_) (fun names typed => ?_)
  · have mover := every.inner _ List.mem_cons_self
    have moverNamed := every.named _ List.mem_cons_self
    have host := every.inner _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hostNamed := every.named _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have processSound := (mover.atoms _ List.mem_cons_self).of_prefix (by simp)
    have moved : World.Every (AtomSound publicNames σ.2) (BoundarySound publicNames σ.2)
        (.mk [name] (process :: atoms) worlds) :=
      .mk (fun atom member => by
          rcases List.mem_cons.mp member with rfl | inAtoms
          · exact processSound
          · exact mover.atoms atom (List.mem_cons_of_mem _ inAtoms)) mover.named mover.inner
    have entered : World.Every (AtomSound publicNames σ.2) (BoundarySound publicNames σ.2)
        (.mk [target] targetAtoms (.mk [name] (process :: atoms) worlds :: targetWorlds)) :=
      .mk host.atoms
        (fun inside member => by
          rcases List.mem_cons.mp member with rfl | inWorlds
          · exact moverNamed
          · exact host.named inside inWorlds)
        (fun inside member => by
          rcases List.mem_cons.mp member with rfl | inWorlds
          · exact moved
          · exact host.inner inside inWorlds)
    refine .mk every.atoms (fun inside member => ?_) (fun inside member => ?_)
    · rcases List.mem_cons.mp member with rfl | inRest
      · exact hostNamed
      · exact every.named inside (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inRest))
    · rcases List.mem_cons.mp member with rfl | inRest
      · exact entered
      · exact every.inner inside (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inRest))
  · have closed := typed.close names
    simp only [World.map_mk, List.map_cons, List.map_nil, closeNamesAt_apply] at closed ⊢
    exact enter_step closed

/-- **A world leaving the world around it is a source step.** -/
theorem exit_observed {publicNames : Finset String} {a : Pattern} {σ : State} (related : Related publicNames a σ)
    {context : Context Pattern} {boundary atomsRest atoms parentAtoms : List Pattern}
    {worlds parentWorlds worldsRest : List (World Pattern)} {name parent process : Pattern}
    (position : Arranged σ context (.mk boundary atomsRest (.mk [parent] parentAtoms
      (.mk [name] (.apply "AOut" [parent, process] :: atoms) worlds :: parentWorlds) :: worldsRest))) :
    ∃ b, SourceStep a b ∧ Related publicNames b (context.fill (.mk boundary atomsRest
      (.mk [name] (process :: atoms) worlds :: .mk [parent] parentAtoms parentWorlds :: worldsRest)), σ.2) := by
  refine observed related position rfl (fun every => ?_) (fun names typed => ?_)
  · have host := every.inner _ List.mem_cons_self
    have hostNamed := every.named _ List.mem_cons_self
    have mover := host.inner _ List.mem_cons_self
    have moverNamed := host.named _ List.mem_cons_self
    have processSound := (mover.atoms _ List.mem_cons_self).of_prefix (by simp)
    have moved : World.Every (AtomSound publicNames σ.2) (BoundarySound publicNames σ.2)
        (.mk [name] (process :: atoms) worlds) :=
      .mk (fun atom member => by
          rcases List.mem_cons.mp member with rfl | inAtoms
          · exact processSound
          · exact mover.atoms atom (List.mem_cons_of_mem _ inAtoms)) mover.named mover.inner
    have left : World.Every (AtomSound publicNames σ.2) (BoundarySound publicNames σ.2)
        (.mk [parent] parentAtoms parentWorlds) :=
      .mk host.atoms (fun inside member => host.named inside (List.mem_cons_of_mem _ member))
        (fun inside member => host.inner inside (List.mem_cons_of_mem _ member))
    refine .mk every.atoms (fun inside member => ?_) (fun inside member => ?_)
    · rcases List.mem_cons.mp member with rfl | member
      · exact moverNamed
      · rcases List.mem_cons.mp member with rfl | inRest
        · exact hostNamed
        · exact every.named inside (List.mem_cons_of_mem _ inRest)
    · rcases List.mem_cons.mp member with rfl | member
      · exact moved
      · rcases List.mem_cons.mp member with rfl | inRest
        · exact left
        · exact every.inner inside (List.mem_cons_of_mem _ inRest)
  · have closed := typed.close names
    simp only [World.map_mk, List.map_cons, List.map_nil, closeNamesAt_apply] at closed ⊢
    exact exit_step closed

/-! ## Issuing a name -/

/-- **Closing a closed pattern without the issued name**, the issued name innermost, lifts its closing without it. -/
theorem close_issue {names : List String} {name : String} {pattern : Pattern}
    (closed : pattern.isWellScopedAt 0 = true) (absent : name ∉ freeVars pattern) :
    closeNamesAt 0 (names ++ [name]) pattern = liftBVars 0 1 (closeNamesAt 0 names pattern) := by
  rw [closeNamesAt_append, liftBVars_closeNamesAt, liftBVars_eq_self_of_isWellScopedAt closed]
  simp only [closeNamesAt, List.length_cons, List.length_nil, Nat.zero_add]
  rw [closeFVar_of_not_mem name pattern 0 absent]

/-- **Closing the issued name in its opened body** closes the body under the restriction. -/
theorem close_issued {names : List String} {name : String} {body : Pattern} (inScope : body.isWellScopedAt 1 = true)
    (absent : name ∉ freeVars body) :
    closeNamesAt 0 (names ++ [name]) (instantiateBVar (.fvar name) body) = closeNamesAt 1 names body := by
  rw [closeNamesAt_append]
  simp only [closeNamesAt, List.length_cons, List.length_nil, Nat.zero_add]
  rw [instantiateBVar_eq_openBVar_of_isWellScoped inScope rfl, close_open_id 0 name body absent]

/-- Closing names in a restriction closes them in its body. -/
theorem close_nu (names : List String) (binder : Option String) (body : Pattern) :
    closeNamesAt 0 names (.apply "ANu" [.lambda binder body]) =
      .apply "ANu" [.lambda binder (closeNamesAt 1 names body)] := by
  rw [closeNamesAt_apply, List.map_cons, List.map_nil, closeNamesAt_lambda, Nat.zero_add]

/-- **A restriction among a world's atoms extrudes around the world**, the rest of the world lifted past it. -/
theorem nu_extrude {bound : List TypeExpr} {boundary atoms : List Pattern} {worlds : List (World Pattern)}
    {binder : Option String} {body : Pattern}
    (typed : Typed bound (.mk boundary (.apply "ANu" [.lambda binder body] :: atoms) worlds)) :
    ProcEquiv ambientCoreCalc ambientBlock nameContext bound
      (toProcess (.mk boundary (.apply "ANu" [.lambda binder body] :: atoms) worlds))
      (.apply "ANu" [.lambda none (toProcess (.mk (boundary.map (liftBVars 0 1)) (body :: atoms.map (liftBVars 0 1))
        (worlds.map (World.map (liftBVars 0 1)))))]) := by
  have members := members_typed typed
  have bodyTyped := nu_inv (typed.atoms _ List.mem_cons_self)
  have extruded := extrusion_equivalent (language := ambientCoreCalc) (block := ambientBlock) bodyTyped
    (others := atoms ++ worlds.map ambientOf) (fun element member => members element (List.mem_cons_of_mem _ member))
    binder
  have lifted : (atoms ++ worlds.map ambientOf).map (liftBVars 0 1) =
      atoms.map (liftBVars 0 1) ++ (worlds.map (World.map (liftBVars 0 1))).map ambientOf := by
    rw [List.map_append, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun world _ => (ambientOf_lift 0 1 world).symm
  rw [lifted] at extruded
  rw [toProcess_mk, toProcess_mk, List.cons_append, List.cons_append]
  exact extruded

/-- **Issuing a name is silent**: the restriction taken apart extrudes through the worlds around it, and the issued
name is restricted innermost. -/
theorem issue_silent {publicNames : Finset String} {a : Pattern} {σ : State} (related : Related publicNames a σ)
    {context : Context Pattern} {boundary atoms : List Pattern} {worlds : List (World Pattern)}
    {binder : Option String} {body : Pattern} {name : String} (notPublic : name ∉ publicNames)
    (notIssued : name ∉ σ.2)
    (position : Arranged σ context (.mk boundary (.apply "ANu" [.lambda binder body] :: atoms) worlds)) :
    Related publicNames a
        (context.fill (.mk boundary (instantiateBVar (.fvar name) body :: atoms) worlds), issue σ.2 [name]) ∧
      potential (context.fill (.mk boundary (instantiateBVar (.fvar name) body :: atoms) worlds), issue σ.2 [name]) <
        potential σ := by
  have sound := related.sound
  have filled := position.sound_every sound
  have nuSound := (World.Every.at_fill context filled).atoms _ List.mem_cons_self
  have bodyTyped := nu_inv nuSound.1.1
  have issuedMembers : ∀ other, other ∈ issue σ.2 [name] ↔ other ∈ σ.2 ∨ other = name := by
    intro other
    simp only [issue, Set.mem_union, Set.mem_ofPred_eq, List.mem_singleton]
  have more : σ.2 ⊆ issue σ.2 [name] := fun other member => (issuedMembers other).mpr (.inl member)
  have fresh : name ∈ issue σ.2 [name] := (issuedMembers name).mpr (.inr rfl)
  have unknown : ∀ pattern, name ∈ freeVars pattern → (∀ other ∈ freeVars pattern, other ∈ publicNames ∨ other ∈ σ.2) →
      False := fun pattern inside known =>
    (known name inside).elim notPublic notIssued
  -- the state after issuing is sound
  have sound' : Sound publicNames
      (context.fill (.mk boundary (instantiateBVar (.fvar name) body :: atoms) worlds), issue σ.2 [name]) := by
    refine sound_replace sound position more (fun other member => ?_) rfl (fun every => ?_)
    · rcases (issuedMembers other).mp member with old | rfl
      · exact sound.issuedHidden other old
      · exact notPublic
    · refine .mk (fun atom member => ?_) every.named every.inner
      rcases List.mem_cons.mp member with rfl | inAtoms
      · exact (every.atoms _ List.mem_cons_self).of_nu subset_rfl fresh
      · exact every.atoms atom (List.mem_cons_of_mem _ inAtoms)
  refine ⟨⟨sound', ?_⟩, potential_lt position.atoms_perm rfl ?_⟩
  · obtain ⟨names, distinct, members, shown⟩ := related.shows
    have nameAbsent : name ∉ names := fun inNames => notIssued ((members name).mp inNames)
    refine ⟨names ++ [name], List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨nameAbsent, distinct⟩),
      fun other => by rw [List.mem_append, List.mem_singleton, members, issuedMembers], ?_⟩
    rw [← shown]
    -- every pattern of the arranged state is closed and does not hold the issued name
    have agreeEvery : World.Every
        (fun atom => closeNamesAt 0 (names ++ [name]) atom = (liftBVars 0 1 ∘ closeNamesAt 0 names) atom)
        (fun boundary => ∀ atom ∈ boundary,
          closeNamesAt 0 (names ++ [name]) atom = (liftBVars 0 1 ∘ closeNamesAt 0 names) atom)
        (context.fill (.mk boundary (.apply "ANu" [.lambda binder body] :: atoms) worlds)) := by
      refine filled.mono (fun atom atomSound => close_issue (by simpa using atomSound.1.1.isWellScopedAt)
        fun inside => unknown atom inside atomSound.2.2) (fun names' boundarySound atom member => ?_)
      obtain ⟨other, rfl, known⟩ := boundarySound
      rw [List.mem_singleton.mp member]
      exact close_issue rfl fun inside => by
        simp only [freeVars, List.mem_singleton] at inside
        subst inside
        exact known.elim notPublic notIssued
    have rootAgree : ∀ atom ∈ (context.fill (.mk boundary (.apply "ANu" [.lambda binder body] :: atoms) worlds)).boundary,
        closeNamesAt 0 (names ++ [name]) atom = (liftBVars 0 1 ∘ closeNamesAt 0 names) atom := by
      rw [position.root_unnamed sound]
      exact fun _ member => absurd member List.not_mem_nil
    have contextAgree := Context.map_congr context rootAgree agreeEvery
    have arrangedMaps := (World.Every.map_eq (World.Every.at_fill context agreeEvery)
      (World.Every.root_at_fill context agreeEvery rootAgree)).trans
      (World.map_comp (closeNamesAt 0 names) (liftBVars 0 1) _).symm
    simp only [World.map_mk, List.map_cons, World.mk.injEq, List.cons.injEq] at arrangedMaps
    obtain ⟨boundaryAgree, ⟨-, atomsAgree⟩, worldsAgree⟩ := arrangedMaps
    have bodyScoped : body.isWellScopedAt 1 = true := by simpa using bodyTyped.isWellScopedAt
    have bodyAbsent : name ∉ freeVars body := fun inside =>
      unknown _ (by simpa [freeVars] using inside) nuSound.2.2
    -- the restriction extrudes through the worlds around it
    have arrangedTyped := (typed_of_every (World.Every.at_fill context filled)).close names
    simp only [World.map_mk, List.map_cons, close_nu] at arrangedTyped
    have extruded := nu_extrude arrangedTyped
    have opened : World.map (closeNamesAt 0 (names ++ [name]))
        (.mk boundary (instantiateBVar (.fvar name) body :: atoms) worlds) =
        .mk ((boundary.map (closeNamesAt 0 names)).map (liftBVars 0 1))
          (closeNamesAt 1 names body :: (atoms.map (closeNamesAt 0 names)).map (liftBVars 0 1))
          ((worlds.map (World.map (closeNamesAt 0 names))).map (World.map (liftBVars 0 1))) := by
      rw [World.map_mk, List.map_cons, close_issued bodyScoped bodyAbsent, boundaryAgree, atomsAgree, worldsAgree]
    rw [← opened] at extruded
    have leftForm : (context.fill (.mk boundary (.apply "ANu" [.lambda binder body] :: atoms) worlds)).map
        (closeNamesAt 0 names) = (context.map (closeNamesAt 0 names)).fill (.mk (boundary.map (closeNamesAt 0 names))
          (.apply "ANu" [.lambda binder (closeNamesAt 1 names body)] :: atoms.map (closeNamesAt 0 names))
          (worlds.map (World.map (closeNamesAt 0 names)))) := by
      rw [Context.fill_map, World.map_mk, List.map_cons, close_nu]
    have filledTyped := (typed_of_every filled).close names
    rw [leftForm] at filledTyped
    have around := fill_extrude (context.map (closeNamesAt 0 names)) filledTyped (by exact boundaryAgree) extruded
    rw [← leftForm, Context.map_comp, ← contextAgree, ← Context.fill_map] at around
    have toArranged := readback_congr (position.process ((typed_of_every (sound_iff.mp sound).2.1).close names))
    have toIssued : ProcEquiv ambientCoreCalc ambientBlock nameContext []
        (readback names (context.fill (.mk boundary (.apply "ANu" [.lambda binder body] :: atoms) worlds)))
        (readback (names ++ [name]) (context.fill (.mk boundary (instantiateBVar (.fvar name) body :: atoms) worlds))) := by
      rw [readback_closed, readback_closed, List.length_append, List.length_singleton, ← restricts_add names.length 1]
      exact restricts_congr names.length (by rw [List.append_nil]; exact around)
    have before := readback_facts names (facts_of_every (sound_iff.mp sound).2.1).1
      (facts_of_every (sound_iff.mp sound).2.1).2
    have after := readback_facts (names ++ [name]) (facts_of_every (sound_iff.mp sound').2.1).1
      (facts_of_every (sound_iff.mp sound').2.1).2
    exact (canonA_eq_iff nameContext_names after.1 after.2 before.1 before.2).mpr
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ toArranged toIssued))
  · simp only [allAtoms, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
    have nu : heatWeight (.apply "ANu" [.lambda binder body]) = size body + 2 := by
      rw [heatWeight_of_heatable (atom := .apply "ANu" [.lambda binder body]) rfl]
      simp [size, sizeList]
    have opened : heatWeight (instantiateBVar (.fvar name) body) ≤ size body :=
      (heatWeight_le _).trans (size_instantiateBVarAt_fvar name body 0).le
    omega

/-! ## Every firing is heating or a source step -/

/-- **Every firing of the store is heating or a source step.** A firing that splits a bag, clears inaction, issues a
name or encloses an ambient keeps the reading and lowers the potential; a firing that opens, enters or exits is a
source step to the new reading. -/
theorem readStep {publicNames : Finset String} {a : Pattern} {σ σ' : State} (related : Related publicNames a σ)
    (stepped : Step (AmbientRule publicNames) σ σ') :
    (Related publicNames a σ' ∧ potential σ' < potential σ) ∨ ∃ b, SourceStep a b ∧ Related publicNames b σ' := by
  obtain ⟨world', issued'⟩ := σ'
  obtain ⟨fresh, fires, ledger⟩ := stepped
  dsimp only at fires ledger
  subst ledger
  obtain ⟨context, inner, inner', holds, rfl, fire⟩ := fires_iff_position.mp fires
  have unissued := fire.unissued
  obtain ⟨rule, boundaryRest, atomsRest, worldsRest, admitted, same, rfl⟩ := Fire.arranged fire
  rcases admitted with ⟨elements, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨binder, body, name, notPublic, rfl, rfl⟩ |
    ⟨name, content, rfl, rfl⟩ | ⟨name, process, atoms, worlds, rfl, rfl⟩ |
    ⟨name, target, process, atoms, targetAtoms, worlds, targetWorlds, rfl, rfl⟩ |
    ⟨name, parent, process, atoms, parentAtoms, worlds, parentWorlds, rfl, rfl⟩
  all_goals simp only [List.nil_append, List.append_nil, List.cons_append, issue_nil] at same ⊢
  · exact .inl (split_silent related ⟨inner, holds, same⟩)
  · exact .inl (clear_silent related ⟨inner, holds, same⟩)
  · exact .inl (issue_silent related notPublic (unissued name (List.mem_singleton_self name)) ⟨inner, holds, same⟩)
  · exact .inl (enclose_silent related ⟨inner, holds, same⟩)
  · exact .inr (open_observed related ⟨inner, holds, same⟩)
  · exact .inr (enter_observed related ⟨inner, holds, same⟩)
  · exact .inr (exit_observed related ⟨inner, holds, same⟩)

end Ambients

end Mettapedia.GSLT.Compilation.Hosting.Nested
