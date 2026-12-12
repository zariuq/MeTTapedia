module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.Correspondence

/-!
# Mobile ambients on nested worlds, measured

The measures of `Hosting.Measures` on the hosting of mobile ambients with restriction on the store of nested worlds
(`Ambients.correspondence`). The source's states are patterns read through their canonical forms, so the measures are
stated over closed typed object processes (`Process`): a state holds a process when it is related to the process's
key.

* **Structural congruence costs no firing** (`absorbsEquations`): equivalent processes have one key, so a state that
  holds one holds the other.
* **Parallel composition is the union of the root worlds** (`parallelIsUnion`): the union of two states (`union`: the
  atoms and the worlds of the two roots side by side, and the two ledgers joined) holds the composition of the
  processes they hold when their ledgers are apart (`Composable`). A sound state holds only public names and names it
  issued, so a name one state issued is held by nothing of the other, and the two blocks of restrictions are one
  block (`readback_union`).
* **The ledgers must be apart** (`Controls.shared_ledger`): the states of `(νn)n[]` and `(νn)open n.0` both issued `n`,
  and in their union `open n.0` opens the world named `n` (`Controls.shared_opens`). But `(νn)n[] | (νn)open n.0` is
  stuck: it is also held by the union of the first state with the state of `(νm)open m.0`, in which nothing fires
  (`Controls.apart_stuck`). Two states that issued one name for two restrictions identify them.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars liftBVars liftBVars_eq_self_of_isWellScopedAt)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType isObjectPattern isObjectPatternList)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex ProcEquiv Members bag_typed bag_fill bag_pair_equivalent
  par_equivalent restricts_congr labels labelsList)
open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc coreSignature)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (ambientBlock prefix_typed)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (nameType procType bag_inv)
open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (canonA canonA_eq_iff)

/-! ## Closed processes -/

/-- **A closed ambient process**: a typed object process over names. -/
abbrev Process :=
  {process : Pattern // HasType ambientCoreCalc nameContext [] process procType ∧ isObjectPattern process = true}

/-- **The parallel composition of two closed processes**: the bag of the two. -/
def par (P Q : Process) : Process :=
  ⟨.collection .hashBag [P.1, Q.1] none,
    bag_typed (Members.cons P.2.1 (Members.cons Q.2.1 Members.nil) :
      Members ambientCoreCalc ambientBlock nameContext [] [P.1, Q.1]),
    by simp [isObjectPattern, isObjectPatternList, P.2.2, Q.2.2]⟩

/-! ## Structural congruence -/

/-- **Structural congruence costs no firing**: equivalent processes have one key, so a state that holds one holds the
other. -/
theorem absorbsEquations (publicNames : Finset String) :
    AbsorbsEquations (fun (P : Process) (σ : State) => Related publicNames (canonA P.1) σ)
      (fun P Q => ProcEquiv ambientCoreCalc ambientBlock nameContext [] P.1 Q.1) := by
  intro P Q σ equivalent related
  have same : canonA P.1 = canonA Q.1 :=
    (canonA_eq_iff nameContext_names P.2.1 P.2.2 Q.2.1 Q.2.2).mpr equivalent
  show Related publicNames (canonA Q.1) σ
  rw [← same]
  exact related

/-! ## Parallel composition -/

/-- **The union of two states**: the atoms and the worlds of the two roots side by side under an unnamed root, and the
two ledgers joined. -/
def union (σ τ : State) : State :=
  (.mk [] (σ.1.atoms ++ τ.1.atoms) (σ.1.worlds ++ τ.1.worlds), σ.2 ∪ τ.2)

/-- **Two states compose** when their ledgers are apart. -/
def Composable (σ τ : State) : Prop := Disjoint σ.2 τ.2

/-- **The union of two sound states is sound.** -/
theorem sound_union {publicNames : Finset String} {σ τ : State} (first : Sound publicNames σ)
    (second : Sound publicNames τ) : Sound publicNames (union σ τ) := by
  obtain ⟨-, everyFirst, hiddenFirst⟩ := sound_iff.mp first
  obtain ⟨-, everySecond, hiddenSecond⟩ := sound_iff.mp second
  obtain ⟨⟨_, atoms, worlds⟩, issued⟩ := σ
  obtain ⟨⟨_, atoms', worlds'⟩, issued'⟩ := τ
  have left := everyFirst.mono (fun _ sound => sound.mono (Set.subset_union_left (t := issued')))
    (fun _ sound => sound.mono (Set.subset_union_left (t := issued')))
  have right := everySecond.mono (fun _ sound => sound.mono (Set.subset_union_right (s := issued)))
    (fun _ sound => sound.mono (Set.subset_union_right (s := issued)))
  show Sound publicNames (.mk [] (atoms ++ atoms') (worlds ++ worlds'), issued ∪ issued')
  refine sound_iff.mpr ⟨rfl, .mk (fun atom member => ?_) (fun world member => ?_) (fun world member => ?_),
    fun name member => member.elim (hiddenFirst name) (hiddenSecond name)⟩
  · rcases List.mem_append.mp member with inFirst | inSecond
    · exact left.atoms atom inFirst
    · exact right.atoms atom inSecond
  · rcases List.mem_append.mp member with inFirst | inSecond
    · exact left.named world inFirst
    · exact right.named world inSecond
  · rcases List.mem_append.mp member with inFirst | inSecond
    · exact left.inner world inFirst
    · exact right.inner world inSecond

/-- **The read-back of a union** is the two read-backs side by side, when the ledgers are apart: a name one state
issued is held by nothing of the other, so the two blocks of restrictions are one block, the first state's names
outermost, and under them the two roots' processes are the union's. -/
theorem readback_union {publicNames : Finset String} {σ τ : State} (first : Sound publicNames σ)
    (second : Sound publicNames τ) (composable : Composable σ τ) {names names' : List String}
    (enumerates : ∀ name, name ∈ names ↔ name ∈ σ.2) (enumerates' : ∀ name, name ∈ names' ↔ name ∈ τ.2) :
    ProcEquiv ambientCoreCalc ambientBlock nameContext []
      (.collection .hashBag [readback names σ.1, readback names' τ.1] none)
      (readback (names ++ names') (union σ τ).1) := by
  obtain ⟨typed, -, held⟩ := toProcess_facts σ.1 first.typed first.named
  obtain ⟨typed', -, held'⟩ := toProcess_facts τ.1 second.typed second.named
  -- a name one state issued is held by nothing of the other
  have absent : ∀ name ∈ names', name ∉ freeVars (toProcess σ.1) := fun name inNames free =>
    (first.known name (held name free)).elim (second.issuedHidden name ((enumerates' name).mp inNames))
      fun issued => Set.disjoint_left.mp composable issued ((enumerates' name).mp inNames)
  have absent' : ∀ name ∈ names, name ∉ freeVars (toProcess τ.1) := fun name inNames free =>
    (second.known name (held' name free)).elim (first.issuedHidden name ((enumerates name).mp inNames))
      fun issued => Set.disjoint_left.mp composable ((enumerates name).mp inNames) issued
  have closedTyped := closeNamesAt_typed typed (fun _ => rfl) names
  have closedTyped' := closeNamesAt_typed typed' (fun _ => rfl) names'
  -- the first body read under the second block, the second body past the first block
  have lifted : liftBVars 0 names'.length (closeNamesAt 0 names (toProcess σ.1)) =
      closeNamesAt 0 (names ++ names') (toProcess σ.1) := by
    rw [liftBVars_closeNamesAt, liftBVars_eq_self_of_isWellScopedAt (by simpa using typed.isWellScopedAt),
      closeNamesAt_append, closeNamesAt_of_not_mem absent, Nat.zero_add]
  have lifted' : liftBVars names'.length names.length (closeNamesAt 0 names' (toProcess τ.1)) =
      closeNamesAt 0 (names ++ names') (toProcess τ.1) := by
    rw [liftBVars_eq_self_of_isWellScopedAt (by simpa using closedTyped'.isWellScopedAt), closeNamesAt_append,
      Nat.zero_add, closeNamesAt_of_not_mem fun name inNames free =>
        absent' name inNames (mem_freeVars_of_closeNamesAt free)]
  -- the two blocks are one block
  have joined := par_equivalent (language := ambientCoreCalc) (block := ambientBlock) (bound := [])
    (first := ⟨names.length, [closeNamesAt 0 names (toProcess σ.1)]⟩)
    (second := ⟨names'.length, [closeNamesAt 0 names' (toProcess τ.1)]⟩)
    (Members.cons (by rw [List.append_nil]; exact closedTyped) Members.nil)
    (Members.cons (by rw [List.append_nil]; exact closedTyped') Members.nil)
  have parIs : (Prenex.par ⟨names.length, [closeNamesAt 0 names (toProcess σ.1)]⟩
      ⟨names'.length, [closeNamesAt 0 names' (toProcess τ.1)]⟩).toPattern ambientBlock =
      Prenex.restricts ambientBlock (names ++ names').length (.collection .hashBag
        [closeNamesAt 0 (names ++ names') (toProcess σ.1), closeNamesAt 0 (names ++ names') (toProcess τ.1)] none) := by
    simp only [Prenex.toPattern, Prenex.par, List.map_cons, List.map_nil, List.singleton_append, lifted, lifted',
      List.length_append]
    rfl
  rw [parIs] at joined
  -- under the block, the two roots' processes are the union's
  have closedAll := closeNamesAt_typed typed (fun _ => rfl) (names ++ names')
  have closedAll' := closeNamesAt_typed typed' (fun _ => rfl) (names ++ names')
  obtain ⟨⟨boundary, atoms, worlds⟩, issued⟩ := σ
  obtain ⟨⟨boundary', atoms', worlds'⟩, issued'⟩ := τ
  simp only [toProcess_mk, closeNamesAt_collection] at closedAll closedAll'
  have members := bag_inv closedAll
  have members' := bag_inv closedAll'
  have inside : ProcEquiv ambientCoreCalc ambientBlock nameContext (List.replicate (names ++ names').length nameType)
      (.collection .hashBag [closeNamesAt 0 (names ++ names') (toProcess (.mk boundary atoms worlds)),
        closeNamesAt 0 (names ++ names') (toProcess (.mk boundary' atoms' worlds'))] none)
      (closeNamesAt 0 (names ++ names') (toProcess (.mk [] (atoms ++ atoms') (worlds ++ worlds')))) := by
    rw [toProcess_mk, toProcess_mk, toProcess_mk, closeNamesAt_collection, closeNamesAt_collection,
      closeNamesAt_collection]
    refine .trans _ _ _ (bag_pair_equivalent members members') (bag_reorder (members.append members') ?_)
    simp only [List.map_append]
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    abel
  exact .trans _ _ _ joined (restricts_congr _ (by rw [List.append_nil]; exact inside))

/-- **Parallel composition is the union of the root worlds**: the union of two states whose ledgers are apart, holding
`P` and `Q`, holds `P | Q`. -/
theorem parallelIsUnion (publicNames : Finset String) :
    ParallelIsUnion (fun (P : Process) (σ : State) => Related publicNames (canonA P.1) σ) par union Composable := by
  intro P Q σ τ relatedP relatedQ composable
  obtain ⟨names, distinct, enumerates, shown⟩ := relatedP.shows
  obtain ⟨names', distinct', enumerates', shown'⟩ := relatedQ.shows
  have sound := sound_union relatedP.sound relatedQ.sound
  have facts := readback_facts names relatedP.sound.typed relatedP.sound.named
  have facts' := readback_facts names' relatedQ.sound.typed relatedQ.sound.named
  have factsUnion := readback_facts (names ++ names') sound.typed sound.named
  have toFirst : ProcEquiv ambientCoreCalc ambientBlock nameContext [] P.1 (readback names σ.1) :=
    (canonA_eq_iff nameContext_names P.2.1 P.2.2 facts.1 facts.2).mp shown.symm
  have toSecond : ProcEquiv ambientCoreCalc ambientBlock nameContext [] Q.1 (readback names' τ.1) :=
    (canonA_eq_iff nameContext_names Q.2.1 Q.2.2 facts'.1 facts'.2).mp shown'.symm
  have stepFirst := bag_fill (language := ambientCoreCalc) (block := ambientBlock) (before := []) (after := [Q.1])
    (rest := none) Members.nil (Members.cons Q.2.1 Members.nil) toFirst
  have stepSecond := bag_fill (language := ambientCoreCalc) (block := ambientBlock) (before := [readback names σ.1])
    (after := []) (rest := none) (Members.cons facts.1 Members.nil) Members.nil toSecond
  simp only [List.nil_append, List.cons_append] at stepFirst stepSecond
  refine ⟨sound, names ++ names', ?_, fun name => ?_, ?_⟩
  · exact List.nodup_append.mpr ⟨distinct, distinct', fun name inFirst name' inSecond same =>
      Set.disjoint_left.mp composable ((enumerates name).mp inFirst) (same ▸ (enumerates' name').mp inSecond)⟩
  · exact List.mem_append.trans (or_congr (enumerates name) (enumerates' name))
  · refine (canonA_eq_iff nameContext_names factsUnion.1 factsUnion.2 (par P Q).2.1 (par P Q).2.2).mpr ?_
    exact .symm _ _ (.trans _ _ _ stepFirst (.trans _ _ _ stepSecond
      (readback_union relatedP.sound relatedQ.sound composable enumerates enumerates')))

/-! ## Controls -/

namespace Controls

variable {publicNames : Finset String} {n m : String}

/-- `open n.0`. -/
def opener (name : String) : Pattern := .apply "AOpen" [.fvar name, .apply "AZero" []]

/-- **The state of `(νn)n[]`**: an empty world named `n` at the root, and `n` issued. -/
def ambState (name : String) : State := (.mk [] [] [.mk [.fvar name] [] []], {name})

/-- **The state of `(νn)open n.0`**: the capability at the root, and `n` issued. -/
def openState (name : String) : State := (.mk [] [opener name] [], {name})

/-- **The state of `(νn)n[]` shows the process it reads back.** -/
theorem ambState_related (hidden : n ∉ publicNames) :
    Related publicNames (canonA (readback [n] (ambState n).1)) (ambState n) := by
  refine ⟨sound_iff.mpr ⟨rfl, .mk (fun _ member => absurd member List.not_mem_nil) (fun world member => ?_)
    (fun world member => ?_), fun name member => ?_⟩, [n], List.nodup_singleton n, fun name => ?_, rfl⟩
  · rw [List.mem_singleton.mp member]
    exact ⟨n, rfl, .inr (Set.mem_singleton n)⟩
  · rw [List.mem_singleton.mp member]
    exact .mk (fun _ member => absurd member List.not_mem_nil) (fun _ member => absurd member List.not_mem_nil)
      (fun _ member => absurd member List.not_mem_nil)
  · rw [Set.mem_singleton_iff.mp member]
    exact hidden
  · simp [ambState]

/-- **The state of `(νn)open n.0` shows the process it reads back.** -/
theorem openState_related (hidden : n ∉ publicNames) :
    Related publicNames (canonA (readback [n] (openState n).1)) (openState n) := by
  refine ⟨sound_iff.mpr ⟨rfl, .mk (fun atom member => ?_) (fun _ member => absurd member List.not_mem_nil)
    (fun _ member => absurd member List.not_mem_nil), fun name member => ?_⟩, [n], List.nodup_singleton n,
    fun name => ?_, rfl⟩
  · rw [List.mem_singleton.mp member]
    refine ⟨⟨prefix_typed (by simp) (.fvar rfl) coreSignature.unit_typed, by
      simp [opener, isObjectPattern, isObjectPatternList]⟩, by simp [opener, labels, labelsList],
      fun name free => .inr ?_⟩
    simpa [opener, openState, freeVars] using free
  · rw [Set.mem_singleton_iff.mp member]
    exact hidden
  · simp [openState]

/-- **`(νn)open n.0` reads back alike for every name.** -/
theorem readback_openState (name : String) :
    readback [name] (openState name).1 =
      .apply "ANu" [.lambda none (.collection .hashBag [.apply "AOpen" [.bvar 0, .apply "AZero" []]] none)] := by
  simp [readback, openState, opener, toProcess_mk, closeNamesAt, Mettapedia.OSLF.MeTTaIL.Substitution.closeFVar,
    Prenex.restricts]

/-- The union of the states of `(νn)n[]` and `(νn)open n.0` holds no atom heating takes apart. -/
theorem potential_shared (name : String) : potential (union (ambState name) (openState name)) = 0 := by
  simp [potential, union, ambState, openState, opener, allAtoms, allAtoms.allAtomsList, Heatable]

/-- **In the union of the states of `(νn)n[]` and `(νn)open n.0` the capability opens the world named `n`.** -/
theorem shared_opens (publicNames : Finset String) (name : String) :
    ∃ σ', Step (AmbientRule publicNames) (union (ambState name) (openState name)) σ' := by
  have fire := Fire.mk (Rules := AmbientRule publicNames) (issued := (union (ambState name) (openState name)).2)
    (rule := { take := [opener name], takeWorlds := [.mk [.fvar name] [] []], make := [.apply "AZero" []] })
    (boundary := []) (atoms := [opener name]) (worlds := [.mk [.fvar name] [] []]) (boundaryRest := [])
    (atomsRest := []) (taken := [.mk [.fvar name] [] []]) (worldsRest := [])
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.fvar name, .apply "AZero" [], [], [], rfl, rfl⟩))))) List.nodup_nil
    (fun _ none => absurd none List.not_mem_nil) (.refl []) (.refl _) (.refl _) (.cons (World.Equiv.refl _) .nil)
  exact ⟨(_, _), [], .here fire, rfl⟩

/-- **Every rule takes an atom or a world.** -/
theorem takes_something {rule : Rule Pattern} {fresh : List String} (admitted : AmbientRule publicNames rule fresh) :
    rule.take ≠ [] ∨ rule.takeWorlds ≠ [] := by
  rcases admitted with ⟨_, rfl, -⟩ | ⟨rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, rfl, -⟩ <;> simp

/-- **Nothing fires in a world that holds no atom and no world.** -/
theorem empty_stuck {issued : Set String} {boundary : List Pattern} {world' : World Pattern} {fresh : List String} :
    ¬ Fires (AmbientRule publicNames) issued (.mk boundary [] []) world' fresh := by
  intro fires
  cases fires with
  | here fire =>
      cases fire with
      | mk admitted _ _ _ inside among matched =>
          have atomsLength := inside.length_eq
          have worldsLength := among.length_eq
          have takenLength := matched.length_eq
          simp only [List.length_append, List.length_nil] at atomsLength worldsLength
          rcases takes_something admitted with taken | taken
          · exact taken (List.eq_nil_of_length_eq_zero (by omega))
          · exact taken (List.eq_nil_of_length_eq_zero (by omega))
  | inside _ among => exact absurd (List.Perm.nil_eq among) (List.cons_ne_nil _ _).symm

/-- **Nothing fires at `open m.0` beside an empty world named `n ≠ m`**: the capability opens only a world named `m`,
the world named `n` holds nothing, and one world is neither two worlds nor a world holding a world. -/
theorem root_stuck (different : n ≠ m) {issued : Set String} {world' : World Pattern} {fresh : List String} :
    ¬ Fires (AmbientRule publicNames) issued (.mk [] [opener m] [.mk [.fvar n] [] []]) world' fresh := by
  intro fires
  cases fires with
  | here fire =>
      cases fire with
      | @mk rule _ _ _ _ _ atomsRest taken worldsRest admitted _ _ _ inside among matched =>
          have takenIn : ∀ atom ∈ rule.take, atom = opener m := fun atom member =>
            List.mem_singleton.mp (inside.symm.subset (List.mem_append_left _ (List.mem_append_left _ member)))
          have worldsLength := among.length_eq
          have takenLength := matched.length_eq
          simp only [List.length_append, List.length_cons, List.length_nil] at worldsLength
          rcases admitted with ⟨_, rfl, -⟩ | ⟨rfl, -⟩ | ⟨_, _, _, -, rfl, -⟩ | ⟨_, _, rfl, -⟩ |
            ⟨name, process, atoms, worlds, rfl, -⟩ | ⟨_, _, _, _, _, _, _, rfl, -⟩ |
            ⟨name, parent, process, atoms, parentAtoms, worlds, parentWorlds, rfl, -⟩
          · exact absurd (takenIn _ List.mem_cons_self) (by simp [opener])
          · exact absurd (takenIn _ List.mem_cons_self) (by simp [opener])
          · exact absurd (takenIn _ List.mem_cons_self) (by simp [opener])
          · exact absurd (takenIn _ List.mem_cons_self) (by simp [opener])
          · -- opening: the world taken is the one named `n`, and the capability names `m`
            obtain ⟨rfl, -⟩ : name = .fvar m ∧ process = .apply "AZero" [] := by
              simpa [opener] using takenIn _ List.mem_cons_self
            obtain ⟨world, rest, same, restNil, rfl⟩ := List.forall₂_cons_right_iff.mp matched
            obtain rfl := List.forall₂_nil_right_iff.mp restNil
            have member : world ∈ [World.mk [.fvar n] [] []] :=
              among.symm.subset (List.mem_append_left _ List.mem_cons_self)
            rw [List.mem_singleton] at member
            subst member
            exact different (by simpa using same.boundary_perm)
          · -- entering: two worlds taken from one
            simp only [List.length_cons, List.length_nil] at takenLength
            omega
          · -- leaving: the world taken holds a world, and the world named `n` holds none
            obtain ⟨world, rest, same, restNil, rfl⟩ := List.forall₂_cons_right_iff.mp matched
            obtain rfl := List.forall₂_nil_right_iff.mp restNil
            have member : world ∈ [World.mk [.fvar n] [] []] :=
              among.symm.subset (List.mem_append_left _ List.mem_cons_self)
            rw [List.mem_singleton] at member
            subst member
            cases same with
            | mk _ _ worldsPerm related =>
                obtain rfl := List.Perm.nil_eq worldsPerm
                cases related
  | @inside inner _ _ _ _ _ _ innerFires among =>
      have member : inner ∈ [World.mk [.fvar n] [] []] := among.symm.subset List.mem_cons_self
      rw [List.mem_singleton] at member
      subst member
      exact empty_stuck innerFires

/-- **Nothing fires in the union of the states of `(νn)n[]` and `(νm)open m.0`**, for `n ≠ m`. -/
theorem apart_stuck (different : n ≠ m) (σ' : State) :
    ¬ (target publicNames).Step (union (ambState n) (openState m)) σ' := by
  rintro ⟨fresh, fires, -⟩
  exact root_stuck different fires

/-- **Control: composition needs the ledgers apart.** The states of `(νn)n[]` and `(νn)open n.0` both issued `n`, and in
their union `open n.0` opens the world named `n`. But `(νn)n[] | (νn)open n.0` is stuck: it is also held by the union
of the first state with the state of `(νm)open m.0`, in which nothing fires. Two states that issued one name for two
restrictions identify them. -/
theorem shared_ledger (nHidden : n ∉ publicNames) (mHidden : m ∉ publicNames) (different : n ≠ m) :
    ¬ ParallelIsUnion (fun (P : Process) (σ : State) => Related publicNames (canonA P.1) σ) par union
      (fun _ _ => True) := by
  intro parallel
  have amb := ambState_related nHidden
  have opens := openState_related nHidden
  have opens' : Related publicNames (canonA (readback [n] (openState n).1)) (openState m) := by
    have related := openState_related mHidden
    rwa [readback_openState, ← readback_openState n] at related
  let first : Process := ⟨_, readback_facts [n] amb.sound.typed amb.sound.named⟩
  let second : Process := ⟨_, readback_facts [n] opens.sound.typed opens.sound.named⟩
  -- the union that shares `n` opens the world named `n`: a source step
  have shared : Related publicNames (canonA (par first second).1) (union (ambState n) (openState n)) :=
    parallel amb opens trivial
  obtain ⟨σ', stepped⟩ := shared_opens publicNames n
  obtain ⟨b, sourceStep, -⟩ : ∃ b, SourceStep (canonA (par first second).1) b ∧ Related publicNames b σ' := by
    rcases readStep shared stepped with ⟨-, lower⟩ | observed
    · rw [potential_shared] at lower
      exact absurd lower (Nat.not_lt_zero _)
    · exact observed
  -- the union with the ledgers apart holds the same process, and nothing fires in it
  have apart : Related publicNames (canonA (par first second).1) (union (ambState n) (openState m)) :=
    parallelIsUnion publicNames amb opens' (Set.disjoint_singleton.mpr different)
  obtain ⟨σ₁, σ₂, path, step, -⟩ := forward apart sourceStep
  rcases path.cases_head with same | ⟨σ'', silent, -⟩
  · subst same
    exact apart_stuck different σ₂ step
  · exact apart_stuck different σ'' silent.1

/-- **The control at concrete names**: no name public, `n` and `m` issued. -/
theorem shared_ledger_at_names :
    ¬ ParallelIsUnion (fun (P : Process) (σ : State) => Related ∅ (canonA P.1) σ) par union (fun _ _ => True) :=
  shared_ledger (n := "n") (m := "m") (Finset.notMem_empty _) (Finset.notMem_empty _) (by decide)

end Controls

#print axioms absorbsEquations
#print axioms sound_union
#print axioms readback_union
#print axioms parallelIsUnion
#print axioms Controls.shared_opens
#print axioms Controls.apart_stuck
#print axioms Controls.shared_ledger
#print axioms Controls.shared_ledger_at_names

end Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients
