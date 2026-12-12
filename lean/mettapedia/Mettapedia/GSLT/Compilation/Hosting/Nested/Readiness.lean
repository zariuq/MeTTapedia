module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients

/-!
# Readiness after nested opens

The source is `a[open b.0 | b[k[in m.0]]] | open a.0 | m[]`. Opening `a` and then `b` leaves `k` beside `m`, and the
next reaction is `k` entering `m`.

* **On nested worlds the entry is the next firing** (`worlds_open_open_enter`). Opening `a`, opening `b` and the entry
  are three firings in a row: an open moves the opened world's atoms and worlds into its parent.
* **On the flat store of located atoms the entry waits** (`located_opens`, `located_entry_waits`,
  `located_migrate_migrate_enter`). The two opens fire there as well, and each leaves an opened marker. The marker of
  `k` stays at the location of `b`, and the marker of `m` is at the root. From any state holding only these atoms, no
  two firings put `k` inside `m`. An atom leaves an opened location only by migrating, one atom and one opened
  location per firing. Migrating `b`'s opened marker, then `k`'s marker, and then the entry takes three firings, the
  fewest possible.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested.Readiness

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Substitution (closeFVar instantiateBVar instantiateBVarAt liftBVars liftBVars_zero)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting (RuleInstance)
open Mettapedia.Languages.ProcessCalculi.Ambient.Steps (LocRedex)
open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (placeAt)
open Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients (AmbientRule)

/-! ## Nested worlds -/

/-- The inert process. -/
def zero : Pattern := .apply "AZero" []

/-- `open n.0`. -/
def openCap (name : String) : Pattern := .apply "AOpen" [.fvar name, zero]

/-- `in n.0`. -/
def inCap (name : String) : Pattern := .apply "AIn" [.fvar name, zero]

/-- `k[in m.0]`. -/
def kWorld : World Pattern := .mk [.fvar "k"] [inCap "m"] []

/-- `m[]`. -/
def mWorld : World Pattern := .mk [.fvar "m"] [] []

/-- `b[k[in m.0]]`. -/
def bWorld : World Pattern := .mk [.fvar "b"] [] [kWorld]

/-- `a[open b.0 | b[k[in m.0]]]`. -/
def aWorld : World Pattern := .mk [.fvar "a"] [openCap "b"] [bWorld]

/-- `a[open b.0 | b[k[in m.0]]] | open a.0 | m[]`, heated. -/
def start : World Pattern := .mk [] [openCap "a"] [aWorld, mWorld]

/-- After opening `a`. -/
def afterA : World Pattern := .mk [] [zero, openCap "b"] [bWorld, mWorld]

/-- After opening `b`: `k` is beside `m`. -/
def afterB : World Pattern := .mk [] [zero, zero] [kWorld, mWorld]

/-- After `k` enters `m`. -/
def entered : World Pattern := .mk [] [zero, zero] [.mk [.fvar "m"] [] [.mk [.fvar "k"] [zero] []]]

/-- **Opening `a`, opening `b` and the entry are three firings in a row.** -/
theorem worlds_open_open_enter (publicNames : Finset String) (issued : Set String) :
    Fires (AmbientRule publicNames) issued start afterA [] ∧ Fires (AmbientRule publicNames) issued afterA afterB [] ∧
      Fires (AmbientRule publicNames) issued afterB entered [] := by
  refine ⟨.here ?_, .here ?_, .here ?_⟩
  · exact Fire.mk (rule := { take := [.apply "AOpen" [.fvar "a", zero]]
                             takeWorlds := [.mk [.fvar "a"] [openCap "b"] [bWorld]]
                             make := zero :: [openCap "b"]
                             makeWorlds := [bWorld] })
      (boundaryRest := []) (atomsRest := []) (taken := [aWorld]) (worldsRest := [mWorld])
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl⟩))))) List.nodup_nil
      (fun _ none => absurd none List.not_mem_nil) (.refl _) (.refl _) (.refl _) (.cons (World.Equiv.refl _) .nil)
  · exact Fire.mk (rule := { take := [.apply "AOpen" [.fvar "b", zero]]
                             takeWorlds := [.mk [.fvar "b"] [] [kWorld]]
                             make := [zero]
                             makeWorlds := [kWorld] })
      (boundaryRest := []) (atomsRest := [zero]) (taken := [bWorld]) (worldsRest := [mWorld])
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl⟩))))) List.nodup_nil
      (fun _ none => absurd none List.not_mem_nil) (.refl _) (.swap _ _ _) (.refl _)
      (.cons (World.Equiv.refl _) .nil)
  · exact Fire.mk (rule := { takeWorlds := [.mk [.fvar "k"] [.apply "AIn" [.fvar "m", zero]] [], .mk [.fvar "m"] [] []]
                             makeWorlds := [.mk [.fvar "m"] [] [.mk [.fvar "k"] [zero] []]] })
      (boundaryRest := []) (atomsRest := [zero, zero]) (taken := [kWorld, mWorld]) (worldsRest := [])
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, [], [], [], [], rfl, rfl⟩)))))) List.nodup_nil
      (fun _ none => absurd none List.not_mem_nil) (.refl _) (.refl _) (.refl _)
      (.cons (World.Equiv.refl _) (.cons (World.Equiv.refl _) .nil))

/-! ## The flat store of located atoms -/

/-- The inert located process. -/
def lzero : Pattern := .apply "LZero" []

/-- A located atom over names. -/
def at3 (label first second third : String) : Pattern := .apply label [.fvar first, .fvar second, .fvar third]

/-- `k`'s marker at `m`'s location: `k` inside `m`. -/
def kInsideM : Pattern := at3 "LAmb" "lm" "lk" "k"

/-- The heated source as located atoms: the root `root`, and the locations `la`, `lb`, `lk` and `lm` of `a`, `b`, `k`
and `m`. -/
def heated : List Pattern :=
  [.apply "LOpen" [.fvar "root", .fvar "a", lzero], at3 "LAmb" "root" "la" "a", .apply "LOpen" [.fvar "la", .fvar "b", lzero],
    at3 "LAmb" "la" "lb" "b", at3 "LAmb" "lb" "lk" "k", .apply "LIn" [.fvar "lk", .fvar "m", lzero],
    at3 "LAmb" "root" "lm" "m"]

/-- The atoms after opening `a` and `b`. -/
def opened : List Pattern :=
  [lzero, at3 "LOpened" "la" "lb" "b", lzero, at3 "LOpened" "root" "la" "a", at3 "LAmb" "lb" "lk" "k",
    .apply "LIn" [.fvar "lk", .fvar "m", lzero], at3 "LAmb" "root" "lm" "m"]

/-- The atoms after opening `a` and `b`, or after one firing more: the marker of the opened `b` may have migrated to
the root. -/
def openedOrMigrated : List Pattern := at3 "LOpened" "root" "lb" "b" :: opened

/-- The atoms beside both opens. -/
def besideBoth : List Pattern :=
  [at3 "LAmb" "lb" "lk" "k", .apply "LIn" [.fvar "lk", .fvar "m", lzero], at3 "LAmb" "root" "lm" "m"]

/-- The atoms beside the first open. -/
def besideFirst : List Pattern := .apply "LOpen" [.fvar "la", .fvar "b", lzero] :: at3 "LAmb" "la" "lb" "b" :: besideBoth

/-- The atoms beside the second open. -/
def besideSecond : List Pattern := lzero :: at3 "LOpened" "root" "la" "a" :: besideBoth

/-- **The two opens fire on the flat store too**, from the heated source to the atoms after both. -/
theorem located_opens (publicNames : Finset String) :
    NestedRule "root" publicNames
        (Ledger.rule [.apply "LOpen" [.fvar "root", .fvar "a", lzero], at3 "LAmb" "root" "la" "a"] []
          [lzero, at3 "LOpened" "root" "la" "a"]) [] ∧
      NestedRule "root" publicNames
        (Ledger.rule [.apply "LOpen" [.fvar "la", .fvar "b", lzero], at3 "LAmb" "la" "lb" "b"] []
          [lzero, at3 "LOpened" "la" "lb" "b"]) [] ∧
      heated = [.apply "LOpen" [.fvar "root", .fvar "a", lzero], at3 "LAmb" "root" "la" "a"] ++ besideFirst ∧
      ([lzero, at3 "LOpened" "root" "la" "a"] ++ besideFirst).Perm
        ([.apply "LOpen" [.fvar "la", .fvar "b", lzero], at3 "LAmb" "la" "lb" "b"] ++ besideSecond) ∧
      opened = [lzero, at3 "LOpened" "la" "lb" "b"] ++ besideSecond := by
  refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨.open (.fvar "root") (.fvar "la") (.fvar "a") lzero, rfl, rfl⟩))),
    Or.inr (Or.inr (Or.inr (Or.inl ⟨.open (.fvar "la") (.fvar "lb") (.fvar "b") lzero, rfl, rfl⟩))), rfl, ?_, rfl⟩
  exact (List.perm_append_comm (l₁ := [lzero, at3 "LOpened" "root" "la" "a"])
    (l₂ := [.apply "LOpen" [.fvar "la", .fvar "b", lzero], at3 "LAmb" "la" "lb" "b"])).append_right besideBoth

theorem relocate_fvar (source target name : String) :
    relocate source target (.fvar name) = .fvar (if name = source then target else name) := by
  unfold relocate
  by_cases same : name = source
  · subst same
    simp [closeFVar, instantiateBVar, instantiateBVarAt, liftBVars_zero]
  · simp [closeFVar, instantiateBVar, instantiateBVarAt, same]

theorem relocate_apply (source target label : String) (arguments : List Pattern) :
    relocate source target (.apply label arguments) = .apply label (arguments.map (relocate source target)) := by
  simp [relocate, closeFVar, instantiateBVar, instantiateBVarAt, List.map_map, Function.comp_def]

/-- **One firing after the opens, at most the marker of `b` has moved**: every rule instance taking and reading atoms
after the opens makes atoms of `openedOrMigrated`. -/
theorem opened_makes {publicNames : Finset String} {instance_ : RuleInstance Pattern} {fresh : List String}
    (admitted : NestedRule "root" publicNames instance_ fresh) (taken : ∀ atom ∈ instance_.take, atom ∈ opened)
    (read : ∀ atom ∈ instance_.read, atom ∈ opened) : ∀ atom ∈ instance_.produce, atom ∈ openedOrMigrated := by
  rcases admitted with ⟨elements, rfl, -⟩ | ⟨rfl, -⟩ | ⟨binder, body, name, -, rfl, -⟩ | ⟨redex, rfl, -⟩ |
    ⟨atom, location, place, name, live, placed, isLive, rfl, -⟩
  · have := taken _ (List.mem_singleton_self _)
    simp [opened, at3, lzero] at this
  · simp [Ledger.rule]
  · have := taken _ (List.mem_singleton_self _)
    simp [opened, at3, lzero] at this
  · cases redex with
    | move entering parent mover target moverName targetName continuation =>
        have capability := taken _ (List.mem_cons_self ..)
        have marker := taken _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        have kept := read _ (List.mem_singleton_self _)
        clear taken read
        cases entering <;>
          simp [opened, at3, lzero, LocRedex.capabilityPart, LocRedex.markerPart, LocRedex.capability,
            LocRedex.before] at capability marker kept
        simp_all
    | «open» place location name continuation =>
        have capability := taken _ (List.mem_cons_self ..)
        simp [opened, at3, lzero, LocRedex.capabilityPart] at capability
  · have openedMarker := read _ (List.mem_cons_self ..)
    simp [opened, at3, lzero] at openedMarker
    rcases openedMarker with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases isLive with ⟨absurdRoot, -⟩ | ⟨parent, name', rfl⟩
      · exact absurd absurdRoot (by decide)
      · have marker := read _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        simp [opened, at3, lzero] at marker
    · have source := taken _ (List.mem_singleton_self _)
      simp only [opened, List.mem_cons, List.not_mem_nil, or_false] at source
      simp only [Ledger.rule, List.mem_singleton]
      rintro _ rfl
      rcases source with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [openedOrMigrated, opened, at3, lzero, relocate_apply, relocate_fvar]
      simp [placeAt, Mettapedia.Languages.ProcessCalculi.Ambient.Decoding.placeOf,
        Mettapedia.Languages.ProcessCalculi.Ambient.Decoding.markers, at3] at placed

/-- **Two firings after the opens, `k` is not inside `m`**: no rule instance taking and reading atoms of
`openedOrMigrated` makes `k`'s marker at `m`'s location. -/
theorem migrated_never_enters {publicNames : Finset String} {instance_ : RuleInstance Pattern} {fresh : List String}
    (admitted : NestedRule "root" publicNames instance_ fresh)
    (taken : ∀ atom ∈ instance_.take, atom ∈ openedOrMigrated)
    (read : ∀ atom ∈ instance_.read, atom ∈ openedOrMigrated) : kInsideM ∉ instance_.produce := by
  rcases admitted with ⟨elements, rfl, -⟩ | ⟨rfl, -⟩ | ⟨binder, body, name, -, rfl, -⟩ | ⟨redex, rfl, -⟩ |
    ⟨atom, location, place, name, live, placed, isLive, rfl, -⟩
  · have := taken _ (List.mem_singleton_self _)
    simp [openedOrMigrated, opened, at3, lzero] at this
  · simp [Ledger.rule]
  · have := taken _ (List.mem_singleton_self _)
    simp [openedOrMigrated, opened, at3, lzero] at this
  · cases redex with
    | move entering parent mover target moverName targetName continuation =>
        have capability := taken _ (List.mem_cons_self ..)
        have marker := taken _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        have kept := read _ (List.mem_singleton_self _)
        clear taken read
        cases entering <;>
          simp [openedOrMigrated, opened, at3, lzero, LocRedex.capabilityPart, LocRedex.markerPart,
            LocRedex.capability, LocRedex.before] at capability marker kept
        simp_all
    | «open» place location name continuation =>
        have capability := taken _ (List.mem_cons_self ..)
        simp [openedOrMigrated, opened, at3, lzero, LocRedex.capabilityPart] at capability
  · have openedMarker := read _ (List.mem_cons_self ..)
    have source := taken _ (List.mem_singleton_self _)
    simp [openedOrMigrated, opened, at3, lzero] at openedMarker
    simp only [openedOrMigrated, opened, List.mem_cons, List.not_mem_nil, or_false] at source
    simp only [Ledger.rule, List.mem_singleton]
    rcases openedMarker with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases source with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [kInsideM, at3, lzero, relocate_apply, relocate_fvar]

/-- **Atoms through a firing**: when every rule instance taking and reading atoms of `X` makes atoms of `Y`, and `X`
is within `Y`, a firing from a state with atoms of `X` reaches a state with atoms of `Y`. -/
theorem within_after {root : String} {publicNames : Finset String} {X Y : Pattern → Prop}
    (makes : ∀ instance_ fresh, NestedRule root publicNames instance_ fresh → (∀ atom ∈ instance_.take, X atom) →
      (∀ atom ∈ instance_.read, X atom) → ∀ atom ∈ instance_.produce, Y atom)
    (within : ∀ atom, X atom → Y atom) {σ : Ledger.State Pattern String} (atoms : ∀ o ∈ σ.1.present, X o.1)
    {f : Ledger.Fir Pattern × List String} (admitted : (store root publicNames).Admits (s := σ) f) :
    ∀ o ∈ ((store root publicNames).result (s := σ) f admitted).1.present, Y o.1 := by
  intro o member
  rcases (Ledger.mem_present_after admitted).mp member with ⟨present, -⟩ | made
  · exact within _ (atoms o present)
  · have takenX : ∀ atom ∈ f.1.rule.take, X atom := by
      intro atom mem
      rw [← Ledger.taken_labels admitted] at mem
      obtain ⟨o', mem', rfl⟩ := List.mem_map.mp mem
      exact atoms o' (Ledger.taken_present admitted mem')
    have readX : ∀ atom ∈ f.1.rule.read, X atom := by
      intro atom mem
      rw [← Ledger.read_labels admitted] at mem
      obtain ⟨o', mem', rfl⟩ := List.mem_map.mp mem
      exact atoms o' (Ledger.read_present admitted mem')
    have produced : o.1 ∈ f.1.rule.produce := by
      rw [← Ledger.made_labels admitted]
      exact List.mem_map_of_mem made
    exact makes _ _ (Ledger.rules_of admitted) takenX readX _ produced

/-- **On the flat store the entry waits for migrations**: from a state holding only the atoms after the two opens, no
two firings put `k` inside `m`. -/
theorem located_entry_waits {publicNames : Finset String} {σ : Ledger.State Pattern String}
    (atoms : ∀ o ∈ σ.1.present, o.1 ∈ opened) {first : Ledger.Fir Pattern × List String}
    (firstAdmitted : (store "root" publicNames).Admits (s := σ) first) {second : Ledger.Fir Pattern × List String}
    (secondAdmitted : (store "root" publicNames).Admits (s := (store "root" publicNames).result (s := σ) first firstAdmitted)
      second) :
    ∀ o ∈ ((store "root" publicNames).result (s := _) second secondAdmitted).1.present, o.1 ≠ kInsideM := by
  have once := within_after (Y := (· ∈ openedOrMigrated))
    (fun _ _ admitted taken read => opened_makes admitted taken read)
    (fun _ member => List.mem_cons_of_mem _ member) atoms firstAdmitted
  refine within_after (X := (· ∈ openedOrMigrated)) (Y := (· ≠ kInsideM))
    (fun _ _ admitted taken read atom made same => migrated_never_enters admitted taken read (same ▸ made))
    (fun atom member same => ?_) once secondAdmitted
  subst same
  simp [openedOrMigrated, opened, kInsideM, at3, lzero] at member

/-- **Two migrations and then the entry**: on the flat store, `b`'s opened marker migrates to the root, then `k`'s
marker does, and then `k` enters `m`. Each is a rule instance of the store. -/
theorem located_migrate_migrate_enter (publicNames : Finset String) :
    NestedRule "root" publicNames
        (Ledger.rule [at3 "LOpened" "la" "lb" "b"] [at3 "LOpened" "root" "la" "a"] [at3 "LOpened" "root" "lb" "b"]) [] ∧
      NestedRule "root" publicNames
        (Ledger.rule [at3 "LAmb" "lb" "lk" "k"] [at3 "LOpened" "root" "lb" "b"] [at3 "LAmb" "root" "lk" "k"]) [] ∧
      NestedRule "root" publicNames
        (Ledger.rule [.apply "LIn" [.fvar "lk", .fvar "m", lzero], at3 "LAmb" "root" "lk" "k"]
          [at3 "LAmb" "root" "lm" "m"] [lzero, kInsideM]) [] := by
  refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨at3 "LOpened" "la" "lb" "b", "la", "root", .fvar "a", [], ?_, Or.inl ⟨rfl, rfl⟩,
      ?_, rfl⟩))),
    Or.inr (Or.inr (Or.inr (Or.inr ⟨at3 "LAmb" "lb" "lk" "k", "lb", "root", .fvar "b", [], ?_, Or.inl ⟨rfl, rfl⟩,
      ?_, rfl⟩))),
    Or.inr (Or.inr (Or.inr (Or.inl ⟨.move true (.fvar "root") (.fvar "lk") (.fvar "lm") (.fvar "k") (.fvar "m") lzero,
      rfl, rfl⟩)))⟩
  · simp [placeAt, Mettapedia.Languages.ProcessCalculi.Ambient.Decoding.placeOf,
      Mettapedia.Languages.ProcessCalculi.Ambient.Decoding.markers, at3]
  · simp [at3, relocate_apply, relocate_fvar]
  · simp [placeAt, Mettapedia.Languages.ProcessCalculi.Ambient.Decoding.placeOf,
      Mettapedia.Languages.ProcessCalculi.Ambient.Decoding.markers, at3]
  · simp [at3, relocate_apply, relocate_fvar]

#print axioms worlds_open_open_enter
#print axioms located_opens
#print axioms located_entry_waits
#print axioms located_migrate_migrate_enter

end Mettapedia.GSLT.Compilation.Hosting.Nested.Readiness
