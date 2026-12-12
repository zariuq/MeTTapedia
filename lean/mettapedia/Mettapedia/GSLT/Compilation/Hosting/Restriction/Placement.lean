module

public import Mettapedia.GSLT.Compilation.Hosting.Ledger
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiNamedAdequacy

/-!
# Restriction as issued names: π on the ledger store

The named π-calculus (`PiCalculus.Process`, reduction modulo structural congruence, scope extrusion included) is
placed on the ledger store over ground atoms (`Ledger.store`): its atoms are processes, and its ledger issues names
under the issuing discipline (`NamesOnTheStep.Issues`).

* **A state of the store** (`State`) is a configuration whose atoms are processes, and the set of names it has issued.
  It reads back as the issued names restricted over its atoms in parallel (`readback`, `Shows`). The source reads a
  process as the canonical form of its translation in π's presentation (`key`), which structurally congruent
  processes share (`key_eq_of_congruent`).
* **Four rules** (`PiRule`): `communicate` takes an input atom and an output atom on one name and makes the
  continuation; `split` takes `P | Q` and makes `P` and `Q`; `clear` takes `0`; `issue` takes `(νx)P`, issues a name
  `n` that is not public, and makes `P{n/x}`. The ledger checks that `n` is new and that every name a firing writes
  is public or issued (`Ledger.disciplined`). The public names are fixed with the store; the ledger answers for the
  others (`hidden`).
* **A firing read back** (`readback_before`, `readback_after`, `potential_after`, `communicate_observed`,
  `heating_silent`): these hold for the ledger store over processes under any rules that include the firing, so π
  with replication reads its firings with them.
* **Heating is silent, communication is observed** (`readStep`): from a related state, `split`, `clear` and `issue`
  keep the state read back up to structural congruence and lower the unheated structure of the atoms (`heat`,
  `potential`); `communicate` is a reduction of the process read back. Scope extrusion and the exchange of
  restrictions are no firing at all: the ledger is a set, and an atom is read beside every other under every issued
  name.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Restriction

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
open Mettapedia.Languages.ProcessCalculi.PiCalculus (Process Name Congruent parList nuList nuList_append
  nuList_congruent parList_perm nuList_perm mem_freeNames_parList Reduces reduces_of_congruent reduces_nuList
  reduces_parLeft substitute_self)
open Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance (piToPattern)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.Compilation.Hosting.Ledger (Occ Fir naming rule Enumerates)

/-! ## π on the ledger store -/

/-- **The names of an atom the ledger answers for**: its free names that are not public. -/
def hidden (publicNames : Finset Name) (P : Process) : Set Name := {n | n ∈ P.freeNames ∧ n ∉ publicNames}

/-- **π's four rules**, with the names each issues: `communicate`, `split`, `clear`, and `issue`, whose name is not
public. -/
def PiRule (publicNames : Finset Name) (r : RuleInstance Process) (fresh : List Name) : Prop :=
  (∃ (x y z : Name) (R : Process), r = rule [.input x y R, .output x z] [] [R.substitute y z] ∧ fresh = []) ∨
    (∃ P Q : Process, r = rule [.par P Q] [] [P, Q] ∧ fresh = []) ∨
    (r = rule [.nil] [] [] ∧ fresh = []) ∨
    ∃ (x : Name) (P : Process) (n : Name), n ∉ publicNames ∧ r = rule [.nu x P] [] [P.substitute x n] ∧ fresh = [n]

/-- **The store**: the ledger store over processes, under π's rules. -/
abbrev store (publicNames : Finset Name) := Ledger.store (hidden publicNames) (PiRule publicNames)

/-- A state of the store: a configuration of atoms and the names it has issued. -/
abbrev State := Ledger.State Process Name

/-- **The store as a system**: its admitted firings. -/
abbrev target (publicNames : Finset Name) : GSLT := Ledger.target (hidden publicNames) (PiRule publicNames)

/-! ## Reading a state back -/

/-- **The process a store reads back as**: the issued names, restricted over the atoms in parallel. -/
def readback (names : List Name) (occurrences : List (Occ Process)) : Process :=
  nuList names (parList (occurrences.map Prod.fst))

/-- **A process as π's presentation reads it**: the canonical form of its translation. -/
def key (P : Process) : Pattern := Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiPrenexForms.canon (piToPattern P)

/-- **Structurally congruent processes have one key.** -/
theorem key_eq_of_congruent {P Q : Process} (congruent : Congruent P Q) : key P = key Q := by
  obtain ⟨derivation⟩ := congruent
  have first := Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiNamed.translation_process P
  have second := Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiNamed.translation_process Q
  unfold key Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiPrenexForms.canon
  rw [ite_eq_left first, ite_eq_left second]
  exact Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexForm.canonR_eq_of_structural derivation

/-- **A state shows a source state** when it reads back as a process with that key. -/
def Shows (a : Pattern) (σ : State) : Prop :=
  ∃ names occurrences, Enumerates σ names occurrences ∧ key (readback names occurrences) = a

theorem readback_congruent {σ : State} {names names' : List Name} {occurrences occurrences' : List (Occ Process)}
    (first : Enumerates σ names occurrences) (second : Enumerates σ names' occurrences') :
    Congruent (readback names occurrences) (readback names' occurrences') := by
  obtain ⟨namesPerm, occurrencesPerm⟩ := first.perm second
  exact (nuList_perm namesPerm _).trans (nuList_congruent names' (parList_perm (occurrencesPerm.map Prod.fst)))

/-- **A state shows at most one source state.** -/
theorem shows_unique {a b : Pattern} {σ : State} (first : Shows a σ) (second : Shows b σ) : a = b := by
  obtain ⟨names, occurrences, enumerates, rfl⟩ := first
  obtain ⟨names', occurrences', enumerates', rfl⟩ := second
  exact key_eq_of_congruent (readback_congruent enumerates enumerates')

/-- **π, read through its presentation**: a source state steps to the key of every reduct of every process with its
key. -/
def SourceStep (a b : Pattern) : Prop := ∃ P Q : Process, key P = a ∧ key Q = b ∧ Nonempty (P ⇝ Q)

/-- **The source system**: the named π-calculus, its processes read through their keys. -/
def source : GSLT := equalityGSLT Pattern SourceStep

/-! ## Atoms without replication, and their unheated structure -/

/-- Whether a process has no replicated input. -/
def replicationFree : Process → Bool
  | .nil => true
  | .par P Q => replicationFree P && replicationFree Q
  | .input _ _ P => replicationFree P
  | .output _ _ => true
  | .nu _ P => replicationFree P
  | .replicate _ _ _ => false

theorem replicationFree_renameFree (P : Process) (y z : Name) :
    replicationFree (P.renameFree y z) = replicationFree P := by
  induction P with
  | nil | output => rfl
  | par P Q ihP ihQ => simp only [Process.renameFree, replicationFree, ihP, ihQ]
  | replicate => simp only [Process.renameFree, replicationFree]
  | input x w P ih =>
      simp only [Process.renameFree, replicationFree]
      split_ifs <;> simp_all only
  | nu x P ih =>
      simp only [Process.renameFree, replicationFree]
      split_ifs <;> simp_all only

theorem replicationFree_substitute : (P : Process) → (y z : Name) →
    replicationFree (P.substitute y z) = replicationFree P
  | .nil, _, _ => by rw [Process.substitute]
  | .output _ _, _, _ => by rw [Process.substitute]; rfl
  | .par P Q, y, z => by
    rw [Process.substitute]
    simp only [replicationFree, replicationFree_substitute P y z, replicationFree_substitute Q y z]
  | .input x w P, y, z => by
    rw [Process.substitute]
    split_ifs <;> simp only [replicationFree, replicationFree_substitute (P.renameFree w (P.freshFor y z)) y z,
      replicationFree_substitute P y z, replicationFree_renameFree]
  | .nu x P, y, z => by
    rw [Process.substitute]
    split_ifs <;> simp only [replicationFree, replicationFree_substitute (P.renameFree x (P.freshFor y z)) y z,
      replicationFree_substitute P y z, replicationFree_renameFree]
  | .replicate x w P, y, z => by
    rw [Process.substitute]
    split_ifs <;> simp only [replicationFree]
termination_by P => P.nodeCount
decreasing_by all_goals (simp only [Process.nodeCount, Process.nodeCount_renameFree]; omega)

/-- **The unheated structure of an atom**: its parallel compositions, inactions and restrictions outside every
guard. -/
def heat : Process → ℕ
  | .nil => 1
  | .par P Q => heat P + heat Q + 1
  | .nu _ P => heat P + 1
  | .input _ _ _ => 0
  | .output _ _ => 0
  | .replicate _ _ _ => 0

theorem heat_renameFree (P : Process) (y z : Name) : heat (P.renameFree y z) = heat P := by
  induction P with
  | nil | output | input | replicate => rfl
  | par P Q ihP ihQ => simp only [Process.renameFree, heat, ihP, ihQ]
  | nu x P ih =>
      simp only [Process.renameFree, heat]
      split_ifs <;> simp_all only

theorem heat_substitute : (P : Process) → (y z : Name) → heat (P.substitute y z) = heat P
  | .nil, _, _ => by rw [Process.substitute]
  | .output _ _, _, _ => by rw [Process.substitute]; rfl
  | .par P Q, y, z => by
    rw [Process.substitute]
    simp only [heat, heat_substitute P y z, heat_substitute Q y z]
  | .input x w P, y, z => by
    rw [Process.substitute]
    split_ifs <;> simp only [heat]
  | .nu x P, y, z => by
    rw [Process.substitute]
    split_ifs <;> simp only [heat, heat_substitute (P.renameFree x (P.freshFor y z)) y z,
      heat_substitute P y z, heat_renameFree]
  | .replicate x w P, y, z => by
    rw [Process.substitute]
    split_ifs <;> simp only [heat]
termination_by P => P.nodeCount
decreasing_by all_goals (simp only [Process.nodeCount, Process.nodeCount_renameFree]; omega)

/-- **The potential of a state**: the unheated structure of its atoms. -/
def potential (σ : State) : ℕ := σ.1.present.fold (· + ·) 0 fun o => heat o.1

theorem potential_eq_sum (σ : State) : potential σ = ∑ o ∈ σ.1.present, heat o.1 :=
  (Finset.sum_eq_fold _ _).symm

theorem potential_eq {σ : State} {names : List Name} {occurrences : List (Occ Process)}
    (enumerates : Enumerates σ names occurrences) : potential σ = (occurrences.map fun o => heat o.1).sum := by
  have same : σ.1.present = occurrences.toFinset := Finset.ext fun o => by
    rw [List.mem_toFinset]
    exact (enumerates.mem_occurrences o).symm
  rw [potential_eq_sum, same, List.sum_toFinset _ enumerates.occurrences_nodup]

/-! ## The relation -/

/-- **A sound state**: its equations are trivial, its atoms replicate nothing, every hidden name of an atom is issued
(the ledger's `Invariant`), and no issued name is public. -/
structure Sound (publicNames : Finset Name) (σ : State) : Prop where
  trivialEquations : ∀ e ∈ σ.1.equations, e.1 = e.2
  unreplicated : ∀ o ∈ σ.1.present, replicationFree o.1 = true
  issued : Invariant (naming (hidden publicNames)) σ
  issuedHidden : ∀ n ∈ σ.2, n ∉ publicNames

/-- **A state of the store related to a source state**: a sound state that shows it. -/
structure Related (publicNames : Finset Name) (a : Pattern) (σ : State) : Prop where
  sound : Sound publicNames σ
  shows : Shows a σ

/-- **Every free name of an atom of a state with the invariant is public or issued.** -/
theorem public_or_issued {publicNames : Finset Name} {σ : State}
    (invariant : Invariant (naming (hidden publicNames)) σ) {o : Occ Process} (present : o ∈ σ.1.present) {n : Name}
    (free : n ∈ o.1.freeNames) : n ∈ publicNames ∨ n ∈ σ.2 := by
  by_cases inPublic : n ∈ publicNames
  · exact .inl inPublic
  · exact .inr (invariant (Or.inr ⟨o, present, free, inPublic⟩))

/-! ## A firing read back, under any rules -/

section Firing

variable {publicNames : Finset Name} {Rules : RuleInstance Process → List Name → Prop} {σ : State}
  {f : Fir Process × List Name}

/-- **The process read back before a firing**, its taken occurrences first. -/
theorem readback_before (admitted : (Ledger.store (hidden publicNames) Rules).Admits (s := σ) f) {names : List Name}
    {occurrences : List (Occ Process)}
    (perm : occurrences.Perm (f.1.selection.taken ++ occurrences.filter fun o => o ∉ f.1.selection.taken)) :
    Congruent (readback names occurrences)
      (nuList names
        (parList (f.1.rule.take ++ (occurrences.filter fun o => o ∉ f.1.selection.taken).map Prod.fst))) :=
  nuList_congruent names (parList_perm (Ledger.labels_before admitted perm))

/-- **The process read back after a firing**, its made occurrences first. -/
theorem readback_after (admitted : (Ledger.store (hidden publicNames) Rules).Admits (s := σ) f) (names : List Name)
    (occurrences : List (Occ Process)) :
    readback names (f.1.selection.made ++ occurrences.filter fun o => o ∉ f.1.selection.taken) =
      nuList names
        (parList (f.1.rule.produce ++ (occurrences.filter fun o => o ∉ f.1.selection.taken).map Prod.fst)) := by
  rw [readback, Ledger.labels_after admitted]

/-- **The potential after a firing**: the heat of the taken occurrences goes, the heat of the made occurrences comes. -/
theorem potential_after (admitted : (Ledger.store (hidden publicNames) Rules).Admits (s := σ) f) {names : List Name}
    {occurrences : List (Occ Process)} (enumerates : Enumerates σ names occurrences) {names' : List Name}
    (perm : occurrences.Perm (f.1.selection.taken ++ occurrences.filter fun o => o ∉ f.1.selection.taken))
    (enumerates' : Enumerates ((Ledger.store (hidden publicNames) Rules).result (s := σ) f admitted) names'
      (f.1.selection.made ++ occurrences.filter fun o => o ∉ f.1.selection.taken)) :
    potential ((Ledger.store (hidden publicNames) Rules).result (s := σ) f admitted) + (f.1.rule.take.map heat).sum =
      potential σ + (f.1.rule.produce.map heat).sum := by
  have weigh : ∀ l : List (Occ Process), ((l.map Prod.fst).map heat).sum = (l.map fun o => heat o.1).sum :=
    fun l => by
      rw [List.map_map]
      rfl
  rw [potential_eq enumerates', potential_eq enumerates, (perm.map _).sum_eq, ← Ledger.taken_labels admitted,
    ← Ledger.made_labels admitted, weigh, weigh, List.map_append, List.map_append, List.sum_append,
    List.sum_append]
  omega

/-- The atoms a firing makes replicate nothing when the atoms it takes replicate nothing. -/
theorem unreplicated_after (admitted : (Ledger.store (hidden publicNames) Rules).Admits (s := σ) f)
    (unreplicated : ∀ o ∈ σ.1.present, replicationFree o.1 = true)
    (produced : (∀ P ∈ f.1.rule.take, replicationFree P = true) → ∀ P ∈ f.1.rule.produce, replicationFree P = true) :
    ∀ o ∈ ((Ledger.store (hidden publicNames) Rules).result (s := σ) f admitted).1.present,
      replicationFree o.1 = true := by
  intro o member
  rcases (Ledger.mem_present_after admitted).mp member with ⟨present, _⟩ | made
  · exact unreplicated o present
  · refine produced (fun P inTake => ?_) o.1 ?_
    · rw [← Ledger.taken_labels admitted] at inTake
      obtain ⟨taken, inTaken, rfl⟩ := List.mem_map.mp inTake
      exact unreplicated taken (Ledger.taken_present admitted inTaken)
    · rw [← Ledger.made_labels admitted]
      exact List.mem_map_of_mem made

/-- **A communication is a reduction of the process read back.** -/
theorem communicate_reduces (admitted : (Ledger.store (hidden publicNames) Rules).Admits (s := σ) f)
    {x y z : Name} {R : Process} (hrule : f.1.rule = rule [.input x y R, .output x z] [] [R.substitute y z])
    {names : List Name} {occurrences : List (Occ Process)}
    (perm : occurrences.Perm (f.1.selection.taken ++ occurrences.filter fun o => o ∉ f.1.selection.taken)) :
    Nonempty (readback names occurrences ⇝
      readback names (f.1.selection.made ++ occurrences.filter fun o => o ∉ f.1.selection.taken)) := by
  have before := readback_before admitted (names := names) perm
  rw [readback_after admitted names occurrences]
  rw [hrule] at before ⊢
  simp only [rule, List.cons_append, List.nil_append, parList] at before ⊢
  exact reduces_of_congruent (before.trans (nuList_congruent names (Congruent.assoc _ _ _).symm))
    (reduces_nuList names (reduces_parLeft _ ⟨.comm x y z R⟩)) (Congruent.refl _)

/-- **An observed firing**: from a state that shows a source state, a firing that issues nothing and reduces the
process read back is a source step to the state its result shows. -/
theorem observed_of_reduces {a : Pattern} (shows : Shows a σ)
    (admitted : (Ledger.store (hidden publicNames) Rules).Admits (s := σ) f) (hfresh : f.2 = [])
    (reduces : ∀ {names : List Name} {occurrences : List (Occ Process)}, Enumerates σ names occurrences →
      occurrences.Perm (f.1.selection.taken ++ occurrences.filter fun o => o ∉ f.1.selection.taken) →
        Nonempty (readback names occurrences ⇝
          readback names (f.1.selection.made ++ occurrences.filter fun o => o ∉ f.1.selection.taken))) :
    ∃ b, source.Step a b ∧ Shows b ((Ledger.store (hidden publicNames) Rules).result (s := σ) f admitted) := by
  obtain ⟨names, occurrences, enumerates, shown⟩ := shows
  have memNames : ∀ m, m ∈ names ↔ m ∈ σ.2 ∨ m ∈ f.2 := fun m => by
    rw [hfresh]
    simp [enumerates.mem_names m]
  obtain ⟨perm, enumerates'⟩ := Ledger.occurrences_after admitted enumerates enumerates.names_nodup memNames
  exact ⟨_, ⟨readback names occurrences, _, shown, rfl, reduces enumerates perm⟩, ⟨names, _, enumerates', rfl⟩⟩

/-- **Communication is observed**: from a state that shows a source state, a communicating firing is a source step to
the state its result shows. -/
theorem communicate_observed {a : Pattern} (shows : Shows a σ)
    (admitted : (Ledger.store (hidden publicNames) Rules).Admits (s := σ) f) {x y z : Name} {R : Process}
    (hrule : f.1.rule = rule [.input x y R, .output x z] [] [R.substitute y z]) (hfresh : f.2 = []) :
    ∃ b, source.Step a b ∧ Shows b ((Ledger.store (hidden publicNames) Rules).result (s := σ) f admitted) :=
  observed_of_reduces shows admitted hfresh fun _ perm => communicate_reduces admitted hrule perm

/-- The heating rules: split, clear and issue. -/
def Heating (publicNames : Finset Name) (r : RuleInstance Process) (fresh : List Name) : Prop :=
  (∃ P Q : Process, r = rule [.par P Q] [] [P, Q] ∧ fresh = []) ∨ (r = rule [.nil] [] [] ∧ fresh = []) ∨
    ∃ (x : Name) (P : Process) (n : Name), n ∉ publicNames ∧ r = rule [.nu x P] [] [P.substitute x n] ∧ fresh = [n]

/-- **Heating is silent**: from a state that shows a source state and whose hidden names are issued, splitting,
clearing and issuing keep the state read back up to structural congruence and lower the potential. -/
theorem heating_silent {a : Pattern} (issued : Invariant (naming (hidden publicNames)) σ) (shows : Shows a σ)
    (admitted : (Ledger.store (hidden publicNames) Rules).Admits (s := σ) f)
    (heating : Heating publicNames f.1.rule f.2) :
    Shows a ((Ledger.store (hidden publicNames) Rules).result (s := σ) f admitted) ∧
      potential ((Ledger.store (hidden publicNames) Rules).result (s := σ) f admitted) < potential σ := by
  obtain ⟨names, occurrences, enumerates, shown⟩ := shows
  rcases heating with ⟨P, Q, hrule, hfresh⟩ | ⟨hrule, hfresh⟩ | ⟨x, P, n, notPublic, hrule, hfresh⟩
  · -- split
    have memNames : ∀ m, m ∈ names ↔ m ∈ σ.2 ∨ m ∈ f.2 := fun m => by
      rw [hfresh]
      simp [enumerates.mem_names m]
    obtain ⟨perm, enumerates'⟩ := Ledger.occurrences_after admitted enumerates enumerates.names_nodup memNames
    have before := readback_before admitted (names := names) perm
    have after := readback_after admitted names occurrences
    have potentials := potential_after admitted enumerates perm enumerates'
    rw [hrule] at before after potentials
    simp only [rule, List.cons_append, List.nil_append, parList] at before after
    simp only [rule, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, heat] at potentials
    refine ⟨⟨names, _, enumerates', ?_⟩, by omega⟩
    rw [after, ← shown]
    exact key_eq_of_congruent (before.trans (nuList_congruent names (Congruent.assoc _ _ _))).symm
  · -- clear
    have memNames : ∀ m, m ∈ names ↔ m ∈ σ.2 ∨ m ∈ f.2 := fun m => by
      rw [hfresh]
      simp [enumerates.mem_names m]
    obtain ⟨perm, enumerates'⟩ := Ledger.occurrences_after admitted enumerates enumerates.names_nodup memNames
    have before := readback_before admitted (names := names) perm
    have after := readback_after admitted names occurrences
    have potentials := potential_after admitted enumerates perm enumerates'
    rw [hrule] at before after potentials
    simp only [rule, List.cons_append, List.nil_append, parList] at before after
    simp only [rule, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, heat] at potentials
    refine ⟨⟨names, _, enumerates', ?_⟩, by omega⟩
    rw [after, ← shown]
    exact key_eq_of_congruent (before.trans (nuList_congruent names (Congruent.nilLeft _))).symm
  · -- issue
    have unissued := Ledger.issued_fresh admitted issued (n := n) (by rw [hfresh]; simp)
    have notIssued : n ∉ σ.2 := unissued.1
    have notFree : ∀ o ∈ σ.1.present, n ∉ o.1.freeNames := fun o present free =>
      unissued.2 o present ⟨free, notPublic⟩
    have memNames : ∀ m, m ∈ names ++ [n] ↔ m ∈ σ.2 ∨ m ∈ f.2 := fun m => by
      rw [hfresh]
      simp [enumerates.mem_names m]
    have namesNodup : (names ++ [n]).Nodup := List.nodup_append.mpr ⟨enumerates.names_nodup,
      List.nodup_singleton n, fun first firstIn second secondIn same => by
        rw [List.mem_singleton] at secondIn
        subst secondIn same
        exact notIssued ((enumerates.mem_names _).mp firstIn)⟩
    obtain ⟨perm, enumerates'⟩ := Ledger.occurrences_after admitted enumerates namesNodup memNames
    have before := readback_before admitted (names := names) perm
    have after := readback_after admitted (names ++ [n]) occurrences
    have potentials := potential_after admitted enumerates perm enumerates'
    have takenAtom : ∃ o ∈ σ.1.present, o.1 = .nu x P := by
      have inTake : Process.nu x P ∈ f.1.rule.take := by
        rw [hrule]
        simp [rule]
      rw [← Ledger.taken_labels admitted] at inTake
      obtain ⟨o, inTaken, same⟩ := List.mem_map.mp inTake
      exact ⟨o, Ledger.taken_present admitted inTaken, same⟩
    obtain ⟨o, present, isNu⟩ := takenAtom
    have notFreeNu : n ∉ (Process.nu x P).freeNames := isNu ▸ notFree o present
    have notFreeRest :
        n ∉ (parList ((occurrences.filter fun o => o ∉ f.1.selection.taken).map Prod.fst)).freeNames := by
      rw [mem_freeNames_parList]
      rintro ⟨S, member, free⟩
      obtain ⟨o', inRest, rfl⟩ := List.mem_map.mp member
      simp only [List.mem_filter, decide_eq_true_eq] at inRest
      exact notFree o' ((enumerates.mem_occurrences o').mp inRest.1) free
    rw [hrule] at before after potentials
    simp only [rule, List.cons_append, List.nil_append, parList] at before after
    simp only [rule, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, heat, heat_substitute] at potentials
    refine ⟨⟨names ++ [n], _, enumerates', ?_⟩, by omega⟩
    rw [after, ← shown, nuList_append]
    refine key_eq_of_congruent (Congruent.symm (before.trans (nuList_congruent names ?_)))
    -- `(νx)P | rest` is `(νn)(P{n/x} | rest)`
    have renamed : Congruent (.nu x P) (.nu n (P.substitute x n)) := by
      by_cases same : n = x
      · subst same
        rw [substitute_self]
        exact Congruent.refl _
      · have absent : n ∉ P.freeNames := fun free =>
          notFreeNu (by simp only [Process.freeNames, Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨free, same⟩)
        exact ⟨.alpha_nu x n P absent⟩
    exact (Congruent.par renamed (Congruent.refl _)).trans ⟨.symm _ _ (.nu_par n _ _ notFreeRest)⟩

end Firing

/-! ## The step read back -/

section Step

variable {publicNames : Finset Name} {σ : State} {f : Fir Process × List Name}

/-- **Every admitted firing keeps a state sound.** -/
theorem sound_after (sound : Sound publicNames σ) (admitted : (store publicNames).Admits (s := σ) f) :
    Sound publicNames ((store publicNames).result (s := σ) f admitted) := by
  refine ⟨Ledger.equations_after admitted, unreplicated_after admitted sound.unreplicated ?_,
    Ledger.invariant_after admitted sound.issued, fun n member => ?_⟩
  · intro taken
    rcases Ledger.rules_of admitted with ⟨x, y, z, R, hrule, -⟩ | ⟨P, Q, hrule, -⟩ | ⟨hrule, -⟩ |
        ⟨x, P, m, -, hrule, -⟩ <;>
      rw [hrule] at taken ⊢ <;> intro S member <;>
      simp only [rule, List.mem_cons, List.not_mem_nil, or_false] at member
    · subst member
      have inputFree := taken (.input x y R) (by simp [rule])
      simpa [replicationFree, replicationFree_substitute] using inputFree
    · have parFree := taken (.par P Q) (by simp [rule])
      simp only [replicationFree, Bool.and_eq_true] at parFree
      rcases member with rfl | rfl
      · exact parFree.1
      · exact parFree.2
    · subst member
      have nuFree := taken (.nu x P) (by simp [rule])
      simpa [replicationFree, replicationFree_substitute] using nuFree
  · rcases (Ledger.ledger_after admitted).mp member with old | new
    · exact sound.issuedHidden n old
    · rcases Ledger.rules_of admitted with ⟨_, _, _, _, _, hfresh⟩ | ⟨_, _, _, hfresh⟩ | ⟨_, hfresh⟩ |
        ⟨_, _, m, notPublic, _, hfresh⟩ <;> rw [hfresh] at new
      · exact absurd new List.not_mem_nil
      · exact absurd new List.not_mem_nil
      · exact absurd new List.not_mem_nil
      · rw [List.mem_singleton] at new
        subst new
        exact notPublic

/-- **Every firing from a related state is silent or observed.** Splitting, clearing and issuing keep the source
state and lower the potential; communicating is a source step to the state its result shows. -/
theorem readStep {a : Pattern} {σ' : State} (related : Related publicNames a σ)
    (step : (target publicNames).Step σ σ') :
    (Related publicNames a σ' ∧ potential σ' < potential σ) ∨
      ∃ b, source.Step a b ∧ Related publicNames b σ' ∧ Shows b σ' := by
  obtain ⟨f, admitted, rfl⟩ := step
  have sound := sound_after related.sound admitted
  rcases Ledger.rules_of admitted with ⟨x, y, z, R, hrule, hfresh⟩ | heating
  · obtain ⟨b, stepped, shows⟩ := communicate_observed related.shows admitted hrule hfresh
    exact .inr ⟨b, stepped, ⟨sound, shows⟩, shows⟩
  · obtain ⟨shows, lower⟩ := heating_silent related.sound.issued related.shows admitted heating
    exact .inl ⟨⟨sound, shows⟩, lower⟩

end Step

#print axioms key_eq_of_congruent
#print axioms shows_unique
#print axioms potential_eq
#print axioms readback_before
#print axioms readback_after
#print axioms potential_after
#print axioms communicate_observed
#print axioms heating_silent
#print axioms sound_after
#print axioms readStep

end Mettapedia.GSLT.Compilation.Hosting.Restriction
