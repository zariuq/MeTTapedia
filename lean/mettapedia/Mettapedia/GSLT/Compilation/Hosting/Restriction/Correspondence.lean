module

public import Mettapedia.GSLT.Compilation.Hosting.Restriction.Blocks
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting

/-!
# Restriction as issued names: the weak correspondence

The named π-calculus, read through its presentation (`source`), and the store of `Ledger` under π's rules (`target`)
correspond weakly (`correspondence`): heating is silent, its potential the unheated structure of the atoms,
communication is observed, and a state shows the process it reads back modulo π's static theory.

* **Heating to guards** (`heat_all`): from a related state, splitting, clearing and issuing reach a state whose atoms
  are all guards, each firing silent. A restriction issues a name new to the ledger and to every public name
  (`heat_atom`).
* **A source step from guards is one communication** (`communicate_of_cold`). The source step is read in π's
  presentation (`piToPattern`) on the process read back, its garbage restrictions dropped (`nuList_filter`); the block
  of that process is the atoms, closed, under one restriction per issued name (`decompose_heated`). Its step there is
  a communication of two of those atoms (`PrenexForm.reflect_presented`, `PrenexForm.rawStep_guards`): an input atom
  and an output atom on one name, since closing distinct issued names keeps them apart (`closeNamesAt_fvar_injective`).
  The store fires `communicate` on them, and the state after it reads back as the reduct.
* **Every related state is reached from a process** (`initial_related`): a replication-free process whose free
  names are public is related to the store of its one atom, with nothing issued.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Restriction

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence SilentStep)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (Enabled)
open Mettapedia.Languages.ProcessCalculi.PiCalculus (Process Name Congruent parList nuList nuList_congruent
  parList_perm mem_freeNames_parList freeNames_nuList)
open Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance (piToPattern piCalc)
open Mettapedia.Languages.ProcessCalculi.PiCalculus.Blocks (piBlock piRepBlock)
open Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexForm (piToPattern_parList isGuard nu_garbage
  rawStep_guards reflect_presented)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Substitution (closeFVar)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex decompose decompose_bag decompose_restricts decompose_sound
  SortedEquiv isObject_toPattern isObject_closeFVar canonR replicationPresentations)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiPrenexForms (canon presentations canonical typed_of_domain
  domain_of_typed names_context)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiPartners (processes Reduces reduces_canonical rawSuccessors_sound
  process_of_raw reduces_process equivalent_of_canon_eq)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiNamed (translation_process named_reduces reduces_source
  equivalent_of_equation)
open Mettapedia.GSLT.Compilation.Hosting.Ledger (Occ Fir rule freshCopy absent_of_freshCopy)

/-! ## Garbage restrictions and closed guards -/

/-- **Restrictions of names free nowhere are garbage**: restricting the names a filter keeps, when it keeps every
name free in the process, is restricting them all. -/
theorem nuList_filter (keep : Name → Bool) : ∀ (names : List Name) (process : Process),
    (∀ n ∈ names, n ∈ process.freeNames → keep n = true) →
      Congruent (nuList names process) (nuList (names.filter keep) process)
  | [], _, _ => Congruent.refl _
  | n :: names, process, keeps => by
      have rest := nuList_filter keep names process fun m member => keeps m (List.mem_cons_of_mem _ member)
      by_cases kept : keep n = true
      · rw [List.filter_cons_of_pos kept]
        exact Congruent.nu n rest
      · rw [List.filter_cons_of_neg kept]
        have absent : n ∉ (nuList names process).freeNames := by
          rw [freeNames_nuList, Finset.mem_sdiff]
          exact fun inside => kept (keeps n List.mem_cons_self inside.1)
        exact (nu_garbage absent).trans rest

/-- **A guard atom, closed**: an input or an output on its channel, closed. -/
theorem closed_guard_cases (names : List Name) {S : Process} (guard : heat S = 0)
    (unreplicated : replicationFree S = true) :
    (∃ x y R, S = .input x y R ∧ closeNamesAt 0 names (piToPattern S) =
      .apply "PiInp" [closeNamesAt 0 names (.fvar x),
        .lambda none (closeNamesAt 1 names (closeFVar 0 y (piToPattern R)))]) ∨
    ∃ x z, S = .output x z ∧ closeNamesAt 0 names (piToPattern S) =
      .apply "PiOut" [closeNamesAt 0 names (.fvar x), closeNamesAt 0 names (.fvar z)] := by
  cases S with
  | input x y R =>
      refine .inl ⟨x, y, R, rfl, ?_⟩
      simp only [piToPattern, closeNamesAt_apply, List.map_cons, List.map_nil, closeNamesAt_lambda, Nat.zero_add]
  | output x z =>
      refine .inr ⟨x, z, rfl, ?_⟩
      simp only [piToPattern, closeNamesAt_apply, List.map_cons, List.map_nil]
  | nil | par | nu => simp [heat] at guard
  | replicate => simp [replicationFree] at unreplicated

theorem isGuard_closed (names : List Name) {S : Process} (guard : heat S = 0)
    (unreplicated : replicationFree S = true) : isGuard (closeNamesAt 0 names (piToPattern S)) = true := by
  rcases closed_guard_cases names guard unreplicated with ⟨x, y, R, -, same⟩ | ⟨x, z, -, same⟩ <;>
    rw [same] <;> simp [isGuard]

/-! ## Firings of occurrences -/

section Occurrences

variable {publicNames : Finset Name}

/-- **Admitting a firing of occurrences** at a sound state: it takes present occurrences, makes absent ones, issues new
names, and makes atoms that name nothing beyond what it takes and issues. -/
theorem admits_firing {σ : State} (sound : Sound publicNames σ) {take produce : List Process}
    {taken made : List (Occ Process)} {fresh : List Name} (takenDistinct : taken.Nodup) (madeDistinct : made.Nodup)
    (takes : taken.map Prod.fst = take) (outputs : made.map Prod.fst = produce)
    (takenIn : ∀ o ∈ taken, o ∈ σ.1.present) (madeOut : ∀ o ∈ made, o ∉ σ.1.present)
    (nodup : fresh.Nodup) (unissued : ∀ n ∈ fresh, n ∉ σ.2)
    (writes : ∀ P ∈ produce, ∀ n ∈ P.freeNames, n ∈ fresh ∨ ∃ S ∈ take, n ∈ S.freeNames)
    (piRule : PiRule publicNames (rule take [] produce) fresh) :
    (store publicNames).Admits (s := σ) (⟨rule take [] produce, [], ⟨taken, [], made⟩⟩, fresh) :=
  Ledger.admits_occurrences (read := []) (kept := []) sound.trivialEquations sound.issued takenDistinct
    madeDistinct takes rfl outputs takenIn (fun _ member => absurd member List.not_mem_nil)
    (fun _ member => absurd member List.not_mem_nil) madeOut nodup unissued
    (fun P inProduce n named => (writes P inProduce n named.1).imp_right fun ⟨S, inTake, free⟩ =>
      ⟨S, List.mem_append_left _ inTake, free, named.2⟩) piRule

/-- **The communication of an input atom and an output atom** on one name, its continuation made at copy `k`. -/
def communication (input output : Occ Process) (x y z : Name) (R : Process) (k : ℕ) : Fir Process × List Name :=
  (⟨rule [.input x y R, .output x z] [] [R.substitute y z], [], ⟨[input, output], [], [(R.substitute y z, k)]⟩⟩,
    [])

/-- The continuation names nothing beyond the input and the output. -/
theorem communication_writes (x y z : Name) (R : Process) :
    ∀ S ∈ [R.substitute y z], ∀ n ∈ S.freeNames, n ∈ ([] : List Name) ∨
      ∃ S' ∈ [Process.input x y R, Process.output x z], n ∈ S'.freeNames := fun S inProduce n free => by
  rw [List.mem_singleton] at inProduce
  subst inProduce
  have inside := Process.substitute_freeNames R y z free
  rw [Finset.mem_insert] at inside
  rcases inside with same | inside
  · exact Or.inr ⟨.output x z, by simp, by rw [same]; simp [Process.freeNames]⟩
  · exact Or.inr ⟨.input x y R, by simp, by
      simp only [Process.freeNames, Finset.mem_insert]
      exact Or.inr inside⟩

/-- **A communication is admitted** at a sound state that holds its input atom and its output atom, its continuation
made at an absent copy. -/
theorem communication_admits {σ : State} (sound : Sound publicNames σ) {input output : Occ Process} {x y z : Name}
    {R : Process} {k : ℕ} (isInput : input.1 = .input x y R) (isOutput : output.1 = .output x z)
    (inputIn : input ∈ σ.1.present) (outputIn : output ∈ σ.1.present)
    (madeOut : (R.substitute y z, k) ∉ σ.1.present) :
    (store publicNames).Admits (s := σ) (communication input output x y z R k) := by
  have distinct : input ≠ output := fun same => by
    rw [same, isOutput] at isInput
    cases isInput
  exact admits_firing sound (take := [.input x y R, .output x z]) (produce := [R.substitute y z])
    (taken := [input, output]) (made := [(R.substitute y z, k)]) (fresh := [])
    (List.nodup_cons.mpr ⟨by simpa using distinct, List.nodup_singleton _⟩) (List.nodup_singleton _)
    (by simp [isInput, isOutput]) rfl (by simp [inputIn, outputIn])
    (fun o inMade => by
      rw [List.mem_singleton] at inMade
      subst inMade
      exact madeOut)
    List.nodup_nil (by simp) (communication_writes x y z R) (Or.inl ⟨x, y, z, R, rfl, rfl⟩)

end Occurrences

/-! ## Heating to guards -/

section Heating

variable {publicNames : Finset Name}

/-- **The silent steps of the store** from a state related to `a`. -/
abbrev Silent (publicNames : Finset Name) (a : Pattern) : State → State → Prop :=
  SilentStep (target publicNames) (Related publicNames) (fun _ σ => potential σ) a

theorem silent_of_heating {a : Pattern} {σ : State} (related : Related publicNames a σ) {f : Fir Process × List Name}
    (admitted : (store publicNames).Admits (s := σ) f) (heating : Heating publicNames f.1.rule f.2) :
    Silent publicNames a σ ((store publicNames).result (s := σ) f admitted) := by
  obtain ⟨shows, lower⟩ := heating_silent related.sound.issued related.shows admitted heating
  exact ⟨⟨f, admitted, rfl⟩, ⟨sound_after related.sound admitted, shows⟩, lower⟩

/-- **An atom with unheated structure heats**: `0` clears, `P | Q` splits, and `(νx)P` issues a name new to the ledger
and to every public name. -/
theorem heat_atom {a : Pattern} {σ : State} (related : Related publicNames a σ) {o : Occ Process}
    (present : o ∈ σ.1.present) (hot : heat o.1 ≠ 0) : ∃ σ', Silent publicNames a σ σ' := by
  obtain ⟨names, occurrences, enumerates, -⟩ := related.shows
  obtain ⟨P, c⟩ := o
  cases P with
  | nil =>
      have admitted := admits_firing (publicNames := publicNames) related.sound (take := [.nil]) (produce := [])
        (taken := [(.nil, c)]) (made := []) (fresh := []) (List.nodup_singleton _) List.nodup_nil rfl rfl
        (by simpa using present) (by simp) List.nodup_nil (by simp) (by simp) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      exact ⟨_, silent_of_heating related admitted (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  | par P Q =>
      have madeOut : ∀ o ∈ [(P, freshCopy σ), (Q, freshCopy σ + 1)], o ∉ σ.1.present := fun o member => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact absent_of_freshCopy le_rfl
        · exact absent_of_freshCopy (Nat.le_succ _)
      have writes : ∀ S ∈ [P, Q], ∀ n ∈ S.freeNames, n ∈ ([] : List Name) ∨ ∃ S' ∈ [Process.par P Q],
          n ∈ S'.freeNames := fun S member n free => by
        refine Or.inr ⟨.par P Q, List.mem_singleton_self _, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact Finset.mem_union_left _ free
        · exact Finset.mem_union_right _ free
      have admitted := admits_firing (publicNames := publicNames) related.sound (take := [.par P Q])
        (produce := [P, Q]) (taken := [(.par P Q, c)]) (made := [(P, freshCopy σ), (Q, freshCopy σ + 1)])
        (fresh := []) (List.nodup_singleton _) (by simp) rfl rfl (by simpa using present) madeOut List.nodup_nil
        (by simp) writes (Or.inr (Or.inl ⟨P, Q, rfl, rfl⟩))
      exact ⟨_, silent_of_heating related admitted (Or.inl ⟨P, Q, rfl, rfl⟩)⟩
  | nu x P =>
      obtain ⟨n, outside⟩ : ∃ n, n ∉ publicNames ∪ names.toFinset :=
        ⟨_, Mettapedia.FreshString.fresh_not_mem _⟩
      have notPublic : n ∉ publicNames := fun inside => outside (Finset.mem_union_left _ inside)
      have notIssued : n ∉ σ.2 := fun inside =>
        outside (Finset.mem_union_right _ (List.mem_toFinset.mpr ((enumerates.mem_names n).mpr inside)))
      have writes : ∀ S ∈ [P.substitute x n], ∀ m ∈ S.freeNames, m ∈ [n] ∨ ∃ S' ∈ [Process.nu x P],
          m ∈ S'.freeNames := fun S member m free => by
        rw [List.mem_singleton] at member
        subst member
        have inside := Process.substitute_freeNames P x n free
        rw [Finset.mem_insert] at inside
        rcases inside with same | inside
        · exact Or.inl (by rw [same]; exact List.mem_singleton_self _)
        · exact Or.inr ⟨.nu x P, List.mem_singleton_self _, inside⟩
      have admitted := admits_firing (publicNames := publicNames) related.sound (take := [.nu x P])
        (produce := [P.substitute x n]) (taken := [(.nu x P, c)]) (made := [(P.substitute x n, freshCopy σ)])
        (fresh := [n]) (List.nodup_singleton _) (List.nodup_singleton _) rfl rfl (by simpa using present)
        (fun o member => by
          rw [List.mem_singleton] at member
          subst member
          exact absent_of_freshCopy le_rfl)
        (List.nodup_singleton _) (by simpa using notIssued) writes
        (Or.inr (Or.inr (Or.inr ⟨x, P, n, notPublic, rfl, rfl⟩)))
      exact ⟨_, silent_of_heating related admitted (Or.inr (Or.inr ⟨x, P, n, notPublic, rfl, rfl⟩))⟩
  | input | output | replicate => exact (hot rfl).elim

/-- **Heating ends at guards**: from a related state, silent steps reach a related state whose atoms are all
guards. -/
theorem heat_all {a : Pattern} : ∀ (bound : ℕ) (σ : State), potential σ ≤ bound → Related publicNames a σ →
    ∃ τ, Relation.ReflTransGen (Silent publicNames a) σ τ ∧ Related publicNames a τ ∧
      ∀ o ∈ τ.1.present, heat o.1 = 0
  | 0, σ, bounded, related => by
      refine ⟨σ, .refl, related, fun o present => ?_⟩
      by_contra hot
      obtain ⟨σ', silent⟩ := heat_atom related present hot
      have lower : potential σ' < potential σ := silent.2.2
      omega
  | bound + 1, σ, bounded, related => by
      by_cases cold : ∀ o ∈ σ.1.present, heat o.1 = 0
      · exact ⟨σ, .refl, related, cold⟩
      · push Not at cold
        obtain ⟨o, present, hot⟩ := cold
        obtain ⟨σ', silent⟩ := heat_atom related present hot
        have lower : potential σ' < potential σ := silent.2.2
        obtain ⟨τ, path, related', cold'⟩ := heat_all bound σ' (by omega) silent.2.1
        exact ⟨τ, .head silent path, related', cold'⟩

end Heating

/-! ## A source step from guards -/

section Communication

variable {publicNames : Finset Name}

/-- **From guards, a source step is one communication**: an input atom and an output atom on one name communicate,
and the state after it shows the end of the step. -/
theorem communicate_of_cold {a b : Pattern} {τ : State} (related : Related publicNames a τ)
    (cold : ∀ o ∈ τ.1.present, heat o.1 = 0) (stepped : source.Step a b) :
    ∃ τ', (target publicNames).Step τ τ' ∧ Related publicNames b τ' ∧ Shows b τ' := by
  obtain ⟨P, Q, rfl, rfl, reduction⟩ := stepped
  obtain ⟨names, occurrences, enumerates, shown⟩ := related.shows
  have coldAtom : ∀ o ∈ occurrences, heat o.1 = 0 ∧ replicationFree o.1 = true := fun o inOccurrences =>
    ⟨cold o ((enumerates.mem_occurrences o).mp inOccurrences),
      related.sound.unreplicated o ((enumerates.mem_occurrences o).mp inOccurrences)⟩
  -- the issued names free in some atom
  obtain ⟨L, LIs⟩ : ∃ L : List Name,
      L = names.filter fun n => decide (n ∈ (parList (occurrences.map Prod.fst)).freeNames) := ⟨_, rfl⟩
  have nodupL : L.Nodup := by
    rw [LIs]
    exact enumerates.names_nodup.filter _
  have freeL : ∀ n ∈ L, ∃ S ∈ occurrences.map Prod.fst, n ∈ S.freeNames := fun n member => by
    rw [LIs, List.mem_filter, decide_eq_true_eq] at member
    exact mem_freeNames_parList.mp member.2
  have garbage : Congruent (readback names occurrences) (nuList L (parList (occurrences.map Prod.fst))) := by
    rw [LIs]
    exact nuList_filter _ names _ fun n _ free => decide_eq_true free
  have keyH : key (nuList L (parList (occurrences.map Prod.fst))) = key P :=
    (key_eq_of_congruent garbage).symm.trans shown
  -- the source step, read in π's presentation on the process read back
  have HIn := translation_process (nuList L (parList (occurrences.map Prod.fst)))
  have PIn := translation_process P
  obtain ⟨T, reducesP, Q', congruentQ, equivalentQ⟩ := named_reduces reduction
  have reducesH : Reduces (piToPattern (nuList L (parList (occurrences.map Prod.fst)))) T :=
    reduces_source PIn HIn (equivalent_of_canon_eq PIn HIn keyH.symm) reducesP
  obtain ⟨shown', presented, next, member, nextStep, equivalentNext⟩ := reduces_canonical HIn reducesH
  have raw := rawSuccessors_sound _ (Nat.lt_succ_self _) member
  have presentedR : shown' ∈ replicationPresentations piRepBlock 2
      (canonR piRepBlock (piToPattern (nuList L (parList (occurrences.map Prod.fst))))) := by
    have inPresentations := presented
    unfold canon presentations at inPresentations
    rw [ite_eq_left HIn] at inPresentations
    exact inPresentations
  have typedH := (typed_of_domain HIn).1
  have objectH := (typed_of_domain HIn).2
  -- its block: the atoms, closed, under one restriction per issued name
  have formH : decompose piBlock (piToPattern (nuList L (parList (occurrences.map Prod.fst)))) =
      ⟨L.length, occurrences.map fun o => closeNamesAt 0 L (piToPattern o.1)⟩ := by
    rw [decompose_heated nodupL (fun S member => by
        obtain ⟨o, inOccurrences, rfl⟩ := List.mem_map.mp member
        exact (coldAtom o inOccurrences).1)
      (fun S member => by
        obtain ⟨o, inOccurrences, rfl⟩ := List.mem_map.mp member
        exact (coldAtom o inOccurrences).2) freeL, List.map_map]
    rfl
  have guardsComps : ∀ c ∈ occurrences.map (fun o => closeNamesAt 0 L (piToPattern o.1)), isGuard c = true := by
    intro c member
    obtain ⟨o, inOccurrences, rfl⟩ := List.mem_map.mp member
    exact isGuard_closed L (coldAtom o inOccurrences).1 (coldAtom o inOccurrences).2
  have guardsH : ∀ c ∈ (decompose piBlock (piToPattern (nuList L (parList (occurrences.map Prod.fst))))).components,
      isGuard c = true := by
    rw [formH]
    exact guardsComps
  obtain ⟨copies, copiesIn, target', steppedT, equivalentT⟩ :=
    reflect_presented names_context typedH objectH guardsH presentedR raw
  have noCopies : copies = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun copy inCopies => ?_
    have inComponents := copiesIn copy inCopies
    rw [formH] at inComponents
    obtain ⟨o, inOccurrences, same⟩ := List.mem_map.mp inComponents
    rcases closed_guard_cases L (coldAtom o inOccurrences).1 (coldAtom o inOccurrences).2 with
      ⟨x, y, R, -, shape⟩ | ⟨x, z, -, shape⟩ <;> rw [shape] at same <;> simp at same
  have blockIn : processes (Prenex.toPattern piBlock
      (decompose piBlock (piToPattern (nuList L (parList (occurrences.map Prod.fst)))))) := by
    apply domain_of_typed ((SortedEquiv.typed_iff
      (decompose_sound (language := piCalc) (block := piBlock) typedH).2).mp typedH)
    rw [formH]
    refine isObject_toPattern fun c inComponents => ?_
    obtain ⟨o, -, rfl⟩ := List.mem_map.mp inComponents
    rw [isObject_closeNamesAt]
    exact (typed_of_domain (translation_process o.1)).2
  rw [noCopies, List.append_nil, formH] at steppedT
  rw [formH] at blockIn
  have targetIn := process_of_raw blockIn steppedT
  -- the step of the presentation is a communication of two atoms
  obtain ⟨first, firstInside, second, secondInside, channel, binder, body, datum, atFirst, atSecond, targetIs⟩ :=
    rawStep_guards L.length guardsComps steppedT
  have h₁ : first < occurrences.length := by simpa using firstInside
  simp only [List.getElem_map] at atFirst
  obtain ⟨o₁, o₁Is⟩ : ∃ o₁, occurrences[first]'h₁ = o₁ := ⟨_, rfl⟩
  rw [o₁Is] at atFirst
  have o₁Member : o₁ ∈ occurrences := by
    rw [← o₁Is]
    exact List.getElem_mem h₁
  rcases closed_guard_cases L (coldAtom o₁ o₁Member).1 (coldAtom o₁ o₁Member).2 with
    ⟨x, y, R, isInput, shape₁⟩ | ⟨x, z, -, shape₁⟩
  swap
  · rw [shape₁] at atFirst
    simp at atFirst
  rw [shape₁] at atFirst
  have parts₁ : closeNamesAt 0 L (.fvar x) = channel ∧ none = binder ∧
      closeNamesAt 1 L (closeFVar 0 y (piToPattern R)) = body := by
    simpa using atFirst
  obtain ⟨rfl, rfl, rfl⟩ := parts₁
  have h₂ : second < (occurrences.eraseIdx first).length := by
    have inside := secondInside
    rwa [List.eraseIdx_map, List.length_map] at inside
  have secondEq := List.getElem_of_eq
    (List.eraseIdx_map (fun o : Occ Process => closeNamesAt 0 L (piToPattern o.1)) occurrences first) secondInside
  rw [secondEq] at atSecond
  simp only [List.getElem_map] at atSecond
  obtain ⟨o₂, o₂Is⟩ : ∃ o₂, (occurrences.eraseIdx first)[second]'h₂ = o₂ := ⟨_, rfl⟩
  rw [o₂Is] at atSecond
  have o₂Rest : o₂ ∈ occurrences.eraseIdx first := by
    rw [← o₂Is]
    exact List.getElem_mem h₂
  have o₂Member : o₂ ∈ occurrences := List.mem_of_mem_eraseIdx o₂Rest
  rcases closed_guard_cases L (coldAtom o₂ o₂Member).1 (coldAtom o₂ o₂Member).2 with
    ⟨x', y', R', -, shape₂⟩ | ⟨x', z, isOutput, shape₂⟩
  · rw [shape₂] at atSecond
    simp at atSecond
  rw [shape₂] at atSecond
  have parts₂ : closeNamesAt 0 L (.fvar x') = closeNamesAt 0 L (.fvar x) ∧
      closeNamesAt 0 L (.fvar z) = datum := by
    simpa using atSecond
  obtain ⟨sameChannel, rfl⟩ := parts₂
  rw [closeNamesAt_fvar_injective 0 nodupL sameChannel] at isOutput
  rw [List.eraseIdx_map, List.eraseIdx_map, instantiate_closed_input] at targetIs
  -- the atoms left beside the two
  have permOccurrences : (o₁ :: o₂ :: (occurrences.eraseIdx first).eraseIdx second).Perm occurrences := by
    have one := List.getElem_cons_eraseIdx_perm h₁
    have two := List.getElem_cons_eraseIdx_perm h₂
    rw [o₁Is] at one
    rw [o₂Is] at two
    exact (two.cons o₁).trans one
  -- the communication, fired in the store
  have o₁In : o₁ ∈ τ.1.present := (enumerates.mem_occurrences o₁).mp o₁Member
  have o₂In : o₂ ∈ τ.1.present := (enumerates.mem_occurrences o₂).mp o₂Member
  have admitted := communication_admits related.sound isInput isOutput o₁In o₂In (absent_of_freshCopy le_rfl)
  -- the state after it shows the end of the step
  have memNames : ∀ m, m ∈ names ↔ m ∈ τ.2 ∨ m ∈ ([] : List Name) := fun m => by
    simp [enumerates.mem_names m]
  obtain ⟨perm, enumerates'⟩ := Ledger.occurrences_after admitted enumerates enumerates.names_nodup memNames
  have joined : ([o₁, o₂] ++ (occurrences.eraseIdx first).eraseIdx second).Perm
      ([o₁, o₂] ++ occurrences.filter fun o => o ∉ [o₁, o₂]) := permOccurrences.trans perm
  have restFilter := (List.perm_append_left_iff [o₁, o₂]).mp joined
  have keyW :
      key (nuList L (parList (R.substitute y z :: ((occurrences.eraseIdx first).eraseIdx second).map Prod.fst))) =
        key Q := by
    have WIn := translation_process
      (nuList L (parList (R.substitute y z :: ((occurrences.eraseIdx first).eraseIdx second).map Prod.fst)))
    have sameForm : decompose piBlock target' = decompose piBlock (piToPattern
        (nuList L (parList (R.substitute y z :: ((occurrences.eraseIdx first).eraseIdx second).map Prod.fst)))) := by
      rw [targetIs, decompose_restricts, decompose_bag, piToPattern_nuList, decompose_restricts, piToPattern_parList,
        closeNamesAt_piParList, decompose_piParList]
      simp only [List.map_cons, List.map_map, Function.comp_def]
    have E₁ := (decompose_sound (language := piCalc) (block := piBlock) (typed_of_domain targetIn).1).2
    have E₂ := (decompose_sound (language := piCalc) (block := piBlock) (typed_of_domain WIn).1).2
    rw [sameForm] at E₁
    have equation := SortedEquiv.toEquationEquiv (Relation.EqvGen.trans _ _ _ E₁ (Relation.EqvGen.symm _ _ E₂))
    have nextIn := reduces_process HIn nextStep
    have TIn := reduces_process HIn reducesH
    calc key (nuList L (parList (R.substitute y z :: ((occurrences.eraseIdx first).eraseIdx second).map Prod.fst)))
        = canon target' := (canonical.same targetIn (equivalent_of_equation targetIn WIn equation)).symm
      _ = canon next := canonical.same targetIn (equivalent_of_equation targetIn nextIn equivalentT)
      _ = canon T := (canonical.same TIn equivalentNext).symm
      _ = canon (piToPattern Q') := (canonical.same (translation_process Q') equivalentQ).symm
      _ = key Q := key_eq_of_congruent congruentQ
  have keepsAfter : ∀ n ∈ names,
      n ∈ (parList (R.substitute y z :: (occurrences.filter fun o => o ∉ [o₁, o₂]).map Prod.fst)).freeNames →
        decide (n ∈ (parList (occurrences.map Prod.fst)).freeNames) = true := fun n _ free => by
    rw [decide_eq_true_eq, mem_freeNames_parList]
    rw [mem_freeNames_parList] at free
    obtain ⟨S, inList, inS⟩ := free
    rcases List.mem_cons.mp inList with rfl | inRest
    · have inside := Process.substitute_freeNames R y z inS
      rw [Finset.mem_insert] at inside
      rcases inside with same | inside
      · exact ⟨o₂.1, List.mem_map_of_mem o₂Member, by rw [isOutput, same]; simp [Process.freeNames]⟩
      · refine ⟨o₁.1, List.mem_map_of_mem o₁Member, ?_⟩
        rw [isInput]
        simp only [Process.freeNames, Finset.mem_insert]
        exact Or.inr inside
    · obtain ⟨o, inFilter, rfl⟩ := List.mem_map.mp inRest
      exact ⟨o.1, List.mem_map_of_mem (List.mem_filter.mp inFilter).1, inS⟩
  have garbageAfter := nuList_filter _ names _ keepsAfter
  rw [← LIs] at garbageAfter
  have congruentY : Congruent (parList (R.substitute y z :: (occurrences.filter fun o => o ∉ [o₁, o₂]).map Prod.fst))
      (parList (R.substitute y z :: ((occurrences.eraseIdx first).eraseIdx second).map Prod.fst)) :=
    parList_perm ((restFilter.symm.map Prod.fst).cons _)
  have shows : Shows (key Q) ((store publicNames).result (s := τ) _ admitted) := by
    refine ⟨names, _, enumerates', ?_⟩
    rw [readback_after admitted names occurrences]
    show key (nuList names (parList (R.substitute y z :: (occurrences.filter fun o => o ∉ [o₁, o₂]).map Prod.fst))) =
      key Q
    exact (key_eq_of_congruent (garbageAfter.trans (nuList_congruent L congruentY))).trans keyW
  exact ⟨_, ⟨_, admitted, rfl⟩, ⟨sound_after related.sound admitted, shows⟩, shows⟩

/-- **Every source step is silent heating and one communication.** -/
theorem forward {a b : Pattern} {σ : State} (related : Related publicNames a σ) (stepped : source.Step a b) :
    ∃ σ₁ σ₂, Relation.ReflTransGen (Silent publicNames a) σ σ₁ ∧ (target publicNames).Step σ₁ σ₂ ∧
      Related publicNames b σ₂ ∧ Shows b σ₂ := by
  obtain ⟨τ, path, related', cold⟩ := heat_all (potential σ) σ le_rfl related
  obtain ⟨τ', step, related'', shows⟩ := communicate_of_cold related' cold stepped
  exact ⟨τ, τ', path, step, related'', shows⟩

end Communication

/-! ## The correspondence -/

/-- **The named π-calculus and the store with its ledger correspond weakly**: heating is silent, its potential the
unheated structure of the atoms, communication is observed, and a state shows the process it reads back. -/
def correspondence (publicNames : Finset Name) : WeakCorrespondence source (target publicNames) where
  related := Related publicNames
  shows := Shows
  shows_unique := shows_unique
  potential := fun _ σ => potential σ
  readStep := readStep
  forward := forward

/-- **The store of a process**: its one atom, nothing issued. -/
def initial (P : Process) : State := (⟨[], {(P, 0)}⟩, ∅)

/-- **A process is related to its store** when it replicates nothing and its free names are public. -/
theorem initial_related {publicNames : Finset Name} {P : Process} (closed : P.freeNames ⊆ publicNames)
    (unreplicated : replicationFree P = true) : Related publicNames (key P) (initial P) := by
  refine ⟨⟨fun e member => absurd member List.not_mem_nil, fun o member => ?_, ?_, fun n member => ?_⟩,
    [], [(P, 0)], ⟨List.nodup_nil, fun n => ?_, List.nodup_singleton _, fun o => ?_⟩, ?_⟩
  · rw [show o = (P, 0) from Finset.mem_singleton.mp member]
    exact unreplicated
  · intro n member
    rcases member with ⟨e, inEquations, -⟩ | ⟨o, present, free, notPublic⟩
    · exact absurd inEquations List.not_mem_nil
    · rw [show o = (P, 0) from Finset.mem_singleton.mp present] at free
      exact absurd (closed free) notPublic
  · simp [initial] at member
  · simp [initial]
  · simp [initial]
  · exact key_eq_of_congruent (Congruent.nilRight P)

#print axioms nuList_filter
#print axioms admits_firing
#print axioms heat_atom
#print axioms heat_all
#print axioms communicate_of_cold
#print axioms forward
#print axioms correspondence
#print axioms initial_related

end Mettapedia.GSLT.Compilation.Hosting.Restriction
