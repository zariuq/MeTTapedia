module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification.PatternAnswers
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification.StuckWriting

/-!
# The check's solution, read in the calculus

A firing that asks for a most general solution is admitted only where the specification's check
finds the solver's solution `σ` most general (`hoGeneralOK`), and the check compares terms as its
writer (`hoWrite`) writes them out under `σ`. This file reads those comparisons in the calculus,
for equations between closed erased terms with no generative name at a scope level.

* **The writer reads only the unknowns of the term** (`hoInstance_congr`, `hoSW_congr`). So the
  writer law holds with written-ness asked only on the term's own unknowns
  (`hoWrite_sw_on_keys`): the solver's solution is checked written out on the unknowns of the
  equations, not everywhere.
* **Under a checked solution the writer writes erasures out by structure**
  (`hoWrite_erase_of_generalOK`): on a term whose metavariables are those of the equations, each
  applied unknown is η-long or stands for an unknown (`writable_of_generalOK`), as the check's
  reading of the solver's values gives (`generalOK_reading`).
* **The check's solution is read as the calculus's principal answer** (`checked_reading`): the
  equations written out alike give the principal answer `σc`, and every term over the equations'
  metavariables is written out as the erasure of its instance along `σc`, under a key map that is
  one to one on what those instances mention. So the check's comparisons of such terms are
  comparisons of instances along `σc` (`checked_same_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open TCalcSpec.HigherOrder

/-! ## The writer reads only the unknowns of the term -/

theorem mem_hoKeys_of_keyOf {x : Raw} {key : TCalcSpec.VarKey} (known : hoKeyOf x = some key) :
    key ∈ hoKeys x [] := by
  cases x <;> simp_all [hoKeyOf, hoKeys]

/-- The unknown a text marker copies is an unknown of its arguments. -/
theorem hoTextArg_key {f : String} {args : List Raw} {key : TCalcSpec.VarKey}
    (text : hoTextArg f args = some key) : ∃ t ∈ args, key ∈ hoKeys t [] := by
  unfold hoTextArg at text
  split at text
  · split at text
    · next x => exact ⟨x, List.mem_singleton_self x, mem_hoKeys_of_keyOf text⟩
    · cases text
  · cases text

mutual
/-- **The unknowns an applied unknown is applied to are unknowns of the term.** -/
theorem mem_hoKeys_of_heads : ∀ (t : Raw) (p : TCalcSpec.VarKey × List Raw),
    p ∈ hoHeads t → p.1 ∈ hoKeys t []
  | .lam b, p, inside => by
      simpa only [hoKeys] using mem_hoKeys_of_heads b p (by simpa only [hoHeads] using inside)
  | .app f args, p, inside => by
      simp only [hoHeads, List.mem_append] at inside
      simp only [hoKeys]
      rw [mem_hoKeysList]
      rcases inside with head | later
      · unfold hoHeadOf at head
        split at head
        · split at head
          · next h a rest =>
              split at head
              · next key known =>
                  rw [List.mem_singleton] at head
                  subst head
                  exact Or.inl ⟨h, List.mem_cons_self .., mem_hoKeys_of_keyOf known⟩
              · simp at head
          · simp at head
        · simp at head
      · exact Or.inl (mem_hoKeysList_of_heads args p later)
  | .var _, _, inside | .loc _, _, inside | .bvar _, _, inside | .code _, _, inside
  | .str _, _, inside | .name _, _, inside | .fresh _, _, inside => by simp [hoHeads] at inside

theorem mem_hoKeysList_of_heads : ∀ (ts : List Raw) (p : TCalcSpec.VarKey × List Raw),
    p ∈ hoHeadsList ts → ∃ t ∈ ts, p.1 ∈ hoKeys t []
  | [], _, inside => by simp [hoHeadsList] at inside
  | t :: ts, p, inside => by
      simp only [hoHeadsList, List.mem_append] at inside
      rcases inside with first | rest
      · exact ⟨t, List.mem_cons_self .., mem_hoKeys_of_heads t p first⟩
      · obtain ⟨u, uIn, found⟩ := mem_hoKeysList_of_heads ts p rest
        exact ⟨u, List.mem_cons_of_mem _ uIn, found⟩
end

mutual
/-- **The instance of a term reads only its unknowns.** -/
theorem hoInstance_congr {τ τ' : HOSolution} : ∀ (d : Nat) (t : Raw),
    (∀ k ∈ hoKeys t [], τ k = τ' k) → hoInstance τ d t = hoInstance τ' d t
  | _, .var i, same => by
      simp only [hoInstance, same (.vFrame i) (by simp [hoKeys])]
  | _, .loc i, same => by
      simp only [hoInstance, same (.vLocal i) (by simp [hoKeys])]
  | d, .lam b, same => by
      simp only [hoInstance]
      rw [hoInstance_congr (d + 1) b (fun k inside => same k (by simpa only [hoKeys] using inside))]
  | d, .app f args, same => by
      have inArgs : ∀ k, (∃ t ∈ args, k ∈ hoKeys t []) → τ k = τ' k := fun k found =>
        same k (by simp only [hoKeys]; exact (mem_hoKeysList args [] k).mpr (Or.inl found))
      simp only [hoInstance]
      cases text : hoTextArg f args with
      | some key => simp only [inArgs key (hoTextArg_key text)]
      | none => simp only [hoInstanceList_congr d args inArgs]
  | _, .bvar _, _ | _, .code _, _ | _, .str _, _ | _, .name _, _ | _, .fresh _, _ => rfl

theorem hoInstanceList_congr {τ τ' : HOSolution} : ∀ (d : Nat) (ts : List Raw),
    (∀ k, (∃ t ∈ ts, k ∈ hoKeys t []) → τ k = τ' k) →
      hoInstanceList τ d ts = hoInstanceList τ' d ts
  | _, [], _ => rfl
  | d, t :: ts, same => by
      simp only [hoInstanceList]
      rw [hoInstance_congr d t (fun k inside => same k ⟨t, List.mem_cons_self .., inside⟩),
        hoInstanceList_congr d ts (fun k ⟨u, uIn, inside⟩ =>
          same k ⟨u, List.mem_cons_of_mem _ uIn, inside⟩)]
end

/-- An application of an unknown is written out reading the solution at that unknown only. -/
theorem hoSWAppFrom_congr {τ τ' : HOSolution} (d : Nat) (f : String) (args written : List Raw)
    (same : ∀ h a rest key, args = h :: a :: rest → hoKeyOf h = some key → τ key = τ' key) :
    hoSWAppFrom τ d f args written = hoSWAppFrom τ' d f args written := by
  unfold hoSWAppFrom
  split
  · split
    · next h a rest _ wtl =>
        split
        · next key known => simp only [hoSWApply, same h a rest key rfl known]
        · rfl
    · rfl
  · rfl

mutual
/-- **Writing out by structure reads only the unknowns of the term.** -/
theorem hoSW_congr {τ τ' : HOSolution} : ∀ (d : Nat) (t : Raw),
    (∀ k ∈ hoKeys t [], τ k = τ' k) → hoSW τ d t = hoSW τ' d t
  | _, .var i, same => by
      simp only [hoSW, hoSWKey, same (.vFrame i) (by simp [hoKeys])]
  | _, .loc i, same => by
      simp only [hoSW, hoSWKey, same (.vLocal i) (by simp [hoKeys])]
  | d, .lam b, same => by
      simp only [hoSW]
      rw [hoSW_congr (d + 1) b (fun k inside => same k (by simpa only [hoKeys] using inside))]
  | d, .app f args, same => by
      have inArgs : ∀ k, (∃ t ∈ args, k ∈ hoKeys t []) → τ k = τ' k := fun k found =>
        same k (by simp only [hoKeys]; exact (mem_hoKeysList args [] k).mpr (Or.inl found))
      simp only [hoSW]
      rw [hoSWList_congr d args inArgs]
      exact hoSWAppFrom_congr d f args _ (fun h a rest key split known =>
        inArgs key ⟨h, by rw [split]; exact List.mem_cons_self .., mem_hoKeys_of_keyOf known⟩)
  | _, .bvar _, _ | _, .code _, _ | _, .str _, _ | _, .name _, _ | _, .fresh _, _ => rfl

theorem hoSWList_congr {τ τ' : HOSolution} : ∀ (d : Nat) (ts : List Raw),
    (∀ k, (∃ t ∈ ts, k ∈ hoKeys t []) → τ k = τ' k) → hoSWList τ d ts = hoSWList τ' d ts
  | _, [], _ => rfl
  | d, t :: ts, same => by
      simp only [hoSWList]
      rw [hoSW_congr d t (fun k inside => same k ⟨t, List.mem_cons_self .., inside⟩),
        hoSWList_congr d ts (fun k ⟨u, uIn, inside⟩ =>
          same k ⟨u, List.mem_cons_of_mem _ uIn, inside⟩)]
end

/-- Whether an applied unknown is written out by structure depends on its value only. -/
theorem writableHead_congr {τ τ' : HOSolution} {p : TCalcSpec.VarKey × List Raw}
    (same : τ p.1 = τ' p.1) : WritableHead τ p ↔ WritableHead τ' p := by
  unfold WritableHead HOEtaLongP hoValue
  rw [same]

/-- A solution restricted to some unknowns: it gives no value to the others. -/
def restrictTo (keys : List TCalcSpec.VarKey) (τ : HOSolution) : HOSolution := fun k =>
  if k ∈ keys then τ k else none

/-- **The writer law, with written-ness asked on the term's own unknowns.** On a term with
nothing left to perform and no text, with enough steps, the writer writes out by structure where
each value of an unknown of the term is written out and each applied unknown is η-long or stands
for an unknown. -/
theorem hoWrite_sw_on_keys {τ : HOSolution} {n : Nat} {t : Raw}
    (written : ∀ k ∈ hoKeys t [], ∀ v, τ k = some v → hoIsNormal v = true)
    (steps : hoSize t ≤ n) (normal : hoIsNormal t = true) (noText : hoHasText t = false)
    (heads : ∀ p ∈ hoHeads t, WritableHead τ p) :
    hoWrite false n τ t = hoSW τ 0 t := by
  let τ' := restrictTo (hoKeys t []) τ
  have agree : ∀ k ∈ hoKeys t [], τ' k = τ k := fun k inside => by
    simp only [τ', restrictTo, inside, ↓reduceIte]
  have written' : τ'.Written := by
    intro k v value
    simp only [τ', restrictTo] at value
    split at value
    · next inside => exact written k inside v value
    · cases value
  have heads' : ∀ p ∈ hoHeads t, WritableHead τ' p := fun p inside =>
    (writableHead_congr (agree p.1 (mem_hoKeys_of_heads t p inside))).mpr (heads p inside)
  have write : hoWrite false n τ t = hoWrite false n τ' t := by
    unfold hoWrite
    rw [hoInstance_congr 0 t (fun k inside => (agree k inside).symm)]
  rw [write, hoWrite_sw_of_writable written' steps normal noText heads',
    hoSW_congr 0 t agree]

/-! ## What the check's renaming apart outside the equations says -/

/-- Two elements of a list that a map sends to one value are one, where the values found are
distinct. -/
theorem filterMap_nodup_inj {α β : Type} {f : α → Option β} {j : β} :
    ∀ {l : List α}, (l.filterMap f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = some j →
      f y = some j → x = y
  | [], _, _, _, inside, _, _, _ => by simp at inside
  | a :: l, nodup, x, y, xIn, yIn, fx, fy => by
      rw [List.filterMap_cons] at nodup
      cases fa : f a with
      | none =>
          rw [fa] at nodup
          rcases List.mem_cons.mp xIn with rfl | xIn'
          · rw [fa] at fx
            cases fx
          rcases List.mem_cons.mp yIn with rfl | yIn'
          · rw [fa] at fy
            cases fy
          exact filterMap_nodup_inj nodup xIn' yIn' fx fy
      | some b =>
          rw [fa] at nodup
          obtain ⟨notIn, nodup'⟩ := List.nodup_cons.mp nodup
          rcases List.mem_cons.mp xIn with rfl | xIn' <;> rcases List.mem_cons.mp yIn with rfl | yIn'
          · rfl
          · rw [fa] at fx
            cases fx
            exact absurd (List.mem_filterMap.mpr ⟨y, yIn', fy⟩) notIn
          · rw [fa] at fy
            cases fy
            exact absurd (List.mem_filterMap.mpr ⟨x, xIn', fx⟩) notIn
          · exact filterMap_nodup_inj nodup' xIn' yIn' fx fy

theorem mem_foldl_value_keys (σ : HOSolution) (x : TCalcSpec.VarKey) :
    ∀ (ks acc : List TCalcSpec.VarKey),
      x ∈ ks.foldl (fun acc k => hoKeys (hoValue σ k) acc) acc ↔
        (∃ k ∈ ks, x ∈ hoKeys (hoValue σ k) []) ∨ x ∈ acc
  | [], acc => by simp
  | k :: ks, acc => by
      rw [List.foldl_cons, mem_foldl_value_keys σ x ks, mem_hoKeys]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (found | here | there)
        · exact Or.inl (Or.inr found)
        · exact Or.inl (Or.inl here)
        · exact Or.inr there
      · rintro ((here | found) | there)
        · exact Or.inr (Or.inl here)
        · exact Or.inl found
        · exact Or.inr (Or.inr there)

theorem termOfKey_of_keyOf {t : Raw} {j : TCalcSpec.VarKey} (known : hoKeyOf t = some j) :
    t = hoTermOfKey j := by
  cases t <;> simp [hoKeyOf] at known <;> subst known <;> rfl

/-- **What the check's renaming apart says** (`hoApartOutside`): each key of `others` outside
`eqKeys` stands under `σ` for an unknown that no value of `σ` on `eqKeys` mentions, and distinct
such keys stand for distinct unknowns. -/
theorem apartOutside_facts {eqKeys others : List TCalcSpec.VarKey} {σ : HOSolution}
    (apart : hoApartOutside eqKeys others σ = true) :
    (∀ k ∈ others, k ∉ eqKeys → ∃ j, hoValue σ k = hoTermOfKey j ∧
      ∀ k' ∈ eqKeys, j ∉ hoKeys (hoValue σ k') []) ∧
    (∀ k ∈ others, ∀ k' ∈ others, k ∉ eqKeys → k' ∉ eqKeys →
      hoKeyOf (hoValue σ k) = hoKeyOf (hoValue σ k') → (hoKeyOf (hoValue σ k)).isSome → k = k') := by
  unfold hoApartOutside at apart
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at apart
  obtain ⟨allSome, nodup, notUsed⟩ := apart
  have outsideOf : ∀ k ∈ others, k ∉ eqKeys →
      k ∈ others.eraseDups.filter fun k => !eqKeys.contains k := by
    intro k inOthers notEq
    exact List.mem_filter.mpr ⟨List.mem_eraseDups.mpr inOthers, by simpa using notEq⟩
  rw [List.filterMap_map] at nodup notUsed
  refine ⟨?_, ?_⟩
  · intro k inOthers notEq
    obtain ⟨j, found⟩ := Option.isSome_iff_exists.mp
      (allSome _ (List.mem_map_of_mem (outsideOf k inOthers notEq)))
    refine ⟨j, termOfKey_of_keyOf found, fun k' inEq inKeys => ?_⟩
    have fresh := notUsed j (List.mem_filterMap.mpr ⟨k, outsideOf k inOthers notEq, found⟩)
    have used := (mem_foldl_value_keys σ j eqKeys []).mpr (Or.inl ⟨k', inEq, inKeys⟩)
    rw [List.contains_iff_mem.mpr used] at fresh
    exact absurd fresh (by decide)
  · intro k inOthers k' inOthers' notEq notEq' same isSome
    obtain ⟨j, found⟩ := Option.isSome_iff_exists.mp isSome
    exact filterMap_nodup_inj nodup (outsideOf k inOthers notEq) (outsideOf k' inOthers' notEq')
      found (by show hoKeyOf (hoValue σ k') = some j; rw [← same]; exact found)

/-! ## Under a checked solution the writer writes erasures out by structure -/

section Checked

variable {V : Type} {source : V → MetaArity tcalcSignature} {keySource : V → TCalcSpec.VarKey}

/-- **Each applied unknown of an erasure is written out by structure** under a solution the check
finds most general, where each metavariable of the term is one of the equations' or one the
solution leaves standing for an unknown: it is η-long, or it stands for an unknown. -/
theorem writable_of_generalOK (injective : Function.Injective keySource)
    (store : List (Term (signature tcalcSignature source) [] () ×
      Term (signature tcalcSignature source) [] ()))
    {lv : HOScope} {fuel : Nat} {σ : HOSolution}
    (general : hoGeneralOK lv fuel (eraseStore keySource store)
      (hoEquationKeys (eraseStore keySource store)) σ = true)
    (unleveled : ∀ m, lv.name m = 0) {Γ : Ctx tcalcSignature} {s : Unit}
    (t : Term (signature tcalcSignature source) Γ s)
    (supported : ∀ v ∈ support t, Equational keySource store v ∨
      ∃ j, hoValue σ (keySource v) = hoTermOfKey j) :
    ∀ p ∈ hoHeads (erase keySource t), WritableHead σ p := by
  obtain ⟨μ, -, freeStuck, -, boundRead, -⟩ := generalOK_reading injective store general unleveled
  intro p inside
  obtain ⟨v, occurs, isKey, counted⟩ := heads_erase keySource t p inside
  have positive : 0 < p.2.length := by
    cases arguments : p.2 with
    | nil => exact absurd arguments (hoHeads_args_ne _ p inside)
    | cons _ _ => simp
  rcases supported v occurs with isEquational | ⟨j, stuck⟩
  · by_cases isFree : Unbound keySource (Equational keySource store) μ v
    · exact Or.inr ⟨answerKey σ keySource v, by rw [isKey]; exact freeStuck v isFree⟩
    · obtain ⟨-, -, -, b, value, noHead⟩ := boundRead v isEquational isFree
      refine Or.inl ⟨hoLams (source v).1.length b, b, ?_, ?_, Or.inr noHead⟩
      · rw [isKey]
        exact some_of_value_lams (by rw [← counted]; exact positive) value
      · rw [counted, hoPeel_hoLams]
  · exact Or.inr ⟨j, by rw [isKey]; exact stuck⟩

/-- **Under a solution the check finds most general, the writer writes an erasure out by
structure**, where each metavariable of the term is one of the equations' or one the solution
leaves standing for an unknown. -/
theorem hoWrite_erase_of_generalOK (injective : Function.Injective keySource)
    (store : List (Term (signature tcalcSignature source) [] () ×
      Term (signature tcalcSignature source) [] ()))
    {lv : HOScope} {fuel : Nat} {σ : HOSolution}
    (general : hoGeneralOK lv fuel (eraseStore keySource store)
      (hoEquationKeys (eraseStore keySource store)) σ = true)
    (unleveled : ∀ m, lv.name m = 0) {s : Unit} (t : Term (signature tcalcSignature source) [] s)
    (supported : ∀ v ∈ support t, Equational keySource store v ∨
      ∃ j, hoValue σ (keySource v) = hoTermOfKey j) {n : Nat}
    (steps : hoSize (erase keySource t) ≤ n) :
    hoWrite false n σ (erase keySource t) = hoSW σ 0 (erase keySource t) := by
  obtain ⟨-, -, -, -, -, normal⟩ := generalOK_reading injective store general unleveled
  apply hoWrite_sw_on_keys _ steps (erase_normal keySource t) (erase_noText keySource t)
    (writable_of_generalOK injective store general unleveled t supported)
  intro k inside v value
  obtain ⟨u, occurs, rfl⟩ := (mem_hoKeys_erase keySource t k).mp inside
  rcases supported u occurs with isEquational | ⟨j, stuck⟩
  · have written := normal _ isEquational
    rwa [hoValue, value, Option.getD_some] at written
  · rw [hoValue, value, Option.getD_some] at stuck
    rw [stuck]
    cases j <;> rfl

/-! ## The check's solution is read as the calculus's principal answer -/

/-- **The check's solution, read in the calculus.** Take equations between closed erased terms,
written out alike by the specification's writer under a solution `σ` that its check finds most
general, with no generative name at a scope level and enough steps. Take also a set `outside` of
metavariables outside the equations that `σ` keeps apart: each stands for an unknown, its
`answerKey`, which no value of `σ` on the equations' unknowns mentions, distinct ones for distinct
metavariables. Then there is a principal answer `σc` of the equations at `Frames.contextual` and a
set `free` of metavariables such that:
* every metavariable outside the equations goes to itself;
* every closed term over the equations' metavariables and `outside`, with enough steps, is written
  out as the erasure of its instance along `σc`, under the key map `answerKey σ keySource`, and
  that instance mentions only metavariables of `free`;
* `answerKey σ keySource` is one to one on `free`. -/
theorem checked_reading (injective : Function.Injective keySource)
    (store : List (Term (signature tcalcSignature source) [] () ×
      Term (signature tcalcSignature source) [] ()))
    {lv : HOScope} {fuel n : Nat} {σ : HOSolution}
    (general : hoGeneralOK lv fuel (eraseStore keySource store)
      (hoEquationKeys (eraseStore keySource store)) σ = true)
    (unleveled : ∀ m, lv.name m = 0)
    (steps : ∀ e ∈ store, hoSize (erase keySource e.1) ≤ n ∧ hoSize (erase keySource e.2) ≤ n)
    (solves : ∀ e ∈ store,
      hoWrite false n σ (erase keySource e.1) = hoWrite false n σ (erase keySource e.2))
    (outside : V → Prop)
    (outsideStuck : ∀ u, outside u → ¬ Equational keySource store u ∧
      hoValue σ (keySource u) = hoTermOfKey (answerKey σ keySource u))
    (outsideApart : ∀ u, outside u → ∀ v, Equational keySource store v →
      answerKey σ keySource u ∉ hoKeys (hoValue σ (keySource v)) [])
    (outsideInjective : ∀ u u', outside u → outside u' →
      answerKey σ keySource u = answerKey σ keySource u' → u = u') :
    ∃ (σc : Assignment source source) (free : V → Prop),
      (Interface.Frames.contextual tcalcSignature).Principal (a := ⟨V, source⟩)
        (m := ⟨V, source⟩) (observeStore store) σc ∧
      (∀ v, ¬ Equational keySource store v → σc v = generator source v) ∧
      (∀ t : Term (signature tcalcSignature source) [] (),
        (∀ v ∈ support t, Equational keySource store v ∨ outside v) →
        hoSize (erase keySource t) ≤ n →
        hoWrite false n σ (erase keySource t) = erase (answerKey σ keySource) (instantiate σc t) ∧
          Bounded free (instantiate σc t)) ∧
      (∀ m m', free m → free m' → answerKey σ keySource m = answerKey σ keySource m' → m = m') := by
  have onStore : ∀ e ∈ store, ∀ u, u ∈ support e.1 ∨ u ∈ support e.2 →
      Equational keySource store u := fun e inside u occurs =>
    (mem_equationKeys keySource store (keySource u)).mpr ⟨e, inside, u, occurs, rfl⟩
  have structural : ∀ e ∈ store, hoSW σ 0 (erase keySource e.1) = hoSW σ 0 (erase keySource e.2) := by
    intro e inside
    rw [← hoWrite_erase_of_generalOK injective store general unleveled e.1
        (fun u occurs => Or.inl (onStore e inside u (Or.inl occurs))) (steps e inside).1,
      ← hoWrite_erase_of_generalOK injective store general unleveled e.2
        (fun u occurs => Or.inl (onStore e inside u (Or.inr occurs))) (steps e inside).2]
    exact solves e inside
  obtain ⟨σc, free, stands, outsideGen, bounded, freeInjective, freeFacts, principal⟩ :=
    principal_of_solution injective store general unleveled structural
  refine ⟨σc, fun u => free u ∨ outside u, principal, outsideGen, ?_, ?_⟩
  · intro t supported size
    have standsAll : ∀ u ∈ support t, Stands (answerKey σ keySource) σ (keySource u) (σc u) := by
      intro u occurs
      rcases supported u occurs with isEquational | isOutside
      · exact stands u isEquational
      · rw [outsideGen u (outsideStuck u isOutside).1]
        exact stands_of_unknown u (selfArgs (T := signature tcalcSignature source) (source u).1)
          (outsideStuck u isOutside).2 (eraseArgs_selfArgs (answerKey σ keySource) (source u).1)
    refine ⟨?_, ?_⟩
    · rw [hoWrite_erase_of_generalOK injective store general unleveled t
        (fun u occurs => (supported u occurs).imp id
          (fun isOutside => ⟨_, (outsideStuck u isOutside).2⟩)) size]
      exact (erase_instantiate_of_stands σc σ t standsAll).symm
    · refine bounded_instantiate (fun u => free u ∨ outside u) σc t ?_
      intro u occurs
      rcases supported u occurs with isEquational | isOutside
      · exact fun w inW => Or.inl (bounded u isEquational w inW)
      · rw [outsideGen u (outsideStuck u isOutside).1]
        intro w inW
        rw [support_generator, List.mem_singleton] at inW
        subst inW
        exact Or.inr isOutside
  · -- the answer key is one to one on the free metavariables and the outside ones together
    have freeUsed : ∀ m, free m → answerKey σ keySource m ∈ hoKeys (hoValue σ (keySource m)) [] :=
      fun m isFree => by rw [(freeFacts m isFree).2, mem_hoKeys_termOfKey]
    rintro m m' (isFree | isOutside) (isFree' | isOutside') keys
    · exact freeInjective m m' isFree isFree' keys
    · exact absurd (keys ▸ freeUsed m isFree) (outsideApart m' isOutside' m (freeFacts m isFree).1)
    · exact absurd (keys.symm ▸ freeUsed m' isFree')
        (outsideApart m isOutside m' (freeFacts m' isFree').1)
    · exact outsideInjective m m' isOutside isOutside' keys

/-- **The check's comparisons are comparisons of instances along the principal answer.** Under the
reading of `checked_reading`, two closed terms over the equations' metavariables are written out as
one term exactly when their instances along `σc` are one term. -/
theorem checked_same_iff
    {store : List (Term (signature tcalcSignature source) [] () ×
      Term (signature tcalcSignature source) [] ())}
    {σ : HOSolution} {n : Nat} {σc : Assignment source source} {free : V → Prop}
    (writes : ∀ t : Term (signature tcalcSignature source) [] (),
      (∀ v ∈ support t, Equational keySource store v) → hoSize (erase keySource t) ≤ n →
      hoWrite false n σ (erase keySource t) = erase (answerKey σ keySource) (instantiate σc t) ∧
        Bounded free (instantiate σc t))
    (freeInjective : ∀ m m', free m → free m' →
      answerKey σ keySource m = answerKey σ keySource m' → m = m')
    {a b : Term (signature tcalcSignature source) [] ()}
    (supportedA : ∀ v ∈ support a, Equational keySource store v)
    (supportedB : ∀ v ∈ support b, Equational keySource store v)
    (sizeA : hoSize (erase keySource a) ≤ n) (sizeB : hoSize (erase keySource b) ≤ n) :
    hoWrite false n σ (erase keySource a) = hoWrite false n σ (erase keySource b) ↔
      instantiate σc a = instantiate σc b := by
  obtain ⟨writtenA, boundedA⟩ := writes a supportedA sizeA
  obtain ⟨writtenB, boundedB⟩ := writes b supportedB sizeB
  rw [writtenA, writtenB]
  constructor
  · exact erase_injective_on (answerKey σ keySource) _ _
      (fun m inM m' inM' keys => freeInjective m m' (boundedA m inM) (boundedB m' inM') keys)
  · intro same
    rw [same]

end Checked

#print axioms mem_hoKeys_of_heads
#print axioms hoInstance_congr
#print axioms hoSW_congr
#print axioms hoWrite_sw_on_keys
#print axioms writable_of_generalOK
#print axioms hoWrite_erase_of_generalOK
#print axioms checked_reading
#print axioms checked_same_iff

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification
