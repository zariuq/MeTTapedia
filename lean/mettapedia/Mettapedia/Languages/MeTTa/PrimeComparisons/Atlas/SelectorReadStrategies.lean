module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleComposition

/-!
# The three strategies through the selector, for an operand that reads the world

The selector program offers three strategies for an operand `(color)`: by need (`(use Share (color))`),
by value (`(use Value (color))`) and by name (`(use Fresh (color))`). For operands that yield the same
values in every world, all three are exact through one interface (`ExampleComposition.strategies_scoped_in`).
An operand that reads a space, `(match seen $y $y)`, yields no fixed values
(`ExampleComposition.read_not_yields`): its answers depend on the world.

This module completes the comparison through the selector program itself, for that read, with
predictions indexed by the world. By value and by need the read runs once, and every run answers the
diagonal of the rows (`ExampleComposition.value_read_outcomes`, `ExampleComposition.need_read_outcomes`).
By name the read runs at each use, and every run answers their product (`name_read_outcomes`).

**By name.** The system (`nameReadSystem`) holds its positions under the rely condition that the scope
counter does not decrease and spaces are unchanged; no position of the selector or of the read writes a
space. Its positions:

* the first read, before and after reading (`firstReadF`, `firstRetF`), indexed by the world through the
  rows of `seen`;
* the positions between the two uses, with the first use's result (`ExampleComposition.MidPosS`), for the
  result the read gives (`first_read`);
* the second read, copied at a scope above the first use's names, before and after reading
  (`secondReadF`, `secondRetF`);
* the pair continuation (`ExampleComposition.PairContS`), for the second use's result (`second_read`).

The selector's first steps are forced (`ExampleComposition.outcomes_single_dead`).

**The three-way comparison** (`selector_read_strategies`, `selector_read_name_ne`): through the actual
selector, from every world whose `seen` holds rows with closed atoms, by need and by value answer the
diagonal of the rows and by name their product; with two or more rows these differ.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.SelectorReadStrategies

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage
open Elaboration Toolkit PositionSystems FrameLaws ExampleLiveRevision StoreSupport ExampleComposition

variable {Q : Program mkeys [] () MTy} {supply : ℕ → MClosed}

/-! ## The read's results, as the resampling selector's uses -/

/-- The read's pattern copied at scope `c`. -/
abbrev yAt (c : ℕ) : MData := foD [c] [15] 0

theorem outsideF : ∀ s ∈ ({[15]} : Set (List ℕ)), s ∉ freshSites := by
  intro s hs
  rw [Set.mem_singleton_iff.mp hs]
  simp [freshSites]

theorem live_firstRead (c c₁ s : ℕ) (g : MClosed) : Solvable (headF c ++ rowUse s (rowOfClosed g) (yAt c₁)) := by
  rw [rowUse_closedAt]
  refine solvable_bind_fresh ?_ (by rw [support_inclM]; exact Set.notMem_empty _) (live_colorStoreF .written c)
  intro h
  exact fo_site_ne (by decide) (mem_headF h)

/-- **The first read's result is a first use's result**: the row holding `g`, read at scope `s` by the read
copied at `c₁`, binds its fresh name, below the floor `c₁ + 1`. -/
theorem first_read (c c₁ s : ℕ) (g : MClosed) :
    FirstS {[15]} c (rowUse s (rowOfClosed g) (yAt c₁)) (yAt c₁) g (c₁ + 1) := by
  have fresh : fo [c₁] [15] 0 ∉ storeSupport (headF c ++ []) := by
    rw [List.append_nil]
    intro h
    exact fo_site_ne (by decide) (mem_headF h)
  refine ⟨?_, ?_, ?_, ⟨live_firstRead c c₁ s g, fun target σ solved => ?_⟩⟩
  · rw [rowUse_closedAt]
    exact (FreshBindings.snoc (K := headF c) (L := []) FreshBindings.nil fresh
      (by rw [support_inclM]; exact Set.notMem_empty _)).keepsPrincipal
  · intro x hx
    rw [rowUse_closedAt, storeSupport_singleton, support_foD, support_inclM, Set.union_empty,
      Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨Set.mem_singleton_iff.mpr rfl, fun i hi => by simp at hi; omega⟩
  · intro x hx
    rw [support_foD, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨Set.mem_singleton_iff.mpr rfl, fun i hi => by simp at hi; omega⟩
  · have member : (yAt c₁, incl g) ∈ headF c ++ rowUse s (rowOfClosed g) (yAt c₁) := by
      rw [rowUse_closedAt]
      simp
    rw [solved _ member, incl, Rigid.instantiate_include]

/-- The second read, copied at a scope `c₂` at or above the first use's floor, binds a name fresh for
everything before it. -/
theorem fresh_second {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} {f₁ : ℕ}
    (first : FirstS {[15]} c L₁ t₁ g₁ f₁) (n : ℕ) {c₂ : ℕ} (above : f₁ ≤ c₂) :
    fo [c₂] [15] 0 ∉ storeSupport (head2 c L₁ t₁ n) := by
  intro h
  rcases head2_names first n h with ⟨-, below⟩ | inFresh
  · have := below c₂ (List.mem_singleton_self _)
    omega
  · simp [freshSites] at inFresh

theorem live_secondRead {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} {f₁ : ℕ}
    (first : FirstS {[15]} c L₁ t₁ g₁ f₁) (n : ℕ) {c₂ : ℕ} (above : f₁ ≤ c₂) (s : ℕ) (h : MClosed) :
    Solvable (head2 c L₁ t₁ n ++ rowUse s (rowOfClosed h) (yAt c₂)) := by
  rw [rowUse_closedAt]
  exact solvable_bind_fresh (fresh_second first n above) (by rw [support_inclM]; exact Set.notMem_empty _)
    (live_head2S outsideF first n)

/-- **The second read's result is a second use's result**, below the floor `c₂ + 1`. -/
theorem second_read {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} {f₁ : ℕ}
    (first : FirstS {[15]} c L₁ t₁ g₁ f₁) (n : ℕ) {c₂ : ℕ} (above : f₁ ≤ c₂) (s : ℕ) (h : MClosed) :
    SecondS {[15]} c L₁ t₁ n (rowUse s (rowOfClosed h) (yAt c₂)) (yAt c₂) h (c₂ + 1) := by
  have fresh : fo [c₂] [15] 0 ∉ storeSupport (head2 c L₁ t₁ n ++ []) := by
    rw [List.append_nil]
    exact fresh_second first n above
  refine ⟨?_, ?_, ?_, ⟨live_secondRead first n above s h, fun target σ solved => ?_⟩⟩
  · rw [rowUse_closedAt]
    exact (FreshBindings.snoc (K := head2 c L₁ t₁ n) (L := []) FreshBindings.nil fresh
      (by rw [support_inclM]; exact Set.notMem_empty _)).keepsPrincipal
  · intro x hx
    rw [rowUse_closedAt, storeSupport_singleton, support_foD, support_inclM, Set.union_empty,
      Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨Set.mem_singleton_iff.mpr rfl, fun i hi => by simp at hi; omega⟩
  · intro x hx
    rw [support_foD, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨Set.mem_singleton_iff.mpr rfl, fun i hi => by simp at hi; omega⟩
  · have member : (yAt c₂, incl h) ∈ head2 c L₁ t₁ n ++ rowUse s (rowOfClosed h) (yAt c₂) := by
      rw [rowUse_closedAt]
      simp
    rw [solved _ member, incl, Rigid.instantiate_include]

/-- The pair continuation never writes a space. -/
theorem pairContS_keeps {b : Branch mkeys [] () MTy} {p : Multiset (Set MClosed)} {r f : ℕ}
    {w w' : World mkeys [] ()} {bs : Multiset (Branch mkeys [] () MTy)}
    (pos : PairContS {[15]} b p r f) (moved : Move D Q supply w b w' bs) : w'.spaces = w.spaces := by
  cases pos with
  | returned first second =>
      obtain ⟨rfl, -⟩ := letBind_inv moved
      rfl
  | bound first second m =>
      obtain ⟨rfl, -⟩ := ret_inv moved
      rfl
  | done first second m => exact (finished_no_move moved).elim


/-! ## By name through the selector, indexed by the world -/

/-- The read copied at `c₁`, as the first use of the resampling selector called at `c`. -/
def firstReadF (c c₁ : ℕ) : Branch mkeys [] () MTy :=
  ⟨headF c, .eval (.query spSeen (yAt c₁) (.ret (yAt c₁))), [frameAFAt c], []⟩

/-- The first use after reading, at scope `s`, the row holding `g`. -/
def firstRetF (c c₁ s : ℕ) (g : MClosed) : Branch mkeys [] () MTy :=
  ⟨headF c ++ rowUse s (rowOfClosed g) (yAt c₁), .eval (.ret (yAt c₁)), [frameAFAt c], []⟩

/-- The read copied at `c₂`, as the second use, after the first use's result. -/
def secondReadF (c : ℕ) (L₁ : List (Constraint mkeys [] ())) (t₁ : MData) (n c₂ : ℕ) : Branch mkeys [] () MTy :=
  ⟨head2 c L₁ t₁ n, .eval (.query spSeen (yAt c₂) (.ret (yAt c₂))), [frameBFAt c n], []⟩

/-- The second use after reading, at scope `s`, the row holding `h`. -/
def secondRetF (c : ℕ) (L₁ : List (Constraint mkeys [] ())) (t₁ : MData) (n c₂ s : ℕ) (h : MClosed) :
    Branch mkeys [] () MTy :=
  ⟨head2 c L₁ t₁ n ++ rowUse s (rowOfClosed h) (yAt c₂), .eval (.ret (yAt c₂)), [frameBFAt c n], []⟩

/-- The positions of the resampling selector using the read, in worlds whose `seen` holds rows with the
closed atoms `gs`: the first read predicts the product of the rows; each first value `g`, until the second
read, predicts its row of pairs; each second value, its pair. -/
inductive NameReadPos (gs : List MClosed) :
    World mkeys [] () → Branch mkeys [] () D.Ty → Multiset (Set MClosed) → ℕ → Prop
  | first {w : World mkeys [] ()} {c c₁ : ℕ} :
      w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _) → c₁ < w.scope →
      NameReadPos gs w (firstReadF c c₁) (prodOf gs) 15
  | firstRet {w : World mkeys [] ()} {c c₁ : ℕ} (s : ℕ) (g : MClosed) :
      w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _) → c₁ < w.scope →
      NameReadPos gs w (firstRetF c c₁ s g) (rowOf gs g) 14
  | mid {w : World mkeys [] ()} {b : Branch mkeys [] () D.Ty} {p : Multiset (Set MClosed)} {r f : ℕ} :
      MidPosS {[15]} gs 0 b p r f → f ≤ w.scope →
      w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _) → NameReadPos gs w b p r
  | second {w : World mkeys [] ()} {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed}
      {f₁ : ℕ} (first : FirstS {[15]} c L₁ t₁ g₁ f₁) (n c₂ : ℕ) : f₁ ≤ c₂ →
      w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _) →
      NameReadPos gs w (secondReadF c L₁ t₁ n c₂) (rowOf gs g₁) 5
  | secondRet {w : World mkeys [] ()} {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed}
      {f₁ : ℕ} (first : FirstS {[15]} c L₁ t₁ g₁ f₁) (n c₂ s : ℕ) (h : MClosed) : f₁ ≤ c₂ →
      NameReadPos gs w (secondRetF c L₁ t₁ n c₂ s h) {pairOf g₁ h} 4
  | pair {w : World mkeys [] ()} {b : Branch mkeys [] () D.Ty} {p : Multiset (Set MClosed)} {r f : ℕ} :
      PairContS {[15]} b p r f → f ≤ w.scope → NameReadPos gs w b p r

theorem name_first_futures (gs : List MClosed) (c c₁ s : ℕ) (w : World mkeys [] ())
    (held : w.spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _)) (lt : c₁ < w.scope) :
    ∀ hs : List MClosed, Futures (D := D) (NameReadPos gs w) ((hs.map (firstRetF c c₁ s) : List _) : Multiset _)
      (hs.map (rowOf gs)).sum ((hs.map fun _ => 14 : List ℕ) : Multiset ℕ)
  | [] => by simpa using Futures.zero
  | g :: rest => by
      have head : NameReadPos gs w (firstRetF c c₁ s g) (rowOf gs g) 14 := .firstRet s g held lt
      have tail := name_first_futures gs c c₁ s w held lt rest
      simp only [List.map_cons, List.sum_cons, ← Multiset.cons_coe] at tail ⊢
      exact Futures.cons head tail

theorem name_second_futures (gs : List MClosed) {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData}
    {g₁ : MClosed} {f₁ : ℕ} (first : FirstS {[15]} c L₁ t₁ g₁ f₁) (n c₂ s : ℕ) (above : f₁ ≤ c₂)
    (w : World mkeys [] ()) : ∀ hs : List MClosed,
    Futures (D := D) (NameReadPos gs w) ((hs.map (secondRetF c L₁ t₁ n c₂ s) : List _) : Multiset _)
      (hs.map fun h => ({pairOf g₁ h} : Multiset (Set MClosed))).sum ((hs.map fun _ => 4 : List ℕ) : Multiset ℕ)
  | [] => by simpa using Futures.zero
  | h :: rest => by
      have head : NameReadPos gs w (secondRetF c L₁ t₁ n c₂ s h) {pairOf g₁ h} 4 := .secondRet first n c₂ s h above
      have tail := name_second_futures gs first n c₂ s above w rest
      simp only [List.map_cons, List.sum_cons, ← Multiset.cons_coe] at tail ⊢
      exact Futures.cons head tail

/-- The rely condition of the by-name system: the scope counter does not decrease, and spaces are
unchanged. -/
def ScopeSpaces (w w' : World mkeys [] ()) : Prop := w.scope ≤ w'.scope ∧ w'.spaces = w.spaces

/-- **The by-name system of the selector using the read**, indexed by the world. -/
noncomputable def nameReadSystem (hQ : SelectorProgram Q readOperand) (gs : List MClosed) :
    RelySystem D Q supply (answers (D := D)) ScopeSpaces where
  Pos := NameReadPos gs
  live := by
    intro w b G r pos
    cases pos with
    | @first c c₁ held lt => exact live_colorStoreF .written c
    | @firstRet c c₁ s g held lt => exact (first_read c c₁ s g).determined.1
    | mid pos reached held =>
        cases pos with
        | returned first => exact first.determined.1
        | bound first n => exact live_store1S outsideF first n
        | running first n => exact live_store1S outsideF first n
        | calling first n => exact live_store1S outsideF first n
    | second first n c₂ above held => exact live_head2S outsideF first n
    | secondRet first n c₂ s h above => exact live_secondRead first n above s h
    | pair pos reached => exact (pairContS (Q := Q) (supply := supply) outsideF).live pos
  stable := by
    rintro w w' b G r ⟨le, same⟩ pos
    cases pos with
    | first held lt => exact .first ((congrFun same seenAddr).trans held) (lt_of_lt_of_le lt le)
    | firstRet s g held lt => exact .firstRet s g ((congrFun same seenAddr).trans held) (lt_of_lt_of_le lt le)
    | mid pos reached held => exact .mid pos (reached.trans le) ((congrFun same seenAddr).trans held)
    | second first n c₂ above held => exact .second first n c₂ above ((congrFun same seenAddr).trans held)
    | secondRet first n c₂ s h above => exact .secondRet first n c₂ s h above
    | pair pos reached => exact .pair pos (reached.trans le)
  move := by
    intro w b G r w' bs pos moved
    cases pos with
    | @first c c₁ held lt =>
        obtain ⟨h, det, rfl, rfl⟩ := query_inv moved
        have same := addressed_seen (live_colorStoreF .written c) det
        subst same
        refine ⟨⟨Nat.le_succ _, rfl⟩, _, 0, _, _, ?_,
          name_first_futures gs c c₁ w.scope w.fresh held (by show c₁ < w.scope + 1; omega) gs,
          by simp [answers, prodOf], ?_, by simp⟩
        · rw [held, add_zero, Multiset.map_coe, List.map_map]
          rfl
        · intro s member
          obtain ⟨_, -, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
          decide
    | @firstRet c c₁ s g held lt =>
        obtain ⟨rfl, rfl⟩ := ret_inv moved
        exact ⟨⟨le_refl _, rfl⟩, _, 0, _, _, (add_zero _).symm,
          Futures.single (NameReadPos.mid (MidPosS.returned (first_read c c₁ s g)) (by omega) held),
          by simp [answers], by simp, by simp⟩
    | mid pos reached held =>
        cases pos with
        | returned first =>
            obtain ⟨rfl, rfl⟩ := letBind_inv moved
            exact ⟨⟨Nat.le_succ _, rfl⟩, _, 0, _, _, (add_zero _).symm,
              Futures.single (NameReadPos.mid (MidPosS.bound first w.scope)
                (by show _ ≤ w.scope + 1; omega) held), by simp [answers], by simp, by simp⟩
        | bound first n =>
            obtain ⟨rfl, rfl⟩ := letStart_inv moved
            exact ⟨⟨le_refl _, rfl⟩, _, 0, _, _, (add_zero _).symm,
              Futures.single (NameReadPos.mid (MidPosS.running first n) reached held), by simp [answers], by simp,
              by simp⟩
        | @running c L₁ t₁ g₁ f₁ first n =>
            obtain ⟨θ, principal, rfl, rfl⟩ := run_inv moved
            have code : instantiate θ (codeFAt c) = color :=
              code_of_call (mode := "Fresh") (sc := [c]) (site := [102]) (y := sym "Fresh")
                (by simp [store1, headF, colorStoreF, callFIn, codeFAt]) principal.1
            refine ⟨⟨le_refl _, rfl⟩, {⟨store1 c L₁ t₁ n, .eval (.apply color), [frameBFAt c n], []⟩}, 0, _, _, ?_,
              Futures.single (NameReadPos.mid (MidPosS.calling first n) reached held), by simp [answers], by simp,
              by simp⟩
            rw [add_zero, hQ.reflect, code]
        | @calling c L₁ t₁ g₁ f₁ first n =>
            obtain ⟨bC, aC, split, deadC⟩ := hQ.colorSplit
            obtain ⟨rfl, rfl⟩ := apply_inv moved ⟨colorAt readOperand, by rw [split]; simp, live_head2S outsideF first n⟩
            obtain ⟨eqn, deadAll⟩ := call_split_dead (fs := [frameBFAt c n]) (ps := []) split
              (deadC · · w.scope (store1 c L₁ t₁ n))
            refine ⟨⟨Nat.le_succ _, rfl⟩, {secondReadF c L₁ t₁ n w.scope}, _, _, {5}, ?_,
              Futures.single (NameReadPos.second first n w.scope reached held), by simp [answers], by simp, deadAll⟩
            rw [eqn, Multiset.singleton_add]
            rfl
    | @second c L₁ t₁ g₁ f₁ first n c₂ above held =>
        obtain ⟨h, det, rfl, rfl⟩ := query_inv moved
        have same := addressed_seen (live_head2S outsideF first n) det
        subst same
        refine ⟨⟨Nat.le_succ _, rfl⟩, _, 0, _, _, ?_, name_second_futures gs first n c₂ w.scope above w.fresh gs,
          by simp [answers, rowOf], ?_, by simp⟩
        · rw [held, add_zero, Multiset.map_coe, List.map_map]
          rfl
        · intro s member
          obtain ⟨_, -, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp member)
          decide
    | @secondRet c L₁ t₁ g₁ f₁ first n c₂ s h above =>
        obtain ⟨rfl, rfl⟩ := ret_inv moved
        exact ⟨⟨le_refl _, rfl⟩, _, 0, _, _, (add_zero _).symm,
          Futures.single (NameReadPos.pair (PairContS.returned first (second_read first n above s h)) (Nat.zero_le _)),
          by simp [answers], by simp, by simp⟩
    | pair pos reached =>
        obtain ⟨L, dead, P, R, split, futures, count, ranks, deadAll⟩ :=
          (pairContS (Q := Q) (supply := supply) outsideF).move pos reached moved
        exact ⟨⟨move_scope_mono moved, pairContS_keeps pos moved⟩, L, dead, P, R, split,
          futures.mono fun ⟨_, le, pos'⟩ => NameReadPos.pair pos' le, count, ranks, deadAll⟩
  progress := by
    intro w b G r pos unfinished
    cases pos with
    | @first c c₁ held lt =>
        exact ⟨_, _, Move.query (D := D) (P := Q) (supply := supply) w (headF c) spSeen (yAt c₁) (.ret (yAt c₁))
          [frameAFAt c] [] seenAddr (determines_incl (live_colorStoreF .written c) seenAddr)⟩
    | firstRet s g held lt => exact ⟨_, _, .ret _ _ _ _ _⟩
    | mid pos reached held =>
        cases pos with
        | returned first => exact ⟨_, _, .letBind _ _ _ _ _ _ _ _⟩
        | bound first n => exact ⟨_, _, .letStart _ _ _ _ _ _ _ _⟩
        | running first n =>
            obtain ⟨θ, principal⟩ := principal_store1S outsideF first n
            exact ⟨_, _, .run _ _ _ _ _ θ principal⟩
        | calling first n =>
            obtain ⟨_, _, split, _⟩ := hQ.colorSplit
            exact ⟨_, _, .apply _ _ _ _ _ ⟨colorAt readOperand, by rw [split]; simp, live_head2S outsideF first n⟩⟩
    | @second c L₁ t₁ g₁ f₁ first n c₂ above held =>
        exact ⟨_, _, Move.query (D := D) (P := Q) (supply := supply) w (head2 c L₁ t₁ n) spSeen (yAt c₂)
          (.ret (yAt c₂)) [frameBFAt c n] [] seenAddr (determines_incl (live_head2S outsideF first n) seenAddr)⟩
    | secondRet first n c₂ s h above => exact ⟨_, _, .ret _ _ _ _ _⟩
    | pair pos reached => exact (pairContS (Q := Q) (supply := supply) outsideF).progress pos unfinished w reached
  answer := by
    intro w b G r pos finished
    cases pos with
    | first held lt => exact absurd finished.1 (List.cons_ne_nil _ _)
    | firstRet s g held lt => exact absurd finished.1 (List.cons_ne_nil _ _)
    | mid pos reached held =>
        cases pos with
        | returned first => exact absurd finished.1 (List.cons_ne_nil _ _)
        | bound first n =>
            obtain ⟨-, t', focus⟩ := finished
            cases focus
        | running first n => exact absurd finished.1 (List.cons_ne_nil _ _)
        | calling first n => exact absurd finished.1 (List.cons_ne_nil _ _)
    | second first n c₂ above held => exact absurd finished.1 (List.cons_ne_nil _ _)
    | secondRet first n c₂ s h above => exact absurd finished.1 (List.cons_ne_nil _ _)
    | pair pos reached => exact (pairContS (Q := Q) (supply := supply) outsideF).answer pos finished

/-- **By name through the selector, a read is exact indexed by the world**: in every program carrying the
selector with `(color)` defined as `(match seen $y $y)`, from a world whose `seen` holds rows with the
closed atoms `gs`, every run of `(use Fresh (color))` answers the product of `gs`, `(Pair g h)` once for each
`g` and each `h`. The read runs at each use, each time from the world it finds. -/
theorem name_read_outcomes (hQ : SelectorProgram Q readOperand) (gs : List MClosed)
    (spaces : MClosed → Multiset (Row mkeys [] ()))
    (held : spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _)) :
    SharedWorld.Outcomes D Q supply ⟨⟨0, 0, spaces⟩, {⟨[], .eval (.apply (call "Fresh")), [], []⟩}⟩ = {prodOf gs} := by
  show SharedWorld.Outcomes D Q supply ⟨⟨0, 0, spaces⟩, {⟨[], .eval (.apply (useOf (sym "Fresh"))), [], []⟩}⟩ = _
  obtain ⟨bF, aF, splitF, deadF⟩ := hQ.freshSplit
  have matchedF : ∃ e ∈ Q.equations,
      Solvable ([] ++ [(instantiate (copyAt mkeys 0) e.lhs, useOf (sym "Fresh"))]) :=
    ⟨freshE, by rw [splitF]; simp, live_callFIn .written 0⟩
  obtain ⟨eqnF, deadAllF⟩ := call_split_dead (fs := []) (ps := []) splitF (deadF · · 0)
  have e1 : SharedWorld.Outcomes D Q supply ⟨⟨0, 0, spaces⟩, {⟨[], .eval (.apply (useOf (sym "Fresh"))), [], []⟩}⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨1, 0, spaces⟩, cb 0 [] (useOf (sym "Fresh")) [] [] freshE ::ₘ
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _)⟩ := by
    rw [outcomes_single live_nil (Move.apply (D := D) (P := Q) (supply := supply) ⟨0, 0, spaces⟩ []
      (useOf (sym "Fresh")) [] [] matchedF) fun _ _ m => apply_inv m matchedF, eqnF]
    rfl
  have e2 : SharedWorld.Outcomes D Q supply ⟨⟨1, 0, spaces⟩, cb 0 [] (useOf (sym "Fresh")) [] [] freshE ::ₘ
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨1, 0, spaces⟩,
        {⟨callFIn [] (sym "Fresh") 0, .eval (.run (codeFAt 0)), [frameAFAt 0], []⟩} +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _)⟩ :=
    outcomes_single_dead deadAllF (live_callFIn .written 0) (Move.letStart _ _ _ _ _ _ _ _) fun _ _ m => letStart_inv m
  obtain ⟨θ, principal⟩ := principal_callIn (H := []) (site := [102]) (by decide) ModeArg.written 0
  have code : ∀ θ' : Assignment (fam mkeys) (fam mkeys), Principal (callFIn [] (sym "Fresh") 0) θ' →
      instantiate θ' (codeFAt 0) = color := fun θ' principal' =>
    code_of_call (mode := "Fresh") (sc := [0]) (site := [102]) (y := sym "Fresh")
      (List.mem_append_right _ (List.mem_singleton_self _)) principal'.1
  have m3 := Move.run (D := D) (P := Q) (supply := supply) ⟨1, 0, spaces⟩ (callFIn [] (sym "Fresh") 0) (codeFAt 0)
    [frameAFAt 0] [] θ principal
  rw [hQ.reflect, code θ principal] at m3
  have e3 : SharedWorld.Outcomes D Q supply ⟨⟨1, 0, spaces⟩,
        ⟨callFIn [] (sym "Fresh") 0, .eval (.run (codeFAt 0)), [frameAFAt 0], []⟩ ::ₘ
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨1, 0, spaces⟩,
        {⟨callFIn [] (sym "Fresh") 0, .eval (.apply color), [frameAFAt 0], []⟩} +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _)⟩ :=
    outcomes_single_dead deadAllF (live_callFIn .written 0) m3 fun _ _ m => by
      obtain ⟨θ', principal', rfl, rfl⟩ := run_inv m
      rw [hQ.reflect, code θ' principal']
      exact ⟨rfl, rfl⟩
  obtain ⟨bC, aC, splitC, deadC⟩ := hQ.colorSplit
  have matchedC : ∃ e ∈ Q.equations,
      Solvable (callFIn [] (sym "Fresh") 0 ++ [(instantiate (copyAt mkeys 1) e.lhs, color)]) :=
    ⟨colorAt readOperand, by rw [splitC]; simp, live_colorStoreF .written 0⟩
  obtain ⟨eqnC, deadAllC⟩ := call_split_dead (n := 1) (fs := [frameAFAt 0]) (ps := []) splitC
    (deadC · · 1 (callFIn [] (sym "Fresh") 0))
  have e4 : SharedWorld.Outcomes D Q supply ⟨⟨1, 0, spaces⟩,
        ⟨callFIn [] (sym "Fresh") 0, .eval (.apply color), [frameAFAt 0], []⟩ ::ₘ
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _)⟩ =
      SharedWorld.Outcomes D Q supply ⟨⟨2, 0, spaces⟩,
        (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] [] (colorAt readOperand) ::ₘ
          (((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) :
            Multiset _)) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _)⟩ := by
    rw [outcomes_single_dead deadAllF (live_callFIn .written 0)
      (Move.apply (D := D) (P := Q) (supply := supply) ⟨1, 0, spaces⟩ (callFIn [] (sym "Fresh") 0) color
        [frameAFAt 0] [] matchedC) fun _ _ m => apply_inv m matchedC, eqnC]
    rfl
  rw [e1, e2, Multiset.singleton_add, e3, Multiset.singleton_add, e4]
  refine (nameReadSystem (Q := Q) (supply := supply) hQ gs).toWorld.answer_outcomes
    ⟨{15}, {firstReadF 0 1},
      (((bC ++ aC).map (callBranch D 1 (callFIn [] (sym "Fresh") 0) color [frameAFAt 0] []) : List _) : Multiset _) +
        (((bF ++ aF).map (callBranch D 0 [] (useOf (sym "Fresh")) [] []) : List _) : Multiset _), _, ?_,
      Futures.single (NameReadPos.first held (show (1 : ℕ) < 2 by decide)), by simp [answers], ?_⟩
  · rw [Multiset.cons_add, ← Multiset.singleton_add]
    rfl
  · intro d member
    rcases Multiset.mem_add.mp member with inC | inF
    · exact deadAllC d inC
    · exact deadAllF d inF

/-! ## The three strategies through the selector, compared -/

/-- **The three strategies through the actual selector, for the read**: in every program carrying the
selector with `(color)` defined as `(match seen $y $y)`, from every world whose `seen` holds rows with the
closed atoms `gs`, by need and by value every run answers the diagonal of the rows, and by name their
product. -/
theorem selector_read_strategies (hQ : SelectorProgram Q readOperand) (gs : List MClosed)
    (spaces : MClosed → Multiset (Row mkeys [] ()))
    (held : spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _)) :
    SharedWorld.Outcomes D Q supply ⟨⟨0, 0, spaces⟩, {⟨[], .eval (.apply (call "Share")), [], []⟩}⟩ = {diagOf gs} ∧
      SharedWorld.Outcomes D Q supply ⟨⟨0, 0, spaces⟩, {⟨[], .eval (.apply (call "Value")), [], []⟩}⟩ =
        {diagOf gs} ∧
      SharedWorld.Outcomes D Q supply ⟨⟨0, 0, spaces⟩, {⟨[], .eval (.apply (call "Fresh")), [], []⟩}⟩ =
        {prodOf gs} :=
  ⟨need_read_outcomes hQ gs spaces held, value_read_outcomes hQ gs spaces held, name_read_outcomes hQ gs spaces held⟩

theorem card_diagOf (gs : List MClosed) : Multiset.card (diagOf gs) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
      simp only [diagOf, List.map_cons, List.sum_cons, Multiset.card_add, Multiset.card_singleton,
        List.length_cons] at ih ⊢
      omega

theorem card_rowOf (gs : List MClosed) (g : MClosed) : Multiset.card (rowOf gs g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons h rest ih =>
      simp only [rowOf, List.map_cons, List.sum_cons, Multiset.card_add, Multiset.card_singleton,
        List.length_cons] at ih ⊢
      omega

theorem card_prodOf_rows (gs hs : List MClosed) :
    Multiset.card (hs.map (rowOf gs)).sum = hs.length * gs.length := by
  induction hs with
  | nil => simp
  | cons h rest ih =>
      simp only [List.map_cons, List.sum_cons, Multiset.card_add, ih, card_rowOf, List.length_cons]
      ring

/-- **By name differs from by value and by need through the selector**, as soon as `seen` holds two or
more rows: the product of the rows answers `|gs|²` answers, the diagonal `|gs|`. -/
theorem selector_read_name_ne (hQ : SelectorProgram Q readOperand) (gs : List MClosed)
    (spaces : MClosed → Multiset (Row mkeys [] ()))
    (held : spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _)) (two : 2 ≤ gs.length) :
    SharedWorld.Outcomes D Q supply ⟨⟨0, 0, spaces⟩, {⟨[], .eval (.apply (call "Fresh")), [], []⟩}⟩ ≠
      SharedWorld.Outcomes D Q supply ⟨⟨0, 0, spaces⟩, {⟨[], .eval (.apply (call "Value")), [], []⟩}⟩ := by
  rw [name_read_outcomes hQ gs spaces held, value_read_outcomes hQ gs spaces held, Ne,
    Set.singleton_eq_singleton_iff]
  intro same
  have counted := congrArg Multiset.card same
  rw [prodOf, card_prodOf_rows, card_diagOf] at counted
  nlinarith

/-- **The comparison in the selector program itself**: `(color)` defined as `(match seen $y $y)` beside the
three uses. -/
theorem pat_read_strategies (gs : List MClosed) (spaces : MClosed → Multiset (Row mkeys [] ()))
    (held : spaces seenAddr = ((gs.map rowOfClosed : List _) : Multiset _)) :
    SharedWorld.Outcomes D (Pat readOperand) supply ⟨⟨0, 0, spaces⟩, {⟨[], .eval (.apply (call "Share")), [], []⟩}⟩ =
        {diagOf gs} ∧
      SharedWorld.Outcomes D (Pat readOperand) supply
          ⟨⟨0, 0, spaces⟩, {⟨[], .eval (.apply (call "Value")), [], []⟩}⟩ = {diagOf gs} ∧
      SharedWorld.Outcomes D (Pat readOperand) supply
          ⟨⟨0, 0, spaces⟩, {⟨[], .eval (.apply (call "Fresh")), [], []⟩}⟩ = {prodOf gs} :=
  selector_read_strategies (patSelector readOperand) gs spaces held

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.SelectorReadStrategies
