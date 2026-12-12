module

public import Mettapedia.Languages.MeTTa.HE.EquationOrbitRows
public import Mettapedia.Languages.MeTTa.HE.CheckedEquationDecision
public import Mettapedia.Data.List.OptionMapM

/-!
# A checked catalogue of complete HE equation frontiers

The bounded alphabet is shared by all rows. Check every row instance before taking the
finite product of successful checks. The product preserves actual stored positions and
never treats exhausted coverage as a negative match.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.EquationOrbitCatalogue

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes named_in_alphabet privateNames)
open Spec.Eval.Steps Spec.Match.Merge
open Spec.Type.Presentation.TypeSubst (typeVars typeVarsList)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Type.Presentation.ScopeObservation (typeVars_renameTypeVars renameTypeVars_congr_on_typeVars)
open Spec.Bindings.ScopeObservation (LogicalMergeRel renameBindings)
open Spec.Bindings.ScopeObservation.ModelTransport (specTypeBindingSatisfied_iff_heBindingSatisfied_translated)
open CheckedEquationFrontier (asEquation asEquation_sound)
open EquationOrbitRows (variants variant_sound variant_complete variant_nonempty keys syntaxNames spares
  spares_length spares_nodup_avoids)

def candidate (query : Atom) (incoming : Bindings) (budget position : Nat)
    (left right pattern body : Atom) : Option (List EquationWork) :=
  (CheckedEquationDecision.check query pattern incoming budget).map fun verdict =>
    match verdict with
    | .miss _ => []
    | .hit record _ => [⟨position, left, right, pattern, body, record⟩]

private theorem candidate_sound {space : Space} {live : List Atom} {query : Atom} {incoming : Bindings}
    {budget position : Nat} {left right pattern body : Atom} {work : List EquationWork}
    (stored : space.atoms[position]? = some (.expression [.symbol "=", left, right]))
    (variant : AlphaVariantRel live query incoming left right pattern body)
    (accepted : candidate query incoming budget position left right pattern body = some work) :
    EquationRowResultsRel live query incoming position (.expression [.symbol "=", left, right]) work := by
  cases selected : CheckedEquationDecision.check query pattern incoming budget with
  | none => simp [candidate, selected] at accepted
  | some verdict =>
    cases verdict with
    | miss no =>
      have shape : [] = work := Option.some.inj (by simpa only [candidate, selected, Option.map_some] using accepted)
      subst work
      refine EquationFreshening.row_miss_of_instance stored variant (fun matched output valid => ?_)
      obtain ⟨heOutput, heMerge⟩ := (HEMergeRel.exists_iff_logical matched incoming).mpr ⟨output, valid.2⟩
      exact no ⟨heOutput, matched, valid.1, heMerge⟩
    | hit record licensed =>
      obtain ⟨matched, matchedBy, merged⟩ := licensed
      have same : [⟨position, left, right, pattern, body, record⟩] = work :=
        Option.some.inj (by simpa only [candidate, selected, Option.map_some] using accepted)
      subst work
      exact .hit position left right pattern body matched record variant matchedBy merged

structure Problem where
  space : Space
  retained : List String
  live : List Atom
  query : Atom
  incoming : Bindings

namespace Problem

def visible (problem : Problem) := EquationScope.visibleNames problem.live problem.query problem.incoming
def writtenNames (problem : Problem) : List String := problem.space.atoms.flatMap typeVars
def fixedNames (problem : Problem) := problem.retained ++ problem.visible ++ problem.writtenNames
def spare (problem : Problem) := spares problem.fixedNames problem.writtenNames.length
def alphabet (problem : Problem) := (problem.fixedNames ++ problem.spare).dedup

theorem spare_private (problem : Problem) (name : String) (found : name ∈ problem.spare) :
    name ∈ problem.alphabet ∧ name ∉ problem.visible := by
  refine ⟨List.mem_dedup.mpr (List.mem_append_right _ found), ?_⟩
  intro visible
  exact (spares_nodup_avoids ..).2 name found (by simp [fixedNames, visible])

abbrev Full (problem : Problem) := EquationFrontierRel problem.space problem.live problem.query problem.incoming

def rowOptions (problem : Problem) (budget : Nat) (entry : Atom × Nat) : Option (List (List EquationWork)) :=
  match asEquation entry.1 with
  | none => some [[]]
  | some (left, right) =>
    (variants problem.visible problem.alphabet left right).mapM fun (pattern, body) =>
      candidate problem.query problem.incoming budget entry.2 left right pattern body

def checked (problem : Problem) (budget : Nat) : Option (List (List (List EquationWork))) :=
  problem.space.atoms.zipIdx.mapM (problem.rowOptions budget)

def enumerate (problem : Problem) (budget : Nat) : Option (List (List EquationWork)) :=
  (problem.checked budget).map fun choices => (List.sections choices).map List.flatten

end Problem

theorem enumerate_eventually (problem : Problem) :
    ∃ lower, ∀ budget, lower ≤ budget → ∃ frontiers, problem.enumerate budget = some frontiers := by
  have row (entry : Atom × Nat) : ∃ lower, ∀ budget, lower ≤ budget →
      ∃ options, problem.rowOptions budget entry = some options := by
    obtain ⟨atom, position⟩ := entry
    cases parsed : asEquation atom with
    | none => exact ⟨0, fun _ _ => ⟨[[]], by simp [Problem.rowOptions, parsed]⟩⟩
    | some pair =>
      obtain ⟨left, right⟩ := pair
      let build (budget : Nat) (pair : Atom × Atom) := candidate problem.query problem.incoming budget position left right pair.1 pair.2
      have total (variant : Atom × Atom) : ∃ lower, ∀ budget, lower ≤ budget → ∃ work, build budget variant = some work := by
        obtain ⟨lower, enough⟩ := CheckedEquationDecision.check_eventually problem.query variant.1 problem.incoming
        refine ⟨lower, fun budget plenty => ?_⟩
        obtain ⟨verdict, checked⟩ := enough budget plenty
        simp only [build, candidate, checked, Option.map_some]
        exact ⟨_, rfl⟩
      obtain ⟨lower, ready⟩ := Mettapedia.Data.List.option_mapM_eventually build
        (variants problem.visible problem.alphabet left right) (fun variant _ => total variant)
      exact ⟨lower, fun budget enough => by simpa only [Problem.rowOptions, parsed, build] using ready budget enough⟩
  obtain ⟨lower, ready⟩ := Mettapedia.Data.List.option_mapM_eventually problem.rowOptions
    problem.space.atoms.zipIdx (fun entry _ => row entry)
  refine ⟨lower, fun budget enough => ?_⟩
  obtain ⟨checked, computed⟩ := ready budget enough
  simp only [Problem.enumerate, Problem.checked, computed, Option.map_some]
  exact ⟨_, rfl⟩

private theorem mapM_exact {X Y : Type*} {f : X → Option Y} :
    ∀ {inputs : List X} {outputs : List Y}, inputs.mapM f = some outputs →
      List.Forall₂ (fun a b => f a = some b) inputs outputs := by
  intro inputs
  induction inputs with
  | nil =>
    intro outputs run
    have same : some [] = some outputs := run
    cases same
    exact .nil
  | cons head tail ih =>
    intro outputs run
    rw [List.mapM_cons] at run
    cases first : f head with
    | none => simp [first] at run
    | some current =>
      cases rest : tail.mapM f with
      | none => simp [first, rest] at run
      | some suffix =>
        have packed : current :: suffix = outputs := by simpa [first, rest] using run
        subst outputs
        exact .cons first (ih rest)

private theorem mapM_keeps_results {X Y : Type*} {f g : X → Option Y}
    (stable : ∀ x y, f x = some y → g x = some y) {inputs : List X} {outputs : List Y}
    (early : inputs.mapM f = some outputs) : inputs.mapM g = some outputs := by
  have checked := mapM_exact early
  clear early
  induction checked with
  | nil => rfl
  | cons first rest ih => simp [List.mapM_cons, stable _ _ first, ih]

private theorem candidate_stable {query incoming budget position left right pattern body out} (extra : Nat)
    (ready : candidate query incoming budget position left right pattern body = some out) :
    candidate query incoming (budget + extra) position left right pattern body = some out := by
  cases decided : CheckedEquationDecision.check query pattern incoming budget with
  | none => simp [candidate, decided] at ready
  | some verdict =>
    have still := CheckedEquationDecision.check_stable (Nat.le_add_right budget extra) decided
    simpa only [candidate, decided, still] using ready

/-- A successful coverage check accounts for the actual result records, not just
their existence. More match depth cannot change a returned catalogue. -/
theorem enumerate_stable (problem : Problem) {budget : Nat} (extra : Nat) {frontiers : List (List EquationWork)}
    (ready : problem.enumerate budget = some frontiers) : problem.enumerate (budget + extra) = some frontiers := by
  have rowStable (entry : Atom × Nat) (rows : List (List EquationWork))
      (done : problem.rowOptions budget entry = some rows) : problem.rowOptions (budget + extra) entry = some rows := by
    obtain ⟨atom, position⟩ := entry
    cases parsed : asEquation atom with
    | none => simpa only [Problem.rowOptions, parsed] using done
    | some pair =>
      obtain ⟨left, right⟩ := pair
      simp only [Problem.rowOptions, parsed] at done ⊢
      exact mapM_keeps_results (fun _ _ => candidate_stable extra) done
  cases table : problem.checked budget with
  | none => simp [Problem.enumerate, table] at ready
  | some choices =>
    have same : problem.checked (budget + extra) = some choices := mapM_keeps_results rowStable table
    simpa only [Problem.enumerate, same, Option.map_some] using
      (show some ((List.sections choices).map List.flatten) = some frontiers by simpa [Problem.enumerate, table] using ready)

private theorem follow_left {X Y : Type*} {R : X → Y → Prop} {xs : List X} {ys : List Y}
    (aligned : List.Forall₂ R xs ys) {x : X} (present : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction aligned with
  | nil => cases present
  | @cons a b xs ys first rest ih =>
    rcases List.mem_cons.mp present with rfl | earlier
    · exact ⟨b, List.mem_cons_self, first⟩
    · obtain ⟨y, listed, related⟩ := ih earlier
      exact ⟨y, List.mem_cons_of_mem _ listed, related⟩

private theorem row_check {problem : Problem} {budget position : Nat} {left right : Atom}
    {options : List (List EquationWork)} (built : problem.rowOptions budget
      (.expression [.symbol "=", left, right], position) = some options) :
    List.Forall₂ (fun pair out => candidate problem.query problem.incoming budget position left right pair.1 pair.2 = some out)
      (variants problem.visible problem.alphabet left right) options := by
  apply mapM_exact
  simpa only [Problem.rowOptions, asEquation] using built

private theorem row_sound {problem : Problem} {budget : Nat} {entry : Atom × Nat}
    {options : List (List EquationWork)} {chosen : List EquationWork}
    (stored : problem.space.atoms[entry.2]? = some entry.1)
    (built : problem.rowOptions budget entry = some options) (inside : chosen ∈ options) :
    EquationRowResultsRel problem.live problem.query problem.incoming entry.2 entry.1 chosen := by
  obtain ⟨atom, position⟩ := entry
  cases parsed : asEquation atom with
  | none =>
    have exactOptions : [[]] = options := by simpa [Problem.rowOptions, parsed] using built
    subst options
    obtain rfl := List.mem_singleton.mp inside
    apply EquationRowResultsRel.irrelevant
    intro lhs rhs same
    change atom = _ at same
    rw [same] at parsed
    cases parsed
  | some pair =>
    obtain ⟨left, right⟩ := pair
    obtain rfl := asEquation_sound parsed
    obtain ⟨selected, legal, accepted⟩ := follow_left (row_check built).flip inside
    exact candidate_sound stored (variant_sound legal) accepted

/-- Each member is licensed by the original source judgment. An empty catalogue
cannot stand in for failed matcher coverage. -/
theorem enumerate_sound {problem : Problem} {budget : Nat} {frontiers : List (List EquationWork)}
    (built : problem.enumerate budget = some frontiers) : ∀ selected ∈ frontiers, problem.Full selected := by
  cases answered : problem.checked budget with
  | none => simp [Problem.enumerate, answered] at built
  | some choices =>
    have equal : (List.sections choices).map List.flatten = frontiers := by
      simpa [Problem.enumerate, answered] using built
    subst frontiers
    intro selected member
    obtain ⟨blocks, possible, rfl⟩ := List.mem_map.mp member
    apply EquationFrontierRel.completed
    have align (entries : List (Atom × Nat)) (all : ∀ e ∈ entries, e ∈ problem.space.atoms.zipIdx)
        {choices : List (List (List EquationWork))} {blocks : List (List EquationWork)}
        (checked : List.Forall₂ (fun e c => problem.rowOptions budget e = some c) entries choices)
        (selected : List.Forall₂ (· ∈ ·) blocks choices) :
        List.Forall₂ (fun e b => EquationRowResultsRel problem.live problem.query problem.incoming e.2 e.1 b)
          entries blocks := by
      induction checked generalizing blocks with
      | nil => cases selected; exact .nil
      | cons first rest ih =>
        cases selected with
        | cons picked later =>
          exact .cons (row_sound (List.mem_zipIdx_iff_getElem?.mp (all _ List.mem_cons_self)) first picked)
            (ih (fun e here => all e (List.mem_cons_of_mem _ here)) later)
    exact align _ (fun _ here => here) (mapM_exact answered) (List.mem_sections.mp possible)

/-- Occurrence, source syntax, and chosen instance are exact. Logical output bindings may
have distinct concrete presentations, with exactly the same solution theory and support. -/
structure WorkAgrees (source target : EquationWork) : Prop where
  position : source.position = target.position
  left : source.left = target.left
  right : source.right = target.right
  pattern : source.pattern = target.pattern
  body : source.body = target.body
  bindings : BindingSourceAgreement source.bindings target.bindings

private theorem match_agrees {left right : Atom} {source target : Bindings}
    (a : MatchRel equalityGroundedSemantic left right source)
    (b : MatchRel equalityGroundedSemantic left right target) : BindingSourceAgreement source target := by
  constructor
  · intro valuation
    rw [specTypeBindingSatisfied_iff_heBindingSatisfied_translated,
      specTypeBindingSatisfied_iff_heBindingSatisfied_translated]
    exact Spec.Match.SolutionTheory.matchRel_solutionTheory_unique a b _
  · intro name
    rw [QueryBindingProjection.SourceSupport.match_support a name,
      QueryBindingProjection.SourceSupport.match_support b name]

private theorem candidate_covers {query left right pattern body : Atom} {incoming matched output : Bindings}
    {budget position : Nat} {block : List EquationWork}
    (sourceMatch : MatchRel equalityGroundedSemantic query pattern matched)
    (sourceMerge : LogicalMergeRel matched incoming output)
    (computed : candidate query incoming budget position left right pattern body = some block) :
    List.Forall₂ WorkAgrees [⟨position, left, right, pattern, body, output⟩] block := by
  cases checked : CheckedEquationDecision.check query pattern incoming budget with
  | none => simp [candidate, checked] at computed
  | some verdict =>
    cases verdict with
    | miss no =>
      obtain ⟨heOutput, heMerge⟩ := (HEMergeRel.exists_iff_logical matched incoming).mpr ⟨output, sourceMerge⟩
      exact (no ⟨heOutput, matched, sourceMatch, heMerge⟩).elim
    | hit record licensed =>
      have exactBlock : [⟨position, left, right, pattern, body, record⟩] = block :=
        Option.some.inj (by simpa only [candidate, checked, Option.map_some] using computed)
      subst block
      obtain ⟨other, matchedOther, mergedOther⟩ := licensed
      have adjusted := (LogicalMergeRel.congr_inputs (match_agrees sourceMatch matchedOther) (.refl incoming)).mp sourceMerge
      exact .cons ⟨rfl, rfl, rfl, rfl, rfl, adjusted.outputs_agree mergedOther.logical⟩ .nil

private theorem fits_written {problem : Problem} {row : Atom} (stored : row ∈ problem.space.atoms) :
    (typeVars row).length ≤ problem.writtenNames.length := by
  unfold Problem.writtenNames
  have fits {rows : List Atom} (present : row ∈ rows) :
      (typeVars row).length ≤ (rows.flatMap typeVars).length := by
    induction rows with
    | nil => cases present
    | cons head tail ih =>
      rcases List.mem_cons.mp present with rfl | later
      · simp
      · simpa only [List.flatMap_cons, List.length_append] using (ih later).trans (Nat.le_add_left _ _)
  exact fits stored

private theorem some_variant {problem : Problem} {left right : Atom}
    (stored : .expression [.symbol "=", left, right] ∈ problem.space.atoms) :
    ∃ pair, pair ∈ variants problem.visible problem.alphabet left right := by
  apply variant_nonempty (spare := problem.spare)
  · rw [Problem.spare, spares_length]
    apply (List.dedup_sublist _).length_le.trans
    simpa [syntaxNames, typeVars, typeVarsList] using fits_written stored
  · exact (spares_nodup_avoids _ _).1
  · exact problem.spare_private

/-- A declared equation needs a coverage check even if it would fail to match. -/
theorem zero_declines {problem : Problem} {left right : Atom} (position : Nat)
    (stored : problem.space.atoms[position]? = some (.expression [.symbol "=", left, right])) :
    problem.enumerate 0 = none := by
  cases complete : problem.checked 0 with
  | none => simp [Problem.enumerate, complete]
  | some rows =>
    let e : Atom × Nat := (.expression [.symbol "=", left, right], position)
    have present : e ∈ problem.space.atoms.zipIdx := List.mem_zipIdx_iff_getElem?.mpr stored
    obtain ⟨options, _, built⟩ := follow_left (mapM_exact complete) present
    obtain ⟨pair, listed⟩ := some_variant (problem := problem) (List.mem_iff_getElem?.mpr ⟨position, stored⟩)
    obtain ⟨out, _, chosen⟩ := follow_left (row_check built) listed
    have invalid : candidate problem.query problem.incoming 0 position left right pair.1 pair.2 = none := by
      simp [candidate, CheckedEquationDecision.check, CheckedAnnotatedDecision.check]
    rw [invalid] at chosen
    cases chosen

private theorem row_cover {problem : Problem} {budget : Nat} {entry : Atom × Nat}
    {options : List (List EquationWork)} {source : List EquationWork}
    (stored : problem.space.atoms[entry.2]? = some entry.1)
    (derived : EquationRowResultsRel problem.live problem.query problem.incoming entry.2 entry.1 source)
    (named : ∀ work ∈ source, ∀ name ∈ syntaxNames work.pattern work.body, name ∈ problem.alphabet)
    (built : problem.rowOptions budget entry = some options) :
    ∃ chosen ∈ options, List.Forall₂ WorkAgrees source chosen := by
  obtain ⟨atom, position⟩ := entry
  cases derived with
  | irrelevant _ shape =>
    have parsed : asEquation atom = none := by
      cases found : asEquation atom with
      | none => rfl
      | some pair => exact (shape pair.1 pair.2 (asEquation_sound found)).elim
    have equal : [[]] = options := by simpa [Problem.rowOptions, parsed] using built
    exact ⟨[], equal ▸ List.mem_cons_self, .nil⟩
  | miss left right pattern body legal absent =>
    obtain ⟨pair, listed⟩ := some_variant (problem := problem) (List.mem_iff_getElem?.mpr ⟨position, stored⟩)
    obtain ⟨chosen, inside, selected⟩ := follow_left (row_check built) listed
    have valid := candidate_sound stored (variant_sound listed) selected
    cases valid with
    | irrelevant | miss => exact ⟨[], inside, .nil⟩
    | hit newLeft newRight newPattern newBody matched output otherLegal matching merged =>
      exact (absent newPattern newBody otherLegal matched output ⟨matching, merged⟩).elim
  | hit left right pattern body matched output legal matching merged =>
    have allowed := named _ List.mem_cons_self
    have listed := variant_complete legal allowed
    obtain ⟨selected, inside, computed⟩ := follow_left (row_check built) listed
    exact ⟨selected, inside, candidate_covers matching merged.logical computed⟩

private theorem cover_alphabet {problem : Problem} {budget : Nat}
    {frontiers : List (List EquationWork)} {source : List EquationWork}
    (built : problem.enumerate budget = some frontiers)
    (derived : problem.Full source)
    (named : ∀ work ∈ source, ∀ name ∈ syntaxNames work.pattern work.body, name ∈ problem.alphabet) :
    ∃ chosen ∈ frontiers, List.Forall₂ WorkAgrees source chosen := by
  cases answered : problem.checked budget with
  | none => simp [Problem.enumerate, answered] at built
  | some options =>
    have equal : (List.sections options).map List.flatten = frontiers := by simpa [Problem.enumerate, answered] using built
    subst frontiers
    cases derived with
    | @completed source proof =>
      have compose {entries : List (Atom × Nat)} {source : List (List EquationWork)}
          (licensed : List.Forall₂ (fun e b => EquationRowResultsRel problem.live problem.query problem.incoming e.2 e.1 b)
            entries source)
          (origin : ∀ e ∈ entries, e ∈ problem.space.atoms.zipIdx) {options : List (List (List EquationWork))}
          (checked : List.Forall₂ (fun e b => problem.rowOptions budget e = some b) entries options)
          (named : ∀ work ∈ source.flatten, ∀ n ∈ syntaxNames work.pattern work.body, n ∈ problem.alphabet) :
          ∃ picked ∈ List.sections options, List.Forall₂ WorkAgrees source.flatten picked.flatten := by
        induction licensed generalizing options with
        | nil => cases checked; exact ⟨[], List.mem_sections.mpr .nil, .nil⟩
        | cons issued rest ih =>
          cases checked with
          | cons accepted later =>
            obtain ⟨first, seen, head⟩ := row_cover
              (List.mem_zipIdx_iff_getElem?.mp (origin _ List.mem_cons_self)) issued
              (fun w here => named w (List.mem_append_left _ here)) accepted
            obtain ⟨tail, picked, suffix⟩ := ih
              (fun e here => origin e (List.mem_cons_of_mem _ here)) later
              (fun w here => named w (List.mem_append_right _ here))
            exact ⟨first :: tail, List.mem_sections.mpr (.cons seen (List.mem_sections.mp picked)), List.rel_append head suffix⟩
      obtain ⟨selected, listed, exactFrontier⟩ := compose proof (fun _ here => here) (mapM_exact answered) named
      exact ⟨selected.flatten, List.mem_map_of_mem listed, exactFrontier⟩

def instanceWord (frontier : List EquationWork) : List String :=
  frontier.flatMap fun work => syntaxNames work.pattern work.body

theorem instances_avoid_visible {problem : Problem} {frontier : List EquationWork}
    (full : problem.Full frontier) {work : EquationWork} (inside : work ∈ frontier)
    {name : String} (seen : name ∈ problem.visible) : name ∉ syntaxNames work.pattern work.body := by
  obtain ⟨matched, atSource⟩ := full.occurrence inside
  obtain ⟨f, _, pattern, body, avoids⟩ := atSource.selected.1
  intro belongs
  simp only [syntaxNames, EquationFreshening.alphaRename_eq pattern,
    EquationFreshening.alphaRename_eq body, typeVars_renameTypeVars, ← List.map_append] at belongs
  obtain ⟨before, fromRule, rfl⟩ := List.mem_map.mp belongs
  exact avoids before ((List.mem_append.mp fromRule).imp ((atomOccurs_iff_mem_typeVars ..).mpr)
    ((atomOccurs_iff_mem_typeVars ..).mpr)) ((EquationScope.mem_visibleNames_iff ..).mp seen)

theorem WorkAgrees.same_order {source target : List EquationWork} (whole : List.Forall₂ WorkAgrees source target) :
    source.map EquationWork.position = target.map EquationWork.position := by
  induction whole with
  | nil => rfl
  | cons exactFirst _ sameTail => exact congrArg₂ List.cons exactFirst.position sameTail

theorem instanceWord_bounded {problem : Problem} {frontier : List EquationWork} (source : problem.Full frontier) :
    (instanceWord frontier).length ≤ problem.writtenNames.length := by
  have perRow {entry : Atom × Nat} {results : List EquationWork}
      (source : EquationRowResultsRel problem.live problem.query problem.incoming entry.2 entry.1 results) :
      (instanceWord results).length ≤ (typeVars entry.1).length := by
    rcases entry with ⟨atom, position⟩
    cases source with
    | irrelevant | miss => exact Nat.zero_le _
    | hit left right pattern body matched output alpha matching merged =>
      obtain ⟨f, injective, lhs, rhs, fresh⟩ := alpha
      rw [EquationFreshening.alphaRename_eq lhs, EquationFreshening.alphaRename_eq rhs]
      simp [instanceWord, syntaxNames, typeVars_renameTypeVars, typeVars, typeVarsList]
  have total {entries : List (Atom × Nat)} {parts : List (List EquationWork)}
      (covered : List.Forall₂ (fun e b => EquationRowResultsRel problem.live problem.query problem.incoming e.2 e.1 b)
        entries parts) : (instanceWord parts.flatten).length ≤ ((entries.map Prod.fst).flatMap typeVars).length := by
    induction covered with
    | nil => exact Nat.le_refl _
    | cons here later ih =>
      simpa only [List.flatten_cons, instanceWord, List.flatMap_append, List.map_cons, List.flatMap_cons, List.length_append]
        using Nat.add_le_add (perRow here) ih
  cases source with
  | completed entered => simpa [Problem.writtenNames, List.zipIdx_map_fst] using total entered

private theorem instanceWord_rename (p : Equiv.Perm String) (frontier : List EquationWork) :
    instanceWord (frontier.map (EquationWork.rename p)) = (instanceWord frontier).map p := by
  induction frontier with
  | nil => rfl
  | cons work tail ih =>
    simp only [List.map_cons, instanceWord, List.flatMap_cons] at ih ⊢
    have names : syntaxNames (work.rename p).pattern (work.rename p).body = (syntaxNames work.pattern work.body).map p := by
      simp [EquationWork.rename, syntaxNames, typeVars_renameTypeVars, List.map_append]
    rw [names, ih, List.map_append]

private theorem atoms_fixed (p : Equiv.Perm String) (atoms : List Atom)
    (fixed : Fixes (atoms.flatMap typeVars) p) : atoms.map (renameTypeVars p) = atoms := by
  calc
    _ = atoms.map id := by
      apply List.map_congr_left
      intro atom listed
      exact (renameTypeVars_congr_on_typeVars atom
        (fun name found => fixed name (List.mem_flatMap.mpr ⟨atom, listed, found⟩))).trans
        (Spec.Type.Presentation.ScopeObservation.renameTypeVars_id atom)
    _ = atoms := List.map_id _

private theorem problem_fixed {problem : Problem} {p : Equiv.Perm String} (fixed : Fixes problem.fixedNames p) :
    Spec.Eval.Renaming.space p problem.space = problem.space ∧
    problem.live.map (renameTypeVars p) = problem.live ∧
    renameTypeVars p problem.query = problem.query ∧ renameBindings p problem.incoming = problem.incoming := by
  have queryNames (name : String) (visible : QueryVisibleName problem.live problem.query problem.incoming name) : p name = name :=
    fixed name (by
      have belongs : name ∈ problem.visible := (EquationScope.mem_visibleNames_iff ..).mpr visible
      simp [Problem.fixedNames, belongs])
  refine ⟨?_, ?_, EquationScope.caller_fixed p queryNames⟩
  · have atoms := atoms_fixed p problem.space.atoms (fun name found => fixed name (by
      have included : name ∈ problem.writtenNames := found
      simp [Problem.fixedNames, included]))
    unfold Spec.Eval.Renaming.space
    rw [atoms]
  · apply atoms_fixed p
    intro name inSupport
    obtain ⟨atom, kept, occurs⟩ := List.mem_flatMap.mp inSupport
    exact queryNames name (.inr (.inl ⟨atom, kept, (atomOccurs_iff_mem_typeVars ..).mpr occurs⟩))

/-- A returned catalogue covers every source frontier under one global renaming
fixing the written theory, the caller's support, and previously observed names.
All ordered occurrences and cross-row equality patterns are retained. -/
theorem orbit_complete {problem : Problem} {budget : Nat} {frontiers : List (List EquationWork)}
    (built : problem.enumerate budget = some frontiers) {source : List EquationWork}
    (derived : problem.Full source) :
    ∃ p : Equiv.Perm String, Fixes problem.fixedNames p ∧
      ∃ chosen ∈ frontiers, List.Forall₂ WorkAgrees (source.map (EquationWork.rename p)) chosen := by
  have enough : (privateNames problem.fixedNames (instanceWord source)).length ≤ problem.spare.length := by
    rw [Problem.spare, spares_length]
    exact (List.dedup_sublist _).length_le.trans ((List.length_filter_le _ _).trans (instanceWord_bounded derived))
  have spareOK := spares_nodup_avoids problem.fixedNames problem.writtenNames.length
  obtain ⟨p, fixed, bounded⟩ := named_in_alphabet problem.fixedNames problem.spare (instanceWord source) spareOK.1 spareOK.2 enough
  obtain ⟨spaceSame, liveSame, querySame, bindingsSame⟩ := problem_fixed fixed
  have renamed := derived.rename p
  rw [spaceSame, liveSame, querySame, bindingsSame] at renamed
  refine ⟨p, fixed, cover_alphabet built renamed ?_⟩
  intro work member name appears
  apply List.mem_dedup.mpr
  apply bounded
  rw [← instanceWord_rename]
  exact List.mem_flatMap.mpr ⟨work, member, appears⟩

end Mettapedia.Languages.MeTTa.HE.EquationOrbitCatalogue
