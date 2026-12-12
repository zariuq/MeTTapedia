module

public import Mettapedia.GSLT.Compilation.EvaluationMachineLowering
public import Mettapedia.OSLF.MeTTaIL.RuleBinding

/-! # Binding evidence on derived machine contractions

A contraction places each guest endpoint beneath one fresh control constructor.
Premise sites keep their original addresses, including their local binders.
The rule matcher can read the original metavariable's dependency arguments
at the corresponding address of the generated schema.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.RuleBinding
variable (n : Layout) (r : RewriteRule) (i : Nat) (s k : String)

theorem lifted_declared (row : MetavariableOccurrence) :
    occurrenceDeclared (wrapRule n r i s k) (liftOccurrence row) = occurrenceDeclared r row := by
  obtain ⟨name,site,path,args⟩ := row
  cases site <;> rfl

theorem lifted_depth (site : RulePatternSite) (path : List Nat) :
    occurrenceDepthAtSite? (wrapRule n r i s k) site (liftedPath site path) =
      occurrenceDepthAtSite? r site path := by
  cases site <;> rfl

theorem lifted_dependencies (spec : RuleBindingSpec) (name : String) (apart : k ≠ name) :
    dependencies? (liftBindings k spec) name = dependencies? spec name := by
  simp [dependencies?,liftBindings,List.filter_append,apart]

private theorem sharedAddress (row : MetavariableOccurrence) (name : String) (site : RulePatternSite) (path : List Nat) :
    ((liftOccurrence row).name == name && (liftOccurrence row).site == site &&
      (liftOccurrence row).path == liftedPath site path) =
      (row.name == name && row.site == site && row.path == path) := by
  by_cases same : row.site = site
  · rw [← same]
    cases row with
    | mk x site p args => cases site <;> simp [liftOccurrence,liftedPath]
  · have apart : (row.site == site) = false := by
      change decide (row.site = site) = false
      simp [same]
    simp [liftOccurrence,apart]

theorem lifted_arguments (spec : RuleBindingSpec) (name : String) (site : RulePatternSite)
    (path : List Nat) (apart : k ≠ name) :
    arguments? (wrapRule n r i s k) (liftBindings k spec) name site (liftedPath site path) =
      arguments? r spec name site path := by
  simp only [arguments?,lifted_dependencies k spec name apart,bind,Option.bind]
  cases dependencies? spec name with
  | none => rfl
  | some deps =>
    have dec := lifted_declared n r i s k (⟨name,site,path,[]⟩ : MetavariableOccurrence)
    simp only [liftOccurrence] at dec
    rw [dec]
    by_cases ok : occurrenceDeclared r ⟨name,site,path,[]⟩
    · simp only [ok,guard,↓reduceIte,pure,liftBindings,List.filter_map,Function.comp_def,sharedAddress]
      generalize h : spec.occurrences.filter (fun row => row.name == name && row.site == site && row.path == path) = rows
      cases rows with
      | nil => rfl
      | cons row rest =>
        cases rest with
        | nil =>
          simp only [List.map_cons,List.map_nil,lifted_declared]
          rfl
        | cons => rfl
    · simp [ok]

private def siteKey (row : MetavariableOccurrence) := (row.name,row.site,row.path)
private def liftKey (q : String × RulePatternSite × List Nat) := (q.1,q.2.1,liftedPath q.2.1 q.2.2)
private theorem liftKey_injective : Function.Injective liftKey := by
  rintro ⟨x,site,p⟩ ⟨y,other,q⟩ equal
  simp only [liftKey,Prod.mk.injEq] at equal
  obtain ⟨rfl,rfl,h⟩ := equal
  cases site <;> simpa [liftedPath] using h

/-- Adding a fresh, closed continuation preserves the declaration check on
the actual wrapped rule. This includes uniqueness of every occurrence
address and groundness of each dependency argument at its local depth. -/
theorem wrapped_admitted (spec : RuleBindingSpec) (source : admittedFor r spec = true)
    (freshCtx : k ∉ r.typeContext.map Prod.fst) (freshDeps : k ∉ spec.dependencies.map Prod.fst)
    (freshUses : k ∉ spec.occurrences.map MetavariableOccurrence.name) :
    admittedFor (wrapRule n r i s k) (liftBindings k spec) = true := by
  simp only [admittedFor,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at source ⊢
  obtain ⟨⟨⟨⟨⟨ctx,deps⟩,occ⟩,len⟩,covered⟩,valid⟩ := source
  have extend {xs : List String} (ok : xs.Nodup) (fresh : k ∉ xs) : (xs ++ [k]).Nodup := by
    simpa [List.nodup_append,ok] using (show ∀ x ∈ xs, x ≠ k from fun _ h e => fresh (e ▸ h))
  have ctx' := extend ctx freshCtx
  have deps' := extend deps freshDeps
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · simpa [wrapRule] using ctx'
  · simpa [liftBindings] using deps'
  · change ((spec.occurrences.map liftOccurrence).map siteKey).Nodup
    have old : (spec.occurrences.map siteKey).Nodup := occ
    exact (by simpa only [List.map_map,siteKey,liftKey,liftOccurrence,Function.comp_def] using
      (old.map liftKey_injective))
  · simp [wrapRule,liftBindings,len]
  · intro entry inside
    rcases List.mem_append.mp inside with before | last
    · obtain ⟨decl,mem,equal⟩ := List.any_eq_true.mp (covered entry before)
      exact List.any_eq_true.mpr ⟨decl,List.mem_append_left _ mem,equal⟩
    · obtain rfl := List.mem_singleton.mp last
      exact List.any_eq_true.mpr ⟨(k,[]),List.mem_append_right _ (List.mem_singleton_self _),by simp⟩
  · intro item inside
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp inside
    have diff : k ≠ row.name := fun eq => freshUses (eq ▸ List.mem_map_of_mem mem)
    simpa only [liftOccurrence,lifted_depth,lifted_dependencies k spec row.name diff,
      ← lifted_declared n r i s k row] using valid row mem

private theorem extra_occurrences (spec : RuleBindingSpec) (name : String) (site : RulePatternSite)
    (path : List Nat) (apart : k ≠ name) :
    let same := fun row : MetavariableOccurrence => row.name == name && row.site == site && row.path == path
    (completedBindings k spec).occurrences.filter same = (liftBindings k spec).occurrences.filter same := by
  dsimp only
  simp only [completedBindings,liftBindings,List.filter_append,List.filter_cons,List.filter_nil]
  simp [apart,← List.filter_append,← List.map_append]

/-- At every old name the complete named declaration reads exactly the
same dependency arguments as before wrapping. The two explicit uses added
by the textual reader are confined to the fresh continuation. -/
theorem contraction_arguments (spec : RuleBindingSpec) (name : String) (site : RulePatternSite)
    (path : List Nat) (apart : k ≠ name) :
    arguments? (contractionRule n r i s k) (completedBindings k spec) name site (liftedPath site path) =
      arguments? r spec name site path := by
  rw [← lifted_arguments n r i s k spec name site path apart]
  unfold arguments?
  rw [extra_occurrences k spec name site (liftedPath site path) apart]
  rfl

private def atKont (k : String) (site : RulePatternSite) : MetavariableOccurrence := ⟨k,site,[1],[]⟩

private theorem completion_rows (spec : RuleBindingSpec) :
    (completedBindings k spec).occurrences.Perm
      (atKont k .left :: atKont k .right :: (liftBindings k spec).occurrences) := by
  let left := fun (row : MetavariableOccurrence) => row.site == .left
  let xs := (spec.occurrences.takeWhile left).map liftOccurrence
  let ys := (spec.occurrences.dropWhile left).map liftOccurrence
  have merged : xs ++ ys = (liftBindings k spec).occurrences := by
    simp [xs,ys,← List.map_append,liftBindings]
  rw [← merged]
  change ((xs ++ [atKont k .left] ++ ys) ++ [atKont k .right]).Perm _
  have moveL : (xs ++ [atKont k .left] ++ ys).Perm (atKont k .left :: (xs ++ ys)) := by
    simp [List.append_assoc]
  have moveR := List.perm_middle (a := atKont k .right) (l₁ := xs ++ ys) (l₂ := [])
  exact (moveL.append_right _).trans (List.Perm.cons _ (by simpa using moveR))

private theorem freshParts (spec : RuleBindingSpec) (declared : r.bindings = some spec) :
    n.wrapperName r ∉ r.typeContext.map Prod.fst ∧
    n.wrapperName r ∉ spec.dependencies.map Prod.fst ∧
    n.wrapperName r ∉ spec.occurrences.map MetavariableOccurrence.name := by
  have all := n.wrapperName_fresh r
  simp only [ruleNames,declared,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.mem_append,not_or] at all
  tauto

/-- The actual generated name is fresh for each guest occurrence, including
ones that occur only in a premise or explicit binding declaration. -/
theorem generated_arguments (spec : RuleBindingSpec) (declared : r.bindings = some spec)
    (row : MetavariableOccurrence) (mem : row ∈ spec.occurrences) :
    let k := n.wrapperName r
    arguments? (contractionRule n r i s k) (completedBindings k spec)
      row.name row.site (liftedPath row.site row.path) = arguments? r spec row.name row.site row.path := by
  apply contraction_arguments
  intro eq
  exact (freshParts n r spec declared).2.2 (eq ▸ List.mem_map_of_mem mem)

/-- The agreement check of the binding reader holds on the lifted
declaration as a whole, including the two fresh explicit occurrences. -/
theorem contraction_admitted (spec : RuleBindingSpec) (declared : r.bindings = some spec)
    (source : admittedFor r spec = true) :
    let k := n.wrapperName r
    admittedFor (contractionRule n r i s k) (completedBindings k spec) = true := by
  let k := n.wrapperName r
  obtain ⟨ctx,deps,uses⟩ := freshParts n r spec declared
  have old := wrapped_admitted n r i s k spec source ctx deps uses
  simp only [admittedFor,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at old ⊢
  obtain ⟨⟨⟨⟨⟨c,d⟩,distinct⟩,len⟩,covered⟩,valid⟩ := old
  have rows := completion_rows k spec
  have absent (site : RulePatternSite) :
      siteKey (atKont k site) ∉ (liftBindings k spec).occurrences.map siteKey := by
    intro member
    obtain ⟨item,itemMem,equal⟩ := List.mem_map.mp member
    change item ∈ spec.occurrences.map liftOccurrence at itemMem
    obtain ⟨row,inRows,rfl⟩ := List.mem_map.mp itemMem
    exact uses (List.mem_map.mpr ⟨row,inRows,congrArg Prod.fst equal⟩)
  have freshD : dependencies? (completedBindings k spec) k = some [] := by
    have none : spec.dependencies.filter (fun pair => pair.1 == k) = [] :=
      List.filter_eq_nil_iff.mpr (fun x mem h => deps (List.mem_map.mpr ⟨x,mem,eq_of_beq h⟩))
    simp [dependencies?,completedBindings,liftBindings,List.filter_append,none]
  refine ⟨⟨⟨⟨⟨c,d⟩,?_⟩,len⟩,covered⟩,?_⟩
  · apply (rows.map siteKey).nodup_iff.mpr
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨by simp [siteKey,atKont],absent _⟩,⟨absent _,distinct⟩⟩
  · intro row mem
    rcases List.mem_cons.mp (rows.mem_iff.mp mem) with left | rest
    · subst row
      exact ⟨by change (some k == some k) = true; simp,by dsimp only [atKont]; rw [freshD]; rfl⟩
    · rcases List.mem_cons.mp rest with right | original
      · subst row
        exact ⟨by change (some k == some k) = true; simp,by dsimp only [atKont]; rw [freshD]; rfl⟩
      · exact valid _ original

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering
