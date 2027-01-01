module

public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceReader
public import Mettapedia.GSLT.Compilation.EvaluationBindingSourceContractions
import all Mettapedia.GSLT.Compilation.EvaluationMachineLowering
import all Mettapedia.GSLT.Compilation.EvaluationScopedContraction

/-! # Public sort inference on a generated scoped contraction

The source constructor positions determine the occurrences read by the
sorter. The wrapper inserts its fresh continuation twice, both times at the
declared continuation sort. A complete and consistent guest context then
passes through the public row sorter unchanged except for that new entry.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Spec)
open SourceInventory
open LanguageDef.ModuleSource
open LanguageDef.WellSorted
open LanguageDef.EquationSortInference
open LanguageDef.SchemaSortInference
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (var_)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (app)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (sortCtors)
open private names_fresh from Mettapedia.GSLT.Compilation.EvaluationScopedContraction

/-- Each constructor in a schema belongs to the guest. The noncollection
forms include locally open binders and explicit substitutions. -/
inductive LocatedSyntax (l : LanguageDef.Source) : Pattern → Prop where
  | fvar (x : String) : LocatedSyntax l (.fvar x)
  | bvar (i : Nat) : LocatedSyntax l (.bvar i)
  | app (g : GrammarRule) (decl : g ∈ l.terms) (xs : List Pattern)
      (children : ∀ x ∈ xs, LocatedSyntax l x) : LocatedSyntax l (.apply g.label xs)
  | lam (b : Option String) {x : Pattern} (body : LocatedSyntax l x) : LocatedSyntax l (.lambda b x)
  | multi (a : Nat) (bs : List String) {x : Pattern} (body : LocatedSyntax l x) : LocatedSyntax l (.multiLambda a bs x)
  | subst {x y : Pattern} (body : LocatedSyntax l x) (value : LocatedSyntax l y) : LocatedSyntax l (.subst x y)

private theorem find_decl {l : LanguageDef.Source} (unique : (l.terms.map GrammarRule.label).Nodup)
    {g : GrammarRule} (mem : g ∈ l.terms) : constructorRule? l g.label = some g := by
  cases h : l.terms.find? (fun o => o.label == g.label) with
  | none => exact ((List.find?_eq_none.mp h) g mem (by simp)).elim
  | some other =>
    have eq := List.find?_some h
    obtain rfl := List.inj_on_of_nodup_map unique (List.mem_of_find?_eq_some h) mem (eq_of_beq eq)
    exact h

private theorem positions_extend {l : LanguageDef.Source} (s : Spec) (valid : l.validate = [])
    {x : Pattern} (formed : LocatedSyntax l x) : ∀ Γ ty,
    occurrences (rowPresentation l s) Γ ty x = occurrences l Γ ty x := by
  induction formed with
  | fvar | bvar | subst => intros; rfl
  | lam _ _ ih => intro Γ ty; cases ty <;> simp [occurrences,ih]
  | multi a ns _ ih =>
    intro Γ ty; cases ty with
    | arrow domain rest => cases domain <;> simp [occurrences,ih]
    | _ => rfl
  | app g mem xs children ih =>
    intro Γ ty
    rw [occurrences,occurrences,constructorRule?_eq valid mem,find_decl (DeclarationKeys.distinct_term_headers l s valid) (original_member mem)]
    suffices ∀ ps, argumentOccurrences (rowPresentation l s) Γ xs ps = argumentOccurrences l Γ xs ps from this _
    clear children
    induction xs with
    | nil => intro ps; cases ps <;> rfl
    | cons x xs rec_ =>
      intro ps
      cases ps with
      | nil => rfl
      | cons p ps =>
        simp only [argumentOccurrences,rec_ (fun t h => ih t (List.mem_cons_of_mem _ h)) ps]
        cases parameterType? p <;> simp [ih x List.mem_cons_self]

private theorem root_type {l : LanguageDef.Source} (s : Spec) (valid : l.validate = []) {g : GrammarRule}
    (mem : g ∈ (rowPresentation l s).terms) (ctx : List (String × TypeExpr)) (args : List Pattern) :
    rootSorts (rowPresentation l s) ctx (.apply g.label args) = some [.base g.category] := by
  let select := fun r : GrammarRule => if r.label = g.label then some (TypeExpr.base r.category) else none
  let terms := (rowPresentation l s).terms
  have asList : terms.filterMap select = terms.flatMap (fun x => if x = g then [.base g.category] else []) := by
    rw [List.filterMap_eq_flatMap_toList]
    refine List.flatMap_congr (fun x hx => ?_)
    by_cases same : x = g
    · simp [select,same]
    · have diff : x.label ≠ g.label := fun eq => same (List.inj_on_of_nodup_map
          (DeclarationKeys.distinct_term_headers l s valid) hx mem eq)
      simp [select,same,diff]
  change some (terms.filterMap select) = _
  rw [asList,flat_at g (fun z => [TypeExpr.base g.category]) terms (DeclarationKeys.distinct_term_headers l s valid).of_map mem]

private theorem complete_reading {r : RewriteRule} {found : List Occurrence}
    (covered : ∀ x ∈ (Schema.ofRule r).variables, (FreeTypeContext.ofList r.typeContext x).isSome)
    (consistent : ∀ e ∈ found, FreeTypeContext.ofList r.typeContext e.name = some e.sort) :
    checkReading (Schema.ofRule r) found = .ok r.typeContext := by
  have extra : readingContext (Schema.ofRule r) found = r.typeContext := by
    suffices h : (FreeTypeContext.entriesOn (fun x => if (FreeTypeContext.ofList r.typeContext x).isSome then none else firstSort found x)
        (Schema.ofRule r).variables) = [] by
      exact congrArg (r.typeContext ++ ·) h |>.trans (List.append_nil _)
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e used
    obtain ⟨name,ty⟩ := e
    obtain ⟨inside,bad⟩ := (FreeTypeContext.entriesOn_mem_iff ..).mp used
    simp [covered name inside] at bad
  have all : found.find? (fun e => FreeTypeContext.ofList r.typeContext e.name != some e.sort) = none :=
    List.find?_eq_none.mpr (fun e inside => by simp [consistent e inside])
  have present : (Schema.ofRule r).variables.find? (fun x => (FreeTypeContext.ofList r.typeContext x).isNone) = none :=
    List.find?_eq_none.mpr (fun x inside => by obtain ⟨ty,h⟩ := Option.isSome_iff_exists.mp (covered x inside); simp [h])
  simp [checkReading,extra,all,present]

/-- The declarations on the guest row already give the unique sorts of all
its metavariables at this root. This test precedes wrapping. -/
def SuppliedSorts (l : LanguageDef.Source) (r : RewriteRule) (root : String) : Prop :=
  (∀ x ∈ r.left.freeFvarNames ++ r.right.freeFvarNames, (FreeTypeContext.ofList r.typeContext x).isSome) ∧
  ∀ e ∈ pairOccurrences l r.left r.right (.base root), FreeTypeContext.ofList r.typeContext e.name = some e.sort

theorem infer_contraction (l : LanguageDef.Source) (s : Spec) (valid : l.validate = []) (r : RewriteRule)
    (quiet : r.premises = []) (left : LocatedSyntax l r.left) (right : LocatedSyntax l r.right)
    (idx : Nat) (root : String) (decl : root ∈ l.typeNames) (vars : SuppliedSorts l r root) :
    let n := layout l
    let w := contractionRule n r idx root (n.wrapperName r)
    inferRuleSort (rowPresentation l s) [] w = .ok w := by
  let n := layout l
  let sig := rowPresentation l s
  let k := n.wrapperName r
  let w := contractionRule n r idx root k
  let v : Occurrence := ⟨k,[],.base (n.kont root)⟩
  let row := fun h => constructorRow h n.state [baseParam "term" root,baseParam "kont" (n.kont root)]
  have ctl (h) (mem : h ∈ [n.reduce root,n.eval root]) : row h ∈ sig.terms := fixed_member decl (by
    simp at mem; rcases mem with rfl | rfl <;> simp [row,sortCtors,n])
  have fixed (h) (mem : h ∈ [n.reduce root,n.eval root]) : constructorRule? sig h = some (row h) :=
    find_decl (DeclarationKeys.distinct_term_headers l s valid) (ctl h mem)
  have one : ruleCandidates sig w = [.base n.state] := by
    have result := root_type s valid (ctl _ List.mem_cons_self) w.typeContext [r.left,.fvar k]
    change rootSorts sig w.typeContext (.apply (n.reduce root) [r.left,.fvar k]) = some [.base n.state] at result
    change ((rootSorts sig w.typeContext (.apply (n.reduce root) [r.left,.fvar k])).getD []).eraseDups = _
    rw [result]; rfl
  have pos (h : String) (mem : h ∈ [n.reduce root,n.eval root]) (x : Pattern) (good : LocatedSyntax l x) :
      occurrences sig [] (.base n.state) (.apply h [x,.fvar k]) = occurrences l [] (.base root) x ++ [v] := by
    rw [occurrences,fixed h mem]
    simp [row,constructorRow,baseParam,argumentOccurrences,parameterType?,occurrences,v]
    exact positions_extend s valid good [] (.base root)
  have observed : pairOccurrences sig w.left w.right (.base n.state) =
      (occurrences l [] (.base root) r.left ++ [v]) ++ (occurrences l [] (.base root) r.right ++ [v]) := by
    exact congrArg₂ List.append (pos _ List.mem_cons_self _ left) (pos _ (by simp) _ right)
  have clean : k ∉ r.typeContext.map Prod.fst := by
    have h := n.wrapperName_fresh r; simp only [ruleNames,List.mem_append,not_or] at h; tauto
  have absent : FreeTypeContext.ofList r.typeContext k = none := by
    cases h : FreeTypeContext.ofList r.typeContext k with
    | none => rfl
    | some ty => exact (clean (List.mem_map_of_mem (LanguageDef.SortedRewriting.mem_of_ofList_eq_some h))).elim
  have atK : FreeTypeContext.ofList w.typeContext k = some (.base (n.kont root)) := by
    change FreeTypeContext.ofList (r.typeContext ++ [(k,_)]) k = _
    rw [ofList_append,absent]; simp [FreeTypeContext.ofList]
  have kept {x ty} (known : FreeTypeContext.ofList r.typeContext x = some ty) : FreeTypeContext.ofList w.typeContext x = some ty := by
    change FreeTypeContext.ofList (r.typeContext ++ [(k,_)]) x = _
    rw [ofList_append,known]; rfl
  have reading := complete_reading (r := w) (found := pairOccurrences sig w.left w.right (.base n.state)) (by
      intro x mem
      change x ∈ ((_ ++ _) ++ w.premises.flatMap premiseTypedVariables).eraseDups at mem
      rw [show w.premises = [] from quiet] at mem
      change x ∈ (((r.left.freeFvarNames ++ [k]) ++ (r.right.freeFvarNames ++ [k])) ++ []).eraseDups at mem
      simp only [List.append_nil,List.mem_eraseDups,List.mem_append,List.mem_singleton] at mem
      rcases mem with (a | rfl) | (b | rfl)
      · obtain ⟨ty,h⟩ := Option.isSome_iff_exists.mp (vars.1 x (List.mem_append_left _ a)); simp [kept h]
      · simp [atK]
      · obtain ⟨ty,h⟩ := Option.isSome_iff_exists.mp (vars.1 x (List.mem_append_right _ b)); simp [kept h]
      · simp [atK]) (by
        intro e mem
        rw [observed] at mem
        rcases List.mem_append.mp mem with a | b
        · rcases List.mem_append.mp a with orig | last
          · exact kept (vars.2 e (List.mem_append_left _ orig))
          · obtain rfl := List.mem_singleton.mp last; exact atK
        · rcases List.mem_append.mp b with orig | last
          · exact kept (vars.2 e (List.mem_append_right _ orig))
          · obtain rfl := List.mem_singleton.mp last; exact atK)
  have returns : inferRuleTypeContext sig [] w = .ok w.typeContext := by
    rw [inferRuleTypeContext,one]
    have atSort : readingsAt sig (signatureSorts []) (Schema.ofRule w) (.base n.state) = [.ok w.typeContext] := by
      change ((premisesReadings sig _ (Schema.ofRule w) _ w.premises).map _) = _
      rw [show w.premises = [] from quiet]
      exact congrArg List.singleton reading
    simp [inferTypeContext,readings,attempts,atSort,Except.toOption]
  change inferRuleSort sig [] w = .ok w
  simp [inferRuleSort,returns]

#print axioms infer_contraction
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
