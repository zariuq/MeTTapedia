import Mettapedia.GSLT.Compilation.EvaluationEmissionHygiene

/-! # Exact rewrite bodies at the ordinary module insertion

For each source row, structural validation excludes source variables equal to
old constructor labels, and namespace freshness excludes newly introduced
labels. Generated controls use the same checked register names on both sides.
Consequently inserting the emitted rewrite block retains every row body.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
namespace InsertionHygiene
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.AuthoredEvaluation (Spec)
open SourceInventory (constructors slots wrappers)
open Administration (rawRows)

private theorem list_clean {visible : List String} {ps : List Pattern} (each : ∀ x ∈ ps, x.nullaryClean visible [] = true) :
    Pattern.nullaryCleanList visible [] ps = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact Bool.and_eq_true_iff.mpr ⟨each _ List.mem_cons_self,ih (fun x mem => each x (List.mem_cons_of_mem _ mem))⟩

mutual
  private theorem clean_of_names (visible : List String) : ∀ p : Pattern, (∀ x ∈ p.freeFvarNames, x ∉ visible) →
      p.nullaryClean visible [] = true
    | .fvar n, safe => by simp [Pattern.nullaryClean,safe n (by simp [Pattern.freeFvarNames])]
    | .bvar _, _ => rfl
    | .apply _ xs, safe => clean_names_list visible xs safe
    | .lambda _ t, safe | .multiLambda _ _ t, safe => clean_of_names visible t safe
    | .subst t u, safe => Bool.and_eq_true_iff.mpr ⟨clean_of_names visible t (fun x mem => safe x (List.mem_append_left _ mem)),
        clean_of_names visible u (fun x mem => safe x (List.mem_append_right _ mem))⟩
    | .collection _ xs _, safe => clean_names_list visible xs (fun x mem => safe x (List.mem_append_left _ mem))
  private theorem clean_names_list (visible : List String) : ∀ ps : List Pattern,
      (∀ x ∈ Pattern.freeFvarNamesList ps, x ∉ visible) → Pattern.nullaryCleanList visible [] ps = true
    | [], _ => rfl
    | p :: ps, safe => Bool.and_eq_true_iff.mpr ⟨clean_of_names visible p (fun x mem => safe x (List.mem_append_left _ mem)),
        clean_names_list visible ps (fun x mem => safe x (List.mem_append_right _ mem))⟩
end

private theorem variables_disjoint {l : LanguageDef} (valid : l.validate = []) {r : RewriteRule} (source : r ∈ l.rewrites)
    {x : String} (var : x ∈ r.left.freeFvarNames ∨ x ∈ r.right.freeFvarNames) : x ∉ l.terms.map GrammarRule.label := by
  have checked := LanguageDef.validateRewrite_eq_nil_of_validate_eq_nil l valid r source
  simp only [LanguageDef.validateRewrite,List.append_eq_nil_iff] at checked
  have wild := checked.2
  simp only [LanguageDef.validateRulePatterns,List.append_eq_nil_iff] at wild
  have missing := List.flatMap_eq_nil_iff.mp wild.1.1.1.2 x
    (by simpa only [List.mem_eraseDups,List.mem_append,LanguageDef.patternFvarNames,List.contains_nil,Bool.not_false,
      List.filter_true] using Or.inl var)
  intro collision
  simp [collision] at missing

theorem guest_resolves {l : LanguageDef} {s : Spec} {keep : Bool} {c : Code} (em : emitFor l s keep = .ok c)
    (valid : l.validate = []) {r : RewriteRule} (source : r ∈ l.rewrites) (plain : r.premises = [])
    (visible : List String) (known : visible ⊆ (constructors c).map GrammarRule.label) : r.resolveNullary visible = r := by
  apply RewriteRule.resolveNullary_eq_self_of_clean
  have fresh (x) (var : x ∈ r.left.freeFvarNames ∨ x ∈ r.right.freeFvarNames) : x ∉ visible := by
    intro hit
    apply emitted_preserves_guest_identifier em source (x := x) ?_ (variables_disjoint valid source var) (known hit)
    simp only [schemaIdentifiers,ruleNames,List.mem_append]
    tauto
  simp [RewriteRule.nullaryClean,plain,clean_of_names visible r.left (fun x mem => fresh x (.inl mem)),
    clean_of_names visible r.right (fun x mem => fresh x (.inr mem))]

private theorem controls_resolve {l : LanguageDef} {s : Spec} {keep : Bool} {c : Code} (em : emitFor l s keep = .ok c)
    {g : GrammarRule} (source : g ∈ l.terms) (visible : List String) (known : visible ⊆ (constructors c).map GrammarRule.label)
    (r : RewriteRule) (member : r ∈ controlRules (layout l) s g (slots s g)) : r.resolveNullary visible = r := by
  let n := layout l
  let x := fun i => Pattern.fvar (register n.forbidden g.params.length (argName i))
  let k := Pattern.fvar (register n.forbidden g.params.length "continuation")
  let args := (List.range g.params.length).map x
  let obj := Pattern.apply g.label args
  let frame := fun i stage => packFrame n g.label stage (args.eraseIdx i) k
  let Clean := fun p : Pattern => p.nullaryClean visible [] = true
  have operand (i : Nat) (fits : i < g.params.length) : Clean (x i) := by
    have absent : register n.forbidden g.params.length (argName i) ∉ visible :=
      fun hit => emitted_operand_fresh em source ⟨i,fits⟩ (known hit)
    simp [Clean,x,Pattern.nullaryClean,absent]
  have cont : Clean k := by
    have absent : register n.forbidden g.params.length "continuation" ∉ visible :=
      fun hit => emitted_continuation_fresh em _ (known hit)
    simp [Clean,k,Pattern.nullaryClean,absent]
  have allArgs : ∀ p ∈ args, Clean p := by
    intro p mem
    obtain ⟨i,idx,rfl⟩ := List.mem_map.mp mem
    exact operand i (List.mem_range.mp idx)
  have object : Clean obj := list_clean allArgs
  have suspended (i stage : Nat) : Clean (frame i stage) := by
    apply list_clean
    intro p mem
    rcases List.mem_append.mp mem with arg | last
    · exact allArgs p (List.mem_of_mem_eraseIdx arg)
    · exact List.mem_singleton.mp last ▸ cont
  have two (h : String) (a b : Pattern) (one : Clean a) (other : Clean b) : Clean (.apply h [a,b]) :=
    Bool.and_eq_true_iff.mpr ⟨one,Bool.and_eq_true_iff.mpr ⟨other,rfl⟩⟩
  have resolves (name ctx a b) (one : Clean a) (other : Clean b) : (controlRule name ctx a b).resolveNullary visible = _ :=
    RewriteRule.resolveNullary_eq_self_of_clean _ _ (by simpa [controlRule,RewriteRule.nullaryClean,Clean] using And.intro one other)
  have validSlot (p : OperandSlot) (mem : p ∈ slots s g) : Clean (x p.index) := by
    obtain ⟨i,inOrder,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,field⟩ := ((emitFor_coverage l s keep).mp ⟨c,em⟩).1 g source i inOrder
    exact operand i (List.getElem?_eq_some_iff.mp field).1
  by_cases value : g.label ∈ s.values
  · simp only [controlRules,value,↓reduceIte,Id.run_pure,List.mem_singleton] at member
    subst r; exact resolves _ _ _ _ (two _ _ _ object cont) (two _ _ _ object cont)
  · cases ss : slots s g with
    | nil =>
      simp only [controlRules,value,↓reduceIte,ss,List.head?_nil,Id.run_pure,List.mem_singleton] at member
      subst r; exact resolves _ _ _ _ (two _ _ _ object cont) (two _ _ _ object cont)
    | cons h t =>
      simp only [controlRules,value,↓reduceIte,ss,List.head?_cons,Id.run_pure,List.mem_cons] at member
      rw [ss] at validSlot
      rcases member with rfl | rest
      · exact resolves _ _ _ _ (two _ _ _ object cont) (two _ _ _ (validSlot h List.mem_cons_self) (suspended _ _))
      · obtain ⟨⟨p,j⟩,at_,rfl⟩ := List.mem_map.mp rest
        apply resolves _ _ _ _ (two _ _ _ (validSlot p (List.fst_mem_of_mem_zipIdx at_)) (suspended _ _))
        cases next : (h::t)[j+1]? with
        | none => exact two _ _ _ object cont
        | some q => exact two _ _ _ (validSlot q (List.mem_iff_getElem?.mpr ⟨j+1,next⟩)) (suspended _ _)

theorem resolved_rows {l : LanguageDef} {s : Spec} {c : Code} (em : emitFor l s false = .ok c)
    (valid : l.validate = []) (plain : ∀ r ∈ l.rewrites, r.premises = [])
    (visible : List String) (known : visible ⊆ (constructors c).map GrammarRule.label) :
    (rawRows c).map (RewriteRule.resolveNullary visible) = rawRows c := by
  apply List.map_eq_self_iff.mpr
  intro r member
  rw [SourceInventory.emitted_rows em] at member
  simp only [SourceInventory.rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append] at member
  rcases member with (control | halt) | wrap
  · obtain ⟨g,inTerms,inControl⟩ := List.mem_flatMap.mp control
    exact controls_resolve em inTerms visible known _ inControl
  · obtain ⟨ty,_,rfl⟩ := List.mem_map.mp halt; exact emitted_halt_resolves em ty visible known
  · obtain ⟨⟨rule,i⟩,idx,one⟩ := List.mem_flatMap.mp wrap
    have inGuest := List.fst_mem_of_mem_zipIdx idx
    obtain ⟨ty,_,rfl⟩ := List.mem_map.mp one
    exact (emitted_wrapper_resolves em inGuest i ty visible known).trans (by rw [guest_resolves em valid inGuest (plain _ inGuest) visible known])

end InsertionHygiene
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering
