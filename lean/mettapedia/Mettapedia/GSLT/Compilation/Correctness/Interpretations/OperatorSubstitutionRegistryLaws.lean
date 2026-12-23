module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionRegistry
import Mettapedia.Data.List.ExceptMapM

/-!
# The equations of a computed operator action

A visible declaration and its registration refer to the same position.
The resulting action has a defining equation for every explicit and
implicit head. In particular an empty interpretation is the identity
on a fixed entry, including symbols absent from all queries.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.Control.OperatorTemplates (Rule build)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ContextSubstitution (lift substitute substituteList_eq_map)
open TelescopeAbstraction (BetaSteps)
open DependentJudgments

open FamilyReading.Receiving (Hop templates)
open IndCompiler.Contextual (Program)
open ConstantExpansion (Bodies expand expandCtx TypedInterpretation)
open Pattern (literalHead)
open ConstructorNames (Kind)
open SourceOperands (value values)

variable {src dst : Entry} {h : Hop} {images : Bodies Tower.Head} {op : Rule}
  {d f : ConstructorNames.Interpretation} {name : DeclName} {raw label : String}
  {kind : Kind} {n : Nat}

/-- The lexical occurrence retains the position of its final
registration. Structural declarations appended after the authored
ones cannot move that position. -/
theorem registered_name (src : Entry) (i : Fin src.view.length) :
    ((program src).profiles.map Prod.fst)[i.val]? = some (src.view.get i).name := by
  obtain ⟨_,_,_,_,_,atLast,meaning⟩ := src.lookup_source i
  obtain ⟨_,name,_,_⟩ := ConstructorNames.selected meaning
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp atLast
  have registration := src.resolved
  cases mapped : src.symbols.mapM (ConstructorNames.resolve src.symbols) with
  | error msg => rw [mapped] at registration; contradiction
  | ok rows =>
    rw [mapped] at registration
    have same : rows ++ src.collections = (program src).profiles := Except.ok.inj registration
    have pairs := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ mapped
    have bound := inside.trans_eq pairs.length_eq
    have last := pairs.get inside bound
    simp only [List.get_eq_getElem,ConstructorNames.resolve] at last
    split at last <;> try contradiction
    split at last <;> try contradiction
    have installed := Except.ok.inj last
    rw [← same,List.getElem?_map,List.getElem?_append_left bound,
      List.getElem?_eq_getElem bound,name,← installed]
    rfl

theorem same_registration (left : d ∈ src.view) (right : f ∈ src.view) (eq : d.name = f.name) :
    d = f := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp left
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp right
  have ai := registered_name src i
  have aj := registered_name src j
  have inside := (List.getElem?_eq_some_iff.mp ai).1
  have nodup : ((program src).profiles.map Prod.fst).Nodup := src.registration.unique
  have same := (List.Nodup.getElem?_inj inside nodup).mp (ai.trans ((congrArg some eq).trans aj.symm))
  exact congrArg src.view.get (Fin.ext same)

theorem site_lookup (found : ConstructorNames.lookup src.view kind label = some d) :
    site src d.name = some d := by
  obtain ⟨mem,_,role,key⟩ := ConstructorNames.available found
  unfold site
  cases pick : src.view.find? (·.name == d.name) with
  | none => exact False.elim (List.find?_eq_none.mp pick d mem (by simp))
  | some entry =>
    have selected := List.find?_some pick
    have same : entry = d :=
      same_registration (List.mem_of_find?_eq_some pick) mem (eq_of_beq selected)
    simp [same,role,key,found,guard]

theorem site_resolves (seen : site src name = some d) :
    d.name = name ∧ ConstructorNames.lookup src.view d.source.kind d.source.label = some d := by
  unfold site at seen
  obtain ⟨entry,_,next⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨selected,found,last⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,ok,eq⟩ := Option.bind_eq_some_iff.mp last
  cases eq
  have same : d.name = name := by
    unfold guard at ok
    split at ok
    · assumption
    · contradiction
  obtain ⟨_,_,role,key⟩ := ConstructorNames.available found
  exact ⟨same,by rw [role,key]; exact found⟩

theorem registry_lookup (seen : registry src dst h = some images)
    (found : ConstructorNames.lookup src.view kind label = some d) :
    operatorImage src dst h d = some (images d.name) := by
  have ok := registry_at_view seen (ConstructorNames.available found).1
  rwa [headImage,site_lookup found] at ok

/-- A renaming written with its operands gives the constructor at its
canonical spelling, with every operand in its own position. -/
theorem renamed_head {t : Term 0} (seen : renamedHead dst d op = some t) :
    ∃ (f : ConstructorNames.Interpretation) (key : String),
      forwardHead d f = some t ∧ constructor dst (literalHead key) = some f ∧
      op.arity = d.before.arity ∧
      op.image = .apply (literalHead key) ((List.range op.arity).map Pattern.bvar) := by
  unfold renamedHead at seen
  split at seen
  · rename_i image
    obtain ⟨f,found,next⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨_,passed,route⟩ := Option.bind_eq_some_iff.mp next
    have fits : positional dst f op := by
      unfold guard at passed
      split at passed
      · assumption
      · contradiction
    simp only [positional,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true,decide_eq_true_eq] at fits
    obtain ⟨⟨⟨arity,key⟩,_⟩,body⟩ := fits
    have width : d.before.arity = f.before.arity := by
      unfold forwardHead at route
      split at route
      · assumption
      · contradiction
    obtain ⟨rfl,_⟩ := Pattern.apply.inj (image.symm.trans body)
    exact ⟨f,Pattern.displayHead f.source.label,route,by rwa [key],arity.trans width.symm,
      by rwa [key]⟩
  · contradiction

/-- A written image either renames the constructor or is an expression
over the formal operands. -/
theorem registry_declared (seen : registry src dst h = some images)
    (found : ConstructorNames.lookup src.view .operation (literalHead raw) = some d)
    (assigned : h.ops.lookup raw = some op)
    (ordinary : inheritedSort src h .operation (literalHead raw) = none) :
    (∃ (f : ConstructorNames.Interpretation) (key : String),
      forwardHead d f = some (images d.name) ∧ constructor dst (literalHead key) = some f ∧
      op.arity = d.before.arity ∧
      op.image = .apply (literalHead key) ((List.range op.arity).map Pattern.bvar)) ∨
    op.arity = d.before.arity ∧ ∃ t : Term d.before.arity,
      expression dst (fun _ => none) op.image = some t ∧
      images d.name = closeImage images d (rename Fin.rev t) := by
  have ok := registry_lookup seen found
  obtain ⟨_,_,role,key⟩ := ConstructorNames.available found
  simp only [operatorImage,role,key,ordinary,explicitImage_operation,assigned] at ok
  cases renamed : renamedHead dst d op with
  | some t =>
    rw [renamed] at ok
    obtain rfl : t = images d.name := Option.some.inj ok
    exact .inl (renamed_head renamed)
  | none =>
    rw [renamed] at ok
    have written : declaredOperator dst d op = some (images d.name) := ok
    simp only [declaredOperator,guard,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
      at written
    obtain ⟨_,width,t,read,eq⟩ := written
    refine .inr ⟨?_,t,read,eq.symm.trans (closeOperator_eq ..)⟩
    split at width
    · assumption
    · contradiction

/-- An unchanged spelling is looked up at the target, so the two
declarations may have different internal names or field orders. -/
theorem registry_default (seen : registry src dst h = some images)
    (found : ConstructorNames.lookup src.view kind label = some d)
    (implicitHead : explicitImage h kind label = none)
    (ordinary : inheritedSort src h kind label = none)
    (target : targetView dst kind (targetLabel h kind label) = some f) :
    forwardHead d f = some (images d.name) := by
  have ok := registry_lookup seen found
  obtain ⟨_,_,role,key⟩ := ConstructorNames.available found
  simpa only [operatorImage,role,key,implicitHead,ordinary,defaultImage,target] using ok

theorem registry_sort (seen : registry src dst h = some images)
    (found : ConstructorNames.lookup src.view .family label = some d)
    (target : ConstructorNames.lookup dst.view .family (sortImage h label) = some f) :
    forwardHead d f = some (images d.name) :=
  registry_default seen found (by simp [explicitImage]) (by simp [inheritedSort,guard])
    (by simp [targetView,targetLabel,target])

theorem registry_implicit (seen : registry src dst h = some images)
    (found : ConstructorNames.lookup src.view .operation (literalHead raw) = some d)
    (unchanged : h.ops.lookup raw = none)
    (ordinary : inheritedSort src h .operation (literalHead raw) = none)
    (target : ConstructorNames.lookup dst.view .operation (literalHead raw) = some f) :
    forwardHead d f = some (images d.name) :=
  registry_default seen found (by simp [unchanged]) ordinary (by simp [targetView,target])

theorem registry_nominal {sort word : String} (seen : registry src dst h = some images)
    (found : ConstructorNames.lookup src.view .operation (Motion.nominalHead sort word) = some d)
    (target : ConstructorNames.lookup dst.view .operation
      (Motion.nominalHead (sortImage h sort) word) = some f) :
    forwardHead d f = some (images d.name) :=
  registry_default seen found (by simp)
    (by simp [inheritedSort,guard,Ne.symm (Motion.private_head sort word _)])
    (by simp [targetView,target])

theorem registry_block {shape : IndCompiler.Contextual.Blocks.Shape}
    (seen : registry src dst h = some images)
    (found : ConstructorNames.lookup src.view .operation
      (IndCompiler.Contextual.Blocks.code label shape) = some d)
    (target : ConstructorNames.lookup dst.view .operation
      (IndCompiler.Contextual.Blocks.code label shape) = some f) :
    forwardHead d f = some (images d.name) :=
  registry_default seen found (by simp)
    (by simp [inheritedSort,guard,Ne.symm (IndCompiler.Contextual.Blocks.private_head label shape _)])
    (by simp [targetView,target])

/-- Every explicit sort row has a selected target. A primitive
may stay fixed only if neither side resolves to a declaration.
An operation acting as the type former must act on the original
parameter positions whenever both images are given. -/
theorem registry_sort_row {s t : String} (seen : registry src dst h = some images)
    (member : (s,t) ∈ h.sorts) :
    sortImage h s = t ∧
    ((∃ d f, sortEntry src s = some d ∧ sortEntry dst t = some f ∧
        d.before.arity = f.before.arity ∧
        ∀ op, explicitImage h d.source.kind d.source.label = some op →
          op.arity = f.before.arity ∧
          literalHead (Pattern.displayHead f.source.label) = f.source.label ∧
          (∃ i, constructor dst f.source.label = some i ∧ i.name = f.name) ∧
          op.image = .apply f.source.label ((List.range op.arity).map Pattern.bvar)) ∨
     (sortEntry src s = none ∧ sortEntry dst t = none ∧
        ∃ v, primitiveSort src s = some v ∧ primitiveSort dst t = some v)) := by
  have row := registry_sorts seen member
  rw [consistentSort,Bool.and_eq_true] at row
  refine ⟨eq_of_beq row.1,?_⟩
  have ok := row.2
  dsimp only at ok
  cases a : sortEntry src s <;> cases b : sortEntry dst t <;>
    rw [a,b] at ok <;> try contradiction
  · right
    obtain ⟨v,left,right⟩ := (Option.any_eq_true ..).mp ok
    exact ⟨rfl,rfl,v,left,of_decide_eq_true right⟩
  · rename_i d f
    obtain ⟨arity,constraint⟩ := Bool.and_eq_true_iff.mp ok
    left
    refine ⟨d,f,rfl,rfl,eq_of_beq arity,?_⟩
    intro op provided
    rw [provided] at constraint
    simp only [positional,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true,
      decide_eq_true_eq] at constraint
    exact ⟨constraint.1.1.1,constraint.1.1.2,constraint.1.2,constraint.2⟩

/-- A parameterized sort can be the sole declaration at an operation
spelling. Its changed sort name then directs the implicit action. -/
theorem registry_operation_sort {target : String} (seen : registry src dst h = some images)
    (found : ConstructorNames.lookup src.view .operation (literalHead raw) = some d)
    (alone : ConstructorNames.lookup src.view .family (literalHead raw) = none)
    (row : h.sorts.lookup (literalHead raw) = some target)
    (receives : sortEntry dst target = some f) :
    forwardHead d f = some (images d.name) := by
  have ok := registry_lookup seen found
  obtain ⟨_,_,role,key⟩ := ConstructorNames.available found
  simpa [operatorImage,role,key,inheritedSort,alone,row,guard,receives] using ok

/-- An operation that supplies a sort has a public constructor
spelling. A private internal head cannot acquire this role. -/
theorem sortEntry_lookup (found : sortEntry src label = some d) :
    ConstructorNames.lookup src.view .family label = some d ∨
    (ConstructorNames.lookup src.view .family label = none ∧
      literalHead (Pattern.displayHead label) = label ∧
      ConstructorNames.lookup src.view .operation label = some d) := by
  unfold sortEntry at found
  cases family : ConstructorNames.lookup src.view .family label with
  | some entry =>
    rw [family] at found
    exact .inl found
  | none =>
    rw [family] at found
    obtain ⟨_,permitted,next⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨entry,atHead,last⟩ := Option.bind_eq_some_iff.mp next
    split at last <;> try contradiction
    cases last
    refine .inr ⟨rfl,?_,atHead⟩
    unfold guard at permitted
    split at permitted
    · assumption
    · contradiction

/-- All declared sort images are positional in the lexical views,
including a family declared solely by its operator telescope. -/
theorem registry_sort_default {s t : String} (seen : registry src dst h = some images)
    (member : (s,t) ∈ h.sorts)
    (source : sortEntry src s = some d) (target : sortEntry dst t = some f) :
    forwardHead d f = some (images d.name) := by
  have mapped := (registry_sort_row seen member).1
  rcases sortEntry_lookup source with family | ⟨alone,canonical,op⟩
  · have other : targetView dst .family t = some f := by
      rcases sortEntry_lookup target with one | ⟨none,_,two⟩
      · simp [targetView,one]
      · simp [targetView,none,two]
    exact registry_default seen family (by simp [explicitImage])
      (by simp [inheritedSort,guard]) (by simpa [targetLabel,mapped] using other)
  · obtain ⟨toName,row⟩ : ∃ t, h.sorts.lookup s = some t :=
      Option.isSome_iff_exists.mp (List.lookup_isSome_iff.mpr ⟨_,member,by simp⟩)
    simp only [sortImage,row,Option.getD_some] at mapped
    subst toName
    exact registry_operation_sort (raw := Pattern.displayHead s) seen
      (by rwa [canonical]) (by rwa [canonical]) (by rwa [canonical]) target

/-- Even when spelled twice, the operator at an explicitly renamed
sort denotes the same forwarded registered head. -/
theorem registry_induced {target : String} (seen : registry src dst h = some images)
    (found : ConstructorNames.lookup src.view .operation (literalHead raw) = some d)
    (assigned : h.ops.lookup raw = some op)
    (inherited : inheritedSort src h .operation (literalHead raw) = some target) :
    ∃ (f : ConstructorNames.Interpretation) (key : String),
      forwardHead d f = some (images d.name) ∧ constructor dst (literalHead key) = some f ∧
      op.arity = d.before.arity ∧
      op.image = .apply (literalHead key) ((List.range op.arity).map Pattern.bvar) := by
  unfold inheritedSort at inherited
  obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp inherited
  obtain ⟨targetName,row,last⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨_,guarded,eq⟩ := Option.bind_eq_some_iff.mp last
  have sameName : targetName = target := Option.some.inj eq
  subst targetName
  unfold guard at guarded
  have alone : ConstructorNames.lookup src.view .family (literalHead raw) = none := by
    split at guarded
    · exact Option.isNone_iff_eq_none.mp (by assumption)
    · contradiction
  obtain ⟨l,r,entries,_⟩ := List.lookup_eq_some_iff.mp row
  have member : (literalHead raw,target) ∈ h.sorts := by rw [entries]; simp
  rcases (registry_sort_row seen member).2 with
    ⟨d',f,first,last,same,canonical⟩ | ⟨_,_,_,primitive,_⟩
  · have source := sortEntry_lookup first
    rw [alone,found] at source
    have identical : d' = d := (Option.some.inj (source.resolve_left (by simp)).2.2).symm
    subst d'
    obtain ⟨_,_,role,spelling⟩ := ConstructorNames.available found
    have active : explicitImage h d.source.kind d.source.label = some op := by
      rw [role,spelling,explicitImage_operation,assigned]
    obtain ⟨arity,key,⟨i,actual,atName⟩,body⟩ := canonical op active
    have iMem : i ∈ dst.view := by
      unfold constructor at actual
      cases sel : ConstructorNames.lookup dst.view .operation f.source.label with
      | none =>
        rw [sel] at actual
        exact List.mem_of_find?_eq_some
          (show ConstructorNames.lookup dst.view .family f.source.label = some i from actual)
      | some o =>
        rw [sel] at actual
        have matchName : o = i := Option.some.inj (show some o = some i from actual)
        subst o
        exact List.mem_of_find?_eq_some sel
    have fMem : f ∈ dst.view := by
      rcases sortEntry_lookup last with one | ⟨_,_,two⟩
      · exact (ConstructorNames.available one).1
      · exact (ConstructorNames.available two).1
    have unique := same_registration iMem fMem atName
    subst i
    refine ⟨f,Pattern.displayHead f.source.label,registry_sort_default seen member first last,
      ?_,arity.trans same.symm,?_⟩
    · rwa [key]
    · rwa [key]
  · simp [primitiveSort,found,guard] at primitive

theorem registry_hidden {profile : LanguageDef.DependentSignatures.Profile Tower.Head}
    (seen : registry src dst h = some images) (member : (name,profile) ∈ (program src).profiles)
    (privateName : site src name = none) : images name = .const name := by
  have registered := registry_at seen member
  rw [headImage,privateName] at registered
  exact (Option.some.inj registered).symm

theorem registry_identity (src : Entry) (sorts : h.sorts = []) (ops : h.ops = []) :
    registry src src h = some Tm.const := by
  have fixed (k label) : targetLabel h k label = label := by
    cases k with
    | family => simp [targetLabel,sortImage,sorts]
    | operation =>
      rw [targetLabel]
      split
      · rfl
      · rename_i s x read
        simpa [sortImage,sorts] using (nominalParts_sound read).symm
  have same (name) : headImage src src h name = some (.const name) := by
    unfold headImage
    cases found : site src name with
    | none => rfl
    | some d =>
      obtain ⟨eq,ok⟩ := site_resolves found
      simp [operatorImage,explicitImage,ops,inheritedSort,sorts,defaultImage,fixed,targetView,ok,
        forwardHead_self,eq]
  unfold registry
  simp only [sorts,List.all_nil,ite_true]
  induction (program src).profiles.map Prod.fst with
  | nil => rfl
  | cons name names ih =>
    rw [installHeads,same]
    simp only [bind,pure,Option.bind_some,ih]
    congr 1
    funext key
    split <;> simp_all only

theorem identity_checked {T : Motion.Theory} (formed : T.Formed) :
    Valid T.entry (signatureChecks T.entry Tm.const) := by
  apply signature_iff.mpr
  apply TypedInterpretation.identity
  intro name A known
  change (DependentFormation.extend Tower.rules T.entry.registration.profiles).constantType name =
    some A at known
  unfold DependentFormation.extend at known
  dsimp only at known
  cases found : T.entry.registration.profiles.lookup name with
  | none => rw [found] at known; contradiction
  | some p =>
    rw [found] at known
    obtain rfl := Option.some.inj known
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
    have member : (name,p) ∈ (program T.entry).profiles := by
      change (name,p) ∈ T.entry.registration.profiles
      rw [eq]; simp
    cases formed.constants _ member with
    | snoc _ typed univ => exact ⟨_,typed,univ⟩

#print axioms registry_lookup
#print axioms registry_declared
#print axioms registry_default
#print axioms registry_sort_row
#print axioms registry_sort_default
#print axioms registry_induced
#print axioms registry_identity
#print axioms identity_checked

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
