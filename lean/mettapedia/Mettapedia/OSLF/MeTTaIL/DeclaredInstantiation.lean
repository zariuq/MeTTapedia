module

public import Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec

/-!
# Contextual values under a binding declaration

A rule is a second-order schema: each metavariable has an arity, the sorts of the binders its value may depend on,
and each of its occurrences supplies one argument per dependency (`RuleBindingSpec`). Matching captures a value at a
metavariable's binding occurrence, under the binders above it there. Its **contextual value** reads it through the
arguments the declaration gives that occurrence (`contextualValue?`, `RuleBinding.recoverValue?`): they are distinct
capture binders, and a value that uses a capture binder none of them names has none, since it is no instance of the
occurrence. A metavariable bound by a premise depends on all its capture binders, in order.

A value is read in the ambient context its loose bound variables reach past its capture binders, and lives in every
larger one. The **support** of bindings (`support`) is the largest such reach. The **declared reduct**
(`declaredReduct?`) instantiates a rule's right side by the scoped instantiation (`ScopedRuleMatching.reduct?`) at the
contextual values of its bindings: at each occurrence the dependencies receive that occurrence's arguments and the
ambient variables move under the occurrence's binders. Every ambient context that contains the support gives one
reduct (`declaredReduct?_ambient`); a smaller one leaves the values that reach past it without contextual value
(`contextualValue?_beyond`).

Under the capture convention the binding occurrence names every capture binder in order, so a contextual value's body
is the value itself (`contextualValue?_captureSpine`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (captureSpine captureSpine_length)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (Assignment lookup)
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute)

/-! ## The binding occurrence -/

mutual
/-- **The child address of the first occurrence of a metavariable** in a pattern, in the order `captureDepth` reads
occurrences: constructor arguments and collection elements in order, a binder's body, a substitution's body before
its replacement, and a collection's rest after its elements. -/
def firstOccurrence? (name : String) : Pattern → Option (List Nat)
  | .bvar _ => none
  | .fvar other => if other == name then some [] else none
  | .apply _ arguments => firstOccurrenceList? name 0 arguments
  | .lambda _ body => (firstOccurrence? name body).map (0 :: ·)
  | .multiLambda _ _ body => (firstOccurrence? name body).map (0 :: ·)
  | .subst body replacement =>
      match firstOccurrence? name body with
      | some path => some (0 :: path)
      | none => (firstOccurrence? name replacement).map (1 :: ·)
  | .collection _ elements rest =>
      match firstOccurrenceList? name 0 elements with
      | some path => some path
      | none =>
          match rest with
          | some other => if other == name then some [elements.length] else none
          | none => none
termination_by structural pattern => pattern

/-- The first occurrence in a list of patterns, the `index`-th at child address `index`. -/
def firstOccurrenceList? (name : String) : Nat → List Pattern → Option (List Nat)
  | _, [] => none
  | index, pattern :: patterns =>
      match firstOccurrence? name pattern with
      | some path => some (index :: path)
      | none => firstOccurrenceList? name (index + 1) patterns
termination_by structural _ patterns => patterns
end

/-- **The arguments a metavariable receives at its binding occurrence**: the declared ones at its first occurrence on
the rule's matched side; a metavariable a premise binds receives all its capture binders, in order. -/
def bindingArguments? (rule : RewriteRule) (spec : RuleBindingSpec) (capture : Nat) (name : String) :
    Option (List Pattern) :=
  match firstOccurrence? name rule.left with
  | some path => arguments? rule spec name .left path
  | none => some (captureSpine capture capture)

/-! ## Contextual values -/

/-- **The contextual value of a binding**: the value `value` of metavariable `name`, captured at its binding sites
`sites` under the binders above it there, read through the arguments of its binding occurrence (`bindingArguments?`)
in the ambient context its loose bound variables reach past those binders, and placed in the ambient context of
`ambient` binders, which must contain that one. A value that is no instance of its binding occurrence has none. -/
def contextualValue? (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern) (ambient : Nat)
    (name : String) (value : Pattern) : Option ContextualValue :=
  let capture := (captureDepth name 0 sites).getD 0
  let reach := value.looseBVarRange - capture
  if reach ≤ ambient then do
    let dependencies ← dependencies? spec name
    let binding ← bindingArguments? rule spec capture name
    let read ← recoverValue? dependencies reach capture binding value
    pure { read with ambient := ambient }
  else none

/-- **A rule's bindings as contextual values**: each name's first binding read as its contextual value
(`contextualValue?`), a name whose first binding has none left unassigned (`lookup_assignment`). -/
def assignment (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern) (ambient : Nat) :
    Bindings → Assignment
  | [] => []
  | (name, value) :: rest =>
      let later := (assignment rule spec sites ambient rest).filter fun entry => entry.1 != name
      match contextualValue? rule spec sites ambient name value with
      | some contextual => (name, contextual) :: later
      | none => later

theorem lookup_filter_ne (entries : Assignment) {excluded name : String} (differ : excluded ≠ name) :
    lookup (entries.filter fun entry => entry.1 != excluded) name = lookup entries name := by
  unfold lookup
  rw [List.find?_filter]
  congr 2
  funext entry
  by_cases same : entry.1 = name
  · simp [same, Ne.symm differ]
  · simp [same]

theorem lookup_filter_self (entries : Assignment) (name : String) :
    lookup (entries.filter fun entry => entry.1 != name) name = none := by
  unfold lookup
  rw [List.find?_filter]
  simp only [Option.map_eq_none_iff, List.find?_eq_none]
  intro entry _ kept
  simp at kept

/-- **A name's contextual value is that of its first binding.** -/
theorem lookup_assignment (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern) (ambient : Nat)
    (name : String) : ∀ bindings : Bindings,
      lookup (assignment rule spec sites ambient bindings) name =
        (bindings.find? (·.1 == name)).bind fun entry => contextualValue? rule spec sites ambient name entry.2
  | [] => rfl
  | (other, value) :: rest => by
      by_cases same : other = name
      · subst same
        simp only [assignment, List.find?_cons, beq_self_eq_true, Option.bind_some]
        cases contextualValue? rule spec sites ambient other value with
        | none => exact lookup_filter_self _ other
        | some contextual => simp [lookup]
      · have differ : (other == name) = false := by simp [same]
        have later := lookup_filter_ne (assignment rule spec sites ambient rest) same
        simp only [assignment, List.find?_cons, differ]
        cases contextualValue? rule spec sites ambient other value with
        | none => rw [later, lookup_assignment rule spec sites ambient name rest]
        | some contextual =>
            have skipped : lookup ((other, contextual) ::
                (assignment rule spec sites ambient rest).filter fun entry => entry.1 != other) name =
                lookup ((assignment rule spec sites ambient rest).filter fun entry => entry.1 != other) name := by
              simp [lookup, differ]
            rw [skipped, later, lookup_assignment rule spec sites ambient name rest]

/-! ## The support of bindings and the declared reduct -/

/-- **The support of bindings captured at `sites`**: the largest ambient context a value's loose bound variables
reach past its capture binders. -/
def support (sites : Pattern) (bindings : Bindings) : Nat :=
  bindings.foldr (fun entry reach => max (entry.2.looseBVarRange - (captureDepth entry.1 0 sites).getD 0) reach) 0

theorem reach_le_support {sites : Pattern} : ∀ {bindings : Bindings} {entry : String × Pattern},
    entry ∈ bindings → entry.2.looseBVarRange - (captureDepth entry.1 0 sites).getD 0 ≤ support sites bindings
  | _ :: _, _, .head _ => Nat.le_max_left _ _
  | _ :: _, _, .tail _ member => le_trans (reach_le_support member) (Nat.le_max_right _ _)

/-- **The reduct of a rule under its declaration**, at an ambient context of `ambient` binders: its right side
instantiated by the scoped instantiation at the contextual values of its bindings, captured at `sites`. -/
def declaredReduct? (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern) (ambient : Nat)
    (bindings : Bindings) : Option Pattern :=
  ScopedRuleMatching.reduct? rule spec ambient (assignment rule spec sites ambient bindings)

/-! ## The first occurrence is the one `captureDepth` reads -/

mutual
theorem captureDepth_of_firstOccurrence?_none (name : String) :
    ∀ (depth : Nat) (pattern : Pattern), firstOccurrence? name pattern = none → captureDepth name depth pattern = none
  | _, .bvar _, _ => rfl
  | depth, .fvar other, absent => by
      simp only [firstOccurrence?] at absent
      simp only [captureDepth]
      split at absent <;> simp_all
  | depth, .apply _ arguments, absent => by
      simp only [firstOccurrence?] at absent
      simp only [captureDepth]
      exact captureDepthList_of_firstOccurrenceList?_none name depth 0 arguments absent
  | depth, .lambda _ body, absent => by
      simp only [firstOccurrence?, Option.map_eq_none_iff] at absent
      simp only [captureDepth]
      exact captureDepth_of_firstOccurrence?_none name (depth + 1) body absent
  | depth, .multiLambda arity _ body, absent => by
      simp only [firstOccurrence?, Option.map_eq_none_iff] at absent
      simp only [captureDepth]
      exact captureDepth_of_firstOccurrence?_none name (depth + arity) body absent
  | depth, .subst body replacement, absent => by
      simp only [firstOccurrence?] at absent
      split at absent
      · cases absent
      · rename_i bodyAbsent
        simp only [Option.map_eq_none_iff] at absent
        simp only [captureDepth, captureDepth_of_firstOccurrence?_none name (depth + 1) body bodyAbsent,
          captureDepth_of_firstOccurrence?_none name depth replacement absent]
  | depth, .collection _ elements rest, absent => by
      simp only [firstOccurrence?] at absent
      split at absent
      · cases absent
      · rename_i elementsAbsent
        simp only [captureDepth, captureDepthList_of_firstOccurrenceList?_none name depth 0 elements elementsAbsent]
        cases rest with
        | none => rfl
        | some other =>
            simp only at absent ⊢
            split at absent <;> simp_all

theorem captureDepthList_of_firstOccurrenceList?_none (name : String) :
    ∀ (depth start : Nat) (patterns : List Pattern), firstOccurrenceList? name start patterns = none →
      captureDepthList name depth patterns = none
  | _, _, [], _ => rfl
  | depth, start, pattern :: patterns, absent => by
      simp only [firstOccurrenceList?] at absent
      split at absent
      · cases absent
      · rename_i patternAbsent
        simp only [captureDepthList, captureDepth_of_firstOccurrence?_none name depth pattern patternAbsent]
        exact captureDepthList_of_firstOccurrenceList?_none name depth (start + 1) patterns absent
end

mutual
/-- **The first occurrence is an occurrence of the capture declaration's side**, at its address, captured at its
depth. -/
theorem firstOccurrence?_entry (capture : String → Nat) (site : RulePatternSite) (name : String) :
    ∀ (base : List Nat) (depth : Nat) (pattern : Pattern) {path : List Nat},
      firstOccurrence? name pattern = some path →
        ∃ entry ∈ CaptureBindingSpec.spineOccurrences capture site base depth pattern,
          entry.occurrence.name = name ∧ entry.occurrence.path = base ++ path ∧
            captureDepth name depth pattern = some entry.depth
  | _, _, .bvar _, _, found => by simp [firstOccurrence?] at found
  | base, depth, .fvar other, path, found => by
      simp only [firstOccurrence?] at found
      split at found
      · rename_i same
        cases found
        have named : other = name := beq_iff_eq.mp same
        exact ⟨⟨⟨other, site, base, captureSpine (capture other) depth⟩, depth, none⟩,
          by simp [CaptureBindingSpec.spineOccurrences], named, by simp, by simp [captureDepth, same]⟩
      · cases found
  | base, depth, .apply _ arguments, path, found => by
      simp only [firstOccurrence?] at found
      obtain ⟨entry, inside, named, address, captured⟩ :=
        firstOccurrenceList?_entry capture site name base depth 0 arguments found
      exact ⟨entry, by simpa [CaptureBindingSpec.spineOccurrences] using inside, named, address,
        by simpa [captureDepth] using captured⟩
  | base, depth, .lambda _ body, path, found => by
      simp only [firstOccurrence?, Option.map_eq_some_iff] at found
      obtain ⟨inner, innerFound, rfl⟩ := found
      obtain ⟨entry, inside, named, address, captured⟩ :=
        firstOccurrence?_entry capture site name (base ++ [0]) (depth + 1) body innerFound
      exact ⟨entry, by simpa [CaptureBindingSpec.spineOccurrences] using inside, named, by simpa using address,
        by simpa [captureDepth] using captured⟩
  | base, depth, .multiLambda arity _ body, path, found => by
      simp only [firstOccurrence?, Option.map_eq_some_iff] at found
      obtain ⟨inner, innerFound, rfl⟩ := found
      obtain ⟨entry, inside, named, address, captured⟩ :=
        firstOccurrence?_entry capture site name (base ++ [0]) (depth + arity) body innerFound
      exact ⟨entry, by simpa [CaptureBindingSpec.spineOccurrences] using inside, named, by simpa using address,
        by simpa [captureDepth] using captured⟩
  | base, depth, .subst body replacement, path, found => by
      simp only [firstOccurrence?] at found
      split at found
      · rename_i inner innerFound
        cases found
        obtain ⟨entry, inside, named, address, captured⟩ :=
          firstOccurrence?_entry capture site name (base ++ [0]) (depth + 1) body innerFound
        exact ⟨entry, by simp [CaptureBindingSpec.spineOccurrences, inside], named, by simpa using address,
          by simp [captureDepth, captured]⟩
      · rename_i bodyAbsent
        simp only [Option.map_eq_some_iff] at found
        obtain ⟨inner, innerFound, rfl⟩ := found
        obtain ⟨entry, inside, named, address, captured⟩ :=
          firstOccurrence?_entry capture site name (base ++ [1]) depth replacement innerFound
        exact ⟨entry, by simp [CaptureBindingSpec.spineOccurrences, inside], named, by simpa using address,
          by simp [captureDepth, captureDepth_of_firstOccurrence?_none name (depth + 1) body bodyAbsent, captured]⟩
  | base, depth, .collection kind elements rest, path, found => by
      simp only [firstOccurrence?] at found
      split at found
      · rename_i inner innerFound
        cases found
        obtain ⟨entry, inside, named, address, captured⟩ :=
          firstOccurrenceList?_entry capture site name base depth 0 elements innerFound
        exact ⟨entry, by simp [CaptureBindingSpec.spineOccurrences, inside], named, address,
          by simp [captureDepth, captured]⟩
      · rename_i elementsAbsent
        cases rest with
        | none => cases found
        | some other =>
            simp only at found
            split at found
            · rename_i same
              cases found
              have named : other = name := beq_iff_eq.mp same
              refine ⟨⟨⟨other, site, base ++ [elements.length], captureSpine (capture other) depth⟩, depth, some kind⟩,
                by simp [CaptureBindingSpec.spineOccurrences], named, rfl, ?_⟩
              simp [captureDepth, captureDepthList_of_firstOccurrenceList?_none name depth 0 elements elementsAbsent,
                same]
            · cases found

theorem firstOccurrenceList?_entry (capture : String → Nat) (site : RulePatternSite) (name : String) :
    ∀ (base : List Nat) (depth start : Nat) (patterns : List Pattern) {path : List Nat},
      firstOccurrenceList? name start patterns = some path →
        ∃ entry ∈ CaptureBindingSpec.spineOccurrencesList capture site base depth start patterns,
          entry.occurrence.name = name ∧ entry.occurrence.path = base ++ path ∧
            captureDepthList name depth patterns = some entry.depth
  | _, _, _, [], _, found => by simp [firstOccurrenceList?] at found
  | base, depth, start, pattern :: patterns, path, found => by
      simp only [firstOccurrenceList?] at found
      split at found
      · rename_i inner innerFound
        cases found
        obtain ⟨entry, inside, named, address, captured⟩ :=
          firstOccurrence?_entry capture site name (base ++ [start]) depth pattern innerFound
        exact ⟨entry, by simp [CaptureBindingSpec.spineOccurrencesList, inside], named, by simpa using address,
          by simp [captureDepthList, captured]⟩
      · rename_i patternAbsent
        obtain ⟨entry, inside, named, address, captured⟩ :=
          firstOccurrenceList?_entry capture site name base depth (start + 1) patterns found
        exact ⟨entry, by simp [CaptureBindingSpec.spineOccurrencesList, inside], named, address,
          by simp [captureDepthList, captureDepth_of_firstOccurrence?_none name depth pattern patternAbsent, captured]⟩
end

/-- A metavariable with a first occurrence is captured. -/
theorem captureDepth_of_firstOccurrence? {name : String} {depth : Nat} {pattern : Pattern} {path : List Nat}
    (found : firstOccurrence? name pattern = some path) : (captureDepth name depth pattern).isSome := by
  obtain ⟨_, _, _, _, captured⟩ := firstOccurrence?_entry (fun _ => 0) .left name [] depth pattern found
  simp [captured]

/-! ## Under the capture convention -/

/-- A traversal that reads each bound variable below a bound as itself reads a list of them back. -/
theorem mapM_bvar {capture : Nat} {read : Pattern → Option Nat}
    (reads : ∀ index, index < capture → read (.bvar index) = some index) :
    ∀ indices : List Nat, (∀ index ∈ indices, index < capture) → (indices.map Pattern.bvar).mapM read = some indices
  | [], _ => rfl
  | index :: indices, below => by
      simp [reads index (below index List.mem_cons_self),
        mapM_bvar reads indices fun other inside => below other (List.mem_cons_of_mem _ inside)]

/-- The capture spine of a capture at its own depth names the capture binders in order. -/
theorem variableSpine?_captureSpine (capture : Nat) :
    variableSpine? capture (captureSpine capture capture) = some (List.range capture) := by
  have spine : captureSpine capture capture = (List.range capture).map Pattern.bvar := by
    simp [captureSpine]
  rw [spine, variableSpine?, mapM_bvar (capture := capture) ?reads (List.range capture)
    fun index inside => List.mem_range.mp inside]
  · simp [List.nodup_range]
  · intro index below
    simp [below]

/-- **The capture declaration gives a metavariable its capture binders, in order, at its binding occurrence.** -/
theorem bindingArguments?_captureBindingSpec {rule : RewriteRule} {sorts : String → List TypeExpr}
    (distinct : (rule.typeContext.map Prod.fst).Nodup) {name : String}
    (declared : name ∈ rule.typeContext.map Prod.fst)
    (atCapture : ∀ path, firstOccurrence? name rule.left = some path →
      captureDepth name 0 rule.left = some (sorts name).length) :
    bindingArguments? rule (CaptureBindingSpec.captureBindingSpec rule sorts) (sorts name).length name =
      some (captureSpine (sorts name).length (sorts name).length) := by
  unfold bindingArguments?
  cases found : firstOccurrence? name rule.left with
  | none => rfl
  | some path =>
      obtain ⟨entry, inside, named, address, captured⟩ :=
        firstOccurrence?_entry (fun name => (sorts name).length) .left name [] 0 rule.left found
      have arguments := CaptureBindingSpec.arguments?_captureBindingSpec distinct (.inl ⟨rfl, rfl⟩) inside
        (named ▸ declared)
      rw [named, address, List.nil_append] at arguments
      have depth : entry.depth = (sorts name).length := by
        have := atCapture path found
        rw [captured] at this
        exact Option.some.inj this
      simpa [depth] using arguments

/-- **Under the capture convention a value is its own body**: read through all its capture binders in order, a
value is the body of its contextual value. -/
theorem contextualValue?_captureSpine {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern}
    {ambient : Nat} {name : String} {value : Pattern} {dependencies : List TypeExpr}
    (declared : dependencies? spec name = some dependencies)
    (binding : bindingArguments? rule spec ((captureDepth name 0 sites).getD 0) name =
      some (captureSpine ((captureDepth name 0 sites).getD 0) ((captureDepth name 0 sites).getD 0)))
    (arity : dependencies.length = (captureDepth name 0 sites).getD 0)
    (fits : value.looseBVarRange - (captureDepth name 0 sites).getD 0 ≤ ambient) :
    contextualValue? rule spec sites ambient name value = some ⟨dependencies, ambient, value⟩ := by
  generalize capture : (captureDepth name 0 sites).getD 0 = depth at binding arity fits
  have own : substitute (occurrenceAssignment depth depth (captureSpine depth depth)) value = value := by
    rw [CaptureBindingSpec.occurrenceAssignment_captureSpine (Nat.le_refl depth),
      CaptureBindingSpec.substitute_shiftAssignment, Nat.sub_self, Substitution.liftBVars_zero]
  have inScope : value.isWellScopedAt (dependencies.length + (value.looseBVarRange - depth)) = true :=
    (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by omega)
  have recovered := recoverValue?_substitute (ambient := value.looseBVarRange - depth)
    (variableSpine?_captureSpine depth) (by simp [arity]) inScope
  rw [arity, own] at recovered
  simp only [contextualValue?, capture, ite_eq_left fits, declared, binding, Option.bind_eq_bind, Option.bind_some,
    recovered, Option.pure_def]

/-- **A contextual value is the scoped matcher's recovery** at the binding occurrence, in every ambient context
that contains the value's reach. -/
theorem contextualValue?_eq_recoverValue? {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern}
    {ambient : Nat} {name : String} {value : Pattern}
    (fits : value.looseBVarRange - (captureDepth name 0 sites).getD 0 ≤ ambient) :
    contextualValue? rule spec sites ambient name value =
      (dependencies? spec name).bind fun dependencies =>
        (bindingArguments? rule spec ((captureDepth name 0 sites).getD 0) name).bind fun binding =>
          recoverValue? dependencies ambient ((captureDepth name 0 sites).getD 0) binding value := by
  generalize captureIs : (captureDepth name 0 sites).getD 0 = capture at fits
  have valueFits : value.isWellScopedAt (capture + (value.looseBVarRange - capture)) = true :=
    (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by omega)
  simp only [contextualValue?, captureIs, ite_eq_left fits]
  cases dependencies? spec name with
  | none => rfl
  | some dependencies =>
      cases bindingArguments? rule spec capture name with
      | none => rfl
      | some binding =>
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          cases recovered : recoverValue? dependencies (value.looseBVarRange - capture) capture binding value with
          | some read =>
              obtain ⟨shape, -⟩ := recoverValue?_instance recovered
              rw [recoverValue?_weaken recovered fits, shape]
              rfl
          | none =>
              cases wide : recoverValue? dependencies ambient capture binding value with
              | none => rfl
              | some read =>
                  have narrow := recoverValue?_strengthen wide valueFits
                  rw [recovered] at narrow
                  cases narrow

/-! ## The ambient context -/

/-- **A value reaching past the ambient context has no contextual value there.** -/
theorem contextualValue?_beyond {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern} {ambient : Nat}
    {name : String} {value : Pattern} (beyond : ambient < value.looseBVarRange - (captureDepth name 0 sites).getD 0) :
    contextualValue? rule spec sites ambient name value = none := by
  simp only [contextualValue?, ite_eq_right (Nat.not_le.mpr beyond)]

/-- **A contextual value is the recovery in its ambient context**: the binding occurrence's arguments recover it
there. -/
theorem recoverValue?_of_contextualValue? {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern}
    {ambient : Nat} {name : String} {value : Pattern} {contextual : ContextualValue}
    (read : contextualValue? rule spec sites ambient name value = some contextual) :
    ∃ dependencies binding, dependencies? spec name = some dependencies ∧
      bindingArguments? rule spec ((captureDepth name 0 sites).getD 0) name = some binding ∧
      recoverValue? dependencies ambient ((captureDepth name 0 sites).getD 0) binding value = some contextual := by
  simp only [contextualValue?] at read
  split at read
  · rename_i fits
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at read
    obtain ⟨dependencies, declared, binding, bound, recovered, recoveredValue, rfl⟩ := read
    refine ⟨dependencies, binding, declared, bound, ?_⟩
    rw [recoverValue?_weaken recoveredValue fits]
    obtain ⟨shape, -⟩ := recoverValue?_instance recoveredValue
    rw [shape]
  · cases read

/-- A contextual value's body fits the context its value reaches, with the ambient context it is placed in. -/
theorem contextualValue?_fits {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern} {ambient : Nat}
    {name : String} {value : Pattern} {contextual : ContextualValue}
    (read : contextualValue? rule spec sites ambient name value = some contextual) :
    contextual.ambient = ambient ∧ value.looseBVarRange - (captureDepth name 0 sites).getD 0 ≤ ambient ∧
      contextual.body.isWellScopedAt
        (contextual.dependencies.length + (value.looseBVarRange - (captureDepth name 0 sites).getD 0)) = true := by
  simp only [contextualValue?] at read
  split at read
  · rename_i fits
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at read
    obtain ⟨dependencies, -, binding, -, recovered, recoveredValue, rfl⟩ := read
    obtain ⟨shape, inScope, -⟩ := recoverValue?_instance recoveredValue
    refine ⟨rfl, fits, ?_⟩
    rw [shape] at inScope ⊢
    exact inScope
  · cases read

/-- Two ambient contexts that contain a value's reach give its contextual value alike, up to the ambient context it
is placed in. -/
theorem contextualValue?_ambient {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern} {name : String}
    {value : Pattern} {first second : Nat}
    (firstFits : value.looseBVarRange - (captureDepth name 0 sites).getD 0 ≤ first)
    (secondFits : value.looseBVarRange - (captureDepth name 0 sites).getD 0 ≤ second) :
    contextualValue? rule spec sites first name value =
      (contextualValue? rule spec sites second name value).map fun contextual => { contextual with ambient := first } := by
  simp only [contextualValue?, ite_eq_left firstFits, ite_eq_left secondFits]
  cases dependencies? spec name <;> simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some,
    Option.map_none]
  cases bindingArguments? rule spec ((captureDepth name 0 sites).getD 0) name <;>
    simp only [Option.bind_none, Option.bind_some, Option.map_none]
  cases recoverValue? _ _ _ _ value <;> simp [Option.pure_def]

/-- **Two ambient contexts that contain the support give one assignment**, up to the ambient context of its
values. -/
theorem lookup_assignment_ambient {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern}
    {bindings : Bindings} {first second : Nat} (firstFits : support sites bindings ≤ first)
    (secondFits : support sites bindings ≤ second) (name : String) :
    lookup (assignment rule spec sites first bindings) name =
      (lookup (assignment rule spec sites second bindings) name).map
        fun contextual => { contextual with ambient := first } := by
  rw [lookup_assignment, lookup_assignment]
  cases found : bindings.find? (·.1 == name) with
  | none => rfl
  | some entry =>
      have reach := reach_le_support (sites := sites) (List.mem_of_find?_eq_some found)
      have named : entry.1 = name := by simpa using List.find?_some found
      rw [named] at reach
      simp only [Option.bind_some]
      exact contextualValue?_ambient (le_trans reach firstFits) (le_trans reach secondFits)

/-- The values of the assignment at the support fit it. -/
theorem lookup_assignment_fits {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern}
    {bindings : Bindings} {ambient : Nat} {name : String} {contextual : ContextualValue}
    (found : lookup (assignment rule spec sites ambient bindings) name = some contextual) :
    contextual.ambient = ambient ∧ ∃ reach, reach ≤ support sites bindings ∧
      contextual.body.isWellScopedAt (contextual.dependencies.length + reach) = true := by
  rw [lookup_assignment] at found
  simp only [Option.bind_eq_some_iff] at found
  obtain ⟨entry, entryFound, read⟩ := found
  have reach := reach_le_support (sites := sites) (List.mem_of_find?_eq_some entryFound)
  have named : entry.1 = name := by simpa using List.find?_some entryFound
  rw [named] at reach
  obtain ⟨ambientIs, -, inScope⟩ := contextualValue?_fits read
  exact ⟨ambientIs, _, reach, inScope⟩

mutual
/-- **The scoped instantiation reads the ambient context only through its values**: assignments with the same
dependencies and bodies, at two ambient contexts the bodies fit in, instantiate a pattern of an admitted rule
alike. -/
theorem instantiateWith?_ambient {operation : Pattern → Pattern → Pattern} {rule : RewriteRule}
    {spec : RuleBindingSpec} (admitted : admittedFor rule spec = true) {site : RulePatternSite} {first second : Nat}
    {firstAssignment secondAssignment : Assignment}
    (lookups : ∀ name, lookup firstAssignment name =
      (lookup secondAssignment name).map fun contextual => { contextual with ambient := first })
    (fit : ∀ name contextual, lookup secondAssignment name = some contextual → contextual.ambient = second ∧
      ∃ reach, reach ≤ first ∧ reach ≤ second ∧
        contextual.body.isWellScopedAt (contextual.dependencies.length + reach) = true) :
    ∀ (path : List Nat) (depth : Nat) (pattern : Pattern), DepthCoherent rule site path depth pattern →
      ScopedRuleMatching.instantiateWith? operation rule spec first site path depth firstAssignment pattern =
        ScopedRuleMatching.instantiateWith? operation rule spec second site path depth secondAssignment pattern
  | path, depth, .fvar name, coherent => by
      simp only [ScopedRuleMatching.instantiateWith?, lookups name]
      cases found : lookup secondAssignment name with
      | none => rfl
      | some contextual =>
          obtain ⟨ambientIs, reach, firstFits, secondFits, inScope⟩ := fit name contextual found
          simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
          cases supplied : arguments? rule spec name site path with
          | none => rfl
          | some arguments =>
              simp only [Option.bind_some]
              obtain ⟨dependencies, ambient, body⟩ := contextual
              simp only at ambientIs inScope
              subst ambientIs
              exact instantiateValue?_ambient inScope (arguments?_local admitted supplied coherent.fvar) firstFits
                secondFits
  | _, _, .bvar _, _ => rfl
  | path, depth, .apply label arguments, coherent => by
      simp only [ScopedRuleMatching.instantiateWith?]
      rw [instantiateArgsWith?_ambient admitted lookups fit path depth 0 arguments coherent.constructorArguments]
  | path, depth, .lambda binder body, coherent => by
      simp only [ScopedRuleMatching.instantiateWith?]
      rw [instantiateWith?_ambient admitted lookups fit (path ++ [0]) (depth + 1) body coherent.lambda]
  | path, depth, .multiLambda arity binders body, coherent => by
      simp only [ScopedRuleMatching.instantiateWith?]
      rw [instantiateWith?_ambient admitted lookups fit (path ++ [0]) (depth + arity) body coherent.multiLambda]
  | path, depth, .subst body replacement, coherent => by
      simp only [ScopedRuleMatching.instantiateWith?]
      rw [instantiateWith?_ambient admitted lookups fit (path ++ [0]) (depth + 1) body coherent.substitutionBody,
        instantiateWith?_ambient admitted lookups fit (path ++ [1]) depth replacement
          coherent.substitutionReplacement]
  | path, depth, .collection kind elements rest, coherent => by
      simp only [ScopedRuleMatching.instantiateWith?]
      rw [instantiateArgsWith?_ambient admitted lookups fit path depth 0 elements coherent.collectionArguments]
      cases rest with
      | none => rfl
      | some name =>
          simp only [lookups name]
          cases found : lookup secondAssignment name with
          | none => rfl
          | some contextual =>
              obtain ⟨ambientIs, reach, firstFits, secondFits, inScope⟩ := fit name contextual found
              simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
              cases supplied : arguments? rule spec name site (path ++ [elements.length]) with
              | none => rfl
              | some arguments =>
                  simp only [Option.bind_some]
                  obtain ⟨dependencies, ambient, body⟩ := contextual
                  simp only at ambientIs inScope
                  subst ambientIs
                  rw [instantiateValue?_ambient inScope (arguments?_local admitted supplied coherent.collectionRest)
                    firstFits secondFits]

/-- The ordered companion. -/
theorem instantiateArgsWith?_ambient {operation : Pattern → Pattern → Pattern} {rule : RewriteRule}
    {spec : RuleBindingSpec} (admitted : admittedFor rule spec = true) {site : RulePatternSite} {first second : Nat}
    {firstAssignment secondAssignment : Assignment}
    (lookups : ∀ name, lookup firstAssignment name =
      (lookup secondAssignment name).map fun contextual => { contextual with ambient := first })
    (fit : ∀ name contextual, lookup secondAssignment name = some contextual → contextual.ambient = second ∧
      ∃ reach, reach ≤ first ∧ reach ≤ second ∧
        contextual.body.isWellScopedAt (contextual.dependencies.length + reach) = true) :
    ∀ (path : List Nat) (depth index : Nat) (patterns : List Pattern),
      ArgumentsDepthCoherent rule site path depth index patterns →
      ScopedRuleMatching.instantiateArgsWith? operation rule spec first site path depth firstAssignment index
          patterns =
        ScopedRuleMatching.instantiateArgsWith? operation rule spec second site path depth secondAssignment index
          patterns
  | _, _, _, [], _ => rfl
  | path, depth, index, pattern :: patterns, coherent => by
      simp only [ScopedRuleMatching.instantiateArgsWith?]
      rw [instantiateWith?_ambient admitted lookups fit (path ++ [index]) depth pattern coherent.head,
        instantiateArgsWith?_ambient admitted lookups fit path depth (index + 1) patterns coherent.tail]
end

/-- **The declared reduct does not depend on the ambient context**: every ambient context that contains the support
of the bindings gives the reduct at the support. -/
theorem declaredReduct?_ambient {rule : RewriteRule} {spec : RuleBindingSpec} (admitted : admittedFor rule spec = true)
    {sites : Pattern} {bindings : Bindings} {ambient : Nat} (fits : support sites bindings ≤ ambient) :
    declaredReduct? rule spec sites ambient bindings =
      declaredReduct? rule spec sites (support sites bindings) bindings :=
  instantiateWith?_ambient admitted (lookup_assignment_ambient fits (Nat.le_refl _))
    (fun _ _ found => by
      obtain ⟨ambientIs, reach, below, inScope⟩ := lookup_assignment_fits found
      exact ⟨ambientIs, reach, le_trans below fits, below, inScope⟩)
    [] 0 rule.right (depthCoherent_right rule)

/-! ## What the declared reduct reads of a rule -/

/-- The arguments of a binding occurrence read a rule's matched side only. -/
theorem bindingArguments?_congr {rule other : RewriteRule} (left : rule.left = other.left) (spec : RuleBindingSpec) :
    bindingArguments? rule spec = bindingArguments? other spec := by
  funext capture name
  simp only [bindingArguments?, left,
    CaptureBindingSpec.arguments?_congr (first := rule) (second := other) (site := .left)
      (by simp only [sitePattern?, left]) spec]

/-- **The declared reduct reads a rule's sides only.** -/
theorem declaredReduct?_congr {rule other : RewriteRule} (left : rule.left = other.left)
    (right : rule.right = other.right) (spec : RuleBindingSpec) (sites : Pattern) (ambient : Nat)
    (bindings : Bindings) :
    declaredReduct? rule spec sites ambient bindings = declaredReduct? other spec sites ambient bindings := by
  have values : contextualValue? rule spec sites ambient = contextualValue? other spec sites ambient := by
    funext name value
    simp only [contextualValue?, bindingArguments?_congr left spec]
  have assigned : assignment rule spec sites ambient bindings = assignment other spec sites ambient bindings := by
    induction bindings with
    | nil => rfl
    | cons entry rest inner =>
        obtain ⟨name, value⟩ := entry
        simp only [assignment, inner, values]
  unfold declaredReduct? ScopedRuleMatching.reduct? ScopedRuleMatching.instantiateAt?
  rw [assigned, right]
  exact ScopedRuleMatching.instantiateWith?_congr _ rule other spec ambient .right
    (CaptureBindingSpec.arguments?_congr (by simp only [sitePattern?, right]) spec) _ _ other.right [] 0
    (fun _ _ => rfl)

end Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation
