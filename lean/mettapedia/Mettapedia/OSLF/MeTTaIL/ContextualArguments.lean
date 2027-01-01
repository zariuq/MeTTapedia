module

public import Mettapedia.OSLF.MeTTaIL.RuleBinding

/-!
# Availability at contextual applications

A substitution at a pattern has to be inverted. A substitution at an
input can be evaluated from the assignment already in scope. This
distinction concerns individual occurrences, including two uses in
the same column. A quantified premise extends the local scope without
adding its variables to the next premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.RuleBinding

open Syntax

/-- A successful step can supply a variable occurring only in its
request. The complete checked assignment is visible to later premises.
Quantification keeps these bindings local to the individual member. -/
def supplied : Premise → List String
  | .congruence s t => s.freeFvarNames ++ t.freeFvarNames
  | .scopedStep p => p.source.freeFvarNames ++ p.target.freeFvarNames
  | .relationQuery _ args => args.flatMap Pattern.freeFvarNames
  | _ => []

/-- Only the parameters of the surrounding quantifiers are local to
this call. Earlier fields of a relation have already been matched. -/
def earlier (r : RewriteRule) (i q n : Nat) : List String :=
  let outer := r.left.freeFvarNames ++ (r.premises.take i).flatMap supplied
  match r.premises[i]? with
  | none => outer
  | some p =>
    let localNames := (LanguageDef.Source.premiseForAllParams p).take q
    let fields := match quantifiedBody? q p with
      | some (.relationQuery _ args) => (args.take n).flatMap Pattern.freeFvarNames
      | _ => []
    localNames ++ outer ++ fields

/-- A parameter supplied to an application must name a value of
the surrounding assignment. The enclosing term is checked separately
at its expected sort. -/
def available (r : RewriteRule) (o : MetavariableOccurrence) : Bool :=
  match o.site with
  | .premise i q n =>
    match occurrenceDepthAtSite? r o.site o.path with
    | none => false
    | some d =>
      let seen := earlier r i q n
      o.arguments.all fun a =>
        a.isGroundAt d || (seen.contains o.name && a.isWellScopedAt d &&
          a.freeFvarNames.all seen.contains)
  | .left => false
  | .right =>
    let seen := earlier r r.premises.length 0 0
    match occurrenceDepthAtSite? r o.site o.path with
    | none => false
    | some d => seen.contains o.name && o.arguments.all fun a =>
        a.isWellScopedAt d && a.freeFvarNames.all seen.contains

/-- A rule can contain both implicit captures and expressly applied
variables. An omitted dependency entry keeps the capture convention.
An explicit empty entry instead asserts independence of all binders. -/
def implicitCapture (r : RewriteRule) (b : RuleBindingSpec) (x : String) : Bool :=
  r.typeContext.any (fun v => v.1 == x) &&
  !(b.dependencies.any fun v => v.1 == x) &&
  !(b.occurrences.any fun v => v.name == x)

def explicitPart (r : RewriteRule) (b : RuleBindingSpec) : RewriteRule :=
  {r with typeContext := r.typeContext.filter (fun v => b.dependencies.any fun e => e.1 == v.1)}

theorem explicitPart_of_admittedFor {r : RewriteRule} {b : RuleBindingSpec}
    (ok : admittedFor r b) : explicitPart r b = r := by
  simp only [admittedFor, Bool.and_eq_true] at ok
  have covers := List.all_eq_true.mp ok.1.2
  simp [explicitPart,List.filter_eq_self.mpr covers]

/-- The pattern reader inverts binding occurrences. A premise or
produced operand can additionally read values received earlier. -/
def admittedCalls (r : RewriteRule) (spec : RuleBindingSpec) : Bool :=
  let staticSites := spec.occurrences.filter fun o => !available r o
  decide (r.typeContext.map Prod.fst).Nodup &&
    admittedFor (explicitPart r spec) {spec with occurrences := staticSites} &&
    decide ((spec.occurrences.map fun o => (o.name,o.site,o.path)).Nodup) &&
    spec.occurrences.all fun o => !available r o ||
      (occurrenceDeclared r o &&
        (dependencies? spec o.name).any fun ds => o.arguments.length == ds.length)

theorem available_iff {r : RewriteRule} {o : MetavariableOccurrence}
    {i q n : Nat} (atSite : o.site = .premise i q n) {d : Nat}
    (depth : occurrenceDepthAtSite? r o.site o.path = some d) :
    available r o ↔ ∀ a ∈ o.arguments, a.isGroundAt d ∨
      (o.name ∈ earlier r i q n ∧ a.isWellScopedAt d) ∧
        ∀ x ∈ a.freeFvarNames, x ∈ earlier r i q n := by
  rw [atSite] at depth
  simp only [available,atSite,depth,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem]

theorem admittedCalls_of_admittedFor {r : RewriteRule} {b : RuleBindingSpec}
    (ok : admittedFor r b) : admittedCalls r b := by
  have full := explicitPart_of_admittedFor ok
  simp only [admittedFor,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  rcases ok with ⟨⟨⟨⟨⟨xs,ds⟩,distinct⟩,length⟩,declared⟩,sites⟩
  simp only [admittedCalls,full,admittedFor,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  have sub := List.filter_sublist (p := fun o => !available r o) (l := b.occurrences)
  refine ⟨⟨⟨xs,⟨⟨⟨⟨⟨xs,ds⟩, distinct.sublist (sub.map _)⟩,length⟩,declared⟩,
      fun o h => sites o (sub.subset h)⟩⟩,distinct⟩,?_⟩
  intro o h
  obtain ⟨located,scopeOk⟩ := sites o h
  cases deps : dependencies? b o.name <;> cases depth : occurrenceDepthAtSite? r o.site o.path <;>
    simp [deps,depth] at scopeOk
  simp [located,scopeOk.1]

/-- Every checked application really selects a declared variable and
the number of arguments its telescope requires. -/
theorem admittedCalls_located {r : RewriteRule} {b : RuleBindingSpec}
    (ok : admittedCalls r b) {o : MetavariableOccurrence} (member : o ∈ b.occurrences) :
    occurrenceDeclared r o ∧ ∃ ds, dependencies? b o.name = some ds ∧ o.arguments.length = ds.length := by
  simp only [admittedCalls,admittedFor,Bool.and_eq_true,List.all_eq_true] at ok
  cases h : available r o with
  | true =>
    have active := ok.2 o member
    cases dep : dependencies? b o.name with
    | none => simp [h,dep] at active
    | some ds => simpa [h,dep] using active
  | false =>
    obtain ⟨located,checked⟩ := ok.1.1.2.2 o (List.mem_filter.mpr ⟨member,by simp [h]⟩)
    have restriction : dependencies? {b with occurrences := b.occurrences.filter (fun o => !available r o)} o.name =
        dependencies? b o.name := rfl
    change occurrenceDeclared r o = true at located
    change (match dependencies? _ o.name,occurrenceDepthAtSite? r o.site o.path with
      | some ds,some d => o.arguments.length == ds.length && o.arguments.all (·.isGroundAt d)
      | _,_ => false) = true at checked
    rw [restriction] at checked
    cases deps : dependencies? b o.name <;> cases depth : occurrenceDepthAtSite? r o.site o.path <;>
      simp [deps,depth] at checked
    exact ⟨located,_,rfl,checked.1⟩

#print axioms admittedCalls_of_admittedFor
#print axioms admittedCalls_located
#print axioms available_iff

end Mettapedia.OSLF.MeTTaIL.RuleBinding
