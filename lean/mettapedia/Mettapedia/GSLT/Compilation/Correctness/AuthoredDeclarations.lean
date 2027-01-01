module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredStep

/-!
# Finding typed declarations at finite stages

A candidate supplied by ordinary sort inference is checked just like
any other. A finite stage of the general search also visits choices at
underdetermined occurrences. Each retained choice has a source address.
When a particular profile is requested, its publication and replay use
the same reader as an explicitly supplied profile.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open ModuleGrammar (Entry)
open TypedOccurrenceReader (Reading)
open TypedSourceContexts (ruleBody equationBody)

/-- A direct proposal is an independently checked witness. On an open
question the finite stage may contribute several more. Keep the requested
position of every result and report an unfilled position as open. -/
def inspected {l : LanguageDef.Source} (e : ModuleGrammar.Entry) (source : LanguageDef.Source)
    (r : TypedOccurrenceReader.Reading l) (i : Fin l.rewrites.length) (level : Option Nat) :
    Except String (List r.Selection) :=
  let n := level.getD 0
  let alternate (msg : String) : Except String (List r.Selection) :=
    let sites := FormationChoices.within r e source i n
    if sites.isEmpty then .error s!"open at stage {n} after {msg}" else .ok sites
  match r.propose i with
  | .error msg => alternate msg
  | .ok s =>
    if !e.permitsAt l source i.val s.val.annotations.collections then
      alternate "the proposed carriers differ from the source"
    else if level.isNone then .ok [s.val]
    else
      let sites := FormationChoices.within r e source i n
      if sites.isEmpty then .ok [s.val] else .ok sites


variable {l : LanguageDef.Source} (e : Entry) (R : Reading l)

/-- A bad declaration proposal excludes that proposal. It cannot
exclude an independently checked reading of the same position. -/
def choices {α : Type} (options : List (Decode α)) : Decode (List α) :=
  match options.filterMap Except.toOption with
  | [] => match options with
    | .error msg :: _ => .error msg
    | _ => .error "no checked formation at this level"
  | x :: xs => .ok (x :: xs)

theorem choices_iff {α : Type} {options : List (Decode α)} {x : α} :
    (∃ hits, choices options = .ok hits ∧ x ∈ hits) ↔ .ok x ∈ options := by
  have observed : x ∈ options.filterMap Except.toOption ↔ .ok x ∈ options := by
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨entry,h,seen⟩
      cases entry <;> cases seen
      exact h
    · exact fun h => ⟨_,h,rfl⟩
  rw [← observed]
  unfold choices
  cases h : options.filterMap Except.toOption with
  | nil => cases options with
    | nil => simp
    | cons hd _ => cases hd <;> simp
  | cons => simp

def rulesAt (source : Spelling e) (i : Fin l.rewrites.length) (level : Option Nat) : Decode (List (RuleSite e R)) := do
  let proposed ← inspected e source.val R i level
  choices (proposed.map (rule e R source))

def lawsAt (source : Spelling e) (i : Fin l.equations.length) (n : Nat) : Decode (List (LawSite e R)) := do
  match raw : e.language.equations[i.val]?, labelled : source.val.equations[i.val]? with
  | some original,some written =>
    let eq := l.equations.get i
    unless eq.name == written.name && equationBody eq == equationBody original do
      throw s!"equation {i.val} differs from its source"
    let proposed ← EquationFormation.inspect R ⟨written,original⟩ eq n
    choices (proposed.map (law e R i original written raw (source.property ▸ labelled)))
  | _,_ => throw s!"no source equation at {i.val}"

/-- Each declared rule choice recurs at every sufficiently large
stage, independently of any successful syntax-directed proposal. -/
theorem rule_recurs (source : Spelling e) (site : RuleSite e R)
    (accepted : rule e R source site.selection = .ok site) :
    ∃ n, ∀ m ≥ n, ∃ candidates, rulesAt e R source site.selection.position (some m) = .ok candidates ∧
      site ∈ candidates := by
  obtain ⟨n,h⟩ := FormationChoices.eventually R site.selection
  refine ⟨n,fun m le => ?_⟩
  have fixed : e.permitsAt l source.val site.selection.position.val site.selection.annotations.collections := by
    rw [source.property]
    exact (e.retainsAt_iff l ..).mpr site.carrier
  have present : site.selection ∈ FormationChoices.within R e source.val site.selection.position m :=
    List.mem_filter.mpr ⟨h m le,fixed⟩
  have any := List.ne_nil_of_mem present
  have issued : inspected e source.val R site.selection.position (some m) =
      .ok (FormationChoices.within R e source.val site.selection.position m) := by
    unfold inspected
    cases R.propose site.selection.position <;> simp [any]
  unfold rulesAt
  rw [issued]
  exact choices_iff.mpr (List.mem_map.mpr ⟨_,present,accepted⟩)

def propose (level : Option Nat := none) : Decode (Plan e R) := do
  let source := spelling e
  let rs ← (List.finRange l.rewrites.length).mapM fun i => do
    let x :: _ ← rulesAt e R source i level | throw "no checked rewrite"
    return x
  let qs ← (List.finRange l.equations.length).mapM fun i => do
    let x :: _ ← lawsAt e R source i (level.getD 0) | throw "no checked equation"
    return x
  plan e R rs qs


/-- A defining equation is checked at its unique position in a
temporary declaration family. Its arguments have the same sort
variables as the corresponding source offer. -/
def LawSite.offer (q : LawSite e R) : LawOffer R :=
  let decl := EquationFormation.declarations R q.formation.choice.schema
  let site := q.formation.choice.site
  have empty : ∀ i : Fin decl.rules.length, (decl.rules.get i).names = [] := by
    rintro ⟨i,inside⟩
    cases i with
    | zero => rfl
    | succ i => exact False.elim (Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ inside))
  LawOffer.mk q.position.val q.formation.choice.annotations
    (cast (congrArg (fun ns => List (Mettapedia.GSLT.LanguageDef.Parametric.Ty
      (Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDecode.heads R.source.families)
      (Mettapedia.GSLT.LanguageDef.Parametric.Parameter ns))) (empty site.position)) site.arguments)

def Plan.offers (p : Plan e R) : Offers R :=
  ⟨p.rules.map (fun x => ModuleReplay.record R x.selection),p.laws.map (LawSite.offer e R)⟩

theorem Plan.positions (p : Plan e R) :
    (p.offers e R).rules.map (·.position) = List.range e.language.rewrites.length ∧
    (p.offers e R).laws.map (·.position) = List.range e.language.equations.length := by
  simp only [offers,List.map_map,Function.comp_def,ModuleReplay.record,LawSite.offer,
    p.orderedRules,p.orderedLaws,and_self]

/-- Supply a finite choice at every position. Each entered proof
is verified afresh from the resulting offers by Submission.issue. -/
def submit (origin : Input e l) (level : Option Nat := none) : Decode (Submission e) := do
  let candidate ← propose e R level
  return ⟨l,origin,R,candidate.offers e R⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation

#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation.rule_recurs
