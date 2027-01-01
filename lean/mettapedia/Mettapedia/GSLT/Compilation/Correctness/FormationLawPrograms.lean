module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawSources
public import Mettapedia.GSLT.Compilation.Correctness.InferenceVisits

/-!
# Checked formation laws in a selected application
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ModuleGrammar.Proofs (Assembly)
open AuthoredCompilation (Family)
open LbnfDecode (Decode)
open Judgments (Declaration Inference Call Blocks)

open ModuleGrammar
open Mettapedia.GSLT.LanguageDef.Parametric (Sorts Scheme)
open ParametricDecode (heads Declarations)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

def relations (s : Assembly) :=
  (declarations s).map fun d => LogicRelationDecl.mk d.name (d.inputs ++ d.outputs)

structure Source where
  files : Files Proofs.Authored
  proof : Assembly
  selected : Proofs.select files = some proof
  family : Family
  formed : Family.read proof.entry (relations proof) = .ok family

def source (docs : Files Proofs.Authored) : Decode Source :=
  match chosen : Proofs.select docs with
  | none => .error "failed to assemble the judgment declarations"
  | some s =>
    match read : Family.read s.entry (relations s) with
    | .error msg => .error msg
    | .ok a => .ok ⟨docs,s,chosen,a,read⟩

namespace Source

variable (s : Source)

theorem same : sameSource s.proof s.family := by
  obtain ⟨entry,_⟩ := (Family.read_iff ..).mp s.formed
  obtain ⟨_,_,_,_,objects,_⟩ := (Proofs.select_iff ..).mp s.selected
  simp [sameSource,Owned.same_iff,entry,objects]

theorem formation : s.proof.typed.formation = annotations s.proof :=
  (Proofs.ordered ((Proofs.select_iff ..).mp s.selected).2.2.2.2.2).1

structure Route where
  visit : s.family.LawVisit
  result : Option Record
  assigned : project s.proof s.family visit = .ok result

def route (v : s.family.LawVisit) : Decode s.Route :=
  match h : project s.proof s.family v with
  | .error msg => .error msg
  | .ok r => .ok ⟨v,r,h⟩

/-- A position contributes all its visits, in the order given by the
declarations. Different uses can select different visits. -/
def visits (level : Nat) :=
  (List.finRange s.family.signature.equations.length).flatMap fun i =>
    ResolvedEquations.atLevel s.family.source.literals s.family.reading i level

def readings (level : Nat) := (s.visits level).mapM s.route

def complete (rows : List s.Route) :=
  (List.finRange s.family.signature.equations.length).all fun i =>
    rows.any (fun x => x.visit.offer.position == i)

end Source

variable {s : Source}

def promoted (rows : List s.Route) := rows.filterMap Source.Route.result

def structural (rows : List s.Route) := rows.filterMap fun row =>
  match row.result with
  | some _ => none
  | none => some row.visit.law

def language (rows : List s.Route) : LanguageDef.Source :=
  {s.family.signature with equations := structural rows}

def objects (l : LanguageDef.Source) (c : ParametricDecode.Context) :
    Decode (List (Scheme (heads c.families) ParametricDecode.Rule)) := do
  let H := heads c.families
  let laws ← l.equations.mapM (CollectionViews.equationScheme H)
  let moves ← l.rewrites.mapM fun r => ParametricImports.ordinaryRule H r
  return laws ++ moves

def extend (c : ParametricDecode.Context)
    (rs : List (Scheme (heads c.families) ParametricDecode.Rule)) :=
  {c.signature with rules := c.signature.rules ++ rs}

variable {H : Sorts}

def reconstruct (d : Declarations H) (i : FamilyFormation.Position d) :
    Decode (Σ ts, FamilyFormation.Body d i ts) := do
  let p ← SortInference.constraints d (d.rules.get i).body
  let ts ← ParametricSource.choices p
  return ⟨ts,← FamilyFormation.validate d i ts⟩

def ready (d : Declarations H) :=
  (List.finRange d.rules.length).all fun i => (reconstruct d i).isOk

theorem prepared (d : Declarations H) (ok : ready d) : FamilyFormation.Admissible d := by
  intro i
  have yes := List.all_eq_true.mp ok i (List.mem_finRange _)
  cases eq : reconstruct d i with
  | error msg => rw [eq] at yes; contradiction
  | ok pair =>
    unfold reconstruct at eq
    obtain ⟨_,_,next⟩ := Except.bind_eq_ok eq
    obtain ⟨ts,_,next⟩ := Except.bind_eq_ok next
    obtain ⟨b,read,_⟩ := Except.bind_eq_ok next
    exact ⟨ts,b,(FamilyFormation.validate_iff ..).mp read⟩

/-- Use the same candidate and the same sort checks as a single inference.
The ordinal lives on the source. Its distinct readings can call each other. -/
def Source.accepts (s : Source) (e : InferenceVisits.Choice s.proof) : Bool :=
  (reconstruct (InferenceVisits.install s.proof e.1 e.2)
    (InferenceVisits.position s.proof e.1 e.2)).isOk

def Source.ordinary (s : Source) := (InferenceVisits.table s.proof).filter s.accepts

def Source.covered (s : Source) : Bool :=
  (List.finRange (InferenceVisits.base s.proof).rules.length).all fun i =>
    s.ordinary.any (fun e => e.1 == i)

def blocks (rows : List s.Route) : List Blocks :=
  [{declarations := declarations s.proof, formation := annotations s.proof,
    inferences := s.ordinary.map (·.2.candidate) ++ (promoted rows).map Record.inference}]

theorem Source.ordinary_iff (s : Source) (e : InferenceVisits.Choice s.proof) :
    e ∈ s.ordinary ↔ s.accepts e := by
  obtain ⟨i,r⟩ := e
  have found : Sigma.mk i r ∈ InferenceVisits.table s.proof :=
    List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
      ⟨r,InferenceVisits.listed_row s.proof i r,rfl⟩⟩
  rw [ordinary,List.mem_filter,and_iff_right found]

structure Program where
  input : Source
  level : Nat
  rows : List input.Route
  issued : input.readings level = .ok rows
  complete : input.complete rows
  typed : JudgmentFormation.Reading
  read : JudgmentFormation.read (language rows) (blocks rows) = .ok typed
  extra : List (Scheme (heads typed.context.families) ParametricDecode.Rule)
  actions : objects (language rows) typed.context = .ok extra
  all : (input.covered && ready (extend typed.context extra))

def compile (s : Source) (level : Nat) : Decode Program :=
  match issued : s.readings level with
  | .error msg => .error msg
  | .ok rows =>
    if complete : s.complete rows then
      match read : JudgmentFormation.read (language rows) (blocks rows) with
      | .error msg => .error msg
      | .ok typed =>
        match actions : objects (language rows) typed.context with
        | .error msg => .error msg
        | .ok extra =>
          if ok : (s.covered && ready (extend typed.context extra)) then
            .ok ⟨s,level,rows,issued,complete,typed,read,extra,actions,ok⟩
          else .error "an inference or object declaration lacks a checked formation"
    else .error s!"an equation has no checked reading at level {level}"

def prepare (docs : Files Proofs.Authored) (level : Nat := 0) : Decode Program := do
  compile (← source docs) level

def selectEntry (docs : Files Proofs.Authored) (pick : Option String) :=
  match pick with
  | none => docs
  | some name => {docs with main.document.presentation.entry := some ([name],[])}

def read (files : Files Atom) (pick : Option String := none) (level : Nat := 0) :
    Decode Program := do
  let some docs := Proofs.decode files | throw "the judgment declarations did not decode"
  prepare (selectEntry docs pick) level

namespace Program

variable (p : Program)

abbrev signature := extend p.typed.context p.extra
abbrev conversions := promoted p.rows
abbrev original := p.input.ordinary.map (·.2.candidate)
abbrev inferences := p.original ++ p.conversions.map Record.inference
abbrev declarations := FormationLaws.declarations p.input.proof

theorem coverage : FamilyFormation.Admissible p.signature := prepared _ (Bool.and_eq_true_iff.mp p.all).2

/-- Each source declaration survives with all its directly checkable
interpretations. Alternative readings retain the label and the scope. -/
theorem occurrence (i : InferenceVisits.Position p.input.proof) :
    ∃ r : InferenceVisits.Row p.input.proof i,
      r.candidate ∈ p.original ∧ r.candidate.name = r.statement.name ∧
        r.candidate.context = r.statement.context := by
  have ok := (Bool.and_eq_true_iff.mp p.all).1
  obtain ⟨⟨j,r⟩,member,equal⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp ok i (List.mem_finRange _))
  have same : j = i := beq_iff_eq.mp equal
  subst j
  obtain ⟨name,context,_⟩ := JudgmentViews.positions _ r.resolved
  exact ⟨r,List.mem_map.mpr ⟨_,member,rfl⟩,name,context⟩

theorem cases (i : Fin p.input.family.signature.equations.length) :
    ∃ row ∈ p.rows, row.visit.offer.position = i := by
  obtain ⟨row,member,eq⟩ :=
    List.any_eq_true.mp (List.all_eq_true.mp p.complete i (List.mem_finRange _))
  exact ⟨row,member,beq_iff_eq.mp eq⟩

/-- Count readings. One declaration can contribute both indexed and
structural readings, each in exactly one of the two lists. -/
theorem partition :
    p.conversions.length + (language p.rows).equations.length = p.rows.length := by
  change (promoted p.rows).length + (structural p.rows).length = p.rows.length
  generalize p.rows = rows
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases h : r.result <;>
      simp only [promoted,structural,List.filterMap_cons,h,List.length_cons] at ih ⊢ <;> omega

theorem unmarked {q : Equation} (member : q ∈ (language p.rows).equations) :
    ∃ row ∈ p.rows, row.visit.law = q ∧
      ∀ x, ResolvedEquations.Use.endpoint row.visit = .ok (.base x) →
        ∀ j, (x,j) ∉ p.input.proof.typed.formation := by
  obtain ⟨row,mem,eq⟩ := List.mem_filterMap.mp member
  cases h : row.result with
  | some _ => rw [h] at eq; contradiction
  | none =>
    have none := row.assigned.trans (congrArg Except.ok h)
    exact ⟨row,mem,Option.some.inj (by simpa only [h] using eq),
      fun _ sort => p.input.formation.symm ▸ structural_only none sort⟩

theorem generated {r : Record} (member : r ∈ p.conversions) :
    ∃ row ∈ p.rows, row.result = some r ∧ Issued p.input.proof p.input.family row.visit r := by
  obtain ⟨row,mem,eq⟩ := List.mem_filterMap.mp member
  exact ⟨row,mem,eq,projected (row.assigned.trans (congrArg Except.ok eq))⟩

theorem labels :
    p.signature.rules.map (·.body.label) =
      p.inferences.map Inference.name ++ p.extra.map (·.body.label) := by
  simp only [signature,extend,List.map_append,(Proofs.ordered p.read).2,blocks,
    List.flatMap_singleton,inferences,original,conversions]

theorem site (i : Fin p.inferences.length) :
    ∃ k : FamilyFormation.Site p.signature, k.position.val = i.val ∧
      (p.signature.rules.get k.position).body.label = (p.inferences.get i).name := by
  have size := congrArg List.length p.labels
  simp only [List.length_map,List.length_append] at size
  have bound : i.val < p.signature.rules.length := by
    have inside := i.isLt
    simp only [inferences,List.length_append,List.length_map] at inside
    omega
  obtain ⟨k,same⟩ := (FamilyFormation.admissible_iff _).mp p.coverage ⟨i.val,bound⟩
  have seen := congrArg (fun xs => xs[i.val]?) p.labels
  simp only [List.getElem?_map,List.getElem?_eq_getElem bound,
    List.getElem?_append_left (show i.val < (p.inferences.map Inference.name).length by
      simpa only [List.length_map] using i.isLt),List.getElem?_eq_getElem i.isLt] at seen
  exact ⟨k,congrArg Fin.val same,by rw [same]; exact Option.some.inj seen⟩

theorem law_site (i : Fin p.conversions.length) :
    ∃ k : FamilyFormation.Site p.signature,
      k.position.val = p.original.length + i.val ∧
      (p.signature.rules.get k.position).body.label = (p.conversions.get i).rule.name := by
  let j : Fin p.inferences.length := ⟨p.original.length+i.val,by
    simp [inferences]⟩
  obtain ⟨k,same,label⟩ := p.site j
  refine ⟨k,same,?_⟩
  simpa only [j,inferences,List.get_eq_getElem,List.getElem_append_right
    (Nat.le_add_right _ _),Nat.add_sub_cancel_left,List.getElem_map,Record.inference] using label

end Program

#print axioms Source.ordinary_iff
#print axioms Program.occurrence
#print axioms Program.coverage
#print axioms Program.partition
#print axioms Program.unmarked
#print axioms Program.generated
#print axioms Program.law_site

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
