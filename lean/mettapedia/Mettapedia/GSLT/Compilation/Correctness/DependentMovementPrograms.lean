module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementReading

/-!
# Formation of a dependent movement program

Each source position contributes exactly one schema. Its source
identifier and local scope are recovered from the elaboration of
that very occurrence. Every declaration is checked before accepting
any result, including declarations unused by the proposed run.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

open MovementTelescopes (Selection Site)
open LbnfDecode (Decode)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open FormationSensitive (ContextFormation)

open Mettapedia.OSLF.MeTTaIL.Syntax (CollType TypeExpr)
open ParametricDecode (Hypothesis)

/-- A collection type can first appear in a clause, even if the
declaration of every constructor and judgment is collection-free. -/
def hypothesisKinds : Hypothesis TypeExpr → List CollType
  | .call c => patternsKinds c.args
  | .fresh _ a ps => typeExprKinds a ++ ps.flatMap hypothesisKinds
  | .assuming h ps => patternsKinds h.args ++ ps.flatMap hypothesisKinds
  | .proving _ bs ends x y => bs.flatMap typeExprKinds ++
      ends.toList.flatMap (fun (l,r) => typeExprKinds l ++ typeExprKinds r) ++
      patternKinds x ++ patternKinds y
  | .absent _ x => patternKinds x
  | .each _ _ p => hypothesisKinds p

def collections (s : Selection) : List CollType :=
  s.sites.flatMap fun site =>
    match site.statement with
    | .inference r => sectionKinds (.inferences [r])
    | .movement r =>
      r.context.flatMap (fun (_,a) => typeExprKinds a) ++
      r.premises.flatMap hypothesisKinds ++ patternKinds r.left ++ patternKinds r.right

abbrev Advice := Entry → Site → Suggestions

structure Theory where
  source : Selection
  entry : Entry
  judgments : Signature
  sites : List (Scheme judgments)
  advice : Advice
  objects : assemble source.parts (collections source) = .ok entry
  headers : signature entry (JudgmentTelescopes.headers source.parts) = some judgments
  installed : source.sites.mapM (fun site => lower entry judgments (advice entry site) site) =
    some sites

def compile (s : Selection) (advice : Advice) : Decode Theory := do
  match ok : assemble s.parts (collections s) with
  | .error msg => throw msg
  | .ok e =>
    match hs : signature e (JudgmentTelescopes.headers s.parts) with
    | none => throw "ill-scoped dependent judgment signature"
    | some sig =>
      match made : s.sites.mapM (fun site => lower e sig (advice e site) site) with
      | none => throw "unresolved dependent movement or inference"
      | some rs => return ⟨s,e,sig,rs,advice,ok,hs,made⟩

def read (library : JudgmentTelescopes.Library) (root : Atom) (name : Option String)
    (advice : Advice) : Decode Theory := do
  compile (← MovementTelescopes.select library root name) advice

namespace Theory

variable (T : Theory)

theorem aligned : List.Forall₂
    (fun site r => lower T.entry T.judgments (T.advice T.entry site) site = some r)
    T.source.sites T.sites :=
  List.mapM_eq_some_iff_forall₂.mp T.installed

theorem count : T.source.sites.length = T.sites.length := T.aligned.length_eq

abbrev Index := Fin T.source.sites.length
abbrev original (i : T.Index) := T.source.sites.get i
abbrev atIndex (i : T.Index) := T.sites.get (i.cast T.count)

theorem distinct (i j : T.Index) (h : (T.original i).origin = (T.original j).origin) : i = j :=
  MovementTelescopes.same_origin T.source i j h

theorem occurred (i : T.Index) :
    lower T.entry T.judgments (T.advice T.entry (T.original i)) (T.original i) =
      some (T.atIndex i) :=
  (List.forall₂_iff_get.mp T.aligned).2 i.val i.isLt (i.cast T.count).isLt

theorem origin (i : T.Index) :
    ∃ current, T.entry.atPosition (some (T.original i).afterObjects) = some current ∧
    ∃ c p, clause (T.original i).statement = some c ∧
      parameters current c.arguments = some p ∧ (T.atIndex i).size = p.size ∧
      HEq (T.atIndex i).telescope p.context := by
  obtain ⟨current,active,c,p,src,scope,ps,g,_,_,eq⟩ := written _ _ _ (T.occurred i)
  exact ⟨current,active,c,p,src,scope,by rw [eq],by rw [eq]⟩

def declarations : List Check :=
  (program T.entry).profiles.map (fun p => .scope (.snoc .nil p.2.type)) ++
  T.judgments.map (fun j => .scope j.telescope) ++ T.sites.flatMap Scheme.formation

structure Formed : Prop where
  constants : ∀ p ∈ (program T.entry).profiles,
    ContextFormation (rules T.entry) (.snoc .nil p.2.type)
  judgments : ∀ j ∈ T.judgments, ContextFormation (rules T.entry) j.telescope
  sites : ∀ i : T.Index, Valid T.entry (T.atIndex i).formation

theorem declared : Valid T.entry T.declarations ↔ T.Formed := by
  unfold declarations Valid
  simp only [List.mem_append,or_imp,forall_and,List.forall_mem_map,List.forall_mem_flatMap]
  have scope_ok : ∀ {n} (Γ : Context n),
      DependentFormation.Answers (program T.entry) (Check.scope Γ).answer ↔
        ContextFormation (rules T.entry) Γ := fun Γ =>
    DependentFormation.answers_iff (P := program T.entry) (.context Γ)
  simp only [scope_ok]
  constructor
  · intro h
    exact ⟨h.1.1,h.1.2,fun i => h.2 _ (List.get_mem T.sites (i.cast T.count))⟩
  · intro h
    refine ⟨⟨h.constants,h.judgments⟩,?_⟩
    intro r mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact h.sites (i.cast T.count.symm)

theorem verified : (∃ h, replay T.entry T.declarations h) ↔ T.Formed :=
  (replay_iff _ _).trans T.declared

end Theory

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Theory.origin
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Theory.verified
