module

public import Mettapedia.GSLT.Compilation.EvaluationAddressedClauses

/-! # Raw source answers for literal and first-order addressed rows -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
open Mettapedia.OSLF.MeTTaIL
open Syntax Match Substitution ReferenceStep GeneralFirstOrderProjection

/-- Agreement holds for the whole matcher word, before any store grant is applied. -/
theorem firstOrder_answers {r : RewriteRule} (allowed : ordinary r = true) (data : Pattern) :
    (EvaluationStoredEquation.instances r.left r.right data).map Prod.snd =
      (matchRule r data).filterMap (ruleReduct? r) := by
  simp only [ordinary,captureConvention,Bool.and_eq_true] at allowed
  obtain ⟨⟨⟨_,rhs⟩,left,right⟩,_⟩ := allowed
  rw [matchRule_eq_matchPattern left]
  simp [EvaluationStoredEquation.instances,ruleReduct?_of_readsByCapture right,
    applyBindingsScoped_zero_of_binderFree _ _ _ (checkFirstOrder_sound rhs).binderFree,
    List.map_map,Function.comp_def]

private theorem ground_args (ps ts : List Pattern)
    (each : ∀ p ∈ ps, ∀ t, matchPattern p t = if p = t then [[]] else []) :
    matchArgs ps ts = if ps = ts then [[]] else [] := by
  induction ps generalizing ts with
  | nil => cases ts <;> simp [matchArgs]
  | cons p ps ih =>
    cases ts with
    | nil => simp [matchArgs]
    | cons t ts =>
      have tail := ih ts (fun a h => each a (List.mem_cons_of_mem _ h))
      rw [matchArgs,each p (by simp) t,tail]
      by_cases hp : p = t <;> by_cases ht : ps = ts <;> simp [hp,ht,mergeBindings]

private theorem literal_match {p : Pattern} (fo : FirstOrder p) (closed : freeVars p = []) (data : Pattern) :
    matchPattern p data = if p = data then [[]] else [] := by
  induction p using Pattern.inductionOn generalizing data with
  | hfvar => simp [freeVars] at closed
  | happly c ps ih =>
    have children : ∀ q ∈ ps, FirstOrder q := by cases fo with | constructor _ _ children => exact children
    have vars : ∀ q ∈ ps, freeVars q = [] := by simpa [freeVars,List.flatMap_eq_nil_iff] using closed
    have args := fun ts => ground_args ps ts (fun q mem t => ih q mem (children q mem) (vars q mem) t)
    cases data with
    | apply a ts =>
      rw [matchPattern,args]
      by_cases eq : c = a <;> by_cases same : ps = ts <;> simp [eq,same]
    | _ => simp [matchPattern]
  | hbvar | hlambda | hmultiLambda | hsubst | hcollection => cases fo

private theorem fixed {p : Pattern} (fo : FirstOrder p) : applyBindings [] p = p := by
  induction p using Pattern.inductionOn with
  | hfvar => simp [applyBindings]
  | happly c ps ih =>
    cases fo with
    | constructor _ _ children =>
      rw [applyBindings]
      congr 1
      exact List.map_congr_left (fun q h => ih q h (children q h)) |>.trans (List.map_id _)
  | hbvar | hlambda | hmultiLambda | hsubst | hcollection => cases fo

theorem literal_answers {r : RewriteRule} (allowed : ordinary r = true) (closed : freeVars r.left = []) (data : Pattern) :
    (matchRule r data).filterMap (ruleReduct? r) = if r.left = data then [r.right] else [] := by
  rw [← firstOrder_answers allowed]
  simp only [ordinary,Bool.and_eq_true] at allowed
  obtain ⟨⟨⟨left,right⟩,_⟩,_⟩ := allowed
  rw [EvaluationStoredEquation.instances,literal_match (checkFirstOrder_sound left) closed]
  split <;> simp [fixed (checkFirstOrder_sound right)]

open Mettapedia.OSLF.Binding LanguageDef.BindingSyntax
open ScopedElaboration.SchemaElaboration
open EvaluationAuthoredScopedRule.WorldObjects (object? object_exact)

/-- The selected placement retains its source evidence. A failed specialized
capture test can only fall through to a constructor rule in the checked fragment. -/
theorem placement_origin {l : LanguageDef.Source} {j : Fin l.rewrites.length} {t : TypeExpr} {p : Plan l j t}
    (built : prepare l j t = .ok p) :
    let r := l.rewrites.get j
    (p.route ≠ .stepPremises → r.premises = []) ∧ match p with
      | .literal a b => literalSides? l r t = some (a,b)
      | .scoped c => EvaluationAuthoredScopedRule.prepare l j t = .ok c
      | .firstOrder a b => ordinary r = true ∧
        elaborateAuthoredSchema? l j .left t = some a ∧ elaborateAuthoredOutput? l j .right t = some b
      | .captureSubstitution a b ports => captures r ports = true ∧ ports = inputPorts a ∧
        elaborateAuthoredSchema? l j .left t = some a ∧ elaborateAuthoredOutput? l j .right t = some b
      | .stepPremises qs code => EvaluationPremiseMachine.requests? r = some qs ∧ code = EvaluationPremiseMachine.table l := by
  dsimp only [prepare] at built
  dsimp only
  by_cases quiet : (l.rewrites.get j).premises = []
  · rw [ite_eq_left quiet] at built
    refine ⟨fun _ => quiet,?_⟩
    cases literal : literalSides? l (l.rewrites.get j) t with
    | some sides =>
      obtain ⟨a,b⟩ := sides
      rw [literal] at built
      cases built
      rfl
    | none =>
      rw [literal] at built
      cases input : elaborateAuthoredSchema? l j .left t <;> rw [input] at built
      · cases built
      cases output : elaborateAuthoredOutput? l j .right t <;> rw [output] at built
      · cases built
      rename_i a b
      dsimp only at built
      cases chosen : EvaluationAuthoredScopedRule.fromSides a b with
      | error why =>
        rw [chosen] at built
        dsimp only at built
        by_cases accepts : ordinary (l.rewrites.get j) = true
        · rw [ite_eq_left accepts] at built
          cases built
          exact ⟨accepts,rfl,rfl⟩
        · rw [ite_eq_right accepts] at built
          by_cases cap : captures (l.rewrites.get j) (inputPorts a) = true
          · rw [ite_eq_left cap] at built
            cases built
            exact ⟨cap,rfl,rfl,rfl⟩
          · rw [ite_eq_right cap] at built
            cases built
      | ok c =>
        rw [chosen] at built
        cases built
        simp only [EvaluationAuthoredScopedRule.prepare,quiet,ite_true,input,output,chosen]
  · rw [ite_eq_right quiet] at built
    cases calls : EvaluationPremiseMachine.requests? (l.rewrites.get j) <;> rw [calls] at built
    · cases built
    · cases built
      exact ⟨fun denied => (denied rfl).elim, rfl, rfl⟩

/-- At each canonical literal row the executable equality test and precompiled
replacement give precisely the source matcher word at the checked result sort. -/
theorem literal_word {l : LanguageDef.Source} {j : Fin l.rewrites.length} {t : TypeExpr}
    {a b : Term (signatureOf l) [] t} (built : prepare l j t = .ok (.literal a b)) (focus : Pattern) :
    let r := l.rewrites.get j
    literalTargets a b focus =
      ((matchRule r focus).filterMap (ruleReduct? r)).filterMap (object? l t) := by
  have found := (placement_origin built).2
  change literalSides? l (l.rewrites.get j) t = some (a,b) at found
  let r := l.rewrites.get j
  change literalSides? l r t = some (a,b) at found
  by_cases eligible : ordinary r = true ∧ freeVars r.left = []
  · obtain ⟨ord,closed⟩ := eligible
    cases lhs : object? l t r.left <;> cases rhs : object? l t r.right <;>
      simp [literalSides?,ord,closed,lhs,rhs] at found
    obtain ⟨rfl,rfl⟩ := found
    dsimp only
    change literalTargets _ _ focus = ((matchRule r focus).filterMap (ruleReduct? r)).filterMap _
    rw [literal_answers ord closed]
    simp only [literalTargets,((object_exact t r.left _).mp lhs).2]
    split <;> simp [rhs]
  · have no : (ordinary r && (freeVars r.left).isEmpty) = false := by
      apply Bool.eq_false_iff.mpr
      simpa using eligible
    simp [literalSides?,no,guard] at found

theorem constructor_word {l : LanguageDef.Source} {j : Fin l.rewrites.length} {t : TypeExpr}
    {a : AuthoredSchema l j .left t} {b : AuthoredOutputSchema l j .right t}
    (built : prepare l j t = .ok (.firstOrder a b)) (focus : Pattern) :
    let r := l.rewrites.get j
    constructorTargets l t r focus = ((matchRule r focus).filterMap (ruleReduct? r)).filterMap (object? l t) := by
  have law := firstOrder_answers (placement_origin built).2.1 focus
  simpa [constructorTargets,List.filterMap_map,Function.comp_def] using congrArg (List.filterMap (object? l t)) law

/-- All captures used by a result come from one match. Match order and
multiplicity are preserved before checking output reification. -/
theorem capture_word {l : LanguageDef.Source} {j : Fin l.rewrites.length} {t : TypeExpr}
    {a : AuthoredSchema l j .left t} {b : AuthoredOutputSchema l j .right t} {ports}
    (built : prepare l j t = .ok (.captureSubstitution a b ports)) (focus : Pattern) :
    let r := l.rewrites.get j
    captureTargets l t r focus = ((matchRule r focus).filterMap (ruleReduct? r)).filterMap (object? l t) := by
  have cap := (placement_origin built).2.1
  simp only [captures,captureConvention,Bool.and_eq_true] at cap
  obtain ⟨⟨⟨⟨⟨left,right⟩,_⟩,_⟩,_⟩,_⟩ := cap
  let r := l.rewrites.get j
  change ReferenceStep.readsByCapture r = true at right
  change ReferenceStep.leftByCapture r = true at left
  change captureTargets l t r focus = ((matchRule r focus).filterMap (ruleReduct? r)).filterMap _
  rw [matchRule_eq_matchPattern left]
  simp [captureTargets,ruleReduct?_of_readsByCapture right]

/-- The compiler's capture convention implements beta on arbitrary bodies
and arguments, including bodies which bind more variables. The constructor
and capture names are supplied by the row. -/
theorem beta_reducts {r : RewriteRule} {application abstraction bodyName argName : String}
    (names : bodyName ≠ argName) (allowed : captureConvention r = true)
    (quiet : r.premises = [])
    (lhs : r.left = .apply application [.apply abstraction [.lambda none (.fvar bodyName)],.fvar argName])
    (rhs : r.right = .subst (.fvar bodyName) (.fvar argName))
    (body arg : Pattern) (display : Option String) :
    (matchRule r (.apply application [.apply abstraction [.lambda display body],arg])).filterMap (ruleReduct? r) =
      [instantiateBVar arg body] := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp allowed
  rw [matchRule_eq_matchPattern left]
  simp [ruleReduct?_of_readsByCapture right,lhs,rhs,quiet,matchPattern,matchArgs,mergeBindings,
    applyBindingsScoped,captureSites,captureSitesOf,captureDepth,captureDepthList,names,Ne.symm names,liftBVars_zero]

/-- The placed beta rule has one substituted candidate at its result sort.
Its actual capture recipe supplies the convention used in this calculation. -/
theorem beta_targets {l : LanguageDef.Source} {j : Fin l.rewrites.length} {t : TypeExpr}
    {a : AuthoredSchema l j .left t} {b : AuthoredOutputSchema l j .right t} {ports}
    (built : prepare l j t = .ok (.captureSubstitution a b ports))
    {application abstraction bodyName argName : String} (names : bodyName ≠ argName)
    (lhs : (l.rewrites.get j).left = .apply application [.apply abstraction [.lambda none (.fvar bodyName)],.fvar argName])
    (rhs : (l.rewrites.get j).right = .subst (.fvar bodyName) (.fvar argName))
    (body arg : Pattern) (display : Option String) :
    captureTargets l t (l.rewrites.get j) (.apply application [.apply abstraction [.lambda display body],arg]) =
      (object? l t (instantiateBVar arg body)).toList := by
  have source := placement_origin built
  have cap := source.2.1
  simp only [captures,Bool.and_eq_true] at cap
  rw [capture_word built, beta_reducts names cap.1.1.1.1 (source.1 (by intro eq; cases eq)) lhs rhs]
  cases found : object? l t (instantiateBVar arg body) <;> simp [found]

end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
