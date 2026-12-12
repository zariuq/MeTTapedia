module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.IndexedCaseReceipts
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader

/-!
# Locate authored induction cases in a paper rule signature

Case labels refer to the installed inference rules for one judgment.
Premises, their scopes and their order come from that rule, including
premises introduced under a fresh binder. The learner supplies the proof
script for each case. The returned list follows source declaration order.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.PaperInductionCases

open TCalcSpec (Term)
open RuleFileReader

def concludes (judgment : String) (rule : PaperRule) : Bool :=
  match rule.kind, rule.concls with
  | .infer, [.app head _] => head == judgment
  | _, _ => false

abbrev Scripts := List (String × Term)

def scriptFor (scripts : Scripts) (rule : PaperRule) : Option (PaperRule × Term) :=
  (scripts.lookup rule.name).map fun script => (rule, script)

/-- Every constructor takes one named case, even if its script never
    cites any of that constructor's premises. -/
def lowerCases (judgment : String) (rules : List PaperRule) (scripts : Scripts) :
    Option (List (PaperRule × Term)) := do
  let constructors := rules.filter (concludes judgment)
  let names := constructors.map (·.name)
  let labels := scripts.map Prod.fst
  if names.isEmpty || names.length != names.eraseDups.length ||
      labels.length != labels.eraseDups.length || names.length != labels.length then none
  else constructors.mapM (scriptFor scripts)

private theorem matched_cases {scripts : Scripts} {rules : List PaperRule}
    {paired : List (PaperRule × Term)}
    (matched : rules.mapM (scriptFor scripts) = some paired) :
    paired.map Prod.fst = rules ∧
      ∀ p ∈ paired, scripts.lookup p.1.name = some p.2 := by
  induction rules generalizing paired with
  | nil =>
      change some [] = some paired at matched
      cases matched
      simp
  | cons rule rest ih =>
      simp only [List.mapM_cons, scriptFor] at matched
      cases found : scripts.lookup rule.name with
      | none => simp [found] at matched
      | some script =>
          cases tail : rest.mapM (scriptFor scripts) with
          | none => simp [found, tail] at matched
          | some pairs =>
              simp only [found, Option.map_some] at matched
              change ((rest.mapM (scriptFor scripts)).bind
                (fun ps => some ((rule, script) :: ps))) = some paired at matched
              rw [tail] at matched
              simp only [Option.bind_some, Option.some.injEq] at matched
              subst paired
              obtain ⟨positions, meanings⟩ := ih tail
              refine ⟨by simp [positions], fun p hp => ?_⟩
              rcases List.mem_cons.mp hp with rfl | fromTail
              · exact found
              · exact meanings p fromTail

theorem lowerCases_exact {judgment : String} {rules : List PaperRule} {scripts : Scripts}
    {paired : List (PaperRule × Term)} (lowered : lowerCases judgment rules scripts = some paired) :
    paired.map Prod.fst = rules.filter (concludes judgment) ∧
      ∀ p ∈ paired, scripts.lookup p.1.name = some p.2 := by
  unfold lowerCases at lowered
  dsimp only at lowered
  split at lowered
  · contradiction
  · exact matched_cases lowered

theorem lowerCases_covers {judgment : String} {rules : List PaperRule} {scripts : Scripts}
    {paired : List (PaperRule × Term)} (lowered : lowerCases judgment rules scripts = some paired)
    {rule : PaperRule} (inSource : rule ∈ rules) (selected : concludes judgment rule = true) :
    ∃ script, (rule, script) ∈ paired ∧ scripts.lookup rule.name = some script := by
  obtain ⟨exactRules, exactScripts⟩ := lowerCases_exact lowered
  have present : rule ∈ paired.map Prod.fst := by
    rw [exactRules]
    exact List.mem_filter.mpr ⟨inSource, selected⟩
  obtain ⟨⟨found, script⟩, included, same⟩ := List.mem_map.mp present
  change found = rule at same
  subst found
  exact ⟨script, included, exactScripts _ included⟩

#print axioms lowerCases_covers

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.PaperInductionCases
