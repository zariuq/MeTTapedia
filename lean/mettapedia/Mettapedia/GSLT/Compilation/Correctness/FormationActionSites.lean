module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionInstances
public import Mettapedia.TypeTheory.TelescopeAdequacy

/-!
# Commutation at every slot of the scoped call interpreter
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Transport

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTypeContext)

open Judgments.Meaning (Instance Leaf slots names readCall readFacts weakening signature)
open Mettapedia.TypeTheory.TelescopeJudgment (weakenHyps Sequent)

namespace Arrow

variable {P Q : Stage} (f : Arrow P Q)

theorem binders (Γ : Context) :
    ((mapTypeContext f.symbols Γ).map Prod.snd).reverse =
      (Γ.map Prod.snd).reverse.map f.sort := by
  rw [mapTypeContext,List.map_reverse,List.map_map,List.map_map]
  rfl

/-- All the local hypotheses are copied in their source order. The
old hypotheses are weakened only after entering the selected scope. -/
theorem localGoal (q : P.goal) (a : Judgments.Meaning.Assign Pattern)
    (l t : Leaf) (same : t = leaf f.symbols l) (hs hc ht hu) :
    f.goal (goalAt (M := P.model) (ds := P.heads) q a l hs hc) =
      goalAt (M := Q.model) (ds := Q.heads) (f.goal q)
        (assignment f.symbols a) t ht hu := by
  subst t
  have present := f.facts (Option.some_get hs).symm
  have requested := f.actual (Option.some_get hc).symm
  have facts :
      (readFacts Q.model Q.heads (leaf f.symbols l).scope.length (assignment f.symbols a)
        (leaf f.symbols l).facts).get ht =
        ((readFacts P.model P.heads l.scope.length a l.facts).get hs).map f.value := by
    refine Option.some.inj ((Option.some_get ht).trans ?_)
    simp only [leaf,same_length]
    exact present
  have callEq :
      (readCall Q.model Q.heads (names (leaf f.symbols l).scope) (assignment f.symbols a)
        (leaf f.symbols l).call).get hu =
        f.value ((readCall P.model P.heads (names l.scope) a l.call).get hc) := by
    refine Option.some.inj ((Option.some_get hu).trans ?_)
    simp only [leaf,same_names]
    exact requested
  unfold goalAt goal
  refine Sequent.mk_eq ?_ ?_ ?_
  · simp only [leaf,f.binders]
    exact f.extension _ _
  · apply heq_of_eq
    erw [List.map_append,facts,f.weaken (l.scope.map Prod.snd).reverse q.vars q.hyps]
    erw [← f.binders l.scope]
    rfl
  · exact heq_of_eq callEq.symm

abbrev child {P : Stage} (q : P.goal) (i : Fin P.rules.length)
    (u : Instance P.model P.heads (P.rules.get i) q.concl)
    (k : Fin (slots (P.rules.get i)).length) :=
  TelescopeCalls.atPort (S := signature P.model P.heads P.rules) weakening q i u k

theorem child_goal (q : P.goal) (i : Fin P.rules.length)
    (u : Instance P.model P.heads (P.rules.get i) q.concl)
    (ok : allowed f.symbols u.assign (P.rules.get i))
    (k : Fin (slots (Q.rules.get (f.site i))).length) :
    f.goal (child q i u (f.port i k)) =
      child (f.goal q) (f.site i) (f.send u ok) k :=
  f.localGoal q u.assign _ _ (f.at_port i k)
    (u.facts _ (List.get_mem _ _)) (u.premises _ (List.get_mem _ _))
    ((f.send u ok).facts _ (List.get_mem _ _)) ((f.send u ok).premises _ (List.get_mem _ _))

theorem children (q : P.goal) (i : Fin P.rules.length)
    (u : Instance P.model P.heads (P.rules.get i) q.concl)
    (ok : allowed f.symbols u.assign (P.rules.get i)) :
    Replay.children Q.heads Q.rules (f.goal q) (f.site i) (f.send u ok) =
      (Replay.children P.heads P.rules q i u).map f.goal := by
  change List.ofFn (child (f.goal q) (f.site i) (f.send u ok)) =
    (List.ofFn (child q i u)).map f.goal
  rw [List.map_ofFn]
  refine List.ext_getElem (by simp only [List.length_ofFn,f.width]) ?_
  intro n hn hm
  rw [List.getElem_ofFn,List.getElem_ofFn]
  exact (f.child_goal q i u ok _).symm

#print axioms child_goal
#print axioms children

end Arrow

end Transport

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
