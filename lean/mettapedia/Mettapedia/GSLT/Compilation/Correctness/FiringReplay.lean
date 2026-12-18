module

public import Mettapedia.GSLT.Compilation.Correctness.OpenPresentationSearch

/-!
# The firings of a checked proof graph

The script fixes every rule instance, its contextual assignment, its
ordered premise references and the conclusion it asks for. Each ordinary
instruction must admit precisely that firing. Hypotheses are addressed
by their original positions. References always point into the portion
of the graph that has already been checked.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation

open Hosting.Premises (ContextualInference)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment judgmentFrames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting (Selection)
open Presentation (premiseWorld premiseReads)
open PresentationSearch (Choice)
open Mettapedia.Logic

variable {A : ContextualPresentation}

/-- Read each premise from its declared occurrence, supplying the given
assignment to the entry world and to the fresh copy of the inference. -/
def Fires (r : Choice A.rules A.frame) (xs : List A.Fact) (x : A.Fact) : Prop :=
  let clause := A.rules.rule r.site
  let chosen := ContextualInference.choice
    (world := fun _ : A.Fact => premiseWorld clause) (question := x)
    (P := A.rules.compile) (source := clause) ⟨r.site,rfl⟩ (premiseReads clause) none
    r.values r.values (Open.inputs A xs) ()
  chosen.realizes (judgmentFrames A.arity) (Open.label A)

private theorem premise_at (r : Choice A.rules A.frame) (k : Nat)
    (ok : k < (A.rules.rule r.site).premises.length) :
    (premiseWorld (A.rules.rule r.site)).label (some k) = (A.rules.rule r.site).premises[k] := by
  simp [premiseWorld,List.getD_eq_getElem?_getD,ok]

theorem fires_iff (r : Choice A.rules A.frame) (xs : List A.Fact) (x : A.Fact) :
    Fires r xs x ↔ r.premises = xs ∧ r.conclusion = x := by
  let clause := A.rules.rule r.site
  refine (ContextualInference.choice_iff
    (world := fun _ : A.Fact => premiseWorld clause) (question := x)
    (P := A.rules.compile) (source := clause) ⟨r.site,rfl⟩ (premiseReads clause) none
    r.values r.values (Open.inputs A xs) () (Open.label A)).trans ?_
  constructor
  · rintro ⟨_,_,_,out,ports⟩
    refine ⟨?_,out⟩
    have length : clause.premises.length = xs.length := by
      simpa [Open.inputs,premiseReads] using ports.length_eq.symm
    apply List.ext_getElem
    · simpa [Choice.premises] using length
    intro k hi hj
    have inside : k < clause.premises.length := length.symm ▸ hj
    have same := (List.forall₂_iff_get.mp ports).2 k (by simpa [Open.inputs] using hj)
      (by simpa [premiseReads] using inside)
    simp only [Open.inputs,Open.label,premiseReads,List.get_eq_getElem,List.getElem_map,
      List.getElem_range] at same
    rw [premise_at r k inside] at same
    simpa [Choice.premises] using! same
  · rintro ⟨rfl,rfl⟩
    refine ⟨?_,(fun _ mem => nomatch mem),?_,rfl,?_⟩
    · constructor <;> simp [premiseWorld,premiseReads,Selection.commit]
    · refine List.forall₂_iff_get.mpr ⟨by simp [premiseReads,ContextualInference.compile],?_⟩
      intro k left _
      have inside : k < clause.premises.length := left
      simp only [premiseReads,List.get_eq_getElem,List.getElem_map,List.getElem_range]
      rw [premise_at r k inside]
      rfl
    · refine List.forall₂_iff_get.mpr
        ⟨by simp [Open.inputs,premiseReads,Choice.premises,clause],?_⟩
      intro k _ right
      have inside : k < clause.premises.length := by simpa [premiseReads] using right
      simp only [Open.inputs,Open.label,premiseReads,Choice.premises,
        List.get_eq_getElem,List.getElem_map,List.getElem_range]
      rw [premise_at r k inside]
      rfl

#print axioms fires_iff

namespace Enumeration

open OfferedDerivations (Instructions Code)

variable (read : Enumeration A) (Γ : List A.Fact)

def Act : Input A → List A.Fact → A.Fact → Prop
  | .inl y,ps,x => [] = ps ∧ y = x
  | .inr r,ps,x => Fires r ps x

theorem act_iff (r : Input A) (ps : List A.Fact) (x : A.Fact) :
    Act r ps x ↔ assumptions r = ps ∧ conclusion r = x := by
  cases r with
  | inl => exact Iff.rfl
  | inr r => exact fires_iff r ps x

/-- At each instruction use the selected entry as it stands.
The premise list is read by address from the current cache. -/
inductive Execution : Array A.Fact → Instructions → Array A.Fact → Prop where
  | nil (cache) : Execution cache [] cache
  | next {cache result : Array A.Fact} {n : Nat} {refs : List Nat} {tail : Instructions}
      {r : Input A} {ps : List A.Fact} {x : A.Fact} :
      read.offer Γ n = some r →
      DerivationGraph.lookupPremises cache refs = some ps →
      Act r ps x →
      Execution (cache.push x) tail result →
      Execution cache ((n,refs) :: tail) result

private theorem execution_iff (steps : Instructions) (cache result : Array A.Fact) :
    let _ := read.equality
    (∃ nodes, OfferedDerivations.expand (read.offer Γ) conclusion steps = some nodes ∧
      DerivationGraph.replayFrom (OfferedDerivations.rules (read.offer Γ) assumptions conclusion)
        cache nodes = some result) ↔
      Execution read Γ cache steps result := by
  intro eqA
  let R := OfferedDerivations.rules (read.offer Γ) assumptions conclusion
  induction steps generalizing cache with
  | nil =>
    constructor
    · rintro ⟨nodes,made,replay⟩
      cases Option.some.inj made
      cases Option.some.inj replay
      exact .nil _
    · intro h
      cases h
      exact ⟨[],rfl,rfl⟩
  | cons step tail ih =>
    obtain ⟨n,refs⟩ := step
    constructor
    · rintro ⟨nodes,expanded,checked⟩
      cases got : read.offer Γ n with
      | none => simp [OfferedDerivations.expand,got] at expanded
      | some r =>
        let node : DerivationGraph.Node A.Fact Nat Nat := ⟨conclusion r,n,refs,n⟩
        obtain ⟨xs,more,eq⟩ : ∃ xs,
            OfferedDerivations.expand (read.offer Γ) conclusion tail = some xs ∧
            node::xs = nodes := by
          simpa [OfferedDerivations.expand,got,node] using expanded
        subst nodes
        obtain ⟨next,admitted,rest⟩ : ∃ next, node.replay R cache = some next ∧
            DerivationGraph.replayFrom R next xs = some result :=
          Option.bind_eq_some_iff.mp checked
        obtain ⟨ps,ordered,action,rfl⟩ :=
          (DerivationGraph.Node.replay_eq_some_iff R _ _ node).mp admitted
        refine .next got ordered ((act_iff _ _ _).mpr ?_) ((ih _).mp ⟨xs,more,rest⟩)
        simpa [R,OfferedDerivations.rules,node,got] using action
    · intro ok
      cases ok with
      | @next _ _ _ _ _ r ps x got ordered admitted rest =>
        obtain ⟨ports,rfl⟩ := (act_iff r ps x).mp admitted
        obtain ⟨xs,more,checked⟩ := (ih _).mpr rest
        let node : DerivationGraph.Node A.Fact Nat Nat := ⟨conclusion r,n,refs,n⟩
        have first : node.replay R cache = some (cache.push (conclusion r)) :=
          (DerivationGraph.Node.replay_eq_some_iff R _ _ node).mpr
            ⟨ps,ordered,by simp [R,OfferedDerivations.rules,node,got,ports],rfl⟩
        refine ⟨node::xs,by simp [OfferedDerivations.expand,got,more,node],?_⟩
        exact Option.bind_eq_some_iff.mpr ⟨_,first,checked⟩

/-- Replay agrees in both directions for the particular input script,
with no exchange of references or choices of instantiations. -/
theorem graph_iff (x : A.Fact) (code : Code) :
    read.check Γ x code = true ↔ ∃ cache,
      Execution read Γ #[] code.2 cache ∧ cache[code.1]? = some x := by
  let _ := read.equality
  have steps (cache) := execution_iff read Γ code.2 #[] cache
  dsimp only at steps
  simp only [← steps]
  unfold check OfferedDerivations.check
  cases exp : OfferedDerivations.expand (read.offer Γ) conclusion code.2 with
  | none => simp
  | some nodes =>
    cases seen : DerivationGraph.replay (OfferedDerivations.rules (read.offer Γ) assumptions conclusion) nodes with
    | none => simp [DerivationGraph.replay] at seen; simp [DerivationGraph.replay,seen]
    | some cache => simp [DerivationGraph.replay] at seen; simp [DerivationGraph.replay,seen]

#print axioms graph_iff
end Enumeration

end Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation
