module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleSearchChoices

/-! # Exact matching and collecting for a closed firing candidate
A successful selection satisfies each input at its actual occurrence;
the collected occurrence sets are uniquely determined. These facts
justify using an existing match index rather than enumerating all tuples
and reconstructing the claimed sets by trial. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleSearch
open Publication RulePositions RuleDomains RuleData RuleDispatch GroundLiveDispatcher RuleDomains.ClosedValues
open GroundRuleAdmission (hits hits_exact Ext)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
variable {O : Type} [DecidableEq O]

local instance : DecidableEq Tree := Interchange.Ground.structuralEq

omit [DecidableEq O] in
private theorem matching (s : State T O) (ps : List Tree) (os : List O)
    (len : ps.length = os.length) (present : ∀ o ∈ os, o ∈ s.present)
    (solved : ∀ e ∈ ps.zipWith (fun p o => (p,s.label o)) os, e.1 = e.2) :
    List.Forall₂ (fun p o => o ∈ hits s.present s.label p) ps os := by
  induction ps generalizing os with
  | nil => cases os <;> simp_all
  | cons p ps ih =>
    cases os with
    | nil => simp at len
    | cons o os =>
      have here := solved (p,s.label o) (.head _)
      refine .cons (Finset.mem_filter.mpr ⟨present _ (.head _),here⟩) ?_
      exact ih os (Nat.succ.inj len) (fun u h => present u (.tail _ h)) (fun e h => solved e (.tail _ h))

private theorem collected (g : A → B) (xs : List A) (ys : List B) (len : xs.length = ys.length)
    (ok : ∀ q ∈ xs.zip ys, g q.1 = q.2) : xs.map g = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      exact congrArg₂ List.cons (ok (x,y) (.head _)) (ih ys (Nat.succ.inj len) (fun q h => ok q (.tail _ h)))

def chooseInputs (m : Policy) (s : State T O) (ps : List Tree) :=
  let v := expose m s
  choices (fun p => (hits v.present v.label p).val) ps

def gather (m : Policy) (s : State T O) (c : Clause Unit) :=
  let v := expose m s
  c.core.collect.map (hits v.present v.label)

theorem input_evidence (m : Policy) (sym : Option SymbolCodec) (s : State T O) (c : Clause Unit) (r : Request O)
    (ok : allowed m sym s c r = true) :
    r.selection.taken ∈ chooseInputs m s c.core.body.take ∧ r.selection.read ∈ chooseInputs m s c.core.body.read ∧
      gather m s c = r.seen := by
  let v := expose m s
  let f := detached c (proposal s c r)
  have adm : f.Admits ground v := ((allowed_exact ..).mp ok).2.2.1
  obtain ⟨⟨_,_,_,lt,lr,_,lc⟩,enable,⟨b,θ,model⟩,checks⟩ := adm
  cases b; cases θ
  have knowledge : ∀ e ∈ f.information ground v, e.1 = e.2 := model
  have obligations := (checks () () model).2
  have tk : (f.opened ground).take = c.core.body.take := by
    change c.core.body.take.map (fun x => x) = c.core.body.take; simp
  have rd : (f.opened ground).read = c.core.body.read := by
    change c.core.body.read.map (fun x => x) = c.core.body.read; simp
  have col : f.collectOpened ground = c.core.collect := by
    change c.core.collect.map (fun x => x) = c.core.collect; simp
  have labels : f.row ground v = v.label := rfl
  have sel : f.selection = r.selection := rfl
  refine ⟨(choices_exact ..).mpr (matching v _ _ lt (fun o h => enable.taken_subset (List.mem_toFinset.mpr h)) ?_),
    (choices_exact ..).mpr (matching v _ _ lr (fun o h => enable.kept_subset (List.mem_toFinset.mpr h)) ?_),?_⟩
  · intro e h; apply knowledge e; unfold Firing.information
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simpa only [Firing.matching,tk,labels,sel] using h)))
  · intro e h; apply knowledge e; unfold Firing.information
    exact List.mem_append_left _ (List.mem_append_right _ (by simpa only [Firing.matching,rd,labels,sel] using h))
  · apply collected _ _ _ lc
    intro q h; rw [hits_exact]
    exact obligations q (col ▸ h)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleSearch
