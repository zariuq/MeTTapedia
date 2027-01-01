module

public import Mettapedia.GSLT.Compilation.Correctness.LocalCompletionControls
public import Mettapedia.GSLT.Compilation.Correctness.TypedContractions

/-!
# An open result variable and the caller's free context

An unassigned output name survives substitution as a free variable.
Its typing depends on the caller even when the sort has closed terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedFirings.ResultVariable

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext)
open TypedOccurrences.EmptySort (obj constant a b)

def next : GrammarRule where
  label := "Next"
  category := "T"
  params := [.simple "t" obj]
  syntaxPattern := []

def rule : RewriteRule :=
  ⟨"Choose",[("x",obj),("w",obj)],[],.apply "Next" [.fvar "x"],.fvar "w",none⟩

def language := LanguageDef.Source.ofRows "Naming" [.plain "T"]
  [constant "A",constant "B",next] [] [rule]
def reader := (TypedOccurrenceReader.read language []).toOption.get (by decide +kernel)
abbrev program := compile Engine.RelationEnv.empty reader.sites
def site : program.Site := (ModuleReplay.accept reader {position := 0}).get (by decide +kernel)
def source := Pattern.apply "Next" [a]
def initial : Bindings := [("x",a)]
def caller : FreeTypeContext := fun x => if x = "w" then some obj else none

private theorem root {n : Nat} {P : Program n} {J : Typing} {Γ u v t w ids} {k : P.Site}
    (used : Fires P J Γ u v source w t (k :: ids))
    (index : (P.index k).val = 0)
    (unique : ScopedPatterns.run (P.code k).left source = [initial]) :
    ∃ ws, w = .rule 0 initial ws := by
  cases used with
  | rule _ _ seen _ _ _ _ =>
    rw [unique,List.mem_singleton] at seen
    exact ⟨_,by rw [seen,index]⟩

abbrev uses (F : FreeTypeContext) (Γ : List TypeExpr) (t : Pattern) :=
  ∃ w ids, Fires program (HasType language F) Γ obj obj source w t (site :: ids)

theorem output_iff (F : FreeTypeContext) (Γ : List TypeExpr) (t : Pattern) :
    uses F Γ t ↔ t = .fvar "w" ∧ F "w" = some obj := by
  have shape : program.formation site =
      ⟨obj,obj,[("x",[],obj),("w",[],obj)],[]⟩ := by decide +kernel
  have emit : ScopedPatterns.emit (program.code site).right initial =
      some (.fvar "w") := by decide +kernel
  constructor
  · rintro ⟨w,ids,step⟩
    obtain ⟨ws,rfl⟩ := root step (by decide +kernel) (by decide +kernel)
    obtain ⟨_,_,_,_,run,out,typed⟩ := ModuleReplay.rule_iff.mp step
    have empty : (program.code site).tests = [] := by decide +kernel
    rw [shape,empty] at run
    have noCalls : ws = [] := by
      generalize ModuleReplay.finish initial ws = final at run
      cases run
      rfl
    subst ws
    rw [ModuleReplay.finish,emit] at out
    rw [shape] at typed
    cases out
    cases typed with
    | fvar yes => exact ⟨rfl,yes⟩
  · rintro ⟨rfl,typed⟩
    refine ⟨.rule 0 initial [],[],?_⟩
    rw [ModuleReplay.rule_iff,shape]
    have aType : HasType language F Γ a obj :=
      .constructor (rule := constant "A") (by decide) (by simp [constant,
        Mettapedia.GSLT.LanguageDef.WellSorted.UsesBareCollection,GrammarRule.bareParams]) .nil
    refine ⟨by decide +kernel,?_,by decide +kernel,?_,?_,emit,.fvar typed⟩
    · exact .constructor (rule := next) (by decide) (by simp [next,obj,
        Mettapedia.GSLT.LanguageDef.WellSorted.UsesBareCollection,GrammarRule.bareParams])
        (.cons trivial rfl aType .nil)
    · intro x Δ ty h u seen
      simp at h
      rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · change some a = some u at seen
        cases seen
        exact aType
      · contradiction
    · have empty : (program.code site).tests = [] := by decide +kernel
      rw [empty]
      apply Sequence.nil
      intro x Δ u here absent
      simp at here
      rcases here with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> exact ⟨a,aType⟩

theorem open_result (Γ : List TypeExpr) : uses caller Γ (.fvar "w") :=
  (output_iff ..).mpr ⟨rfl,rfl⟩

theorem no_closed_result (Γ : List TypeExpr) (t : Pattern) :
    ¬ uses .empty Γ t := by simp [output_iff, FreeTypeContext.empty]

theorem no_arbitrary_result (F : FreeTypeContext) (Γ : List TypeExpr) :
    ¬ uses F Γ b := by simp [output_iff,b]

#print axioms output_iff
#print axioms open_result
#print axioms no_closed_result
#print axioms no_arbitrary_result

namespace Generated

def request : RewriteRule :=
  { rule with premises := [.relationQuery "value" [.fvar "w"]] }

def signature := LanguageDef.Source.ofRows "Generated" [.plain "T"]
  [constant "A",constant "B",next] [] [request]

def values : Engine.RelationEnv := ⟨fun name _ =>
  if name == "value" then [[a],[b]] else []⟩
def read := (TypedOccurrenceReader.read signature [⟨"value",[obj]⟩]).toOption.get (by decide +kernel)
abbrev machine := compile values read.sites
def visit : machine.Site := (ModuleReplay.accept read {position := 0}).get (by decide +kernel)
def answers : List Bindings :=
  match (machine.code visit).tests with
  | [.relation j args] => readRelation machine j args initial
  | _ => []

def chosen (p : Pattern) : Bindings := ("w",p) :: initial

abbrev produces (t : Pattern) :=
  ∃ w ids, Fires machine (HasType signature .empty) [] obj obj source w t (visit :: ids)

theorem branches : answers = [chosen a,chosen b] := by decide +kernel

theorem produces_iff (t : Pattern) : produces t ↔ t = a ∨ t = b := by
  constructor
  · rintro ⟨w,ids,fired⟩
    obtain ⟨ws,rfl⟩ := root fired (by decide +kernel) (by decide +kernel)
    obtain ⟨_,_,_,_,run,out,_⟩ := ModuleReplay.rule_iff.mp fired
    let fields := ScopedPatterns.columns (Inputs.schematic.scope (Inputs.schematic.start request)) [.fvar "w"]
    have action : (machine.code visit).tests = [.relation "value" fields] := by
      change (ScopedPremiseCorrespondence.RequestInputs.encode .schematic (read.sites.rule visit)).tests = _
      rw [show read.sites.rule visit = request by decide +kernel]
      rfl
    have choices := branches
    unfold answers at choices
    rw [action] at run choices
    rw [show (machine.formation visit).premises = [.relation [obj]] by decide +kernel] at run
    generalize ModuleReplay.finish initial ws = final at run out
    cases run with
    | cons selected _ rest =>
      cases rest
      cases selected with
      | relation h _ =>
        rw [show readRelation machine "value" fields initial = [chosen a,chosen b] from choices] at h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        have result (p : Pattern) (hp : p = a ∨ p = b) :
            ScopedPatterns.emit (machine.code visit).right (chosen p) = some p := by
          rcases hp with rfl | rfl <;> decide +kernel
        rcases h with left | right
        · rw [left,result a (.inl rfl)] at out
          exact .inl (Option.some.inj out.symm)
        · rw [right,result b (.inr rfl)] at out
          exact .inr (Option.some.inj out.symm)
  · intro choices
    refine ⟨.rule 0 initial [.base (chosen t)],[],?_⟩
    apply (ModuleReplay.replay (OpenTypingSearch.typed signature .empty) machine [] obj obj source t
      (.rule 0 initial [.base (chosen t)]) [visit]).sound 0
    rcases choices with rfl | rfl <;> decide +kernel

open Contraction

abbrev availableAt (rows : List (Fact machine.Site)) (t : Pattern) :=
  ∃ w ids, Observed machine (HasType signature .empty) visit (.request [] obj source)
    (.answer obj w t (visit :: ids)) rows

/-- Two answers of the same rule must coexist in one fixed store.
The same input and program with no supplied answers cannot fire. -/
theorem shared_table :
    (∃ rows, (∀ q ∈ rows, Valid machine (HasType signature .empty) q) ∧
      ∀ t, availableAt rows t ↔ t = a ∨ t = b) ∧
    ∀ t, ¬ availableAt [] t := by
  constructor
  · obtain ⟨u, us, hu⟩ := (produces_iff a).mpr (.inl rfl)
    obtain ⟨v, vs, hv⟩ := (produces_iff b).mpr (.inr rfl)
    obtain ⟨xs, left, one⟩ := Contraction.fires_iff.mp hu
    obtain ⟨ys, right, two⟩ := Contraction.fires_iff.mp hv
    have sound : ∀ q ∈ xs ++ ys, Valid machine (HasType signature .empty) q :=
      fun q h => (List.mem_append.mp h).elim (left q) (right q)
    refine ⟨xs ++ ys, sound, fun t => ⟨?_, ?_⟩⟩
    · rintro ⟨w, ids, hit⟩
      exact (produces_iff t).mp ⟨w, ids, Contraction.fires_iff.mpr ⟨_, sound, hit⟩⟩
    · rintro (rfl | rfl)
      · exact ⟨u, us, Contraction.monotone (fun {_} h => List.mem_append_left _ h) one⟩
      · exact ⟨v, vs, Contraction.monotone (fun {_} h => List.mem_append_right _ h) two⟩
  · rintro t ⟨_, _, hit⟩
    exact needs_answers (by decide +kernel) hit

#print axioms branches
#print axioms produces_iff
#print axioms shared_table

end Generated

end Mettapedia.GSLT.Compilation.Correctness.TypedFirings.ResultVariable
