module

public import Mettapedia.GSLT.Compilation.Correctness.ResidualQueryReplay
public import Mettapedia.GSLT.Compilation.Correctness.ScopedSearch

/-!
# Scoped search with residual tests

Showing the closed acknowledgement first and once suffices for exact
ordered search. The condition allows other equivalent presentations. For the unconverted reader this gives both directions of the
source witness checker, with no premise or assignment restriction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResidualQueries

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding CoreReduction OrderedQueries

namespace Scoped

open ScopedPremiseCorrespondence
open ToTransform (Image Provider Test Code perform queryResults enumerate menu initialReplies)
open ScopedPatterns (Template ReadSlot Columns Field build buildList supply NameOperand Subject)
open ReferenceStep (Frame Inputs Witness)
open Match (Bindings)
open Hosting.Premises.CallReturn.Enumeration (bodyAnswers traverse answersFrom scan)
open CallFirings (visit)

open ScopedSearch (levelWith advance child unchanged Supply)

/-- A presentation policy may also show equivalent terms. Exactly
one occurrence of the closed reply field suffices. -/
def Once (present : Pattern → List Pattern) : Prop :=
  ∃ tail, present unitField = unitField :: tail ∧ unitField ∉ tail

theorem once_unchanged (n : Nat) : Once (unchanged n) := ⟨[],rfl,by simp⟩

private theorem field_exact (bs : Bindings) (v : Pattern) :
    accept.matchesAt bs v = if v = unitField then [[]] else [] := by
  simp only [accept,ScopedPatterns.Field.matchesAt,ScopedPatterns.output_exact]
  cases v with
  | apply label args =>
    cases args with
    | nil =>
      by_cases same : label = "yes"
      · subst label
        simp [unitField,Match.matchPattern,Match.matchArgs]
      · simp [unitField,Match.matchPattern,Ne.symm same,same]
    | cons => simp [unitField,Match.matchPattern]
  | _ => simp [unitField,Match.matchPattern]

private theorem tuple_exact (bs : Bindings) (x y : Pattern) :
    ScopedPatterns.tuple bs [accept,accept] [x,y] =
      if x = unitField ∧ y = unitField then [[]] else [] := by
  by_cases a : x = unitField <;> by_cases b : y = unitField <;>
    simp [ScopedPatterns.tuple,field_exact,Match.mergeBindings,a,b]

private theorem presented {present : Pattern → List Pattern} (single : Once present)
    (bs : Bindings) (f : List Bindings → List Response) (none : f [] = []) :
    (List.sections (reply.map present)).flatMap
        (fun shown => f (ScopedPatterns.tuple bs [accept,accept] shown)) = f [[]] := by
  obtain ⟨tail,shown,single⟩ := single
  have rest (y : Pattern) :
      tail.flatMap (fun x =>
        f (if x = unitField ∧ y = unitField then [[]] else [])) = [] :=
    List.flatMap_eq_nil_iff.mpr fun x hx => by
      have ne : x ≠ unitField := fun eq => single (eq ▸ hx)
      simp [ne,none]
  simp only [reply,List.map_cons,List.map_nil,shown,List.sections,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.flatMap_append,List.flatMap_map,List.flatMap_assoc,tuple_exact,rest]
  simp
  intro x hx
  have ne : x ≠ unitField := fun eq => single (eq ▸ hx)
  simp [ne,none]

theorem read_column {n k : Nat} {left right : Image n} (provider : left.query = table k right.query)
    {present : Pattern → List Pattern} (single : Once present)
    (x : ScopedPatterns.Port) (t : Template ReadSlot) (bs : Bindings) :
    ScopedSearch.query left present (key k x.name) bs (columns x t) =
      (Inspection.fresh bs (.scoped x) (.scoped t)).results.map fun z =>
        Sum.inl (Reply.related reply z) := by
  rw [ScopedSearch.query,Columns.read,offer,provider]
  have fields : (columns x t).fields = [accept, accept] := rfl
  simp only [fields, Inspection.results, Option.bind_eq_bind]
  cases (Subject.scoped t).offer bs with
  | none => rfl
  | some v =>
    cases (NameOperand.scoped x).read bs with
    | none => rfl
    | some name =>
      simp only [Option.bind_some, Option.pure_def, table, read_key]
      split
      · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil]
        rw [presented single bs (fun xs => xs.filterMap fun extra =>
          (Match.mergeBindings bs extra).map fun final => Sum.inl (Reply.related reply final)) rfl]
        rfl
      · rfl

private theorem next_queries {n k : Nat} {left right : Image n} (provider : left.query = table k right.query)
    {present : Pattern → List Pattern} (single : Once present)
    (hints : List Pattern) (rank : Nat) {a b : ScopedSearch.Replies}
    (root : ∀ s, a (.inl s) = b (.inl s)) :
    Replay k (fun q => advance left present a hints rank (.inr q))
      (fun q => advance right present b hints rank (.inr q)) where
  steps := by
    intro s
    simp only [advance,child,root]
  checks := by
    intro op
    cases op <;> rfl
  external := by
    intro label safe bs args
    have eq : left.query label = right.query label := by
      funext req
      simp only [provider,table,safe]
    simp only [advance,ScopedSearch.query,eq]
  internal := by
    intro x t bs
    exact ⟨_,read_column provider single x t bs,rfl⟩

private theorem next_root {a b : Question → List Response} (env : Engine.RelationEnv)
    (l : LanguageDef.Source) (h : Replay (width l) a b) (s : Pattern) :
    (List.finRange l.rewrites.length).flatMap (fun i =>
      let code := (translate env l).rules.get i
      (ScopedPatterns.run code.left s).flatMap fun bs => bodyAnswers a (code.start i.val bs)) =
    (List.finRange l.rewrites.length).flatMap (fun i =>
      let code := (RequestInputs.translate .schematic env l).rules.get i
      (ScopedPatterns.run code.left s).flatMap fun bs => bodyAnswers b (code.start i.val bs)) := by
  simp only [rule_at,RequestInputs.rule_at]
  apply List.flatMap_congr
  intro i _
  apply List.flatMap_congr
  intro bs _
  exact h.start bs (l.rewrites.get i) i (fun p hp =>
    separated (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,List.get_mem _ i,hp⟩)))

variable (env : Engine.RelationEnv) (l : LanguageDef.Source)
  {present : Supply} (single : ∀ i, Once (present i)) (hints : List Pattern)

include single in
theorem level_replay (depth : Nat) :
    (∀ s, levelWith (translate env l) present hints depth (.inl s) =
      levelWith (RequestInputs.translate .schematic env l) present hints depth (.inl s)) ∧
    Replay (width l)
      (fun q => levelWith (translate env l) present hints depth (.inr q))
      (fun q => levelWith (RequestInputs.translate .schematic env l) present hints depth (.inr q)) := by
  induction depth with
  | zero =>
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ => ⟨[],rfl,rfl⟩⟩
  | succ depth ih =>
    constructor
    · intro s
      simp only [levelWith,advance]
      exact next_root env l ih.2 s
    · simp only [levelWith]
      exact next_queries (left := translate env l)
        (right := RequestInputs.translate .schematic env l)
        (k := width l) rfl (single depth) hints depth ih.1

include single in
theorem level_exact (depth : Nat) (s : Pattern) :
    levelWith (translate env l) present hints depth (.inl s) =
      levelWith (RequestInputs.translate .schematic env l) present hints depth (.inl s) :=
  (level_replay env l single hints depth).1 s

theorem discover_iff_checked (s t : Pattern) (w : Witness) :
    (∃ n, answer (w,t) ∈ levelWith (translate env l) unchanged hints n (.inl s)) ↔
      Inputs.schematic.checkStep env l s w = some t := by
  simp only [level_exact env l (present := unchanged) once_unchanged]
  exact ScopedSearch.discover_iff_checked .schematic env l hints s t w

theorem step_iff (s t : Pattern) :
    ReferenceStep.Step env l s t ↔
      ∃ (w : Witness) (n : Nat), answer (w,t) ∈ levelWith (translate env l) unchanged hints n (.inl s) := by
  rw [ReferenceStep.step_iff_exists_check]
  exact exists_congr fun w => (discover_iff_checked env l hints s t w).symm

#print axioms step_iff
#print axioms read_column
#print axioms level_exact
#print axioms discover_iff_checked

end Scoped

end Mettapedia.GSLT.Compilation.Correctness.ResidualQueries

namespace Mettapedia.OSLF.MeTTaIL.CoreLanguageDef

open _root_.Mettapedia.OSLF.MeTTaIL.Syntax
open ReferenceStep (Witness)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.ResidualQueries
open Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence (answer)
open Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence.RequestInputs (translate)

variable (c : CoreLanguageDef) (env : Engine.RelationEnv) (hints : List Pattern)

/-- A finite layer uses the same suggestion and assignment policy as
the ordinary scoped search. No generated name is resolved externally. -/
def search (n : Nat) (s : Pattern) :=
  ScopedSearch.levelWith (c.compile env) ScopedSearch.unchanged hints n (.inl s)

theorem level_exact (n : Nat) (s : Pattern) :
    c.search env hints n s =
      ScopedSearch.levelWith (translate .schematic env c.presentation) ScopedSearch.unchanged hints n (.inl s) :=
  (c.compile_exact (fun img =>
    ScopedSearch.levelWith img ScopedSearch.unchanged hints n (.inl s)) env).trans
    (Scoped.level_exact env c.presentation (present := ScopedSearch.unchanged) Scoped.once_unchanged hints n s)

theorem discover_iff_checked (s t : Pattern) (w : Witness) :
    (∃ n, answer (w,t) ∈ c.search env hints n s) ↔
      ReferenceStep.checkStep env c.presentation s w = some t := by
  simp only [level_exact]
  exact ScopedSearch.discover_iff_checked .schematic env c.presentation hints s t w

theorem step_iff (s t : Pattern) :
    ReferenceStep.Step env c.presentation s t ↔
      ∃ (w : Witness) (n : Nat), answer (w,t) ∈ c.search env hints n s := by
  rw [ReferenceStep.step_iff_exists_check]
  exact exists_congr fun w => (c.discover_iff_checked env hints s t w).symm

#print axioms step_iff
#print axioms discover_iff_checked
#print axioms level_exact

end Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
