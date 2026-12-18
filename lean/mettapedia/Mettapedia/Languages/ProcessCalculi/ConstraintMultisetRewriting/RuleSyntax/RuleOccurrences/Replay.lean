module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences.RetainedEvidence
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences.Closure
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences.Equations
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ObservationChanges

/-!
# Replay of rules with captured arguments

A rule can stay in the registry while its environment is further
constrained. Track the selected rows and the rule through the run.
A later solution determines an earlier one, including the equations
for the actual arguments captured by the rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences

open Interface (Frames)
open Interface.Step.Run (continuous continuous_iff)
open MeTTaCalculus.OccurrenceCommits (Enabled)

universe uO uT uH uE uOcc uR uC uZ

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Frames Tm Hom} {O : Type uOcc} {R : Type uR} {C : Type uC} {Z : Type uZ}
  {E : Extensions.{uO, uH, uE} Hom} {codes : Codes Tm C Z} {ambient : Set C}
  {s t : RState Tm O R C Z}

variable [DecidableEq O] [DecidableEq R]

section

variable (r : (tracked X O R E codes ambient).toStep.Run s)

/-- Continuous membership carries the code, mode, zone and arguments. -/
theorem carried_rule {ρ : R} (live : continuous {Sum.inr ρ} r) :
    ρ ∈ r.last.rules ∧ r.last.held ρ = (s.held ρ).act X r.toLast := by
  induction r with
  | nil t =>
    refine ⟨Finset.inr_mem_disjSum.mp (live (Finset.mem_singleton_self _)),?_⟩
    change t.held ρ = (t.held ρ).act X (X.id _)
    simp [Held.act, show X.act (X.id t.frame) = id from funext X.act_id]
  | @cons t g admitted later ih =>
    obtain ⟨now,rest⟩ := live
    obtain ⟨present,label⟩ := ih rest
    have old : ρ ∈ t.rules := Finset.inr_mem_disjSum.mp (now (Finset.mem_singleton_self _))
    have valid : g.Admits X ambient := (tracked_iff g).mp admitted
    have fresh : ρ ∉ g.madeRules := fun h => valid.1.2.2.madeNew _ h old
    refine ⟨present,label.trans ?_⟩
    let k : Hom (E.target g.ext) later.last.frame := later.toLast
    change ((g.result X).held ρ).act X k =
      (t.held ρ).act X (X.comp k (X.comp (X.id (E.target g.ext)) (E.weaken g.ext)))
    rw [g.result_held_other fresh]
    simp [Held.act,List.map_map,Function.comp_def,X.act_comp,X.act_id]

theorem carried_row {o : O} (live : continuous {Sum.inl o} r) :
    o ∈ r.last.present ∧ r.last.label o = X.act r.toLast (s.label o) := by
  induction r with
  | nil t =>
    exact ⟨Finset.inl_mem_disjSum.mp (live (Finset.mem_singleton_self _)),(X.act_id _).symm⟩
  | @cons t g admitted later ih =>
    obtain ⟨now,rest⟩ := live
    obtain ⟨present,label⟩ := ih rest
    have old : o ∈ t.present := Finset.inl_mem_disjSum.mp (now (Finset.mem_singleton_self _))
    have valid : g.Admits X ambient := (tracked_iff g).mp admitted
    have fresh : o ∉ g.selection.made :=
      fun h => Finset.disjoint_left.mp valid.2.1.fresh (List.mem_toFinset.mpr h) old
    refine ⟨present,label.trans ?_⟩
    let k : Hom (E.target g.ext) later.last.frame := later.toLast
    change X.act k ((g.result X).label o) =
      X.act (X.comp k (X.comp (X.id (E.target g.ext)) (E.weaken g.ext))) (t.label o)
    have stay : (g.result X).label o = X.act (E.weaken g.ext) (t.label o) :=
      Firing.relabel_of_not_mem _ _ _ fresh
    rw [stay, X.act_comp, X.act_comp, X.act_id]

end

/-- Conditions on an assignment to the code before choosing any
particular fresh extension of the frame. -/
def Spec.Satisfied (sp : Spec Tm C Z) (X : Frames Tm Hom) {a b : Obj}
    (assignment : Hom sp.locals b) (state : Hom a b)
    (label : O → Tm a) (args : List (Tm a)) (taken read : List O) : Prop :=
  (∀ x ∈ sp.body.take.zip taken, X.E (X.act assignment x.1) (X.act state (label x.2))) ∧
  (∀ x ∈ sp.body.read.zip read, X.E (X.act assignment x.1) (X.act state (label x.2))) ∧
  (∀ x ∈ sp.body.tell, X.E (X.act assignment x.1) (X.act assignment x.2)) ∧
  ∀ x ∈ sp.params.zip args, X.E (X.act assignment x.1) (X.act state x.2)

namespace RFiring

variable (f : RFiring O R E codes s)

omit [DecidableEq R] [DecidableEq O] in
theorem solution_iff {b : Obj} (σ : Hom (E.target f.ext) b) :
    X.Models σ (f.information X) ↔
      X.Models (X.comp σ (E.weaken f.ext)) s.knowledge ∧
      f.spec.Satisfied X (X.comp σ f.opening) (X.comp σ (E.weaken f.ext))
        s.label (s.argsOf f.use) f.selection.taken f.selection.read := by
  simp only [Frames.Models,Frames.Solves,Prod.map_fst,Prod.map_snd,id_eq,information,Firing.information,env,Spec.Satisfied,Firing.opened,
    Firing.matching,Firing.row,RuleInstance.map,Frames.applyStore,base,Spec.toRule,
    ← List.map_uncurry_zip_eq_zipWith,List.zip_map_left,List.zip_map_right,List.map_map,
    Function.uncurry,Function.comp_def,List.forall_mem_map,List.forall_mem_append,
    and_assoc,X.act_comp]

/-- Exactly the old identifiers a repeated firing needs to have
survived. The newly created identifiers are chosen at the destination. -/
def inputs : Finset (O ⊕ R) :=
  f.base.inputs.disjSum (f.removedRules.toFinset ∪
    match f.use with | .ambient _ => ∅ | .held ρ => {ρ})

variable (r : (tracked X O R E codes ambient).toStep.Run s)
    (live : continuous f.inputs r)

include live in
theorem row_carried {o : O} (h : o ∈ f.base.inputs) :
    o ∈ r.last.present ∧ r.last.label o = X.act r.toLast (s.label o) := by
  apply carried_row r
  have sub : ({Sum.inl o} : Finset (O ⊕ R)) ⊆ f.inputs :=
    Finset.singleton_subset_iff.mpr (Finset.inl_mem_disjSum.mpr h)
  obtain ⟨here,apart⟩ := (continuous_iff ..).mp live
  exact (continuous_iff ..).mpr ⟨sub.trans here,apart.mono_left sub⟩

include live in
theorem rule_carried {ρ : R} (h : ρ ∈ f.removedRules ∨ f.use = .held ρ) :
    ρ ∈ r.last.rules ∧ r.last.held ρ = (s.held ρ).act X r.toLast := by
  apply carried_rule r
  have sub : ({Sum.inr ρ} : Finset (O ⊕ R)) ⊆ f.inputs := by
    refine Finset.singleton_subset_iff.mpr (Finset.inr_mem_disjSum.mpr (Finset.mem_union.mpr ?_))
    rcases h with mem | used
    · exact .inl (List.mem_toFinset.mpr mem)
    · exact .inr (by rw [used]; exact Finset.mem_singleton_self _)
  obtain ⟨here,apart⟩ := (continuous_iff ..).mp live
  exact (continuous_iff ..).mpr ⟨sub.trans here,apart.mono_left sub⟩

include live in
theorem use_carried :
    r.last.codeOf f.use = s.codeOf f.use ∧
    r.last.argsOf f.use = (s.argsOf f.use).map (X.act r.toLast) := by
  cases h : f.use with
  | ambient => exact ⟨rfl,rfl⟩
  | held ρ =>
    have data := (rule_carried f r live (.inr h)).2
    simp [RState.codeOf,RState.argsOf,data,Held.act]
    rfl

omit [DecidableEq O] [DecidableEq R] in
theorem arg_mentioned (ok : f.RuleShapes ambient) {x} (hx : x ∈ s.argsOf f.use) :
    s.Mentions x := by
  have available := ok.available
  cases h : f.use with
  | ambient => simp [h,RState.argsOf] at hx
  | held ρ =>
    rw [h] at available hx
    exact .inr ⟨ρ,available,hx⟩

def recast {p q : Spec Tm C Z} {a : Obj} (e : p = q) (ω : Hom q.locals a) :
    Hom p.locals a := e.symm ▸ ω

theorem recast_iff {p q : Spec Tm C Z} {a : Obj} (e : p = q) (ω : Hom q.locals a)
    (test : (sp : Spec Tm C Z) → Hom sp.locals a → Prop) :
    test p (recast e ω) ↔ test q ω := by subst q; rfl

/-- Retry uses the same program and closures. The opening is supplied
at the old code's telescope, then moved by equality of the codes. -/
def retry (live : continuous f.inputs r) (ext : E.Ext r.last.frame)
    (ω : Hom f.spec.locals (E.target ext)) (made : List O) (newRules : List R) :
    RFiring O R E codes r.last :=
  ⟨f.use,ext,recast (congrArg codes.unfold (f.use_carried r live).1) ω,
    ⟨f.selection.taken,f.selection.read,made⟩,f.seen,newRules,f.installed,
    f.removedRules,f.published⟩

variable (ext : E.Ext r.last.frame) (ω : Hom f.spec.locals (E.target ext))
  (made : List O) (newRules : List R)

local notation "v" => retry f r live ext ω made newRules

theorem retry_solution_iff {b : Obj} (σ : Hom (E.target ext) b) :
    X.Models σ ((v).information X) ↔
      X.Models (X.comp σ (E.weaken ext)) r.last.knowledge ∧
      f.spec.Satisfied X (X.comp σ ω) (X.comp σ (E.weaken ext))
        r.last.label (r.last.argsOf f.use) f.selection.taken f.selection.read := by
  refine (solution_iff (X := X) v σ).trans ?_
  exact and_congr_right' (recast_iff (congrArg codes.unfold (f.use_carried r live).1) ω
    (fun p u => p.Satisfied X (X.comp σ u) (X.comp σ (E.weaken ext))
      r.last.label (r.last.argsOf f.use) f.selection.taken f.selection.read))

theorem retry_shapes (ok : f.Admits X ambient)
    (fresh : (v).Fresh X) (distinct : made.Nodup)
    (len : made.length = f.selection.made.length)
    (apart : newRules.Nodup) (size : newRules.length = f.madeRules.length)
    (unused : ∀ ρ ∈ newRules, ρ ∉ r.last.rules) :
    (v).Shapes X ambient := by
  obtain ⟨_,⟨nd,_,take,read,produce,collect⟩,registry⟩ := ok.1
  obtain ⟨same,args⟩ := f.use_carried r live
  have eq : (v).spec = f.spec := congrArg codes.unfold same
  have available : r.last.Available ambient f.use := by
    have old := registry.available
    cases u : f.use with
    | ambient c => rw [u] at old; exact old
    | held ρ => exact (rule_carried f r live (.inr u)).1
  refine ⟨fresh,?_,?_⟩
  · rw [RowShapes,eq]
    exact ⟨nd,distinct,take,read,produce.trans len.symm,collect⟩
  · refine ⟨available,?_,?_,apart,?_,unused,?_,registry.removedNodup,?_,?_⟩
    · change (v).spec.params.length = (r.last.argsOf f.use).length
      rw [eq,args]
      exact registry.arguments.trans (List.length_map ..).symm
    · rw [eq]; exact registry.installed
    · rw [eq]; exact registry.madeLength.trans size.symm
    · rw [eq]; exact registry.removed
    · rw [eq]
      intro x hx
      obtain ⟨mem,lab⟩ := rule_carried f r live (.inl (List.of_mem_zip hx).2)
      exact ⟨mem,by rw [lab];exact (registry.removedHeld _ hx).2⟩
    · rw [eq]; exact registry.published

theorem retry_enabled (ok : f.Admits X ambient) (new : Disjoint made.toFinset r.last.present) :
    Enabled (fun _ : O => ()) r.last.present ((v).selection.commit (T := Unit)) :=
  ⟨fun _ h => (row_carried f r live (Finset.mem_union.mpr (.inl h))).1,
   fun _ h => (row_carried f r live (Finset.mem_union.mpr (.inr h))).1,
   ok.2.1.apart,new,fun _ h => nomatch h⟩

/-- Each new solution restricts to the old firing. The agreement
includes the terms in the environments of all formerly held rules,
even when those terms do not occur in a row of the message store. -/
theorem restrict_solution (ok : f.Admits X ambient)
    {b : Obj} {σ : Hom (E.target ext) b} (solved : X.Models σ ((v).information X)) :
    ∃ τ : Hom (E.target f.ext) b, X.Models τ (f.information X) ∧
      (∀ a, s.Mentions a → X.E (X.act τ (X.act (E.weaken f.ext) a))
        (X.act σ (X.act (E.weaken ext) (X.act r.toLast a)))) ∧
      ∀ p ∈ f.spec.terms, X.E (X.act τ (X.act f.opening p)) (X.act σ (X.act ω p)) := by
  let k := X.comp σ (E.weaken ext)
  let link : Hom s.frame r.last.frame := r.toLast
  obtain ⟨sol,take,read,tell,args⟩ :=
    (retry_solution_iff f r live ext ω made newRules σ).mp solved
  have known : X.Models (X.comp k link) s.knowledge := r.models_start k sol
  obtain ⟨τ,st,pat⟩ := ok.1.1 b (X.comp k link) (X.comp σ ω)
  have old (a) (h : s.Mentions a) : X.E (X.act τ (X.act (E.weaken f.ext) a))
      (X.act σ (X.act (E.weaken ext) (X.act link a))) := by
    rw [← X.act_comp σ (E.weaken ext),← X.act_comp k link]
    exact st _ h
  have code (p) (hp : p ∈ f.spec.terms) :
      X.E (X.act τ (X.act f.opening p)) (X.act σ (X.act ω p)) := by
    rw [← X.act_comp σ ω]
    exact pat _ hp
  have eq := X.equivalence b
  have labels (o) (h : o ∈ f.base.inputs) :
      X.E (X.act τ (X.act (E.weaken f.ext) (s.label o))) (X.act k (r.last.label o)) := by
    have mem : o ∈ s.present := Finset.inl_mem_disjSum.mp
      (((continuous_iff ..).mp live).1 (Finset.inl_mem_disjSum.mpr h : Sum.inl o ∈ f.inputs))
    rw [(f.row_carried r live h).2]
    have e := old _ (.inl (.inr (.inr ⟨o,mem,rfl⟩)))
    rw [← X.act_comp σ (E.weaken ext)] at e
    exact e
  refine ⟨τ,(solution_iff (X := X) f τ).mpr ?_,old,code⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a ha
    have l := st a.1 (.inl (.inl (List.mem_map.mpr ⟨a,ha,rfl⟩)))
    have u := st a.2 (.inl (.inr (.inl (List.mem_map.mpr ⟨a,ha,rfl⟩))))
    simp only [Frames.Solves,X.act_comp]
    exact eq.trans l (eq.trans (known a ha) (eq.symm u))
  · rintro ⟨p,o⟩ h
    obtain ⟨hp,ho⟩ := List.of_mem_zip h
    simp only [X.act_comp]
    exact eq.trans (pat p (by simp [Spec.terms,Spec.toRule,Rule.terms,hp]))
      (eq.trans (take _ h) (eq.symm (labels o (Finset.mem_union.mpr (.inl (List.mem_toFinset.mpr ho))))))
  · rintro ⟨p,o⟩ h
    obtain ⟨hp,ho⟩ := List.of_mem_zip h
    simp only [X.act_comp]
    exact eq.trans (pat p (by simp [Spec.terms,Spec.toRule,Rule.terms,hp]))
      (eq.trans (read _ h) (eq.symm (labels o (Finset.mem_union.mpr (.inr (List.mem_toFinset.mpr ho))))))
  · intro pair hp
    have l : pair.1 ∈ f.spec.terms := by
      simp [Spec.terms,Spec.toRule,Rule.terms,List.mem_map.mpr ⟨pair,hp,rfl⟩]
    have u : pair.2 ∈ f.spec.terms := by
      simp [Spec.terms,Spec.toRule,Rule.terms,List.mem_map.mpr ⟨pair,hp,rfl⟩]
    simp only [X.act_comp]
    exact eq.trans (pat _ l) (eq.trans (tell pair hp) (eq.symm (pat _ u)))
  · rintro ⟨p,a⟩ h
    obtain ⟨hp,ha⟩ := List.of_mem_zip h
    have mem := arg_mentioned f ok.1.2.2 ha
    rw [(use_carried f r live).2] at args
    change ∀ x ∈ f.spec.params.zip ((s.argsOf f.use).map (X.act link)), _ at args
    rw [List.zip_map_right] at args
    have tied := args _ (List.mem_map.mpr ⟨(p,a),h,rfl⟩)
    simp only [X.act_comp]
    have own : p ∈ f.spec.terms := by simp [Spec.terms,hp]
    have a' : X.E (X.act τ (X.act (E.weaken f.ext) a)) (X.act k (X.act link a)) := by
      simpa only [k,X.act_comp] using old _ mem
    exact eq.trans (pat _ own) (eq.trans tied (eq.symm a'))

#print axioms restrict_solution

/-- No instantiation of this held closure accepts the proposed term. -/
def Rejects {a b : Obj} (codes : Codes Tm C Z) (X : Frames Tm Hom)
    (held : Held Tm C Z a) (state : Hom a b) (term : Tm b) : Prop :=
  ∀ p ∈ (codes.unfold held.code).body.take, ∀ h : Hom (codes.unfold held.code).locals b,
    (∀ e ∈ (codes.unfold held.code).params.zip held.args,
      X.E (X.act h e.1) (X.act state e.2)) → ¬ X.E term (X.act h p)

private theorem rejects_carried {a d b : Obj} (held : Held Tm C Z a) {w : Hom a d}
    {old : Hom a b} {now : Hom d b} {u z : Tm b}
    (valid : Rejects codes X held old u) (same : X.E u z)
    (args : ∀ x ∈ held.args, X.E (X.act old x) (X.act now (X.act w x))) :
    Rejects codes X (held.act X w) now z := by
  intro p hp h matchArgs hit
  apply valid p hp h _ ((X.equivalence _).trans same hit)
  change ∀ x ∈ (codes.unfold held.code).params.zip (held.args.map (X.act w)), _ at matchArgs
  rw [List.zip_map_right] at matchArgs
  rintro ⟨t,a⟩ ha
  have pair := matchArgs _ (List.mem_map.mpr ⟨(t,a),ha,rfl⟩)
  exact (X.equivalence _).trans pair ((X.equivalence _).symm (args a (List.of_mem_zip ha).2))

omit [DecidableEq O] [DecidableEq R] in
theorem query_iff {b : Obj} {σ : Hom (E.target f.ext) b} (q : Z × Tm f.spec.locals) :
    f.unmatchedHolds X σ q ↔
      ∀ ρ ∈ s.rules, (s.held ρ).zone = q.1 →
        Rejects codes X (s.held ρ) (X.comp σ (E.weaken f.ext)) (X.act σ (X.act f.opening q.2)) := by
  simp only [unmatchedHolds,Rejects,X.act_comp]

/-- At each solution only rules that entered since the earlier
reading can invalidate a previously true negative rule query. This
includes a reinstallation under a previously used number. -/
theorem unchanged_query (ok : f.Admits X ambient)
    {b : Obj} {σ : Hom (E.target ext) b} (solved : X.Models σ ((v).information X))
    {ρ : R} (stays : continuous {Sum.inr ρ} r)
    {q : Z × Tm f.spec.locals} (member : q ∈ f.spec.unmatched)
    (zone : (r.last.held ρ).zone = q.1) :
    Rejects codes X (r.last.held ρ) (X.comp σ (E.weaken ext)) (X.act σ (X.act ω q.2)) := by
  obtain ⟨τ,solution,rows,pat⟩ :=
    restrict_solution f r live ext ω made newRules ok solved
  have held : ρ ∈ s.rules :=
    Finset.inr_mem_disjSum.mp (((continuous_iff ..).mp stays).1 (Finset.mem_singleton_self _))
  have before := (query_iff (X := X) f q).mp ((ok.2.2.2 b τ solution).2.1 q member)
  rw [(carried_rule r stays).2] at zone ⊢
  have mentioned : q.2 ∈ f.spec.terms := by
    simp [Spec.terms,List.mem_map.mpr ⟨q,member,rfl⟩]
  refine rejects_carried _ (before ρ held zone) (pat _ mentioned) ?_
  intro a ha
  have h := rows _ (.inr ⟨ρ,held,ha⟩)
  erw [X.act_comp τ (E.weaken f.ext),X.act_comp σ (E.weaken ext)]
  exact h

#print axioms unchanged_query

/-- The changes permitted by the observations, at one new solution. -/
def PreservesQueries {b : Obj} (σ : Hom (E.target ext) b) : Prop :=
  Firing.Changes (f.spec.body.checks.map (Check.map (X.act ω)))
    (f.spec.collect.map (X.act ω))
    (matchesAt X σ (fun o => X.act (E.weaken ext) (X.act r.toLast (s.label o))) s.present)
    (matchesAt X σ (fun o => X.act (E.weaken ext) (r.last.label o)) r.last.present) ∧
  ∀ q ∈ f.spec.unmatched, ∀ ρ ∈ r.last.rules, ¬continuous {Sum.inr ρ} r →
    (r.last.held ρ).zone = q.1 →
    Rejects codes X (r.last.held ρ) (X.comp σ (E.weaken ext)) (X.act σ (X.act ω q.2))

/-- Denotation of code can inspect syntax. Publication can additionally
inspect the whole information store in the new frame. -/
def CodeChecks {b : Obj} (σ : Hom (E.target ext) b) : Prop :=
  (∀ x ∈ f.spec.installs.zip f.installed,
    codes.denotes b (X.act σ (X.act ω x.1.term)) x.2) ∧
  (∀ x ∈ f.spec.removes.zip f.removedRules,
    codes.denotes b (X.act σ (X.act ω x.1.2)) (r.last.held x.2).code) ∧
  ∀ x ∈ f.spec.publishes.zip f.published,
    codes.close (E.target ext) ((v).information X) (X.act ω x.1.1) = some x.2

private theorem reading_iff {b : Obj} (σ : Hom (E.target ext) b) :
    (v).Holds X σ ↔
    Firing.Observes X σ (f.spec.body.checks.map (Check.map (X.act ω)))
      (f.spec.collect.map (X.act ω)) f.seen
      (fun o => X.act (E.weaken ext) (r.last.label o)) r.last.present ∧
    (∀ q ∈ f.spec.unmatched, ∀ ρ ∈ r.last.rules, (r.last.held ρ).zone = q.1 →
      Rejects codes X (r.last.held ρ) (X.comp σ (E.weaken ext)) (X.act σ (X.act ω q.2))) ∧
    f.CodeChecks r live ext ω made newRules σ := by
  let check := fun (sp : Spec Tm C Z) (u : Hom sp.locals (E.target ext)) =>
    Firing.Observes X σ (sp.body.checks.map (Check.map (X.act u)))
      (sp.collect.map (X.act u)) f.seen
      (fun o => X.act (E.weaken ext) (r.last.label o)) r.last.present ∧
    (∀ q ∈ sp.unmatched, ∀ ρ ∈ r.last.rules, (r.last.held ρ).zone = q.1 →
      Rejects codes X (r.last.held ρ) (X.comp σ (E.weaken ext)) (X.act σ (X.act u q.2))) ∧
    (∀ x ∈ sp.installs.zip f.installed, codes.denotes b (X.act σ (X.act u x.1.term)) x.2) ∧
    (∀ x ∈ sp.removes.zip f.removedRules,
      codes.denotes b (X.act σ (X.act u x.1.2)) (r.last.held x.2).code) ∧
    ∀ x ∈ sp.publishes.zip f.published,
      codes.close (E.target ext) ((v).information X) (X.act u x.1.1) = some x.2
  refine Iff.trans ?_ (recast_iff (congrArg codes.unfold (f.use_carried r live).1) ω check)
  exact and_congr_right' (and_congr_left' (forall_congr' fun q =>
    forall_congr' fun _ => query_iff (X := X) (σ := σ) v q))

theorem observations_iff (ok : f.Admits X ambient) {b : Obj} {σ : Hom (E.target ext) b}
    (solved : X.Models σ ((v).information X)) :
    (v).Holds X σ ↔ f.PreservesQueries r ext ω σ ∧ f.CodeChecks r live ext ω made newRules σ := by
  obtain ⟨τ,solution,rows,pat⟩ :=
    restrict_solution f r live ext ω made newRules ok solved
  have observed := Firing.observes_of_agreement (X := X) (s := s.toState) (σ := σ)
    f.base ω (fun o => X.act (E.weaken ext) (X.act r.toLast (s.label o)))
    (ok.2.2.2 _ τ solution).1 (fun o ho => rows _ (.inl (.inr (.inr ⟨o,ho,rfl⟩))))
    (fun p hp => pat p (List.mem_append_left _ hp))
  have sz : (f.spec.collect.map (X.act ω)).length = f.seen.length :=
    (List.length_map ..).trans ok.1.2.1.2.2.2.2.2
  have diff := Firing.changes_iff sz observed
    (fun o => X.act (E.weaken ext) (r.last.label o)) r.last.present
  refine (reading_iff f r live ext ω made newRules σ).trans ?_
  constructor
  · rintro ⟨obs,absent,den⟩
    exact ⟨⟨diff.mp obs,fun q h ρ m _ => absent q h ρ m⟩,den⟩
  · rintro ⟨⟨change,added⟩,den⟩
    refine ⟨diff.mpr change,?_,den⟩
    intro q h ρ m z
    by_cases keep : continuous {Sum.inr ρ} r
    · exact unchanged_query f r live ext ω made newRules ok solved keep h z
    · exact added q h ρ m keep z

#print axioms observations_iff

/-- Re-admission in the actual held-rule step. A retry supplies its
own fresh output names. At each new solution only the row differences,
new possible receivers, and the code-specific observations remain. -/
theorem retry_iff (ok : f.Admits X ambient)
    (fresh : (v).Fresh X) (distinct : made.Nodup)
    (len : made.length = f.selection.made.length) (new : Disjoint made.toFinset r.last.present)
    (apart : newRules.Nodup) (size : newRules.length = f.madeRules.length)
    (unused : ∀ ρ ∈ newRules, ρ ∉ r.last.rules) :
    (rstep X O R E codes ambient).Admits (s := r.last) v ↔ X.Solvable ((v).information X) ∧
      X.Entails ((v).information X) (fun _ σ =>
        f.PreservesQueries r ext ω σ ∧ f.CodeChecks r live ext ω made newRules σ) := by
  have shapes := f.retry_shapes r live ext ω made newRules ok fresh distinct len apart size unused
  have enabled := f.retry_enabled r live ext ω made newRules ok new
  change (v).Admits X ambient ↔ _
  rw [Admits,and_iff_right shapes,and_iff_right enabled]
  refine and_congr_right' (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun sol => ?_)
  exact f.observations_iff r live ext ω made newRules ok sol

/-- Extensional code denotations need no repeated check for install
or removal. A publication still refers to the current information. -/
theorem code_checks_iff (ok : f.Admits X ambient)
    (respects : ∀ (b : Obj) (p q : Tm b), X.E p q →
      ∀ c, codes.denotes b p c → codes.denotes b q c)
    {b : Obj} {σ : Hom (E.target ext) b} (solved : X.Models σ ((v).information X)) :
    f.CodeChecks r live ext ω made newRules σ ↔
      ∀ x ∈ f.spec.publishes.zip f.published,
        codes.close (E.target ext) ((v).information X) (X.act ω x.1.1) = some x.2 := by
  refine ⟨fun h => h.2.2,fun pub => ?_⟩
  obtain ⟨τ,solution,_,pat⟩ := f.restrict_solution r live ext ω made newRules ok solved
  obtain ⟨_,_,install,remove,_⟩ := ok.2.2.2 _ τ solution
  refine ⟨?_,?_,pub⟩
  · intro x hx
    have mem : x.1.term ∈ f.spec.terms := by
      simp [Spec.terms,List.mem_map.mpr ⟨x.1,(List.of_mem_zip hx).1,rfl⟩]
    exact respects b _ _ (pat _ mem) _ (install x hx)
  · intro x hx
    have mem : x.1.2 ∈ f.spec.terms := by
      simp [Spec.terms,List.mem_map.mpr ⟨x.1,(List.of_mem_zip hx).1,rfl⟩]
    rw [(rule_carried f r live (.inl (List.of_mem_zip hx).2)).2]
    exact respects b _ _ (pat _ mem) _ (remove x hx)

#print axioms retry_iff
#print axioms code_checks_iff

end RFiring

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences.ReplayExamples

open Interface.Step.Run (continuous)

open Mettapedia.Logic.LP
open Examples (X Tm E c x shift)
open _root_.Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Controls
  (atoms)
open Equations

/-- Installing an equation preserves both the caller and its input.
It changes the absence observation without violating consistency. -/
def installed : (tracked X ℕ ℕ E Equations.codes (∅ : Set Code)).toStep.Run bare :=
  .cons addFiring ((tracked_iff addFiring).mpr add_admitted) (.nil _)

theorem caller_stays : continuous unmatchedFiring.inputs installed := by
  simp only [installed,continuous]
  decide +kernel

theorem addition_breaks :
    let again := unmatchedFiring.retry installed caller_stays PUnit.unit shift [9] []
    X.Solvable (again.information X) ∧
      ¬unmatchedFiring.PreservesQueries installed PUnit.unit shift
        (b := PUnit.unit) (fun _ => c 7) ∧ ¬again.Admits X (∅ : Set Code) := by
  intro again
  refine ⟨?_,?_,unmatched_refused⟩
  · change X.Solvable (unmatchedAfter.information X)
    rw [unmatchedAfter_information]
    refine ⟨PUnit.unit,fun _ => c 7,fun e h => ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> rfl
  · intro test
    have new : ¬continuous {Sum.inr 2} installed := by
      simp only [installed,continuous]
      decide +kernel
    exact test.2 (true,x) (List.mem_singleton_self _) 2 extended_mem_rules new rfl
      (c 7) (List.mem_singleton_self _) (Subst.id atoms) (fun _ h => absurd h List.not_mem_nil) rfl

/-- In the opposite order, reading the call creates a result but
leaves the request to install the equation available. -/
def answered : (tracked X ℕ ℕ E Equations.codes (∅ : Set Code)).toStep.Run bare :=
  .cons unmatchedFiring ((tracked_iff unmatchedFiring).mpr unmatched_admitted) (.nil _)

theorem installer_stays : continuous addFiring.inputs answered := by
  simp only [answered,continuous]
  decide +kernel

def later := addFiring.retry answered installer_stays PUnit.unit (Subst.id atoms) [] [5]

theorem later_fresh : later.Fresh X := by
  intro b g h
  refine ⟨g,?_,?_⟩
  · intro t _
    change X.E (X.act g (X.act (X.id PUnit.unit) t)) (X.act g t)
    rw [X.act_id]
    exact (X.equivalence _).refl _
  · intro t ht
    have inside : t ∈ addSpec.terms := ht
    simp [addSpec,Spec.terms,Spec.toRule,Rule.terms] at inside
    subst inside
    rfl

theorem install_after_answer : later.Admits X (∅ : Set Code) := by
  refine (RFiring.retry_iff addFiring answered installer_stays PUnit.unit (Subst.id atoms) [] [5]
    add_admitted later_fresh List.nodup_nil rfl (by decide +kernel)
    (List.nodup_singleton _) rfl (by decide +kernel)).mpr ?_
  constructor
  · change X.Solvable [(.var 1,c 7),(c 60,c 60)]
    refine ⟨PUnit.unit,fun _ => c 7,fun e h => ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> rfl
  · intro b σ _
    exact ⟨⟨⟨fun _ h => absurd h List.not_mem_nil,fun _ h => absurd h List.not_mem_nil,fun _ _ h => absurd h List.not_mem_nil,
              fun _ h => absurd h List.not_mem_nil⟩,fun _ h => absurd h List.not_mem_nil⟩,
      fun _ h => absurd h List.not_mem_nil,fun _ h => absurd h List.not_mem_nil,fun _ h => absurd h List.not_mem_nil⟩

#print axioms addition_breaks
#print axioms install_after_answer

/-- Reopen the watcher's parameter at 2 in place of 1, and choose 8
for the new output. Its argument still refers to variable 0. -/
def waitState : (tracked X ℕ ℕ E Closure.codes (∅ : Set Unit)).toStep.Run
    (Closure.closing [(x,c 5)]) := .nil _

def offset : Subst atoms := fun i => .var (i + 2)

def watcher := Closure.watchFiring [(x,c 5)]

theorem watch_live : continuous watcher.inputs waitState := by
  simp only [waitState,continuous]
  decide +kernel

def reopened := watcher.retry waitState watch_live PUnit.unit offset [8] []

theorem fresh_watch : reopened.Fresh X := by
  intro b g h
  refine ⟨fun i => if i = 2 then h 0 else g i,?_,?_⟩
  · rintro a ((member | member | ⟨o,_,rfl⟩) | ⟨ρ,_,member⟩)
    · have h' : a ∈ [x] := member
      obtain rfl := List.mem_singleton.mp h'
      rfl
    · have h' : a ∈ [c 5] := member
      obtain rfl := List.mem_singleton.mp h'
      rfl
    · rfl
    · have h' : a ∈ [x] := member
      obtain rfl := List.mem_singleton.mp h'
      rfl
  · intro a ha
    have mem : a ∈ Closure.watch.terms := ha
    simp [Closure.watch,Spec.terms,Rule.terms,checkTerms] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem closure_replay :
    reopened.env X = [(.var 2,x)] ∧ reopened.Admits X (∅ : Set Unit) ∧
      ¬(Closure.watchFiring []).Admits X (∅ : Set Unit) := by
  refine ⟨rfl,?_,Closure.unbound_refused⟩
  refine (RFiring.retry_iff watcher waitState watch_live PUnit.unit offset [8] []
    Closure.bound_admitted fresh_watch (List.nodup_singleton _) rfl (by decide +kernel)
    List.nodup_nil rfl (fun _ m => absurd m List.not_mem_nil)).mpr ?_
  constructor
  · change X.Solvable [(x,c 5),(c 1,c 1),(.var 2,x)]
    refine ⟨PUnit.unit,fun _ => c 5,fun e h => ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl
  · intro b σ _
    have checks : (watcher.spec.body.checks.map (Check.map (X.act (b := E.target (a := waitState.last.frame) PUnit.unit) offset))) =
        [Check.equal (Term.var 2 : Term atoms) (c 5)] := rfl
    refine ⟨⟨?_,fun _ h => absurd h List.not_mem_nil⟩,
      fun _ h => absurd h List.not_mem_nil,fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩
    rw [checks]
    exact ⟨by simp,by simp,by simp,fun _ h => absurd h List.not_mem_nil⟩

#print axioms closure_replay

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences.ReplayExamples
