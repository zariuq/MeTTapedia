module

public import Mettapedia.GSLT.Compilation.Correctness.FrameNames
public import Mettapedia.GSLT.Compilation.Correctness.RequestInputs

/-!
# Free names in the result of a rule

Every output is assembled by one traversal. A collection rest can
splice several values into that traversal. Renaming commutes with the
assembly, including substitutions performed along the way.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FreeNames

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Mettapedia.GSLT.LanguageDef.Pattern (renameFVars)
open Substitution (freeVars)
open ScopedPatterns (Template Annotate Writer build buildList lowerAt)
open ScopedPremiseCorrespondence

variable (σ : Equiv.Perm String)

variable {α : Type}

def pieces (p : List Pattern × Option String) := (p.1.map (renameFVars σ),p.2)

structure Writes (atSlot : Annotate α) (a b : Writer α) : Prop where
  value : ∀ x path d, σ x = x →
    b.value (atSlot x path d) = (a.value (atSlot x path d)).map (renameFVars σ)
  rest : ∀ x path d k,
    b.rest k (atSlot x path d) = (a.rest k (atSlot x path d)).map (pieces σ)

variable {σ} {atSlot : Annotate α} {a b : Writer α}

theorem Writes.suffix (h : Writes σ atSlot a b) (path : List Nat) (d : Nat) (k : CollType)
    (tail : Option String) :
    b.suffix k (tail.map fun x => atSlot x path d) =
      (a.suffix k (tail.map fun x => atSlot x path d)).map (pieces σ) := by
  cases tail with
  | none => rfl
  | some x => exact h.rest ..

mutual
theorem Writes.form (h : Writes σ atSlot a b) (path : List Nat) (d : Nat) :
    ∀ t, Fixes σ (freeVars t) → build b (lowerAt atSlot path d t) =
       (build a (lowerAt atSlot path d t)).map (renameFVars σ)
  | .fvar x, ok => by
    rw [freeVars] at ok
    exact h.value _ _ _ (ok x List.mem_cons_self)
  | .bvar _, _ => by simp [lowerAt,build,renameFVars]
  | .apply op args, ok => by
    rw [freeVars] at ok
    simp only [lowerAt,build,h.forms _ _ _ args ok,Option.map_map,Function.comp_def,renameFVars]
  | .lambda _ t, ok | .multiLambda _ _ t, ok => by
    rw [freeVars] at ok
    simp only [lowerAt,build,h.form _ _ t ok,Option.map_map,Function.comp_def,renameFVars]
  | .subst u v, ok => by
    rw [freeVars] at ok
    simp only [lowerAt,build,h.form _ _ u ok.append.1,h.form _ _ v ok.append.2,
      Option.bind_eq_bind,Option.bind_map,Option.map_bind,Function.comp_def,Option.pure_def,Option.map_some,openAt]
  | .collection k ts rest, ok => by
    rw [freeVars] at ok
    simp only [lowerAt,build,h.forms _ _ _ ts ok,h.suffix,Option.bind_eq_bind,
      Option.bind_map,Option.map_bind,Function.comp_def,Option.pure_def,Option.map_some,renameFVars,pieces,List.map_append]
termination_by structural t => t

theorem Writes.forms (h : Writes σ atSlot a b) (path : List Nat) (d i : Nat) :
    ∀ ts : List Pattern, Fixes σ (ts.flatMap freeVars) → buildList b (ScopedPatterns.lowerList atSlot path d i ts) =
       (buildList a (ScopedPatterns.lowerList atSlot path d i ts)).map (List.map (renameFVars σ))
  | [], _ => rfl
  | t :: ts, ok => by
    rw [List.flatMap_cons] at ok
    simp only [ScopedPatterns.lowerList,buildList,h.form _ _ t ok.append.1,h.forms _ _ _ ts ok.append.2,
      Option.bind_map,Option.map_bind,Option.map_map,Function.comp_def,List.map_cons]
termination_by structural ts => ts
end

open ScopedPatterns (useBindings Port Capture moved useValues Application application)

theorem elements {op op' : Capture} (h : ∀ v, op'.read (renameFVars σ v) = (op.read v).map (renameFVars σ))
    (ts : List Pattern) :
    (ts.map (renameFVars σ)).mapM op'.read = (ts.mapM op.read).map (List.map (renameFVars σ)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons,List.mapM_cons,List.mapM_cons,ih,h]
    simp only [Option.bind_eq_bind,Option.bind_map,Option.map_bind,
      Function.comp_def,Option.pure_def,Option.map_some,List.map_cons]

theorem stored {op op' : Capture} (h : ∀ v, op'.read (renameFVars σ v) = (op.read v).map (renameFVars σ))
    (bs : Bindings) (x : String) :
    (σ x = x → (useBindings (values σ bs)).value ⟨x,op'⟩ =
      ((useBindings bs).value ⟨x,op⟩).map (renameFVars σ)) ∧
    ∀ k, (useBindings (values σ bs)).rest k ⟨x,op'⟩ =
      ((useBindings bs).rest k ⟨x,op⟩).map (pieces σ) := by
  simp only [useBindings,find]
  cases bs.find? (·.1 == x) with
  | none =>
    refine ⟨fun fixed => ?_,fun _ => rfl⟩
    simp only [Option.map_none,Option.map_some,renameFVars,fixed]
  | some p =>
    obtain ⟨_,v⟩ := p
    refine ⟨fun _ => h v,fun k => ?_⟩
    cases v <;> simp only [Option.map_some,entry,renameFVars] <;> try rfl
    rename_i xs rest
    cases rest <;> try rfl
    dsimp only
    split
    · simp only [elements h xs,Option.map_map,Function.comp_def,pieces]
    · rfl

variable (σ)

theorem writesMoved (s : Pattern) (bs : Bindings) :
    Writes σ (moved s) (useBindings bs) (useBindings (values σ bs)) := by
  have act (x : String) (path : List Nat) (d : Nat) (v : Pattern) :
      (moved s x path d).action.read (renameFVars σ v) =
        ((moved s x path d).action.read v).map (renameFVars σ) := by
    simp only [moved]
    cases captureDepth x 0 s with
    | none => rfl
    | some => rw [ScopedPatterns.displacement_act,move]
  exact ⟨fun x path d => (stored (act x path d) bs x).1,
    fun x path d => (stored (act x path d) bs x).2⟩

theorem writesFrame (f : Frame) (port : Nat) (bs : Bindings) :
    Writes σ (ScopedPatterns.sendAt f port) (ScopedPatterns.supply bs)
      (ScopedPatterns.supply (values σ bs)) := by
  have act (x : String) (path : List Nat) (d : Nat) (v : Pattern) :
      ((ScopedPatterns.sendAt f port x path d).2.ready (values σ bs)).read (renameFVars σ v) =
        (((ScopedPatterns.sendAt f port x path d).2.ready bs).read v).map (renameFVars σ) := by
    simp only [ScopedPatterns.sendAt,ScopedPatterns.ready_exact,ScopedPatterns.action_exact,use]
  exact ⟨fun x path d => (stored (act x path d) bs x).1,
    fun x path d => (stored (act x path d) bs x).2⟩


/-- Binding an operand after applying the free-name action has exactly
the effect of renaming the original binding. -/
theorem writesResult {u v : α → Option Pattern} (slot : Annotate α)
    (act : ∀ x path d, v (slot x path d) = (u (slot x path d)).map (renameFVars σ)) :
    Writes σ slot (useValues u) (useValues v) := by
  refine ⟨fun x path d _ => act x path d,?_⟩
  intro x path d k
  simp only [useValues,act]
  cases u (slot x path d) with
  | none => rfl
  | some t =>
    cases t <;> simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,renameFVars] <;> try rfl
    rename_i rest
    cases rest <;> try rfl
    dsimp only
    split <;> rfl

theorem writesConclusion (f : Frame) (bs : Bindings) :
    Writes σ (ScopedPatterns.produceAt f) (useValues (ScopedPatterns.readFinal bs))
      (useValues (ScopedPatterns.readFinal (values σ bs))) := by
  apply writesResult
  intro x p d
  simp only [ScopedPatterns.readFinal_exact,Frame.conclusion,lookup,Option.bind_eq_bind,Option.map_bind,
    Option.bind_map,Function.comp_def,use]

theorem closes (op : Application) (ambient : Nat) (v : Pattern) :
    op.close ambient (renameFVars σ v) = (op.close ambient v).map (contextual σ) := by
  simp only [Application.close,reach]
  split
  · simp only [Option.bind_eq_bind,Option.map_bind,recover_at,Option.bind_map,
      Function.comp_def,Option.pure_def,Option.map_some]
    rfl
  · rfl

theorem support (table : List (String × Nat)) (bs : Bindings) :
    ScopedPatterns.support table (values σ bs) = ScopedPatterns.support table bs := by
  induction bs with
  | nil => rfl
  | cons p tail ih =>
    unfold ScopedPatterns.support values at *
    rw [List.map_cons,List.foldr_cons,List.foldr_cons,ih]
    simp only [entry,reach]

variable {σ}

theorem resolves (op : Application) (bs : Bindings) (ambient : Nat)
    (static : ∀ args, op.arguments = some args → args.map (renameFVars σ) = args) :
    op.resolve ambient (values σ bs) = (op.resolve ambient bs).map (renameFVars σ) := by
  simp only [Application.resolve,find,Option.bind_eq_bind,Option.bind_map,Option.map_bind,
    Function.comp_def,entry,closes,Option.bind_assoc]
  apply congrArg
  funext x
  apply congrArg
  funext v
  cases h : op.arguments with
  | none => rfl
  | some args =>
    have law := instantiate σ v ambient op.target args
    rw [static args h] at law
    exact law

theorem Fixes.writesApplications {spec : RuleBindingSpec} (ok : Fixes σ (spelling spec))
    (r : RewriteRule) (sites : Pattern) (bs : Bindings) (k : Nat) :
    Writes σ (application r spec sites) (ScopedPatterns.useApplications k bs)
      (ScopedPatterns.useApplications k (values σ bs)) := by
  apply writesResult
  intro x p d
  exact resolves _ _ _ (fun _ m => ok.occurrence m)

theorem Fixes.instantiate {p : Pattern} (ok : Fixes σ (freeVars p)) (f : Frame)
    (port : Nat) (bs : Bindings) (path : List Nat) (d : Nat) :
    f.instantiate port (values σ bs) path d p =
      (f.instantiate port bs path d p).map (renameFVars σ) := by
  rw [← ScopedPatterns.build_at,← ScopedPatterns.build_at]
  exact (writesFrame σ f port bs).form path d p ok

theorem Fixes.request {p : Pattern} (ok : Fixes σ (freeVars p)) (f : Frame)
    (bs : Bindings) (d : Nat) :
    Inputs.schematic.send f (values σ bs) d p =
      (Inputs.schematic.send f bs d p).map (renameFVars σ) := by
  simp only [Inputs.send]
  split
  · rw [← ScopedPatterns.build_moved f.sites _ [] d p,← ScopedPatterns.build_moved f.sites bs [] d p]
    exact (writesMoved σ f.sites bs).form [] d p ok
  · exact ok.instantiate ..

theorem Fixes.ask {p : Pattern} (ok : Fixes σ (freeVars p)) (f : Frame)
    (bs : Bindings) (d : Nat) (final : Bindings) :
    Inputs.schematic.request? f (values σ bs) d p (values σ final) =
      (Inputs.schematic.request? f bs d p final).map (renameFVars σ) := by
  simp only [Inputs.request?,enter,Option.bind_eq_bind,Option.map_bind,Option.bind_map,
    Function.comp_def,ok.request]

/-- Every result mode uses the original binding specification, including
higher-order arguments computed from earlier replies. -/
theorem reduct (r : RewriteRule) (bs : Bindings) (spec : Fixes σ (specNames r))
    (ok : Fixes σ (freeVars r.right)) :
    ruleReduct? r (values σ bs) .schematic =
      (ruleReduct? r bs .schematic).map (renameFVars σ) := by
  rw [← RequestInputs.emit_result,← RequestInputs.emit_result]
  cases b : r.bindings with
  | none =>
    simp only [RequestInputs.result,b,ScopedPatterns.emit]
    exact (writesMoved σ _ bs).form _ _ _ ok
  | some decl =>
    have h : Fixes σ (spelling decl) := by simpa [specNames,b] using spec
    by_cases decide : computedResult r decl = true
    · simp only [RequestInputs.result,b,decide,ite_true,ScopedPatterns.emit]
      exact (writesConclusion σ _ bs).form _ _ _ ok
    · simp only [RequestInputs.result,b,ite_eq_right decide,ScopedPatterns.emit,support]
      exact (h.writesApplications r _ bs _).form _ _ _ ok

#print axioms reduct

end Mettapedia.GSLT.Compilation.Correctness.FreeNames
