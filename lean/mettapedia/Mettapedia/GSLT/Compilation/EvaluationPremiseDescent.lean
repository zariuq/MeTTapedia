module

public import Mettapedia.GSLT.Compilation.EvaluationPremiseMachine

/-! # A finite proof-depth bound for the compiled premise machine

A successful root match reconstructs its input even after later joins extend
the bindings. Consequently every recursive question issued by the admitted
instructions has smaller constructor height. Once the source height has been
reached, more search depth cannot change the ordered proof word.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationPremiseMachine
open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec ReferenceStep GeneralFirstOrderProjection
open Substitution (freeVars)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight sourceListHeight)

private theorem child_height {child : Pattern} {xs : List Pattern} (mem : child ∈ xs) :
    sourceHeight child ≤ sourceListHeight xs := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact Nat.le_max_left ..
    · exact (ih rest).trans (Nat.le_max_right ..)

private theorem capture_height (b : Bindings) {p : Pattern} (shape : FirstOrder p)
    (x : String) (used : x ∈ freeVars p) : sourceHeight (applyBindings b (.fvar x)) ≤ sourceHeight (applyBindings b p) := by
  induction p using Pattern.inductionOn with
  | hfvar y =>
    obtain rfl : x = y := by simpa [freeVars] using used
    rfl
  | happly c args ih =>
    have children : ∀ a ∈ args, FirstOrder a := by cases shape with | constructor _ _ children => exact children
    obtain ⟨a,member,inVar⟩ := List.mem_flatMap.mp (show x ∈ args.flatMap freeVars from by simpa only [freeVars] using used)
    have sub := ih a member (children a member) inVar
    conv_rhs => rw [applyBindings,sourceHeight]
    exact sub.trans (Nat.le_succ_of_le (child_height (List.mem_map.mpr ⟨a,member,rfl⟩)))
  | hbvar | hlambda | hmultiLambda | hsubst | hcollection => cases shape

private theorem captured_below {r : RewriteRule} {qs : List Request} {s : Pattern} {b after_ : Bindings}
    (checked : descending r qs = true) (matched : b ∈ matchRule r s) (extend_ : BindingsExtends b after_) :
    ∀ q ∈ qs, sourceHeight (applyBindings after_ (.fvar q.input)) < sourceHeight s := by
  simp only [descending,Bool.and_eq_true] at checked
  obtain ⟨⟨⟨root,fo⟩,left⟩,all_⟩ := checked
  have shape := checkFirstOrder_sound fo
  rw [matchRule_eq_matchPattern left] at matched
  have same := matchRel_correct_of_extends (matchPattern_sound matched) shape.isMatchCorrect extend_
  intro q hq
  have used := List.contains_iff_mem.mp (List.all_eq_true.mp all_ q hq)
  rw [←same]
  cases head : r.left with
  | apply c args =>
    rw [head] at used shape
    have children : ∀ a ∈ args, FirstOrder a := by cases shape with | constructor _ _ children => exact children
    obtain ⟨a,member,inVar⟩ := List.mem_flatMap.mp (show q.input ∈ args.flatMap freeVars from by simpa only [freeVars] using used)
    have sub := capture_height after_ (children a member) q.input inVar
    conv_rhs => rw [applyBindings,sourceHeight]
    exact Nat.lt_succ_of_le (sub.trans (child_height (List.mem_map.mpr ⟨a,member,rfl⟩)))
  | _ => simp [head] at root

private theorem next_extends {call : Pattern → Answers} {b : Bindings} {q : Request} {w : Witness} {after_ : Bindings}
    (hit : (w,after_) ∈ replies call b q) : BindingsExtends b after_ := by
  obtain ⟨_,_,reply⟩ := List.mem_flatMap.mp hit
  obtain ⟨matched,_,combined⟩ := List.mem_filterMap.mp reply
  obtain ⟨newEnv,merged,same⟩ := Option.map_eq_some_iff.mp combined
  have eq := congrArg Prod.snd same
  cases eq
  exact fun _ _ prev => mergeBindings_subsumed_left merged prev

private theorem resume_agrees {initial : Bindings} {s : Pattern} {f g : Pattern → Answers}
    (same : ∀ t, sourceHeight t < sourceHeight s → f t = g t) (qs : List Request) (b : Bindings)
    (extends_ : BindingsExtends initial b)
    (shrink : ∀ b' : Bindings, BindingsExtends initial b' → ∀ q ∈ qs,
      sourceHeight (applyBindings b' (.fvar q.input)) < sourceHeight s) : resume f b qs = resume g b qs := by
  induction qs generalizing b with
  | nil => rfl
  | cons q qs ih =>
    have next : replies f b q = replies g b q := by
      unfold replies; rw [same _ (shrink b extends_ q List.mem_cons_self)]
    simp only [resume,next]
    apply List.flatMap_congr
    rintro ⟨w,env⟩ used
    have ext := next_extends used
    rw [ih env (fun x v h => ext x v (extends_ x v h))
      (fun b' sup p mem => shrink b' sup p (List.mem_cons_of_mem _ mem))]

private theorem scan_agrees (l : LanguageDef.Source) (f g : Pattern → Answers) (s : Pattern)
    (same : ∀ t, sourceHeight t < sourceHeight s → f t = g t) :
    scan (table l) f s = scan (table l) g s := by
  unfold scan table
  apply List.flatMap_congr
  intro i _
  rw [List.getElem?_map]
  cases here : l.rewrites[i]? with
  | none => rfl
  | some r =>
    cases ok : requests? r with
    | none => simp [row?,ok]
    | some qs =>
      simp only [row?,ok,Option.map_some,Option.join_some,Clause.fire]
      apply List.flatMap_congr
      intro b matched
      rcases (request_fields ok).2 with rfl | check
      · rfl
      · rw [resume_agrees same qs b (initial := b) (fun _ _ h => h)
          (fun b' ext => captured_below check matched ext)]

private theorem positive (s : Pattern) : 0 < sourceHeight s := by cases s <;> simp [sourceHeight]

theorem stable (l : LanguageDef.Source) (n m : Nat) (s : Pattern) (first : sourceHeight s ≤ n)
    (second : sourceHeight s ≤ m) : runAt (table l) n s = runAt (table l) m s := by
  induction n generalizing s m with
  | zero => have := positive s; omega
  | succ n ih =>
    cases m with
    | zero => have := positive s; omega
    | succ m =>
      simp only [runAt]
      exact scan_agrees l _ _ s (fun t smaller => ih m t (by omega) (by omega))

theorem run_word (l : LanguageDef.Source) (env : Engine.RelationEnv) (good : Admitted l) (s : Pattern)
    (fuel : Nat) (enough : sourceHeight s ≤ fuel) : run (table l) s = stepsAt env l fuel s :=
  (stable l _ fuel s (Nat.le_refl _) enough).trans (runAt_eq l env good fuel s)

/-- The selected source ordinal agrees at the individual firing boundary.
The child service can use its own exact budget at every request. -/
theorem clause_word (l : LanguageDef.Source) (env : Engine.RelationEnv) (good : Admitted l) (r : RewriteRule)
    (qs : List Request) (ok : requests? r = some qs) (i : Nat) (s : Pattern) :
    (Clause.mk r qs).fire i (run (table l)) s =
      (matchRule r s).flatMap fun initial =>
        (premisesAtUsing env l (stepsAt env l (sourceHeight s - 1)) (captureSites r) initial r.premises).filterMap fun entry =>
          (ruleReduct? r entry.2).map fun t => (.rule i initial entry.1,t) := by
  unfold Clause.fire
  apply List.flatMap_congr
  intro b matched
  have same := fun t (small : sourceHeight t < sourceHeight s) => run_word l env good t (sourceHeight s - 1) (by omega)
  have ex : resume (run (table l)) b qs = resume (stepsAt env l (sourceHeight s - 1)) b qs := by
    rcases (request_fields ok).2 with rfl | checked
    · rfl
    · exact resume_agrees same qs b (initial := b) (fun _ _ h => h) (fun _ ext => captured_below checked matched ext)
  simp only [ex,resume_eq l env (captureSites r),(request_fields ok).1]

/-- Every returned witness is valid and every finite reference derivation
appears. Two witnesses with the same target remain distinct list occurrences. -/
theorem run_iff (l : LanguageDef.Source) (env : Engine.RelationEnv) (good : Admitted l) (s t : Pattern) (w : Witness) :
    (w,t) ∈ run (table l) s ↔ Fixed.StepValid env l s w t := by
  let fuel := max (sourceHeight s) w.depth
  rw [run_word l env good s fuel (Nat.le_max_left ..)]
  exact ⟨fun h => stepValid_of_mem_stepsAt env l h, fun h => mem_stepsAt_of_stepValid env l h (Nat.le_max_right ..)⟩

end Mettapedia.GSLT.Compilation.EvaluationPremiseMachine
