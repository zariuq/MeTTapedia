module

public import Mettapedia.GSLT.Compilation.EvaluationNonlinearPattern
public import Mettapedia.OSLF.MeTTaIL.CanonicalCongruence
public import Mettapedia.GSLT.Compilation.EvaluationPremiseDescent
import all Mettapedia.GSLT.Compilation.EvaluationPremiseDescent
public import Mettapedia.GSLT.LanguageDef.CostCanonicalSection
public import Mettapedia.GSLT.Compilation.Uniform.OrderedMatching

/-! # One simultaneous join for the raw premises of a constructor rule

All reads in a physical clause share one substitution. The source matcher
instead extends bindings after each ordered child proof. These give exactly
the same support when questions are captured by the input and result
variables are supplied by the input or the premise targets.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises
open Mettapedia.OSLF.MeTTaIL Syntax Match MatchSpec ReferenceStep GeneralFirstOrderProjection
open Mettapedia.OSLF.Framework.PredFiniteSufficient
open Substitution (freeVars)
open EvaluationPremiseMachine (Request Clause Answers resume replies)
open Uniform.OrderedMatching (Covers covers_extends lookup_of_extends lookup_of_valued)
open LinearRootPatterns (shape)

abbrev Relation_ := Pattern → Pattern → Prop

private theorem names_eq {p : Pattern} (fo : FirstOrder p) : freeVars p = p.freeFvarNames := by
  induction p using Pattern.inductionOn with
  | hfvar x => simp [freeVars,Pattern.freeFvarNames]
  | happly c ps ih =>
    cases fo with
    | constructor _ _ children =>
      simp only [freeVars,Pattern.freeFvarNames,Pattern.freeFvarNamesList_eq_flatMap]
      exact List.flatMap_congr (fun a h => ih a h (children a h))
  | hbvar | hlambda | hmultiLambda | hsubst | hcollection => cases fo

private theorem covers_match {p t b} (fo : FirstOrder p) (hit : b ∈ matchPattern p t) : Covers b (freeVars p) := by
  rw [names_eq fo]
  exact LanguageDef.matchRel_coversPattern (matchPattern_sound hit)

private theorem extends_trans {a b c : Bindings} (h : BindingsExtends a b) (k : BindingsExtends b c) :
    BindingsExtends a c := fun x v found => k x v (h x v found)

def inputs (qs : List Request) := qs.map Request.input
def outputs (qs : List Request) := qs.flatMap (fun q => freeVars q.target)

/-- Ground reads of all the child rows under a common assignment. -/
def Reads (R : Relation_) (b : Bindings) (qs : List Request) :=
  ∀ q ∈ qs, R (lookupOrFvar b q.input) (applyBindings b q.target)

inductive Join (R : Relation_) : Bindings → List Request → Bindings → Prop where
  | nil (b) : Join R b [] b
  | cons {q qs b child matched after_ final} (answer : R (lookupOrFvar b q.input) child)
      (read : matched ∈ matchPattern q.target child) (merge : mergeBindings b matched = some after_)
      (rest : Join R after_ qs final) : Join R b (q::qs) final

def support (call : Pattern → Answers) (s t : Pattern) := ∃ w, (w,t) ∈ call s

theorem join_iff (call : Pattern → Answers) (qs : List Request) (b final : Bindings) :
    Join (support call) b qs final ↔ ∃ word, (word,final) ∈ resume call b qs := by
  induction qs generalizing b with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨[],List.mem_cons_self⟩
    · rintro ⟨w,seen⟩; obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp seen); exact .nil _
  | cons q qs ih =>
    constructor
    · intro h
      cases h with
      | @cons _ _ _ child m after_ _ ans read merge tail =>
        obtain ⟨w,childOk⟩ := ans
        obtain ⟨rest,later⟩ := (ih after_).mp tail
        refine ⟨Witness.premiseStep w child m after_ :: rest,List.mem_flatMap.mpr
          ⟨(.premiseStep w child m after_,after_),?_,List.mem_map.mpr ⟨(rest,final),later,rfl⟩⟩⟩
        exact List.mem_flatMap.mpr ⟨(w,child),childOk,List.mem_filterMap.mpr ⟨m,read,by simp [merge]⟩⟩
    · rintro ⟨w,seen⟩
      obtain ⟨⟨cw,after_⟩,used,z⟩ := List.mem_flatMap.mp seen
      obtain ⟨⟨tail,v⟩,later,eq⟩ := List.mem_map.mp z
      obtain rfl : v = final := (Prod.mk.inj eq).2
      obtain ⟨⟨key,child⟩,childOk,fromReply⟩ := List.mem_flatMap.mp used
      obtain ⟨m,read,joined⟩ := List.mem_filterMap.mp fromReply
      obtain ⟨merged,merge,atRow⟩ := Option.map_eq_some_iff.mp joined
      obtain rfl : merged = after_ := (Prod.mk.inj atRow).2
      exact .cons ⟨key,childOk⟩ read merge ((ih _).mpr ⟨tail,later⟩)

theorem Join.extends_ {R b qs final} (h : Join R b qs final) : BindingsExtends b final := by
  induction h with
  | nil => exact fun _ _ h => h
  | cons _ _ merge _ ih => exact extends_trans (fun _ _ h => mergeBindings_subsumed_left merge h) ih

theorem Join.reads {R b qs final} (h : Join R b qs final) (given : Covers b (inputs qs))
    (shapes : ∀ q ∈ qs, FirstOrder q.target) : Reads R final qs := by
  induction h with
  | nil => simp [Reads]
  | @cons q qs b child m after_ final ans read merge tail ih =>
    have left : BindingsExtends b after_ := fun _ _ h => mergeBindings_subsumed_left merge h
    have right : BindingsExtends m after_ := fun _ _ h => mergeBindings_subsumed_right merge h
    intro query member
    rcases List.mem_cons.mp member with rfl | later
    · have input := lookup_of_extends given (extends_trans left tail.extends_) (List.mem_cons_self (a := query.input))
      have output := matchRel_correct_of_extends (matchPattern_sound read) (shapes _ List.mem_cons_self).isMatchCorrect
        (extends_trans right tail.extends_)
      simpa only [←input,output] using ans
    · exact ih (fun x mem => covers_extends given left x (List.mem_cons_of_mem _ mem))
        (fun z hz => shapes z (List.mem_cons_of_mem _ hz)) query later

private theorem join_of_reads {R : Relation_} (theta : Bindings) (qs : List Request) (b : Bindings) (known : List String)
    (valued : BindingsValued b (lookupOrFvar theta)) (bound : Covers b known)
    (moded : ∀ q ∈ qs, q.input ∈ known) (shapes : ∀ q ∈ qs, FirstOrder q.target) (uses : Reads R theta qs) :
    ∃ final, Join R b qs final ∧ BindingsValued final (lookupOrFvar theta) ∧ Covers final (known ++ outputs qs) := by
  induction qs generalizing b known with
  | nil => exact ⟨b,.nil _,valued,by simpa [outputs] using bound⟩
  | cons q qs ih =>
    have seen := uses q List.mem_cons_self
    have same := lookup_of_valued valued bound (moded q List.mem_cons_self)
    obtain ⟨m,read,mval⟩ := matchPattern_applyBindings_complete (bs := theta) (shapes _ List.mem_cons_self).isMatchCorrect
    obtain ⟨after_,merge,aval⟩ := mergeBindings_some_of_valued b m (lookupOrFvar theta) valued mval
    have keep := covers_extends bound (fun _ _ h => mergeBindings_subsumed_left merge h)
    have add := covers_extends (covers_match (shapes _ List.mem_cons_self) read) (fun _ _ h => mergeBindings_subsumed_right merge h)
    have all_ : Covers after_ (known ++ freeVars q.target) := fun x hx => (List.mem_append.mp hx).elim (keep x) (add x)
    obtain ⟨last,path,lv,lc⟩ := ih after_ _ aval all_
      (fun z hz => List.mem_append_left _ (moded z (List.mem_cons_of_mem _ hz)))
      (fun z hz => shapes z (List.mem_cons_of_mem _ hz)) (fun z hz => uses z (List.mem_cons_of_mem _ hz))
    exact ⟨last,.cons (same ▸ seen) read merge path,lv,by simpa [outputs,List.append_assoc] using lc⟩

structure Arm where
  rule : RewriteRule
  qs : List Request
  requests : EvaluationPremiseMachine.requests? rule = some qs
  firstOrder : FirstOrder rule.left
  head : ∃ c xs, rule.left = .apply c xs
  plain : rule.bindings = none
  capture : leftByCapture rule = true
  resultShape : (shape rule.right).isSome
  resultFO : FirstOrder rule.right
  targets : ∀ q ∈ qs, FirstOrder q.target
  moded : ∀ q ∈ qs, q.input ∈ freeVars rule.left
  ranged : freeVars rule.right ⊆ freeVars rule.left ++ outputs qs

def arm? (r : RewriteRule) : Option Arm := do
  let ⟨qs,requests⟩ ← (EvaluationPremiseMachine.requests? r).attach
  match headed : r.left with
  | .apply c xs =>
    if h : checkFirstOrder r.left = true ∧ r.bindings = none ∧ leftByCapture r = true ∧
        (shape r.right).isSome = true ∧ checkFirstOrder r.right = true ∧
        (∀ q ∈ qs, checkFirstOrder q.target = true) ∧ (∀ q ∈ qs, q.input ∈ freeVars r.left) ∧
        freeVars r.right ⊆ freeVars r.left ++ outputs qs then
      return ⟨r,qs,requests,checkFirstOrder_sound h.1,⟨c,xs,headed⟩,h.2.1,h.2.2.1,h.2.2.2.1,
        checkFirstOrder_sound h.2.2.2.2.1,(fun q m => checkFirstOrder_sound (h.2.2.2.2.2.1 q m)),h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩
    else none
  | _ => none

def Arm.fires (a : Arm) (R : Relation_) (s t : Pattern) :=
  ∃ theta : Bindings, applyBindings theta a.rule.left = s ∧ Reads R theta a.qs ∧ applyBindings theta a.rule.right = t

private def RootCaptures (sites : List Pattern) : Prop :=
  ∀ site ∈ sites, ∀ name depth, captureDepth name 0 site = some depth → depth = 0

private theorem captureDepthList_zero {sites : List Pattern} (root : RootCaptures sites) {name : String} {depth : Nat}
    (found : captureDepthList name 0 sites = some depth) : depth = 0 := by
  induction sites with
  | nil => cases found
  | cons first rest ih =>
    cases head : captureDepth name 0 first with
    | none => exact ih (fun site here => root site (List.mem_cons_of_mem _ here)) (by simpa [captureDepthList,head] using found)
    | some k =>
      have exactDepth : depth = k := Option.some.inj (by simpa [captureDepthList,head] using found.symm)
      exact exactDepth.trans (root first List.mem_cons_self _ _ head)

/-- Each child request runs at the depth of its captured input. When all
current captures are at the root and the target has no binders, appending
the target's capture sites maintains that invariant. -/
private theorem requestCaptureSites (qs : List Request) (targets : ∀ q ∈ qs, FirstOrder q.target)
    (sites : List Pattern) (root : RootCaptures sites) (addInputs := false) :
    RootCaptures ((qs.map Request.premise).foldl
      (fun sites premise => (if addInputs then sites ++ Inputs.inputSites premise else sites) ++
        premiseSites sites premise) sites) := by
  induction qs generalizing sites with
  | nil => exact root
  | cons q rest ih =>
    have depth : stepDepth (.apply "" sites) q.premise = 0 := by
      change (captureDepthList q.input 0 sites).getD 0 = 0
      cases found : captureDepthList q.input 0 sites with
      | none => rfl
      | some k => exact captureDepthList_zero root found
    have added : premiseSites sites q.premise = [.multiLambda 0 [] q.target] := by
      change [Pattern.multiLambda (stepDepth (.apply "" sites) q.premise) [] q.target] = _
      rw [depth]
    simp only [List.map_cons,List.foldl_cons,added]
    apply ih (fun r member => targets r (List.mem_cons_of_mem _ member))
    intro site member name k found
    rcases List.mem_append.mp member with old | new
    · split at old
      · rcases List.mem_append.mp old with m | m
        · exact root site m name k found
        · have eq : site = .fvar q.input := List.mem_singleton.mp m
          subst site
          exact captureDepth_of_binderFree name 0 _ rfl k found
      · exact root site old name k found
    · obtain rfl : site = .multiLambda 0 [] q.target := List.mem_singleton.mp new
      exact captureDepth_of_binderFree name 0 q.target (targets q List.mem_cons_self).binderFree k
        (by simpa [captureDepth] using found)

theorem Arm.keepsCaptures (a : Arm) : keepsCaptures (captureSites a.rule) a.rule.right = true := by
  apply keepsCaptures_of_captureDepth_zero
  intro name depth captured
  rw [captureSites,captureSitesOf,← (EvaluationPremiseMachine.request_fields a.requests).1] at captured
  have root : RootCaptures [a.rule.left] := by
    intro p member key amount found
    obtain rfl : p = a.rule.left := List.mem_singleton.mp member
    exact captureDepth_of_binderFree key 0 a.rule.left a.firstOrder.binderFree amount found
  exact captureDepthList_zero (requestCaptureSites a.qs a.targets [a.rule.left] root) captured

private theorem Arm.outcome (a : Arm) (b : Bindings) :
    ruleReduct? a.rule b = some (applyBindings b a.rule.right) := by
  obtain ⟨mask,read⟩ := Option.isSome_iff_exists.mp a.resultShape
  rw [ruleReduct?_of_undeclared a.plain a.keepsCaptures,LinearRootPatterns.scoped_zero _ _ _ read]

theorem Arm.fires_iff (a : Arm) (i : Nat) (call : Pattern → Answers) (s t : Pattern) :
    a.fires (support call) s t ↔ ∃ w, (w,t) ∈ (Clause.mk a.rule a.qs).fire i call s := by
  constructor
  · rintro ⟨theta,input,reads,output⟩
    obtain ⟨b,hit,valued⟩ := matchPattern_applyBindings_complete (bs := theta) a.firstOrder.isMatchCorrect
    rw [input] at hit
    obtain ⟨last,join,lv,bound⟩ := join_of_reads theta a.qs b (freeVars a.rule.left) valued
      (covers_match a.firstOrder hit) a.moded a.targets reads
    have out := applyBindings_eq_of_agree_isMatchCorrect a.resultFO.isMatchCorrect
      (fun x hx => lookup_of_valued lv bound (a.ranged hx))
    obtain ⟨word,ran⟩ := (join_iff call a.qs b last).mp join
    exact ⟨.rule i b word,List.mem_flatMap.mpr ⟨b,(matchRule_eq_matchPattern a.capture s ▸ hit),
      List.mem_filterMap.mpr ⟨(word,last),ran,by simp [a.outcome,out,output]⟩⟩⟩
  · rintro ⟨w,hit⟩
    obtain ⟨b,read,atRow⟩ := List.mem_flatMap.mp hit
    obtain ⟨⟨word,last⟩,ran,done_⟩ := List.mem_filterMap.mp atRow
    obtain ⟨v,reduct,eq⟩ := Option.map_eq_some_iff.mp done_
    have join := (join_iff call a.qs b last).mpr ⟨word,ran⟩
    rw [matchRule_eq_matchPattern a.capture] at read
    have covered := covers_match a.firstOrder read
    exact ⟨last,matchRel_correct_of_extends (matchPattern_sound read) a.firstOrder.isMatchCorrect join.extends_,
      join.reads (fun x hx => by obtain ⟨q,m,rfl⟩ := List.mem_map.mp hx; exact covered _ (a.moded q m)) a.targets,
      (Option.some.inj ((a.outcome last).symm.trans reduct)).trans (Prod.mk.inj eq).2⟩

structure Program (l : LanguageDef.Source) where
  arms : List Arm
  inventory : arms.map Arm.rule = l.rewrites

def compile (l : LanguageDef.Source) : Except String (Program l) := do
  let arms ← l.rewrites.mapM fun r =>
    match arm? r with
    | some a => pure a
    | none => throw s!"{r.name}: expected a constructor rule with captured child inputs and a range-restricted result"
  if ok : arms.map Arm.rule = l.rewrites then return ⟨arms,ok⟩ else throw "raw rule inventory differs"

def Program.derives {l} (p : Program l) (R : Relation_) (s t : Pattern) := ∃ a ∈ p.arms, a.fires R s t

theorem Program.admitted {l} (p : Program l) : EvaluationPremiseMachine.Admitted l := by
  intro r member
  rw [←p.inventory] at member
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp member
  simp [a.requests]

open private scan_agrees from Mettapedia.GSLT.Compilation.EvaluationPremiseDescent
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight)
open EvaluationPremiseMachine (table row? run runAt scan stable run_iff)

private theorem full_scan (l : LanguageDef.Source) (s : Pattern) : scan (table l) (run (table l)) s = run (table l) s := by
  have eq := scan_agrees l (run (table l)) (runAt (table l) (sourceHeight s)) s
    (fun x smaller => stable l _ _ _ (Nat.le_refl _) (by omega))
  exact eq.trans (stable l (sourceHeight s+1) (sourceHeight s) s (by omega) (by omega))

theorem Program.scan_iff {l} (p : Program l) (call : Pattern → Answers) (s t : Pattern) :
    p.derives (support call) s t ↔ support (scan (table l) call) s t := by
  constructor
  · rintro ⟨a,member,hit⟩
    obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨w,atRow⟩ := (a.fires_iff i call s t).mp hit
    have row : (table l)[i]?.join = some ⟨a.rule,a.qs⟩ := by
      simp [table,←p.inventory,List.getElem?_map,found,row?,a.requests]
    refine ⟨w,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr ?_,by simpa only [row] using atRow⟩⟩
    simpa [table,←p.inventory] using (List.getElem?_eq_some_iff.mp found).choose
  · rintro ⟨w,appeared⟩
    obtain ⟨i,_,atRow⟩ := List.mem_flatMap.mp appeared
    cases found : p.arms[i]? with
    | none => simp [table,←p.inventory,List.getElem?_map,found] at atRow
    | some a =>
      refine ⟨a,List.mem_of_getElem? found,(a.fires_iff i call s t).mpr ⟨w,?_⟩⟩
      simpa [table,←p.inventory,List.getElem?_map,found,row?,a.requests] using atRow

theorem Program.derives_fixed {l} (p : Program l) (rel : Engine.RelationEnv) (s t : Pattern) :
    p.derives (Fixed.Step rel l) s t ↔ Fixed.Step rel l s t := by
  have one : Fixed.Step rel l = support (run (table l)) := by
    funext a b; apply propext; exact exists_congr (fun w => (run_iff l rel p.admitted a b w).symm)
  rw [one,p.scan_iff]; simp only [support,full_scan]

def Child (u t : Pattern) := ∃ h xs, t = .apply h xs ∧ u ∈ xs
abbrev Below (u t : Pattern) := Relation.TransGen Child u t

private theorem captured_part (b : Bindings) {p : Pattern} (ordinary : FirstOrder p) {x : String}
    (used : x ∈ freeVars p) : Relation.ReflTransGen Child (lookupOrFvar b x) (applyBindings b p) := by
  induction p using Pattern.inductionOn with
  | hfvar y =>
    obtain rfl : x = y := by simpa [freeVars] using used
    exact .refl
  | happly c xs ih =>
    cases ordinary with
    | constructor _ _ children =>
      obtain ⟨a,inside,seen⟩ := List.mem_flatMap.mp (show x ∈ xs.flatMap freeVars from by simpa only [freeVars] using used)
      exact (ih a inside (children a inside) seen).tail ⟨c,xs.map (applyBindings b),by rw [applyBindings.eq_def],List.mem_map_of_mem inside⟩
  | hbvar | hlambda | hmultiLambda | hsubst | hcollection => cases ordinary

theorem Arm.proper {a : Arm} (b : Bindings) {q} (member : q ∈ a.qs) :
    Below (lookupOrFvar b q.input) (applyBindings b a.rule.left) := by
  obtain ⟨h,xs,left⟩ := a.head
  have used := a.moded q member
  have ordinary := a.firstOrder
  rw [left] at used ordinary ⊢
  cases ordinary with
  | constructor _ _ kids =>
    obtain ⟨x,inside,seen⟩ := List.mem_flatMap.mp (show q.input ∈ xs.flatMap freeVars from by simpa only [freeVars] using used)
    exact Relation.TransGen.tail' (captured_part b (kids x inside) seen)
      ⟨h,xs.map (applyBindings b),by rw [applyBindings.eq_def],List.mem_map_of_mem inside⟩

theorem Program.local {l} (p : Program l) {R S : Relation_} {t v}
    (included : ∀ x, Below x t → ∀ y, R x y → S x y) :
    p.derives R t v → p.derives S t v := by
  rintro ⟨arm,member,b,eq,reads,out⟩
  exact ⟨arm,member,b,eq,(fun q m => included _ (eq ▸ arm.proper b m) _ (reads q m)),out⟩


open LanguageDef.BagNormalForm (hasCanonicalBinderMetadataList_iff)
open private captured_below from Mettapedia.GSLT.Compilation.EvaluationPremiseDescent

/-- All the child's free variables are read at the root of its reply. -/
private theorem at_root {t v : Pattern} {n k : Nat} {x : String} {p : Pattern}
    (shape : FirstOrder p) (h : Fixed.Capture n p t x k v) : k = n := by
  induction shape generalizing t with
  | metavariable => cases h; rfl
  | constructor _ _ _ ih =>
    cases h with
    | argument here _ hit => exact ih _ here hit

private theorem canonical_output {s : Pattern} {b : Bindings}
    (clean : Canonical.Values b) (shape : FirstOrder s) :
    (applyBindings b s).hasCanonicalBinderMetadata := by
  induction shape with
  | metavariable x =>
    rw [applyBindings]
    split
    · rename_i h
      exact clean _ (List.mem_of_find?_eq_some h)
    · rfl
  | constructor _ _ _ ih =>
    rw [applyBindings.eq_def]
    apply hasCanonicalBinderMetadataList_iff.mpr
    intro v m
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
    exact ih _ h

private def Root (f : Frame) : Prop :=
  f.address = none ∧ f.depth = 0 ∧ ∀ x d, captureDepth x 0 f.sites = some d → d = 0

private theorem Arm.root (a : Arm) (i : Inputs) : Root (i.start a.rule) := by
  have raw : RootCaptures [a.rule.left] := by
    intro p member key amount found
    obtain rfl : p = a.rule.left := List.mem_singleton.mp member
    exact captureDepth_of_binderFree key 0 a.rule.left a.firstOrder.binderFree amount found
  cases i with
  | literal =>
    refine ⟨rfl,rfl,fun _ _ h => ?_⟩
    simp only [Inputs.start,captureSites,captureSitesOf,← (EvaluationPremiseMachine.request_fields a.requests).1] at h
    exact captureDepthList_zero (requestCaptureSites a.qs a.targets _ raw) h
  | schematic =>
    refine ⟨by simp [Inputs.start,Address.start,a.plain],rfl,fun _ _ h => ?_⟩
    simp only [Inputs.start,Inputs.sites,Inputs.sitesOf,dependencySites,a.plain,ite_self,
        ← (EvaluationPremiseMachine.request_fields a.requests).1] at h
    exact captureDepthList_zero (requestCaptureSites a.qs a.targets _ raw true) h

private theorem Arm.result (a : Arm) (i : Inputs) (b : Bindings) :
    ruleReduct? a.rule b i = some (applyBindings b a.rule.right) := by
  cases i with
  | literal => exact a.outcome b
  | schematic =>
    obtain ⟨mask,read⟩ := Option.isSome_iff_exists.mp a.resultShape
    have root : ReferenceStep.keepsCaptures (Inputs.schematic.sites a.rule) a.rule.right :=
      keepsCaptures_of_captureDepth_zero (a.root .schematic).2.2 _
    simp only [ruleReduct?, a.plain]
    rw [applyBindingsMoved?_of_keepsCaptures root,LinearRootPatterns.scoped_zero _ _ _ read]

private theorem at_zero {f : Frame} (root : Root f) (i : Inputs) (q : Request) :
    i.level f q.premise = 0 := by
  obtain ⟨bare,level,depth⟩ := root
  have z : (captureDepth q.input 0 f.sites).getD 0 = 0 := by
    cases v : captureDepth q.input 0 f.sites with
    | none => rfl
    | some k => exact depth _ _ v
  cases i <;> simp [Inputs.level,bare,level,Request.premise,stepDepth,inPlaceDepth,z]

private theorem request_known {f : Frame} {bs : Bindings} {q : Request}
    (root : Root f) (i : Inputs) (final : Bindings)
    (given : Inputs.missing bs (.fvar q.input) = []) :
    i.request? f bs (i.level f q.premise) (.fvar q.input) final = some (applyBindings bs (.fvar q.input)) := by
  have sent := instantiate_source f.sites bs (premise := q.premise) rfl rfl
  have level : stepDepth f.sites q.premise = 0 := at_zero root .literal q
  rw [level] at sent
  rw [at_zero root]
  cases i with
  | literal => exact sent
  | schematic =>
    rw [Inputs.request?,Fixed.supplied given]
    simpa only [Inputs.send,root.1,Option.bind_eq_bind,Option.bind_some] using sent

private theorem outputs_at {f : Frame} (root : Root f) (i : Inputs) (q : Request)
    (shape : FirstOrder q.target) {v : Pattern} (clean : v.hasCanonicalBinderMetadata) (e : Option Bindings) :
    i.outputs f (i.level f q.premise) q.target v e = matchPattern q.target v := by
  rw [at_zero root]
  cases i with
  | literal => rfl
  | schematic =>
    obtain ⟨sites,addr,level⟩ := f
    obtain ⟨rfl,rfl,depth⟩ := root
    apply Fixed.outputs _ _ clean
    intro x d t c
    rw [at_root shape c]
    left
    cases h : captureDepth x 0 sites with
    | none => rfl
    | some k => exact (depth _ _ h).symm

private theorem merge_known {bs matched : Bindings} {q : Request}
    (i : Inputs) (given : Inputs.missing bs (.fvar q.input) = []) (final : Bindings)
    (clean : Canonical.Values bs) (next : Canonical.Values matched) :
    i.resolve? bs (.fvar q.input) matched final = mergeBindings bs matched := by
  cases i with
  | literal => rfl
  | schematic =>
    rw [Inputs.resolve?,Fixed.supplied given]
    exact (Canonical.merge clean next).1


private theorem next_root {f : Frame} (root : Root f) (i : Inputs) : i.next f = f := by
  cases i with
  | literal => rfl
  | schematic => cases f; simp [Inputs.next,Root] at *; simp [root.1]

private theorem transfer_calls {env : Engine.RelationEnv} {l m : LanguageDef.Source} {i j : Inputs}
    {f g : Frame} (first : Root f) (second : Root g)
    {qs : List Request} {b final : Bindings} {ws : List Witness}
    (shapes : ∀ q ∈ qs, FirstOrder q.target) (clean : Canonical.Values b)
    (given : Covers b (inputs qs))
    (children : ∀ middle, BindingsExtends b middle → Canonical.Values middle →
      ∀ q ∈ qs, ∀ w v, i.StepValid env l (applyBindings middle (.fvar q.input)) w v →
        v.hasCanonicalBinderMetadata ∧ j.StepValid env m (applyBindings middle (.fvar q.input)) w v)
    (ps : i.PremisesValid env l f b (qs.map Request.premise) ws final) :
    Canonical.Values final ∧ j.PremisesValid env m g b (qs.map Request.premise) ws final := by
  induction qs generalizing b ws with
  | nil => cases ps; exact ⟨clean,.nil _⟩
  | cons q qs ih =>
    have here : q.input ∈ inputs (q::qs) := List.mem_cons_self
    obtain ⟨v,hv⟩ := given q.input here
    have filled : Inputs.missing b (.fvar q.input) = [] := by
      simp [Inputs.missing,Pattern.freeFvarNames,Bindings.lookup,hv]
    rw [List.map_cons] at ps ⊢
    cases ps with
    | @cons _ _ mid _ _ _ _ _ cond rest =>
      cases cond with
      | base wrong => contradiction
      | @step _ _ bs _ _ _ _ _ value w endpoints request child hit merged =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj endpoints)
        have eq := Option.some.inj ((request_known first i mid filled).symm.trans request)
        subst eq
        obtain ⟨reply,valid⟩ := children b (fun _ _ h => h) clean q List.mem_cons_self w value child
        have fo := shapes q List.mem_cons_self
        rw [outputs_at first i q fo reply] at hit
        have cleanHit : Canonical.Values bs := by
          apply (Canonical.matching Canonical.identity [] 0 q.target value reply).values
          rwa [matchPatternReading_identity]
        rw [merge_known i filled mid clean cleanHit] at merged
        have more : BindingsExtends b mid := fun _ _ prev => mergeBindings_subsumed_left merged prev
        have ready := (Canonical.merge clean cleanHit).2 mid merged
        rw [next_root first] at rest
        obtain ⟨last,tail⟩ := ih (fun q' mem => shapes q' (List.mem_cons_of_mem _ mem)) ready
          (covers_extends (fun x mem => given x (List.mem_cons_of_mem _ mem)) more)
          (fun m ext safe q' mem => children m (extends_trans more ext) safe q' (List.mem_cons_of_mem _ mem)) rest
        exact ⟨last,.cons (.step rfl (request_known second j mid filled) valid
          (by rwa [outputs_at second j q fo reply]) (by rwa [merge_known j filled mid clean cleanHit]))
          (by rwa [next_root second])⟩

/-- Renaming a closed clause and recording its types in a different
order leave all computations on its variables unchanged. -/
def Arm.presents (a : Arm) (r : RewriteRule) : Prop :=
  r.bindings = none ∧ r.left = a.rule.left ∧ r.right = a.rule.right ∧ r.premises = a.rule.premises

theorem Arm.self (a : Arm) : a.presents a.rule := ⟨a.plain,rfl,rfl,rfl⟩

private theorem Arm.presents.read {a : Arm} {r : RewriteRule} (h : a.presents r)
    (i : Inputs) (t : Pattern) (b : Bindings) :
    i.matchLeft r t = i.matchLeft a.rule t ∧ i.start r = i.start a.rule ∧
    ruleReduct? r b i = ruleReduct? a.rule b i := by
  obtain ⟨plain,left,right,ps⟩ := h
  cases i <;> simp [Inputs.matchLeft,Inputs.leftValue,ruleReading,Inputs.start,
    Inputs.sites,captureSites,Address.start,dependencySites,ruleReduct?,a.plain,plain,left,right,ps]

/-- At each subterm reachable by a request, a matching row must have
the same body at the same ordinal. Unrelated rows need not agree. -/
theorem transfer {l m : LanguageDef.Source} {env : Engine.RelationEnv}
    {i : Inputs} (j : Inputs) {s t : Pattern} {w : Witness} (clean : s.hasCanonicalBinderMetadata)
    (select : ∀ x, Relation.ReflTransGen Child x s → ∀ (k : Nat) (r : RewriteRule), l.rewrites[k]? = some r →
      ∀ b, b ∈ i.matchLeft r x → ∃ a : Arm, ∃ q, a.presents r ∧ m.rewrites[k]? = some q ∧ a.presents q)
    (step : i.StepValid env l s w t) : t.hasCanonicalBinderMetadata ∧ j.StepValid env m s w t := by
  induction n : sourceHeight s using Nat.strongRecOn generalizing s t w with
  | ind n ih =>
    cases step with
    | @rule _ _ k r b last ws chosen hit ps out =>
      obtain ⟨a,r',src,chosen',dst⟩ := select s .refl k r chosen b hit
      obtain ⟨lhs,frame,result⟩ := src.read i s last
      obtain ⟨lhs',frame',result'⟩ := dst.read j s last
      rw [lhs] at hit
      rw [frame,src.2.2.2] at ps
      rw [result] at out
      have same := MatchedOccurrences.identical (s := s) (r := a.rule) (.inr a.capture) (.inl clean)
      rw [same] at hit
      have raw := LinearCongruence.canonical_match a.capture clean hit
      have full : Covers b (inputs a.qs) := by
        intro x m
        obtain ⟨q,mem,rfl⟩ := List.mem_map.mp m
        rw [matchRule_eq_matchPattern a.capture] at hit
        exact covers_match a.firstOrder hit _ (a.moded q mem)
      have requested := (EvaluationPremiseMachine.request_fields a.requests)
      rw [←requested.1] at ps
      obtain ⟨done_,checks⟩ := transfer_calls (a.root i) (a.root j) a.targets raw full
        (fun middle more good q m word v child => by
          rcases requested.2 with empty | desc
          · rw [empty] at m; cases m
          · have lt := captured_below desc hit more q m
            rw [matchRule_eq_matchPattern a.capture] at hit
            have part := matchRel_correct_of_extends (matchPattern_sound hit) a.firstOrder.isMatchCorrect more
            have below : Below (applyBindings middle (.fvar q.input)) s := part ▸ a.proper middle m
            exact ih _ (n ▸ lt) (canonical_output good (.metavariable q.input))
              (fun x mem => select x (mem.trans below.to_reflTransGen)) child rfl) ps
      rw [a.result,Option.some.injEq] at out
      subst t
      exact ⟨canonical_output done_ a.resultFO,.rule chosen' (by rwa [lhs',same])
        (by rwa [frame',dst.2.2.2,←requested.1]) (result'.trans (a.result _ _))⟩

theorem Program.transport {l} (p : Program l) {env : Engine.RelationEnv}
    {i : Inputs} (j : Inputs) {s t : Pattern} {w : Witness} (clean : s.hasCanonicalBinderMetadata)
    (step : i.StepValid env l s w t) : t.hasCanonicalBinderMetadata ∧ j.StepValid env l s w t := by
  refine transfer j clean ?_ step
  intro _ _ k r chosen _ _
  have atRow := List.mem_of_getElem? chosen
  rw [←p.inventory] at atRow
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp atRow
  exact ⟨a,_,a.self,chosen,a.self⟩

theorem Program.reading {l} (p : Program l) (rel : Engine.RelationEnv) {s t : Pattern}
    (clean : s.hasCanonicalBinderMetadata) :
    Fixed.Step rel l s t ↔ Step rel l s t :=
  exists_congr fun _ => ⟨fun h => (p.transport .schematic clean h).2,fun h => (p.transport .literal clean h).2⟩

theorem Below.canonical {s x} (below : Below x s) (clean : s.hasCanonicalBinderMetadata) :
    x.hasCanonicalBinderMetadata := by
  induction below with
  | single one =>
    obtain ⟨_,_,rfl,m⟩ := one
    exact hasCanonicalBinderMetadataList_iff.mp clean _ m
  | tail _ one ih =>
    obtain ⟨_,_,rfl,m⟩ := one
    exact ih (hasCanonicalBinderMetadataList_iff.mp clean _ m)

theorem Program.derives_step {l} (p : Program l) (rel : Engine.RelationEnv) (s t : Pattern)
    (clean : s.hasCanonicalBinderMetadata) : p.derives (Step rel l) s t ↔ Step rel l s t := by
  rw [←p.reading rel clean,←p.derives_fixed]
  exact ⟨p.local (fun _ d _ => (p.reading rel (Below.canonical d clean)).mpr),
    p.local (fun _ d _ => (p.reading rel (Below.canonical d clean)).mp)⟩

#print axioms Program.transport
#print axioms Program.derives_step

end Mettapedia.GSLT.Compilation.ClosedPremises
