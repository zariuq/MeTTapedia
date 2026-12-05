import Mettapedia.GSLT.Compilation.EvaluationConstructorEqualityWire
import Mettapedia.GSLT.Compilation.EvaluationNonlinearPattern

/-! # A tested constructor pattern, as read from ordinary physical rows

A shape hit records every occurrence and compares the repeated variables.
The disjoint skips cover the rest of the sorted head. Both successors
retain the entire input and continuation. A successful test transfers to
the common offer; a failed test advances to the following source rule.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ConstructorEquality.Probe
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Control (Shape TermView Conforms)
open LinearRootPatterns (shape fits)
open NativeRootFallback (Sh)
open SymbolicTransfer (Certified)

def state (h : String) (t k : Pattern) := Pattern.apply h [t,k]
abbrev Forced (source l : LanguageDef) (rel : Engine.RelationEnv) :=
  DeterministicSegments.Interval (Step rel l) (SymbolicTransfer.guestEnabled source l)

private theorem subst_state (b : Bindings) (h : String) (t k : Pattern) :
    applyBindings b (state h t k) = state h (applyBindings b t) (applyBindings b k) := by
  unfold state; rw [applyBindings.eq_def]; rfl

private theorem subst_wire (b : Bindings) (w : Work) (tail : Pattern) :
    applyBindings b (Wire.encode w tail) = Wire.encode (fillWork b w) (applyBindings b tail) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change applyBindings b (.apply _ [p.left,p.right,Wire.encode w tail]) = _
    rw [applyBindings.eq_def]
    simp only [List.map_cons,List.map_nil,ih]
    rfl

private theorem subst_question (b : Bindings) (w : Work) (y n : Pattern) :
    applyBindings b (Wire.question (Wire.encode w) y n) =
      Wire.question (Wire.encode (fillWork b w)) (applyBindings b y) (applyBindings b n) := by
  unfold Wire.question
  rw [applyBindings.eq_def]
  have empty : applyBindings b Wire.empty = Wire.empty := by unfold Wire.empty; rw [applyBindings.eq_def]; rfl
  simp only [List.map_cons,List.map_nil,subst_wire,empty]

def route (w : Work) (yes no : Pattern) := if w.isEmpty then yes else Wire.question (Wire.encode w) yes no

private theorem subst_route (b : Bindings) (w : Work) (yes no : Pattern) :
    applyBindings b (route w yes no) = route (fillWork b w) (applyBindings b yes) (applyBindings b no) := by
  cases w with
  | nil => rfl
  | cons u us => exact subst_question b _ _ _

private theorem realize {l stage p sh k out} (cert : Certified l stage [p,.fvar k] out)
    (parsed : shape p = some sh) {t : Pattern} (yes : fits sh t = true) (cont : Pattern) :
    ∃ b, applyBindings b p = t ∧ applyBindings b (.fvar k) = cont := by
  have mask := cert.inputShape
  rw [cert.original] at mask
  have m : cert.mask = .con stage [sh,.hole] := by
    simpa [shape,LinearRootPatterns.shapes,parsed,pure] using mask.symm
  have fit : fits cert.mask (state stage t cont) = true := by
    rw [m]; change (decide (stage = stage) && (fits sh t && (true && true))) = true
    simp [yes]
  obtain ⟨env,eq⟩ := cert.realize _ fit
  change applyBindings env (state stage p (.fvar k)) = state stage t cont at eq
  refine ⟨env,?_⟩
  rw [subst_state] at eq
  simpa [state] using eq

structure Skip (l : LanguageDef) (stage next : String) where
  pat : Pattern
  mask : Sh
  k : String
  parsed : shape pat = some mask
  transfer : Certified l stage [pat,.fvar k] (state next pat (.fvar k))

theorem Skip.step_iff {l stage next} (skip : Skip l stage next) {t} (matched : fits skip.mask t = true)
    (cont : Pattern) (rel : Engine.RelationEnv) (u : Pattern) :
    Step rel l (state stage t cont) u ↔ u = state next t cont := by
  obtain ⟨env,a,b⟩ := realize skip.transfer skip.parsed matched cont
  simpa only [←show state stage skip.pat (.fvar skip.k) = .apply stage _ from rfl,subst_state,a,b] using skip.transfer.step_iff env rel u

def sortOf (r : RewriteRule) (x : String) : String :=
  match r.typeContext.lookup x with | some (.base s) => s | _ => ""

structure Test (source target : LanguageDef) (sorts : List String) (head sort stage offer next : String)
    (r : RewriteRule) where
  pattern : Pattern
  mask : Sh
  k : String
  reads : Bindings
  aligned : captures r.left pattern = some reads
  inputShape : shape r.left = some mask
  physicalShape : shape pattern = some mask
  sorted : sortedPattern (Wire.signature source) (sortOf r) sort r.left = true
  supported : Wire.Supported sorts (comparisons (sortOf r) reads []).work
  transfer : Certified target stage [pattern,.fvar k]
    (route (comparisons (sortOf r) reads []).work (state offer pattern (.fvar k)) (state next pattern (.fvar k)))
  privateTest : transfer.row.name ∉ source.rewrites.map RewriteRule.name
  skips : List (Skip target stage next)
  privateSkips : ∀ s ∈ skips, s.transfer.row.name ∉ source.rewrites.map RewriteRule.name
  arity : Nat
  covered : Control.ValueRootPartition.check (NativeRootFallback.signature source) sort
    (.con head (Shape.holes arity)) [mask] (skips.map Skip.mask) = true

private theorem support_fill {b w sorts} (supported : Wire.Supported sorts w) : Wire.Supported sorts (fillWork b w) := by
  intro p mem
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp mem
  exact supported a h

theorem Test.settles {l target sorts head sort stage offer next r}
    (test : Test l target sorts head sort stage offer next r) (installed : Wire.Installed l target sorts)
    (xs : List Pattern) (arity : xs.length = test.arity) (typed : Object (Wire.signature l) sort (.apply head xs))
    (constructorData : Conforms (NativeRootFallback.signature l) sort (.apply head xs)) (k : Pattern) (rel : Engine.RelationEnv) :
    let t := Pattern.apply head xs
    ∃ n, 0 < n ∧ Forced l target rel n (state stage t k)
      (if (matchPattern r.left t).isEmpty then state next t k else state offer t k) := by
  intro t
  cases hit : fits test.mask t with
  | false =>
    have inside : fits (.con head (Shape.holes test.arity)) t = true := by
      change (decide (head = head) && _) = true
      simp only [decide_true,Bool.true_and]
      exact (Shape.fitsArgs_holes (V := TermView.ofPattern)).trans (decide_eq_true arity)
    have count := Control.ValueRootPartition.return_count _ test.covered t constructorData inside
    simp only [List.any_cons,List.any_nil,Bool.or_false,hit,Bool.false_eq_true,ite_false] at count
    obtain ⟨m,mem,match_⟩ : ∃ m ∈ test.skips.map Skip.mask, fits m t = true := by
      by_contra! absent
      have empty_ := List.filter_eq_nil_iff.mpr absent
      rw [empty_] at count; contradiction
    obtain ⟨skip,listed,rfl⟩ := List.mem_map.mp mem
    have missed : matchPattern r.left t = [] := List.eq_nil_iff_forall_not_mem.mpr fun b present => by
      obtain ⟨rs,read,_⟩ := (match_iff (sortOf r) test.inputShape t).mp ⟨b,present⟩
      have yes := captures_fits r.left t test.inputShape read
      simp [hit] at yes
    rw [missed]
    obtain ⟨env,a,b⟩ := realize skip.transfer skip.parsed match_ k
    have quiet := skip.transfer.quiet env (test.privateSkips skip listed)
    change SymbolicTransfer.guestEnabled l target (applyBindings env (state stage skip.pat (.fvar skip.k))) = false at quiet
    rw [subst_state,a,b] at quiet
    exact ⟨1,by omega,.advance quiet (skip.step_iff match_ k rel) (.nil _)⟩
  | true =>
    obtain ⟨env,subject,cont⟩ := realize test.transfer test.physicalShape hit k
    have read := captures_subst env _ _ test.aligned
    rw [subject] at read
    let w := fillWork env (comparisons (sortOf r) test.reads []).work
    have extracted : (comparisons (sortOf r) (fillReads env test.reads) []).work = w :=
      comparisons_subst (sortOf r) env test.reads []
    have well : Well (Wire.signature l) w := extracted ▸ work_typed _ _ (typed_captures _ test.sorted typed read) (by simp [SortedReads])
    have pass : agrees w = !(matchPattern r.left t).isEmpty := by
      have iff_ := match_iff (sortOf r) test.inputShape t
      simp only [read,Option.some.injEq,exists_eq_left',extracted] at iff_
      cases h : matchPattern r.left t with
      | nil => exact Bool.eq_false_iff.mpr (fun yes => by simpa [h] using iff_.mpr yes)
      | cons a as => exact iff_.mp ⟨a,h ▸ List.mem_cons_self⟩
    let yes := state offer t k
    let no := state next t k
    have entry (u) : Step rel target (state stage t k) u ↔ u = route w yes no := by
      have physical := test.transfer.step_iff env rel u
      change Step rel target (applyBindings env (state stage test.pattern (.fvar test.k))) u ↔ _ at physical
      simpa only [subst_state,subject,cont,subst_route,w,yes,no] using physical
    have quiet := test.transfer.quiet env test.privateTest
    change SymbolicTransfer.guestEnabled l target (applyBindings env (state stage test.pattern (.fvar test.k))) = false at quiet
    rw [subst_state,subject,cont] at quiet
    have yesno : (if agrees w then yes else no) = (if (matchPattern r.left t).isEmpty then no else yes) := by
      rw [pass]; cases (matchPattern r.left t).isEmpty <;> rfl
    change ∃ _, _ ∧ Forced l target rel _ _ (if (matchPattern r.left t).isEmpty then no else yes)
    rw [←yesno]
    cases h : w with
    | nil =>
      exact ⟨1,by omega,.advance quiet (by simpa [h,route,agrees] using entry) (.nil _)⟩
    | cons a rest =>
      obtain ⟨n,_,_,forced⟩ := installed.settles rel w well (support_fill test.supported) yes no
      exact ⟨n+1,by omega,.advance quiet (by simpa [route,h] using entry) (by simpa [h] using forced)⟩

private def proofOf (p : Prop) [Decidable p] (reason : String) : Except String (PLift p) :=
  if good : p then .ok ⟨good⟩ else .error reason

private def payload (r : RewriteRule) : Except String (Pattern × String) := do
  let .apply _ [p,.fvar k] := r.left | throw s!"{r.name}: expected a subject and continuation"
  return (p,k)

private def typedContext (l : LanguageDef) (sort : String) (p : Pattern) (k : String) (row : RewriteRule) :=
  let free := LanguageDef.WellSorted.FreeTypeContext.ofList row.typeContext
  decide ((row.typeContext.map Prod.fst).Perm (p.freeFvarNames ++ [k])) &&
    free k == some (.base (EvaluationStructuralValues.NativeTable.layout.kont sort)) &&
    LanguageDef.WellSorted.checkHasType l free [] p (.base sort)

private def readSkip (source target : LanguageDef) (sort stage next : String) (r : RewriteRule) :
    Except String (Skip target stage next) := do
  let (p,k) ← payload r
  unless typedContext source sort p k r do throw s!"{r.name}: incorrect skip type context"
  let some ⟨sh,parsed⟩ := (shape p).attach | throw s!"{r.name}: non-constructor skip"
  let some cert := SymbolicTransfer.check target stage [p,.fvar k] (state next p (.fvar k))
    | throw s!"{r.name}: skip is absent, overlapping, or changes its subject"
  unless cert.row = r && r.name ∉ source.rewrites.map RewriteRule.name do throw s!"{r.name}: invalid skip identity"
  return ⟨p,sh,k,parsed,cert⟩

def readTest (source target : LanguageDef) (sorts : List String) (head sort stage offer next : String)
    (arity : Nat) (r : RewriteRule) : Except String (Test source target sorts head sort stage offer next r) := do
  let rows := target.rewrites.filter (fun row => (EvaluationMachineLowering.Administration.ControlShape.first stage head).admits row.left)
  let some row := rows.find? (fun row => row.name == r.name ++ "/cekTest") | throw s!"{r.name}: missing shape test"
  let (p,k) ← payload row
  unless typedContext source sort p k row do throw s!"{r.name}: incorrect test type context"
  let some ⟨sh,original⟩ := (shape r.left).attach | throw s!"{r.name}: non-constructor source"
  let ⟨skel⟩ ← proofOf (skeleton p = skeleton r.left) s!"{r.name}: shape test changed the source pattern"
  have same : shape p = some sh := by rw [←shape_skeleton p,skel,shape_skeleton r.left,original]
  let some ⟨rs,read⟩ := (captures r.left p).attach | throw s!"{r.name}: unaligned captures"
  let ⟨typed⟩ ← proofOf (sortedPattern (Wire.signature source) (sortOf r) sort r.left = true)
    s!"{r.name}: a source variable has the wrong sort"
  let w := (comparisons (sortOf r) rs []).work
  let ⟨cover⟩ ← proofOf (∀ e ∈ w, e.sort ∈ sorts) s!"{r.name}: missing comparator sort"
  let some cert := SymbolicTransfer.check target stage [p,.fvar k] (route w (state offer p (.fvar k)) (state next p (.fvar k)))
    | throw s!"{r.name}: incorrect comparison, continuation or competing physical row"
  unless cert.row = row && row.name ∉ source.rewrites.map RewriteRule.name do throw s!"{r.name}: invalid test identity"
  let skips ← (rows.filter (fun other => other.name != row.name)).mapM (readSkip source target sort stage next)
  let ⟨partition⟩ ← proofOf (Control.ValueRootPartition.check (NativeRootFallback.signature source) sort
    (.con head (Shape.holes arity)) [sh] (skips.map Skip.mask) = true) s!"{r.name}: shape misses leave a gap or overlap"
  let ⟨testPrivate⟩ ← proofOf (cert.row.name ∉ source.rewrites.map RewriteRule.name) s!"{r.name}: test has a guest identity"
  let ⟨skipsPrivate⟩ ← proofOf (∀ s ∈ skips, s.transfer.row.name ∉ source.rewrites.map RewriteRule.name)
    s!"{r.name}: skip has a guest identity"
  return ⟨p,sh,k,rs,read,original,same,typed,cover,cert,testPrivate,skips,skipsPrivate,arity,partition⟩


end Mettapedia.GSLT.Compilation.ConstructorEquality.Probe
