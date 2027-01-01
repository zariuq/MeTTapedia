module

public import Mettapedia.GSLT.Compilation.EvaluationCaptureTransport
public import Mettapedia.OSLF.MeTTaIL.AlgebraicRoots
public import Mettapedia.GSLT.Compilation.Correctness.ScopedBinderSteps
public import Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
public import Mettapedia.GSLT.Compilation.EvaluationRelayoutGroundRules

/-! # Replaying destination proof events for ordinary constructor rules

The rule ordinal chooses an occurrence. Its source bindings recover the
old redex. The moved redex is matched again to recover the binding order
required by the destination proof checker. The checker verifies both
events and the correspondence of their reducts.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Relayout.Captures
open Mettapedia.OSLF.MeTTaIL Syntax Match MatchSpec ReferenceStep
open GeneralFirstOrderProjection (FirstOrder checkFirstOrder_sound)
open Substitution (freeVars)
open Control.StructuralValues
open Mettapedia.OSLF.Framework.PredFiniteSufficient (lookupOrFvar)
open Mettapedia.OSLF.Framework.GeneralCanonicalAgreement (matchPattern_length_le_one)
open EvaluationAddressedClauses (ordinary captureConvention)

def compatible (p : Slots) (r s : RewriteRule) : Bool :=
  r.premises.isEmpty && s.premises.isEmpty && ordinary r && ordinary s &&
    Layout.aligned p r.left s.left && Layout.aligned p r.right s.right

def tables (p : Slots) (a b : LanguageDef.Source) : Bool :=
  decide (List.Forall₂ (fun r s => compatible p r s = true) a.rewrites b.rewrites)

private theorem ordinary_spec {r : RewriteRule} (ok : ordinary r = true) :
    FirstOrder r.left ∧ FirstOrder r.right ∧ leftByCapture r = true ∧ readsByCapture r = true ∧
    ∀ x ∈ freeVars r.right, x ∈ freeVars r.left := by
  simp only [ordinary,captureConvention,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at ok
  exact ⟨checkFirstOrder_sound ok.1.1.1,checkFirstOrder_sound ok.1.1.2,ok.1.2.1,ok.1.2.2,ok.2⟩

private theorem reduct {r : RewriteRule} (ok : ordinary r = true) (b : Bindings) :
    ruleReduct? r b = some (applyBindings b r.right) := by
  obtain ⟨_,rhs,_,cap,_⟩ := ordinary_spec ok
  rw [ruleReduct?_of_readsByCapture cap,applyBindingsScoped_zero_of_binderFree _ _ _ rhs.binderFree]

/-- A fixed match can be reused by the scoped reading, including
the supplied occurrences of any explicit capture declaration. -/
private theorem output {r : RewriteRule} {s : Pattern} {b : Bindings}
    (ok : ordinary r = true) (quiet : r.premises = []) (hit : b ∈ matchRule r s) :
    ruleReduct? r b .schematic = some (applyBindings b r.right) := by
  obtain ⟨left,right,cap,reads,vars⟩ := ordinary_spec ok
  rw [matchRule_eq_matchPattern cap] at hit
  rw [left.free_names,right.free_names] at vars
  rw [MatchedOccurrences.schematic_reduct quiet hit (left.supports right vars) reads,
    applyBindingsScoped_zero_of_binderFree _ _ _ right.binderFree]

private theorem agreement {r : RewriteRule} {t : Pattern} (ok : ordinary r = true)
    (test : t.hasCanonicalBinderMetadata ∨ r.left.freeFvarNames.Nodup) :
    Inputs.schematic.matchLeft r t = matchRule r t :=
  MatchedOccurrences.identical (.inr (ordinary_spec ok).2.2.1) test .schematic

theorem compatible_inverse {p : Slots} {r s} (ok : compatible p r s = true) :
    compatible (fun c => (p c).symm) s r = true := by
  simp only [compatible,Bool.and_eq_true,Layout.aligned_iff] at ok ⊢
  exact ⟨⟨⟨⟨⟨ok.1.1.1.1.2,ok.1.1.1.1.1⟩,ok.1.1.2⟩,ok.1.1.1.2⟩,ok.1.2.inverse⟩,ok.2.inverse⟩

theorem tables_inverse {p : Slots} {a b} (ok : tables p a b = true) :
    tables (fun c => (p c).symm) b a = true := by
  rw [tables,decide_eq_true_eq] at ok ⊢
  generalize a.rewrites = xs at ok ⊢
  generalize b.rewrites = ys at ok ⊢
  induction ok with
  | nil => exact .nil
  | cons h _ ih => exact .cons (compatible_inverse h) ih

def uniqueMatch : List Bindings → Option Bindings
  | [bs] => some bs
  | _ => none

/-- Checked replay on two supplied redexes. A changed or forged initial
witness, a failed destination match, or an unrelated result fails replay. -/
def replayAt (p : Slots) (a b : LanguageDef.Source) (env : Engine.RelationEnv) (t u : Pattern) :
    Witness → Option (Witness × Pattern)
  | w@(.rule i _ []) => do
    guard (Layout.aligned p t u)
    let v ← checkStep env a t w
    let row ← b.rewrites[i]?
    let bindings ← uniqueMatch (matchRule row u)
    let w' := Witness.rule i bindings []
    let z ← checkStep env b u w'
    guard (Layout.aligned p v z)
    return (w',z)
  | _ => none

/-- Replay an event carried by a query's history. The first-order source
redex is determined by the row and its recorded substitution. -/
def replay (p : Slots) (a b : LanguageDef.Source) (env : Engine.RelationEnv) : Witness → Option Witness
  | w@(.rule i bs []) => do
    let row ← a.rewrites[i]?
    let t := applyBindings bs row.left
    let u ← Layout.image (V := Control.TermView.ofPattern) p t
    return (← replayAt p a b env t u w).1
  | _ => none

theorem replayAt_sound {p : Slots} {a b env t u w w' z}
    (ok : replayAt p a b env t u w = some (w',z)) :
    Rel p t u ∧ StepValid env b u w' z ∧ ∃ v, StepValid env a t w v ∧ Rel p v z := by
  unfold replayAt at ok
  split at ok
  next i bs =>
    simp only [guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,shape,v,src,r,_,ds,_,z',target,_,same,eq⟩ := ok
    split at shape <;> try contradiction
    cases eq
    split at same <;> try contradiction
    exact ⟨(Layout.aligned_iff (V := Control.TermView.ofPattern) ..).mp (by assumption),(checkStep_eq_some_iff ..).mp target,v,
      (checkStep_eq_some_iff ..).mp src,(Layout.aligned_iff (V := Control.TermView.ofPattern) ..).mp (by assumption)⟩
  next => contradiction

theorem move_match {p : Slots} {r s : RewriteRule} {t u : Pattern} {bs : Bindings}
    (ok : compatible p r s = true) (input : Rel p t u) (matched : bs ∈ matchRule r t) :
    ∃ ds, matchRule s u = [ds] ∧ EnvAt p r.left bs ds ∧ Rel p (applyBindings bs r.right) (applyBindings ds s.right) := by
  simp only [compatible,Bool.and_eq_true,Layout.aligned_iff] at ok
  obtain ⟨⟨⟨⟨⟨_,_⟩,src⟩,dst⟩,lhs⟩,rhs⟩ := ok
  obtain ⟨left,right,cap,_,used⟩ := ordinary_spec src
  obtain ⟨left',_,cap',_,_⟩ := ordinary_spec dst
  obtain ⟨ds,read,aligned⟩ := corresponding_match left left' lhs input (by rwa [←matchRule_eq_matchPattern cap])
  exact ⟨ds,(matchRule_eq_matchPattern cap' _).trans read,aligned,substitute right rhs (fun x mem => aligned x (used x mem))⟩

theorem replay_match {p : Slots} {a b : LanguageDef.Source} {r s : RewriteRule} {i t u bs}
    (env : Engine.RelationEnv) (src : a.rewrites[i]? = some r) (dst : b.rewrites[i]? = some s)
    (ok : compatible p r s = true) (input : Rel p t u) (matched : bs ∈ matchRule r t) :
    ∃ ds, matchRule s u = [ds] ∧ EnvAt p r.left bs ds ∧ Rel p (applyBindings bs r.right) (applyBindings ds s.right) ∧
      replay p a b env (.rule i bs []) = some (.rule i ds []) ∧
      replayAt p a b env t u (.rule i bs []) = some (.rule i ds [],applyBindings ds s.right) := by
  obtain ⟨ds,found,bindings,pair⟩ := move_match ok input matched
  simp only [compatible,Bool.and_eq_true,List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨⟨quiet,quiet'⟩,one⟩,two⟩,_⟩,_⟩ := ok
  have hit : ds ∈ matchRule s u := by simp [found]
  have dest : StepValid env b u (.rule i ds []) (applyBindings ds s.right) :=
    .rule dst ((Fixed.included (ordinary_spec two).2.2.1 u).subset hit)
      (quiet' ▸ PremisesValid.nil ds) (output two quiet' hit)
  have old : StepValid env a t (.rule i bs []) (applyBindings bs r.right) :=
    .rule src ((Fixed.included (ordinary_spec one).2.2.1 t).subset matched)
      (quiet ▸ PremisesValid.nil bs) (output one quiet matched)
  have result : replayAt p a b env t u (.rule i bs []) = some (.rule i ds [],applyBindings ds s.right) := by
    simp only [replayAt,guard,(Layout.aligned_iff (V := Control.TermView.ofPattern) ..).mpr input,
      (Layout.aligned_iff (V := Control.TermView.ofPattern) ..).mpr pair,(checkStep_eq_some_iff ..).mpr old,
      dst,found,uniqueMatch,(checkStep_eq_some_iff ..).mpr dest,bind,Option.bind,pure,ite_true]
  have shape := (ordinary_spec one).1
  have was := matchPattern_correct ((matchRule_eq_matchPattern (ordinary_spec one).2.2.1 t) ▸ matched) shape.isMatchCorrect
  refine ⟨ds,found,bindings,pair,?_,result⟩
  simp [replay,src,was,(Layout.image_iff (V := Control.TermView.ofPattern) ..).mpr input,result]

/-- Exact replay suffices when comparing repeated captures literally
cannot distinguish two spellings of a bound variable. -/
theorem move_step_exact {p : Slots} {a b env t u w v} (rows : tables p a b = true) (input : Rel p t u)
    (exactInputs : t.hasCanonicalBinderMetadata ∨ ∀ r ∈ a.rewrites, r.left.freeFvarNames.Nodup)
    (edge : StepValid env a t w v) : ∃ w' z, replay p a b env w = some w' ∧
      replayAt p a b env t u w = some (w',z) ∧ StepValid env b u w' z ∧ Rel p v z := by
  rw [tables,decide_eq_true_eq,List.forall₂_iff_get] at rows
  cases edge with
  | @rule _ _ i r bs final_ ws src matched premises out =>
    obtain ⟨inside,same⟩ := List.getElem?_eq_some_iff.mp src
    let j : Fin b.rewrites.length := ⟨i,rows.1 ▸ inside⟩
    let s := b.rewrites.get j
    have read : b.rewrites[i]? = some s := List.getElem?_eq_getElem j.isLt
    have ok : compatible p r s = true := by simpa [List.get_eq_getElem,same,s,j] using rows.2 i inside j.isLt
    have valid := ok
    simp only [compatible,Bool.and_eq_true,List.isEmpty_iff] at valid
    rw [agreement valid.1.1.1.2 (exactInputs.imp_right fun h => h r (List.mem_of_getElem? src))] at matched
    obtain ⟨ds,_,_,rel,rebuilt,checked⟩ := replay_match env src read ok input matched
    simp only [compatible,Bool.and_eq_true,List.isEmpty_iff] at ok
    rw [ok.1.1.1.1.1] at premises
    cases premises
    rw [output ok.1.1.1.2 ok.1.1.1.1.1 matched] at out
    obtain rfl := Option.some.inj out
    exact ⟨_,_,rebuilt,checked,(replayAt_sound checked).2.1,rel⟩

open Correctness.BinderProjection (witness)

private theorem erased {p : Slots} {t u} (rel : Rel p t u) :
    Rel p (Pattern.eraseBinderMetadata t) (Pattern.eraseBinderMetadata u) := by
  cases rel with
  | @leaf t opaqueTerm =>
    apply Layout.Related.leaf
    change Pattern at t
    cases t <;> first | rfl | cases opaqueTerm
  | @node c xs ys children =>
    change Rel p (Pattern.apply c xs).eraseBinderMetadata (Pattern.apply c ys).eraseBinderMetadata
    simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map]
    apply Layout.Related.node
    intro i
    have pair := children i
    cases a : xs[i]? <;> cases b : ys[p c i]? <;> simp [a,b] at pair ⊢
    exact erased pair
termination_by Control.TermView.ofPattern.size t
decreasing_by
  exact Control.TermView.ofPattern.size_arg (Control.TermView.ofPattern.view_build c xs) (List.mem_of_getElem? a)

private theorem respell {p : Slots} {a b env} {t u : Pattern} {w v}
    (rows : tables p a b = true) (eq : t.eraseBinderMetadata = u.eraseBinderMetadata)
    (edge : StepValid env a t w v) :
    ∃ w' z, StepValid env a u w' z ∧ witness w = witness w' ∧
      v.eraseBinderMetadata = z.eraseBinderMetadata := by
  rw [tables,decide_eq_true_eq,List.forall₂_iff_get] at rows
  cases edge with
  | @rule _ _ i r bs _ _ src hit prem out =>
    obtain ⟨inside,same⟩ := List.getElem?_eq_some_iff.mp src
    have row := rows.2 i inside (rows.1 ▸ inside)
    simp only [List.get_eq_getElem,same,compatible,Bool.and_eq_true,List.isEmpty_iff] at row
    have quiet : r.premises = [] := row.1.1.1.1.1
    rw [quiet] at prem
    cases prem
    obtain ⟨ds,read,values⟩ := Correctness.BinderProjection.matchAt (r' := r) rfl eq hit
    obtain ⟨z,made,result⟩ := Correctness.BinderProjection.produceAt (r' := r) rfl values out
    exact ⟨_,_,.rule src read (quiet ▸ PremisesValid.nil ds) made,
      by rw [witness,witness,values], result⟩

/-- Move a scoped contraction on a named input. The history replays
on canonical spellings. Both ends are lifted to the actual input terms,
preserving the chosen rules and captured terms up to binder spelling.
The values can differ literally when a permutation changes which of
two equal captures is seen first. -/
theorem move_step {p : Slots} {a b env t u w v} (rows : tables p a b = true)
    (input : Rel p t u) (edge : StepValid env a t w v) :
    ∃ w' z, StepValid env b u w' z ∧ Rel p v.eraseBinderMetadata z.eraseBinderMetadata ∧
      ∃ before after result, witness w = witness before ∧ witness after = witness w' ∧
        replay p a b env before = some after ∧
        replayAt p a b env t.eraseBinderMetadata u.eraseBinderMetadata before = some (after,result) ∧
        result.eraseBinderMetadata = z.eraseBinderMetadata := by
  obtain ⟨before,v₀,old,src,val⟩ := respell rows t.eraseBinderMetadata_idempotent.symm edge
  obtain ⟨after,z₀,done,read,target,rel⟩ := move_step_exact rows (erased input)
    (.inl t.eraseBinderMetadata_hasCanonicalBinderMetadata) old
  obtain ⟨w',z,new,dst,val'⟩ := respell (tables_inverse rows) u.eraseBinderMetadata_idempotent target
  exact ⟨w',z,new,by rw [val,← val']; exact erased rel,
    before,after,z₀,src,dst,done,read,val'⟩

#print axioms move_step_exact
#print axioms move_step

/-- Legal occurrences retain both directions of replay. -/
def Event (p : Slots) (a b : LanguageDef.Source) (env : Engine.RelationEnv) (w w' : Witness) :=
  replay p a b env w = some w' ∧ replay (fun c => (p c).symm) b a env w' = some w

open EvaluationPremiseMachine (row? requests? run runAt table scan Clause)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight)

private theorem plain_row {r : RewriteRule} (quiet : r.premises = []) : row? r = some ⟨r,[]⟩ := by
  simp [row?,requests?,quiet]

private theorem scan_related {p : Slots} {a b : LanguageDef.Source} (ok : tables p a b = true)
    (env : Engine.RelationEnv) (call call' : Pattern → EvaluationPremiseMachine.Answers) {t u : Pattern}
    (input : Rel p t u) : List.Forall₂ (Layout.PairBy (Event p a b env) (Rel p))
      (scan (table a) call t) (scan (table b) call' u) := by
  rw [tables,decide_eq_true_eq,List.forall₂_iff_get] at ok
  apply scan_by_ordinal call call' ok.1
  intro i inside other
  let r := a.rewrites[i]
  let s := b.rewrites[i]
  have src : a.rewrites[i]? = some r := List.getElem?_eq_getElem inside
  have dst : b.rewrites[i]? = some s := List.getElem?_eq_getElem other
  have compat : compatible p r s = true := ok.2 i inside other
  have data := compat
  simp only [compatible,Bool.and_eq_true,List.isEmpty_iff] at data
  obtain ⟨⟨⟨⟨⟨quiet,quiet'⟩,one⟩,two⟩,_⟩,_⟩ := data
  change List.Forall₂ _ ((row? r).toList.flatMap _) ((row? s).toList.flatMap _)
  rw [plain_row quiet,plain_row quiet']
  simp only [Option.toList_some,List.flatMap_singleton,Clause.fire,EvaluationPremiseMachine.resume]
  cases word : matchRule r t with
  | nil =>
    have no : matchRule s u = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro ds found
      obtain ⟨bs,back,_,_⟩ := move_match (compatible_inverse compat) input.inverse found
      simp [word] at back
    simp [no]
  | cons bs rest =>
    have len := matchPattern_length_le_one (ordinary_spec one).1 t
    rw [← matchRule_eq_matchPattern (ordinary_spec one).2.2.1,word] at len
    obtain rfl : rest = [] := by simpa using len
    obtain ⟨ds,read,_,answer,fwd,_⟩ := replay_match env src dst compat input (word ▸ List.mem_cons_self)
    obtain ⟨bs',backRead,_,_,back,_⟩ := replay_match env dst src (compatible_inverse compat) input.inverse (read ▸ List.mem_cons_self)
    obtain rfl : bs' = bs := by simpa [word] using backRead.symm
    simp only [read,List.flatMap_singleton,List.filterMap_cons,List.filterMap_nil,reduct one,reduct two,Option.map_some]
    exact .cons ⟨⟨fwd,back⟩,answer⟩ .nil

theorem ordered {p : Slots} {a b : Program} {env} (control : check p a.code b.code = true)
    (guest : tables p a.language b.language = true) :
    Layout.Ordered p (a.code.strategy a.language env) (b.code.strategy b.language env)
      a.scan b.scan (Event p a.language b.language env) := by
  refine ⟨data_present control,fun c => ((check_iff ..).mp control c).2,?_⟩
  intro t u pair
  have pos (v : Pattern) : 0 < sourceHeight v := by cases v <;> simp [sourceHeight]
  simp only [Program.scan,run]
  cases h : sourceHeight t with
  | zero => have := pos t; omega
  | succ =>
    cases k : sourceHeight u with
    | zero => have := pos u; omega
    | succ => exact scan_related guest env _ _ pair

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Relayout.Captures
