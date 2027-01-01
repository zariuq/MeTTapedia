module

public import Mettapedia.GSLT.Compilation.EvaluationContraction
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.Blocks

/-! # Execution rows of the emitted evaluator module

The generated theory ends in one rewrite block. This projection reads that
block from the emitted module. A separate finite comparison can certify that
the ordinary elaborator preserved its rules' operational fields in order,
while inferring additional types in the rule contexts.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
namespace Administration
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine)
open Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Blocks (finalRules)

def rawRows (code : Code) := code.module_.theories.flatMap finalRules

private theorem map_member {A B E : Type*} (f : A → Except E B) {xs : List A} {ys : List B}
    (read : xs.mapM f = .ok ys) {x : A} (inXs : x ∈ xs) :
    ∃ y ∈ ys, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases inXs
  | cons a rest ih =>
    cases h : f a with
    | error err => simp [List.mapM_cons,h,bind,Except.bind] at read
    | ok b =>
      cases hr : rest.mapM f with
      | error err => simp [List.mapM_cons,h,hr,bind,Except.bind] at read
      | ok bs =>
        simp only [List.mapM_cons,h,hr,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at read
        subst ys
        rcases List.mem_cons.mp inXs with rfl | later
        · exact ⟨b,List.mem_cons_self,h⟩
        · obtain ⟨y,mem,ok⟩ := ih hr later
          exact ⟨y,List.mem_cons_of_mem _ mem,ok⟩

/-- The selected emitter retains the original rule order, including the
optional guest prefix for programs whose premises call the guest itself. -/
theorem emitted_rows_for {lang : LanguageDef.Source} {spec : Mettapedia.GSLT.Control.AuthoredEvaluation.Spec}
    {keep : Bool} {selected : RootSelection lang} {code : Code} (emitted : emitFor lang spec keep selected = .ok code) :
    code.layout = layout lang ∧ code.sort = (layout lang).state ∧ ∃ parts roots,
      lang.terms.mapM (constructorCode (layout lang) spec) = .ok parts ∧
      selected.val.mapM (fun (r,i) => liftRule (layout lang) lang r i) = .ok roots ∧
      rawRows code = (if keep then lang.rewrites else []) ++
        (parts.flatMap Prod.snd ++ lang.typeNames.map (haltRule (layout lang)) ++ roots.flatten) := by
  unfold emitFor at emitted
  cases p : lang.terms.mapM (constructorCode (layout lang) spec) with
  | error err => simp [p,bind,Except.bind] at emitted
  | ok parts =>
    cases rs : selected.val.mapM (fun (r,i) => liftRule (layout lang) lang r i) with
    | error err => simp [p,rs,bind,Except.bind] at emitted
    | ok roots =>
      simp only [p,rs,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at emitted
      subst code
      exact ⟨rfl,rfl,parts,roots,rfl,rfl,by cases keep <;>
        simp [rawRows,finalRules,LanguageDef.ModuleSource.StaticInterface.Blocks.blockList]⟩

private theorem emitted_rows {m : Machine} {code : Code} (emitted : emit m = .ok code) :
    ∃ parts roots,
      m.language.terms.mapM (constructorCode (layout m.language) m.spec) = .ok parts ∧
      m.language.rewrites.zipIdx.mapM (fun (r,i) => liftRule (layout m.language) m.language r i) = .ok roots ∧
      rawRows code = parts.flatMap Prod.snd ++ m.language.typeNames.map (haltRule (layout m.language)) ++ roots.flatten := by
  simpa only [Bool.false_eq_true,↓reduceIte,List.nil_append] using (emitted_rows_for (keep := false) emitted).2.2

/-- All administrative rows for each admitted constructor really occur in
the final rewrite block of the module returned by the emitter. -/
theorem emitted_administration {m : Machine} {code : Code} (emitted : emit m = .ok code)
    {g : GrammarRule} (declared : g ∈ m.language.terms) :
    ∃ slots, slots.map OperandSlot.index = m.spec.order g.label ∧
      (∀ s ∈ slots, ∃ x, g.params[s.index]? = some (.simple x (.base s.sort))) ∧
      controlRules (layout m.language) m.spec g slots ⊆ rawRows code := by
  obtain ⟨parts,roots,checked,_,inventory⟩ := emitted_rows emitted
  obtain ⟨⟨types,rules⟩,atPart,ok⟩ := map_member _ checked declared
  obtain ⟨slots,order,valid,rfl⟩ := constructor_slots _ _ _ ok
  refine ⟨slots,order,valid,?_⟩
  intro r hr
  rw [inventory]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,atPart,hr⟩))

theorem emitted_halt {m : Machine} {code : Code} (emitted : emit m = .ok code)
    {sort : String} (declared : sort ∈ m.language.typeNames) :
    haltRule (layout m.language) sort ∈ rawRows code := by
  obtain ⟨_,_,_,_,inventory⟩ := emitted_rows emitted
  rw [inventory]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem declared))

theorem emitted_contraction {m : Machine} {code : Code} (emitted : emit m = .ok code)
    {r : RewriteRule} {index : Nat} (atSource : m.language.rewrites[index]? = some r)
    {sort : String} (atSort : .base sort ∈ Uniform.WellFormedCheck.ruleSorts m.language r) :
    contractionRule (layout m.language) r index sort ((layout m.language).wrapperName r) ∈ rawRows code := by
  obtain ⟨parts,roots,_,checked,inventory⟩ := emitted_rows emitted
  obtain ⟨batch,mem,lowered⟩ := map_member _ checked (List.mk_mem_zipIdx_iff_getElem?.mpr atSource)
  rw [inventory]
  apply List.mem_append_right
  apply List.mem_flatten.mpr
  refine ⟨batch,mem,?_⟩
  change liftRule (layout m.language) m.language r index = .ok batch at lowered
  unfold liftRule at lowered
  dsimp only at lowered
  split at lowered
  · contradiction
  · change Except.ok _ = Except.ok batch at lowered
    obtain rfl := Except.ok.inj lowered
    exact List.mem_map.mpr ⟨sort,List.mem_filterMap.mpr ⟨.base sort,atSort,rfl⟩,rfl⟩

def operationalRow (r : RewriteRule) := {r with typeContext := []}

/-- The ordinary reader can infer or reorder a rule's type context.
This test compares the name, sides, premises and binding declaration
of each actual rule, retaining their order and multiplicity. -/
def readerPreserves (code : Code) (entry : ModuleProgram.Entry) : Bool :=
  (rawRows code).map operationalRow == entry.language.eraseBinderMetadata.rewrites.map operationalRow

theorem same_firing {r s : RewriteRule} (same : operationalRow r = operationalRow s) (a b : Pattern) :
    Fires r a b ↔ Fires s a b := by
  have l := congrArg RewriteRule.left same
  have p := congrArg RewriteRule.premises same
  have u := congrArg RewriteRule.right same
  have d := congrArg RewriteRule.bindings same
  change r.left = s.left at l
  change r.premises = s.premises at p
  change r.right = s.right at u
  change r.bindings = s.bindings at d
  have sites : captureSites r = captureSites s := by simp [captureSites,l,p]
  have sameOutput (bs : Mettapedia.OSLF.MeTTaIL.Match.Bindings) : ruleReduct? r bs = ruleReduct? s bs :=
    congrFun (ruleReduct?_congr l u sites d) bs
  simp only [Fires,p,matchRule_congr l u p d,sameOutput]

theorem fires_ignores_context (rule : RewriteRule) (a b : Pattern) :
    Fires {rule with typeContext := []} a b ↔ Fires rule a b :=
  same_firing (show operationalRow {rule with typeContext := []} = operationalRow rule from rfl) a b

/-- Check the operational fields at an individual row. Other rows may
legitimately require further elaboration, for example expansion of an
arrow-valued constructor slot. -/
def rereadAt? (code : Code) (entry : ModuleProgram.Entry) (index : Nat) : Option RewriteRule := do
  let before ← (rawRows code)[index]?
  let after_ ← entry.language.eraseBinderMetadata.rewrites[index]?
  guard (operationalRow before = operationalRow after_)
  return after_

theorem rereadAt_spec {code : Code} {entry : ModuleProgram.Entry} {i : Nat} {raw cooked : RewriteRule}
    (atSource : (rawRows code)[i]? = some raw) (certified : rereadAt? code entry i = some cooked) :
    entry.language.eraseBinderMetadata.rewrites[i]? = some cooked ∧ cooked.name = raw.name ∧
      ∀ a b, Fires cooked a b ↔ Fires raw a b := by
  cases h : entry.language.eraseBinderMetadata.rewrites[i]? with
  | none => simp [rereadAt?,atSource,h] at certified
  | some row =>
    by_cases same : operationalRow raw = operationalRow row
    · simp [rereadAt?,atSource,h,same,guard] at certified
      subst cooked
      exact ⟨rfl,(congrArg RewriteRule.name same).symm,fun a b => (same_firing same a b).symm⟩
    · simp [rereadAt?,atSource,h,same,guard] at certified

/-- At each index the same premise-free firing survives the comparison.
The rule itself is read from the elaborator's output. -/
theorem reread_index {code : Code} {entry : ModuleProgram.Entry} (checked : readerPreserves code entry = true)
    {i : Nat} {raw : RewriteRule} (atRaw : (rawRows code)[i]? = some raw) :
    ∃ row, entry.language.eraseBinderMetadata.rewrites[i]? = some row ∧ row.name = raw.name ∧
      ∀ a b, Fires row a b ↔ Fires raw a b := by
  have table := beq_iff_eq.mp checked
  change (rawRows code).map operationalRow = entry.language.eraseBinderMetadata.rewrites.map operationalRow at table
  have one := congrArg (fun rs : List RewriteRule => rs[i]?) table
  simp only [List.getElem?_map,atRaw,Option.map_some] at one
  cases h : entry.language.eraseBinderMetadata.rewrites[i]? with
  | none => simp [h] at one
  | some row =>
    rw [h] at one
    have same := Option.some.inj one
    exact ⟨row,rfl,(congrArg RewriteRule.name same).symm,fun a b => (same_firing same a b).symm⟩

theorem Fires.reread_step {code : Code} {entry : ModuleProgram.Entry} (check : readerPreserves code entry = true)
    (env : RelationEnv) {r : RewriteRule} (mem : r ∈ rawRows code) {a b : Pattern} (fired : Fires r a b) :
    Fixed.Step env entry.language.eraseBinderMetadata a b := by
  obtain ⟨i,at_⟩ := List.getElem?_of_mem mem
  obtain ⟨row,atRow,_,agree⟩ := reread_index check at_
  exact ((agree a b).mpr fired).step env (List.mem_of_getElem? atRow)

/-- A constructor's first semantic descent appears as a firing of an actual
row in the emitted module. Its child sort is read from the guest grammar. -/
theorem emitted_focus {m : Machine} {code : Code} (emitted : emit m = .ok code)
    {g : GrammarRule} (inGrammar : g ∈ m.language.terms) (active : g.label ∉ m.spec.values)
    {i : Nat} {rest : List Nat} (order : m.spec.order g.label = i :: rest) :
    ∃ r ∈ rawRows code, r.name = (layout m.language).stem ++ "Focus_" ++ g.label ∧
      ∀ (args : Fin g.params.length → Pattern) (k out : Pattern),
      Fires r ((whole ((layout m.language).eval g.category) g (layout m.language).forbidden).render args k) out ↔
        renderDecision (layout m.language) m.spec g k (m.spec.declaration.inspect () (.apply g.label (List.ofFn args))) = some out := by
  obtain ⟨slots,original,valid,published⟩ := emitted_administration emitted inGrammar
  cases slots with
  | nil => simp [order] at original
  | cons p tail =>
    have first := valid p List.mem_cons_self
    obtain ⟨name,field⟩ := first
    have read : readSlot g p.index = .ok p := by cases p; simp [readSlot,field]
    have fits : p.index < g.params.length := by obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp field; exact h
    obtain ⟨r,mem,identified,fired⟩ := focus_row (layout m.language) m.spec g p tail active fits
    refine ⟨r,published mem,identified,?_⟩
    intro args k out
    have selectedOrder := original.symm
    rw [fired,inspect_focus (layout m.language) m.spec g args k active p _ selectedOrder read fits]
    exact ⟨fun h => congrArg some h.symm,fun h => (Option.some.inj h).symm⟩

end Administration
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering
