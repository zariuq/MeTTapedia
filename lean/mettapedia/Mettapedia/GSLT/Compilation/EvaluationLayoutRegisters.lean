module

public import Mettapedia.GSLT.Compilation.EvaluationSelectedReading

/-! # Checking a frame transfer with the register names written by its producer

Read the operands and continuation from the candidate's left side. Both sides
must reconstruct from these same distinct registers. The rule name is preserved
in the source table and does not participate in this unlabelled observation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep

structure Registers (n : Nat) where
  args : Fin n → String
  outer : String

def fvar? : Pattern → Option String
  | .fvar x => some x
  | _ => none

def fromFields (n : Nat) (fields : List Pattern) (k : Pattern) : Option (Registers n) := do
  let names ← fields.mapM fvar?
  if size : names.length = n then
    return ⟨fun i => names[i.val]'(size.symm ▸ i.isLt), ← fvar? k⟩
  else none

def Registers.read {n : Nat} {avoid : List String} (view : OperandView n avoid) (p : Pattern) : Option (Registers n) :=
  match view,p with
  | .whole ..,.apply _ [.apply _ args,k] => fromFields n args k
  | .focused _ _ index,.apply _ [a,.apply _ rest] => do
    let k ← rest.getLast?
    fromFields n (rest.dropLast.insertIdx index.val a) k
  | _,_ => none

def Registers.pattern {n : Nat} (r : Registers n) {avoid : List String} (v : OperandView n avoid) :=
  v.render (fun i => .fvar (r.args i)) (.fvar r.outer)

private theorem read_fields {n : Nat} (args : Fin n → String) (outer : String) :
    fromFields n (List.ofFn (fun i => Pattern.fvar (args i))) (.fvar outer) = some ⟨args,outer⟩ := by
  have names (xs : List String) : (xs.map Pattern.fvar).mapM fvar? = some xs := by
    induction xs with
    | nil => rfl
    | cons h t ih => simp [List.mapM_cons,ih,fvar?]
  have atNames : List.ofFn (fun i => Pattern.fvar (args i)) = (List.ofFn args).map Pattern.fvar := by
    simp [List.map_ofFn,Function.comp_def]
  unfold fromFields
  rw [atNames,names]
  simp [fvar?]

theorem Registers.read_pattern {n : Nat} {avoid : List String} (r : Registers n) (v : OperandView n avoid) :
    Registers.read v (r.pattern v) = some r := by
  obtain ⟨args,k⟩ := r
  cases v with
  | whole ctrl head => exact read_fields args k
  | focused ctrl frame pos =>
    let vars := List.ofFn (fun i => Pattern.fvar (args i))
    have reinstate : (vars.eraseIdx pos.val).insertIdx pos.val (.fvar (args pos)) = vars := by
      simpa [vars] using List.insertIdx_eraseIdx_getElem (l := vars) (n := pos.val) (by simp [vars])
    simp only [Registers.read,Registers.pattern,OperandView.render,List.getLast?_concat,List.dropLast_concat]
    change fromFields n ((vars.eraseIdx pos.val).insertIdx pos.val (.fvar (args pos))) (.fvar k) = _
    rw [reinstate]; exact read_fields args k

def Registers.separate {n : Nat} (r : Registers n) := (r.outer :: List.ofFn r.args).Nodup

instance {n : Nat} (r : Registers n) : Decidable r.separate := by unfold Registers.separate; infer_instance

private def assignment {n : Nat} (reg : Registers n) (vals : Fin n → Pattern) (k : Pattern) : Bindings :=
  (reg.outer,k) :: List.ofFn (fun i => (reg.args i,vals i))

private theorem instantiate {n : Nat} (r : Registers n) (sep : r.separate) {avoid : List String}
    (v : OperandView n avoid) (vals : Fin n → Pattern) (k : Pattern) :
    applyBindings (assignment r vals k) (r.pattern v) = v.render vals k := by
  obtain ⟨apart,unique⟩ := List.nodup_cons.mp sep
  have operands (i : Fin n) : applyBindings (assignment r vals k) (.fvar (r.args i)) = vals i := by
    have lookup : (List.ofFn (fun j => (r.args j,vals j))).find? (fun row => row.1 == r.args i) = some (r.args i,vals i) := by
      apply List.find?_eq_some_iff_getElem.mpr
      refine ⟨by simp,i,by simp,by simp,?_⟩
      intro j earlier
      simp only [List.getElem_ofFn,Bool.not_eq_eq_eq_not,Bool.not_true,beq_eq_false_iff_ne]
      intro same
      exact (Nat.ne_of_lt earlier) (congrArg Fin.val (List.nodup_ofFn.mp unique same))
    have different : r.outer ≠ r.args i := fun same => apart (List.mem_ofFn.mpr ⟨i,same.symm⟩)
    simp [assignment,applyBindings,different,lookup]
  rw [Registers.pattern,apply_render,funext operands]
  simp [assignment,applyBindings]

def readsTransfer {n : Nat} {avoid : List String} (s t : OperandView n avoid) (rule : RewriteRule) : Bool :=
  (Registers.read s rule.left).any fun r =>
    decide r.separate && isMatchCorrectAux rule.left && isMatchCorrectAux rule.right &&
    ({rule with typeContext := []} == controlRule rule.name [] (r.pattern s) (r.pattern t))

def transfer {n : Nat} {avoid : List String} (l : LanguageDef.Source) (s t : OperandView n avoid) : Bool :=
  (s.shape.select? l).any (readsTransfer s t)

/-- A change of focus permutes the same distinct variables. This is
why the selected rule can be used on terms with any display names. -/
theorem Registers.linear {n : Nat} {r : Registers n} (sep : r.separate)
    {avoid : List String} (v : OperandView n avoid) : (r.pattern v).freeFvarNames.Nodup := by
  have written := List.ofFn_comp' r.args Pattern.fvar
  have append (xs : List String) : Pattern.freeFvarNamesList (xs.map Pattern.fvar ++ [.fvar r.outer]) =
      xs ++ [r.outer] := by
    simpa [List.map_append] using RootQueries.free_fields (xs ++ [r.outer])
  have end_ := (List.perm_append_singleton r.outer (List.ofFn r.args)).symm.nodup sep
  cases v with
  | whole =>
    simpa only [pattern,OperandView.render,Pattern.freeFvarNames,Pattern.freeFvarNamesList,written,
      RootQueries.free_fields,List.append_nil] using end_
  | focused c f i =>
    have inside : i.val < (List.ofFn r.args).length := by simp
    have order : (r.args i :: (List.ofFn r.args).eraseIdx i.val).Perm (List.ofFn r.args) := by
      simpa using List.getElem_cons_eraseIdx_perm inside
    have ok := (order.append_right [r.outer]).symm.nodup end_
    simpa only [pattern,OperandView.render,Pattern.freeFvarNames,Pattern.freeFvarNamesList,
      written,List.eraseIdx_map,append,List.append_nil,List.nil_append,List.singleton_append,List.cons_append] using ok

theorem ControlShape.scoped_iff {q : ControlShape} {l : LanguageDef.Source} {r : RewriteRule}
    (sel : q.select? l = some r) (linear : r.left.freeFvarNames.Nodup)
    (bare : r.bindings = none) (ordinary : isMatchCorrectAux r.left)
    (env : Engine.RelationEnv) (xs : List Pattern) (other out : Pattern) :
    Step env l (q.input xs other) out ↔ Fires r (q.input xs other) out := by
  obtain ⟨rows,quiet⟩ := q.sole sel
  have exactAt : LocalReading env l (q.input xs other) := by
    apply Selected.local_reading (canonical := false) (by simp)
    intro row present i bs hit
    have same : row ∈ l.rewrites.filter (fun x => q.admits x.left) :=
      List.mem_filter.mpr ⟨present,q.admits_of_reading _ _ _ hit⟩
    rw [rows,List.mem_singleton] at same
    subst row
    have direct := leftByCapture_of_binderFree bare (binderFree_of_isMatchCorrectAux _ ordinary)
    simp [Selected.accepts,Selected.eligible,quiet,Uniform.DirectLeftMatching.admits,bare,direct,linear]
  exact (exists_congr (fun _ => exactAt.iff)).symm.trans (q.step_iff sel env xs other out)

theorem ControlShape.reading_iff {mode : Inputs} {q : ControlShape} {l : LanguageDef.Source} {r : RewriteRule}
    (sel : q.select? l = some r) (linear : r.left.freeFvarNames.Nodup)
    (bare : r.bindings = none) (ordinary : isMatchCorrectAux r.left)
    (env : Engine.RelationEnv) (xs : List Pattern) (other out : Pattern) :
    (∃ w, Inputs.StepValid mode env l (q.input xs other) w out) ↔ Fires r (q.input xs other) out := by
  cases mode with
  | literal => exact q.step_iff sel env xs other out
  | schematic => exact q.scoped_iff sel linear bare ordinary env xs other out

theorem transfer_reading_iff {mode : Inputs} {n : Nat} {avoid : List String} {l : LanguageDef.Source}
    {s t : OperandView n avoid} (checked : transfer l s t = true)
    (env : Engine.RelationEnv) (args : Fin n → Pattern) (k out : Pattern) :
    (∃ w, Inputs.StepValid mode env l (s.render args k) w out) ↔ out = t.render args k := by
  cases h : s.shape.select? l with
  | none => simp [transfer,h] at checked
  | some rule =>
    have read : readsTransfer s t rule = true := by simpa [transfer,h] using checked
    cases get : Registers.read s rule.left with
    | none => simp [readsTransfer,get] at read
    | some r =>
      obtain ⟨⟨⟨sep,left⟩,right⟩,eq⟩ := (by simpa [readsTransfer,get,Bool.and_eq_true] using read :
        ((r.separate ∧ isMatchCorrectAux rule.left = true) ∧ isMatchCorrectAux rule.right = true) ∧
        {rule with typeContext := []} = controlRule rule.name [] (r.pattern s) (r.pattern t))
      have lft : rule.left = r.pattern s := congrArg RewriteRule.left eq
      have rgt : rule.right = r.pattern t := congrArg RewriteRule.right eq
      have linear : rule.left.freeFvarNames.Nodup := lft.symm ▸ Registers.linear sep s
      have bare : rule.bindings = none := congrArg RewriteRule.bindings eq
      have only : (∃ w, Inputs.StepValid mode env l (s.render args k) w out) ↔ Fires rule (s.render args k) out := by
        cases s with
        | whole c h' => exact (ControlShape.first c h').reading_iff h linear bare left env (List.ofFn args) k out
        | focused c f i => exact (ControlShape.second c f).reading_iff h linear bare left env ((List.ofFn args).eraseIdx i.val ++ [k]) (args i) out
      rw [only,← fires_ignores_context rule,eq]
      rw [lft] at left
      rw [rgt] at right
      exact layout_instance_iff s t _ _ _ _ args k out left right _ (instantiate r sep s args k)

theorem transfer_step_iff {n : Nat} {avoid : List String} {l : LanguageDef.Source} {s t : OperandView n avoid}
    (checked : transfer l s t = true) (env : Engine.RelationEnv) (args : Fin n → Pattern) (k out : Pattern) :
    Step env l (s.render args k) out ↔ out = t.render args k :=
  transfer_reading_iff (mode := .schematic) checked env args k out

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration
