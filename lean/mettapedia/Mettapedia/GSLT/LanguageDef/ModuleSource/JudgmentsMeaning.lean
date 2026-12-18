module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
public import Mettapedia.TypeTheory.TelescopeJudgment

/-!
# The meaning of `Judgments` and `Inferences` rows: a telescope signature

The rows of a theory's `Judgments` and `Inferences` blocks (`ModuleSource.Judgments`) denote a
signature of hypothetical judgments over variables (`TelescopeJudgment.TSignature`), relative to a
model of the terms their patterns write.

* **Contexts** (`contexts`): de Bruijn contexts. A context is the number of variables in scope, a
  morphism is a renaming of variables, extension adds one variable of a sort, and lifting a
  renaming under `k` binders (`liftK`) keeps the bound variables and moves the others past them.
  Weakening is the shift by one (`weakening`).
* **A model** (`Model`): values over de Bruijn variables, on which renamings act functorially; the
  reading of a pattern at a sort, given the fresh names in scope (innermost first) and an
  assignment of the inference's formals (`Assign`: a formal of sort `A -> B` is a value over one
  bound variable); and the theory's equations and steps, as a relation stable under renaming.
  Reading commutes with renaming (`Model.read_ren`). A path (`Model.Path`) is zero or more steps,
  each between two sorts; with none, the two sorts agree. It is the closure of the model's steps,
  not a relation the model chooses, and it is stable under renaming (`Model.Path.ren`).
* **A judgment declaration is a judgment family** (`judgments`): a judgment is a declared form and
  the values at its places, renamings acting on the values.
* **An inference is a rule schema** (`signature`). Its slots are its judgment premises (`Leaf`):
  `fresh x:A in {…}` makes every premise inside it a slot that binds `x`, of sort `A`; `with j(…)
  in {…}` makes `j(…)` a hypothesis that every premise inside it assumes, read where it is written
  and weakened past the variables bound after it (`readFacts`). An instance at a judgment
  (`Instance`) is an assignment of the formals that reads the conclusion as the judgment and reads
  every premise and hypothesis; it satisfies every claim `[A] l == r`, `[A, B] l ~> r` or
  `[A, B] l ~>* r` (`Model.claim`), which is a side condition of the instance rather than a slot,
  since the theory's equations and steps are the model's relation. Moving an instance along a renaming moves its assignment (`Instance.ren`).
* **Sums** (`sum`): two signatures over the same judgments side by side, for the rules a theory
  supplies beside its rows.

Controls (`Controls`): the slots of a binder premise bind its variable and assume its hypothesis,
read where it is written; a hypothesis written outside the binder is weakened past it; a claim is
a side condition and no slot. Paths (`PathControls`): two steps and zero steps make paths; no path
goes backwards or uses an equation as a step; between two sorts a path needs a step.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.TypeTheory.ParametricJudgment
open Mettapedia.TypeTheory.TelescopeJudgment

/-! ## Renamings -/

/-- A renaming lifted under `k` bound variables: those stay, the others move along `f` past them. -/
def liftK (k : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ := if i < k then i else f (i - k) + k

theorem liftK_zero (f : ℕ → ℕ) : liftK 0 f = f := by
  funext i
  simp [liftK]

theorem liftK_lt {k i : ℕ} (h : i < k) (f : ℕ → ℕ) : liftK k f i = i := ite_eq_left h

theorem liftK_add (k : ℕ) (f : ℕ → ℕ) (i : ℕ) : liftK k f (i + k) = f i + k := by
  unfold liftK
  rw [ite_eq_right (by omega), Nat.add_sub_cancel]

theorem liftK_id (k : ℕ) : liftK k (fun i => i) = fun i => i := by
  funext i
  show (if i < k then i else i - k + k) = i
  split <;> omega

theorem liftK_comp (k : ℕ) (f g : ℕ → ℕ) :
    liftK k (fun i => g (f i)) = fun i => liftK k g (liftK k f i) := by
  funext i
  unfold liftK
  by_cases h : i < k
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by omega), Nat.add_sub_cancel]

theorem liftK_liftK (k m : ℕ) (f : ℕ → ℕ) : liftK k (liftK m f) = liftK (k + m) f := by
  funext i
  unfold liftK
  by_cases h : i < k
  · rw [ite_eq_left h, ite_eq_left (show i < k + m by omega)]
  · rw [ite_eq_right h]
    by_cases h' : i - k < m
    · rw [ite_eq_left h', ite_eq_left (show i < k + m by omega)]
      omega
    · rw [ite_eq_right h', ite_eq_right (show ¬ i < k + m by omega), Nat.sub_sub]
      omega

/-- Lifting under `l + m` variables, after weakening past `m`, is weakening after lifting under `l`.
-/
theorem liftK_shift (l m : ℕ) (f : ℕ → ℕ) (i : ℕ) : liftK (l + m) f (i + m) = liftK l f i + m := by
  unfold liftK
  by_cases h : i < l
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega), show i + m - (l + m) = i - l by omega]
    omega

/-! ## Models -/

/-- An assignment of an inference's formals: a formal of sort `A₁ -> … -> Aₖ -> B` is a value over
`k` bound variables, a formal of sort `B` a value over none. -/
abbrev Assign (Val : Type) := String → Option (ℕ × Val)

/-- An assignment moved along a renaming: a value over `k` bound variables moves under them. -/
def Assign.ren {Val : Type} (ren : (ℕ → ℕ) → Val → Val) (f : ℕ → ℕ) (a : Assign Val) :
    Assign Val :=
  fun x => (a x).map fun kv => (kv.1, ren (liftK kv.1 f) kv.2)

/-- **A model of the terms the rows write.** -/
structure Model where
  /-- Values over de Bruijn variables. -/
  Val : Type
  /-- A renaming of variables acting on values. -/
  ren : (ℕ → ℕ) → Val → Val
  ren_id : ∀ v, ren (fun i => i) v = v
  ren_comp : ∀ (f g : ℕ → ℕ) (v : Val), ren (fun i => g (f i)) v = ren g (ren f v)
  /-- The value a pattern writes at a sort, with the fresh names in scope (innermost first) and an
  assignment of the formals. -/
  read : TypeExpr → List String → Assign Val → Pattern → Option Val
  read_ren : ∀ (A : TypeExpr) (scope : List String) (a : Assign Val) (p : Pattern) (f : ℕ → ℕ),
    read A scope (a.ren ren f) p = (read A scope a p).map (ren (liftK scope.length f))
  /-- The theory's equations (`.equation`) and steps (`.step`) between values of two sorts. -/
  holds : Relation → TypeExpr → TypeExpr → Val → Val → Prop
  holds_ren : ∀ (r : Relation) (A B : TypeExpr) (v w : Val) (f : ℕ → ℕ),
    holds r A B v w → holds r A B (ren f v) (ren f w)

/-- **A path of steps**: `v` (of sort `A`) reaches `w` (of sort `B`) by zero or more of the
theory's steps, each between two sorts. With no step the sorts agree. -/
inductive Model.Path (M : Model) (A : TypeExpr) : TypeExpr → M.Val → M.Val → Prop
  | refl (v : M.Val) : M.Path A A v v
  | tail {B C : TypeExpr} {u v w : M.Val} :
      M.Path A B u v → M.holds .step B C v w → M.Path A C u w

/-- A path moves along a renaming, step by step. -/
theorem Model.Path.ren {M : Model} {A B : TypeExpr} {v w : M.Val} (f : ℕ → ℕ)
    (h : M.Path A B v w) : M.Path A B (M.ren f v) (M.ren f w) := by
  induction h with
  | refl v => exact .refl _
  | tail _ hs ih => exact .tail ih (M.holds_ren _ _ _ _ _ f hs)

/-- **The meaning of a claim**. Structural apartness compares two values of
one sort. It must survive every renaming of ambient variables, which may
identify them. The `depth` variables introduced by this premise stay fixed.
Two structurally distinct values may still be equated by the theory. -/
def Model.claim (M : Model) (c : Claim) (A B : TypeExpr) (v w : M.Val)
    (depth : ℕ := 0) : Prop :=
  match c with
  | .holds r => M.holds r A B v w
  | .path => M.Path A B v w
  | .apart => A = B ∧ ∀ f, M.ren (liftK depth f) v ≠ M.ren (liftK depth f) w

theorem Model.claim_ren {M : Model} (c : Claim) {A B : TypeExpr} {v w : M.Val} (f : ℕ → ℕ)
    {depth : ℕ} (h : M.claim c A B v w depth) :
    M.claim c A B (M.ren (liftK depth f) v) (M.ren (liftK depth f) w) depth := by
  cases c with
  | holds r => exact M.holds_ren r A B v w _ h
  | path => exact Model.Path.ren _ h
  | apart =>
      refine ⟨h.1, fun g => ?_⟩
      rw [← M.ren_comp, ← M.ren_comp, ← liftK_comp]
      exact h.2 _

theorem Model.apart_ne {M : Model} {A B : TypeExpr} {v w : M.Val} {depth : ℕ}
    (h : M.claim .apart A B v w depth) : v ≠ w := by
  simpa only [liftK_id, M.ren_id] using h.2 (fun i => i)

variable (M : Model)

theorem Assign.ren_id (a : Assign M.Val) : a.ren M.ren (fun i => i) = a := by
  funext x
  unfold Assign.ren
  cases a x with
  | none => rfl
  | some kv =>
      show some (kv.1, M.ren (liftK kv.1 fun i => i) kv.2) = some kv
      rw [liftK_id, M.ren_id]

theorem Assign.ren_comp (a : Assign M.Val) (f g : ℕ → ℕ) :
    a.ren M.ren (fun i => g (f i)) = (a.ren M.ren f).ren M.ren g := by
  funext x
  unfold Assign.ren
  cases a x with
  | none => rfl
  | some kv =>
      show some (kv.1, M.ren (liftK kv.1 fun i => g (f i)) kv.2) =
        some (kv.1, M.ren (liftK kv.1 g) (M.ren (liftK kv.1 f) kv.2))
      rw [liftK_comp, M.ren_comp]

/-! ## Contexts and judgments -/

/-- **De Bruijn contexts**: a context is the number of variables in scope, a morphism a renaming,
and a binder the sort of the variable it binds. -/
def contexts : Contexts.{0} where
  Ctx := ℕ
  Hom _ _ := ℕ → ℕ
  id _ := fun i => i
  comp f g := fun i => g (f i)
  Binder := TypeExpr
  ext n _ := n + 1
  lift _ f := liftK 1 f
  lift_id _ _ := liftK_id 1
  lift_comp _ f g := liftK_comp 1 f g

theorem liftAll_eq : ∀ (bs : List TypeExpr) {Γ Δ : ℕ} (f : ℕ → ℕ),
    contexts.liftAll (Γ := Γ) (Δ := Δ) bs f = liftK bs.length f
  | [], _, _, f => (liftK_zero f).symm
  | b :: bs, Γ, Δ, f => by
      change contexts.liftAll (Γ := Γ + 1) (Δ := Δ + 1) bs (liftK 1 f) = _
      rw [liftAll_eq bs (liftK 1 f), liftK_liftK, List.length_cons]

/-- Weakening is the shift by one. -/
def weakening : Weakening contexts where
  wk _ _ := fun i => i + 1
  natural _ f := by
    funext i
    exact liftK_add 1 f i

variable (decls : List Declaration)

/-- The places of a judgment form: its inputs, then its outputs. -/
def places (d : Declaration) : List TypeExpr := d.inputs ++ d.outputs

/-- **A judgment**: a declared form, by its position, and the values at its places. -/
abbrev Judgment := Fin decls.length × List M.Val

/-- A judgment moved along a renaming. -/
def actJ (f : ℕ → ℕ) (j : Judgment M decls) : Judgment M decls := (j.1, j.2.map (M.ren f))

theorem actJ_id (j : Judgment M decls) : actJ M decls (fun i => i) j = j := by
  obtain ⟨d, vs⟩ := j
  have e : M.ren (fun i => i) = id := funext M.ren_id
  simp [actJ, e]

theorem actJ_comp (f g : ℕ → ℕ) (j : Judgment M decls) :
    actJ M decls (fun i => g (f i)) j = actJ M decls g (actJ M decls f j) := by
  obtain ⟨d, vs⟩ := j
  have e : M.ren (fun i => g (f i)) = M.ren g ∘ M.ren f := funext (M.ren_comp f g)
  simp [actJ, e]

/-- **A judgment declaration is a judgment family**, the same in every context. -/
def judgments : Judgments contexts where
  J _ := Judgment M decls
  act f j := actJ M decls f j
  act_id j := actJ_id M decls j
  act_comp f g j := actJ_comp M decls f g j

/-! ## Reading calls -/

/-- The position of the declared form a call names. -/
def declIndex : (ds : List Declaration) → String → Option (Fin ds.length)
  | [], _ => none
  | d :: ds, h => if d.name = h then some ⟨0, by simp⟩ else (declIndex ds h).map Fin.succ

/-- The values of a call's arguments, read at the sorts of its places. -/
def readArgs (scope : List String) (a : Assign M.Val) :
    List TypeExpr → List Pattern → Option (List M.Val)
  | [], [] => some []
  | A :: As, p :: ps => (M.read A scope a p).bind fun v => (readArgs scope a As ps).map (v :: ·)
  | _, _ => none

/-- A call read as a judgment. -/
def readCall (scope : List String) (a : Assign M.Val) (c : Call) : Option (Judgment M decls) :=
  (declIndex decls c.head).bind fun d => (readArgs M scope a (places decls[d]) c.args).map (d, ·)

theorem readArgs_ren (scope : List String) (a : Assign M.Val) (f : ℕ → ℕ) :
    ∀ (As : List TypeExpr) (ps : List Pattern), readArgs M scope (a.ren M.ren f) As ps =
      (readArgs M scope a As ps).map (List.map (M.ren (liftK scope.length f)))
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | A :: As, p :: ps => by
      simp only [readArgs, M.read_ren, readArgs_ren scope a f As ps]
      cases M.read A scope a p <;> cases readArgs M scope a As ps <;> simp

theorem readCall_ren (scope : List String) (a : Assign M.Val) (f : ℕ → ℕ) (c : Call) :
    readCall M decls scope (a.ren M.ren f) c =
      (readCall M decls scope a c).map (actJ M decls (liftK scope.length f)) := by
  unfold readCall
  cases declIndex decls c.head with
  | none => rfl
  | some d =>
      simp only [Option.bind_some, readArgs_ren, Option.map_map]
      rfl

/-! ## Slots -/

/-- **A judgment premise of an inference**: the fresh variables in scope, innermost first, with
their sorts; the hypotheses over it, innermost first, each with the variables in scope where it is
written; and the call. -/
structure Leaf where
  scope : List (String × TypeExpr)
  facts : List (List (String × TypeExpr) × Call)
  call : Call

mutual
  /-- The judgment premises of a premise. -/
  def leaves (scope : List (String × TypeExpr)) (facts : List (List (String × TypeExpr) × Call)) :
      Premise → List Leaf
    | .call c => [⟨scope, facts, c⟩]
    | .fresh x A body => leavesList ((x, A) :: scope) facts body
    | .assuming fact body => leavesList scope ((scope, fact) :: facts) body
    | .proving _ _ _ _ _ => []

  /-- The judgment premises of a list of premises. -/
  def leavesList (scope : List (String × TypeExpr))
      (facts : List (List (String × TypeExpr) × Call)) : List Premise → List Leaf
    | [] => []
    | p :: ps => leaves scope facts p ++ leavesList scope facts ps
end

mutual
  theorem leaves_wf : ∀ (scope : List (String × TypeExpr))
      (facts : List (List (String × TypeExpr) × Call)),
      (∀ fact ∈ facts, fact.1.length ≤ scope.length) → ∀ (p : Premise),
      ∀ l ∈ leaves scope facts p, ∀ fact ∈ l.facts, fact.1.length ≤ l.scope.length
    | _, _, h, .call c, l, hl => by
        simp only [leaves, List.mem_singleton] at hl
        subst hl
        exact h
    | scope, facts, h, .fresh x A body, l, hl =>
        leavesList_wf ((x, A) :: scope) facts
          (fun fact hf => Nat.le_succ_of_le (h fact hf)) body l hl
    | scope, facts, h, .assuming fact body, l, hl =>
        leavesList_wf scope ((scope, fact) :: facts) (by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact Nat.le_refl _
          · exact h f hf) body l hl
    | _, _, _, .proving _ _ _ _ _, _, hl => by simp [leaves] at hl

  theorem leavesList_wf : ∀ (scope : List (String × TypeExpr))
      (facts : List (List (String × TypeExpr) × Call)),
      (∀ fact ∈ facts, fact.1.length ≤ scope.length) → ∀ (ps : List Premise),
      ∀ l ∈ leavesList scope facts ps, ∀ fact ∈ l.facts, fact.1.length ≤ l.scope.length
    | _, _, _, [], _, hl => by simp [leavesList] at hl
    | scope, facts, h, p :: ps, l, hl => by
        simp only [leavesList, List.mem_append] at hl
        rcases hl with hl | hl
        · exact leaves_wf scope facts h p l hl
        · exact leavesList_wf scope facts h ps l hl
end

/-- A claim `[A] l == r`, `[A, B] l ~> r` or `[A, B] l ~>* r` of an inference, with the fresh
variables in scope. -/
structure Condition where
  scope : List (String × TypeExpr)
  claim : Claim
  input : TypeExpr
  output : TypeExpr
  left : Pattern
  right : Pattern

mutual
  /-- The claims of a premise. -/
  def conditions (scope : List (String × TypeExpr)) : Premise → List Condition
    | .call _ => []
    | .fresh x A body => conditionsList ((x, A) :: scope) body
    | .assuming _ body => conditionsList scope body
    | .proving c A B l r => [⟨scope, c, A, B, l, r⟩]

  /-- The claims of a list of premises. -/
  def conditionsList (scope : List (String × TypeExpr)) : List Premise → List Condition
    | [] => []
    | p :: ps => conditions scope p ++ conditionsList scope ps
end

/-- The names of the variables in scope, innermost first. -/
def names (scope : List (String × TypeExpr)) : List String := scope.map Prod.fst

/-- The slots of an inference: its judgment premises. -/
def slots (r : Inference) : List Leaf := leavesList [] [] r.premises

theorem slots_wf (r : Inference) :
    ∀ l ∈ slots r, ∀ fact ∈ l.facts, fact.1.length ≤ l.scope.length :=
  leavesList_wf [] [] (fun _ h => by simp at h) r.premises

/-- The hypotheses of a slot `depth` variables deep: each read where it is written, then weakened
past the variables bound after it. -/
def readFacts (depth : ℕ) (a : Assign M.Val) :
    List (List (String × TypeExpr) × Call) → Option (List (Judgment M decls))
  | [] => some []
  | (sc, c) :: fs => (readCall M decls (names sc) a c).bind fun j =>
      (readFacts depth a fs).map (actJ M decls (· + (depth - sc.length)) j :: ·)

theorem readFacts_ren (depth : ℕ) (a : Assign M.Val) (f : ℕ → ℕ) :
    ∀ fs : List (List (String × TypeExpr) × Call), (∀ fact ∈ fs, fact.1.length ≤ depth) →
      readFacts M decls depth (a.ren M.ren f) fs =
        (readFacts M decls depth a fs).map (List.map (actJ M decls (liftK depth f)))
  | [], _ => rfl
  | (sc, c) :: fs, h => by
      have hsc : sc.length ≤ depth := h _ List.mem_cons_self
      have shift : (fun i => liftK sc.length f i + (depth - sc.length)) =
          fun i => liftK depth f (i + (depth - sc.length)) := by
        funext i
        rw [← liftK_shift, Nat.add_sub_cancel' hsc]
      simp only [readFacts, readCall_ren, names, List.length_map,
        readFacts_ren depth a f fs (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      cases readCall M decls (List.map Prod.fst sc) a c <;>
        cases readFacts M decls depth a fs <;>
        simp [← actJ_comp, shift]

/-! ## Instances -/

/-- **An instance of an inference** at a judgment: an assignment of its formals that reads its
conclusion as the judgment, reads its premises and hypotheses, and satisfies its claims. -/
structure Instance (r : Inference) (j : Judgment M decls) where
  assign : Assign M.Val
  concl : readCall M decls [] assign r.conclusion = some j
  premises : ∀ l ∈ slots r, (readCall M decls (names l.scope) assign l.call).isSome
  facts : ∀ l ∈ slots r, (readFacts M decls l.scope.length assign l.facts).isSome
  conditions : ∀ c ∈ conditionsList [] r.premises, ∃ v w,
    M.read c.input (names c.scope) assign c.left = some v ∧
    M.read c.output (names c.scope) assign c.right = some w ∧
    M.claim c.claim c.input c.output v w (names c.scope).length

variable {M decls}

/-- An instance moved along a renaming. -/
def Instance.ren {r : Inference} {j : Judgment M decls} (f : ℕ → ℕ) (i : Instance M decls r j) :
    Instance M decls r (actJ M decls f j) where
  assign := i.assign.ren M.ren f
  concl := by rw [readCall_ren, i.concl, List.length_nil, liftK_zero]; rfl
  premises l hl := by
    rw [readCall_ren, Option.isSome_map]
    exact i.premises l hl
  facts l hl := by
    rw [readFacts_ren M decls _ _ f _ (slots_wf r l hl), Option.isSome_map]
    exact i.facts l hl
  conditions c hc := by
    obtain ⟨v, w, hv, hw, hh⟩ := i.conditions c hc
    exact ⟨_, _, by rw [M.read_ren, hv]; rfl, by rw [M.read_ren, hw]; rfl,
      Model.claim_ren _ _ hh⟩

theorem Instance.heq {r : Inference} {j j' : Judgment M decls} (hj : j = j')
    {i : Instance M decls r j} {i' : Instance M decls r j'} (h : i.assign = i'.assign) :
    HEq i i' := by
  subst hj
  cases i
  cases i'
  simp only at h
  subst h
  rfl

theorem get_readCall_ren (scope : List String) (a : Assign M.Val) (f : ℕ → ℕ) (c : Call)
    (h : (readCall M decls scope (a.ren M.ren f) c).isSome)
    (h' : (readCall M decls scope a c).isSome) :
    (readCall M decls scope (a.ren M.ren f) c).get h =
      actJ M decls (liftK scope.length f) ((readCall M decls scope a c).get h') := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp h'
  have e := readCall_ren M decls scope a f c
  rw [hj] at e
  simp only [e, hj, Option.map_some, Option.get_some]

theorem get_readFacts_ren (depth : ℕ) (a : Assign M.Val) (f : ℕ → ℕ)
    (fs : List (List (String × TypeExpr) × Call)) (wf : ∀ fact ∈ fs, fact.1.length ≤ depth)
    (h : (readFacts M decls depth (a.ren M.ren f) fs).isSome)
    (h' : (readFacts M decls depth a fs).isSome) :
    (readFacts M decls depth (a.ren M.ren f) fs).get h =
      ((readFacts M decls depth a fs).get h').map (actJ M decls (liftK depth f)) := by
  obtain ⟨js, hjs⟩ := Option.isSome_iff_exists.mp h'
  have e := readFacts_ren M decls depth a f fs wf
  rw [hjs] at e
  simp only [e, hjs, Option.map_some, Option.get_some]

variable (M decls)

/-! ## The signature -/

variable (rows : List Inference)

/-- **The rows' signature**: a rule schema per inference, a slot per judgment premise. -/
def signature : TSignature contexts (judgments M decls) where
  Op := Fin rows.length
  Slot o := Fin (slots rows[o]).length
  binds o s := ((slots rows[o])[s].scope.map Prod.snd).reverse
  Inst o _ j := Instance M decls rows[o] j
  premise {o} {_} {_} i s :=
    (readCall M decls (names (slots rows[o])[s].scope) i.assign (slots rows[o])[s].call).get
      (i.premises _ (List.getElem_mem _))
  instAct f _ i := i.ren f
  premise_act {o} {_} {_} f _ i s := by
    have hl : contexts.liftAll (((slots rows[o])[s].scope.map Prod.snd).reverse) f =
        liftK (names (slots rows[o])[s].scope).length f :=
      (liftAll_eq _ f).trans (by simp [names]; rfl)
    exact (get_readCall_ren _ i.assign f _ _ _).trans
      (congrArg (fun g => actJ M decls g _) hl.symm)
  instAct_id i := Instance.heq (actJ_id M decls _) (Assign.ren_id M _)
  instAct_comp f g _ i := Instance.heq (actJ_comp M decls f g _) (Assign.ren_comp M _ f g)
  assumes {o} {_} {_} i s :=
    (readFacts M decls (slots rows[o])[s].scope.length i.assign (slots rows[o])[s].facts).get
      (i.facts _ (List.getElem_mem _))
  assumes_act {o} {_} {_} f _ i s := by
    have hl : contexts.liftAll (((slots rows[o])[s].scope.map Prod.snd).reverse) f =
        liftK (slots rows[o])[s].scope.length f :=
      (liftAll_eq _ f).trans (by simp; rfl)
    exact (get_readFacts_ren _ i.assign f _ (slots_wf rows[o] _ (List.getElem_mem _)) _ _).trans
      (congrArg (fun g => List.map (actJ M decls g) _) hl.symm)

/-! ## Sums -/

/-- **Two signatures side by side** over the same judgments. -/
def sum {C : Contexts.{0}} {Jd : Judgments C} (σ τ : TSignature C Jd) : TSignature C Jd where
  Op := σ.Op ⊕ τ.Op
  Slot o := match o with
    | .inl o => σ.Slot o
    | .inr o => τ.Slot o
  binds o s := match o, s with
    | .inl o, s => σ.binds o s
    | .inr o, s => τ.binds o s
  Inst o _ j := match o with
    | .inl o => σ.Inst o j
    | .inr o => τ.Inst o j
  premise {o} {_} {_} i s := match o, i, s with
    | .inl _, i, s => σ.premise i s
    | .inr _, i, s => τ.premise i s
  instAct {o} {_} {_} f {_} i := match o, i with
    | .inl _, i => σ.instAct f i
    | .inr _, i => τ.instAct f i
  premise_act {o} {_} {_} f {_} i s := by
    cases o with
    | inl o => exact σ.premise_act f i s
    | inr o => exact τ.premise_act f i s
  instAct_id {o} {_} {_} i := by
    cases o with
    | inl o => exact σ.instAct_id i
    | inr o => exact τ.instAct_id i
  instAct_comp {o} {_} {_} {_} f g {_} i := by
    cases o with
    | inl o => exact σ.instAct_comp f g i
    | inr o => exact τ.instAct_comp f g i
  assumes {o} {_} {_} i s := match o, i, s with
    | .inl _, i, s => σ.assumes i s
    | .inr _, i, s => τ.assumes i s
  assumes_act {o} {_} {_} f {_} i s := by
    cases o with
    | inl o => exact σ.assumes_act f i s
    | inr o => exact τ.assumes_act f i s

/-! ## Controls -/

namespace Controls

/-- `fresh x:Expr in {with lookup(x, A) in {eq(x, x, A)}}`: one slot, binding `x` and assuming
`lookup(x, A)`, read with `x` in scope. -/
example : leavesList [] [] [Judgments.Controls.binderPremise] =
    [⟨[("x", .base "Expr")], [([("x", .base "Expr")], ⟨"lookup", [.fvar "x", .fvar "A"]⟩)],
      ⟨"eq", [.fvar "x", .fvar "x", .fvar "A"]⟩⟩] := rfl

/-- A hypothesis written outside the binder is read with nothing in scope and weakened past the
variable the binder adds. -/
example : leavesList [] []
    [.assuming ⟨"h", [.fvar "A"]⟩ [.fresh "x" (.base "Expr") [.call ⟨"j", [.fvar "x"]⟩]]] =
    [⟨[("x", .base "Expr")], [([], ⟨"h", [.fvar "A"]⟩)], ⟨"j", [.fvar "x"]⟩⟩] := rfl

/-- A claim is no slot: it is a side condition, with the variables in scope. -/
example : leavesList [] [] [.fresh "x" (.base "Expr")
    [.proving (.holds .equation) (.base "Expr") (.base "Expr") (.fvar "x") (.fvar "x")]] = [] :=
  rfl

example : conditionsList [] [.fresh "x" (.base "Expr")
    [.proving (.holds .equation) (.base "Expr") (.base "Expr") (.fvar "x") (.fvar "x")]] =
    [⟨[("x", .base "Expr")], .holds .equation, .base "Expr", .base "Expr", .fvar "x", .fvar "x"⟩] :=
  rfl

/-- A path claim is a side condition too. -/
example : conditionsList [] [.proving .path (.base "Expr") (.base "Level") (.fvar "a") (.fvar "b")]
    = [⟨[], .path, .base "Expr", .base "Level", .fvar "a", .fvar "b"⟩] := rfl

/-- Lifting under one binder keeps the bound variable and moves the others past it. -/
example : liftK 1 (· + 5) 0 = 0 ∧ liftK 1 (· + 5) 3 = 8 := by decide

/-- Lifting is not the plain renaming: under a binder, variable `0` stays. -/
example : liftK 1 (· + 5) 0 ≠ 0 + 5 := by decide

end Controls

/-! ## Path controls -/

namespace PathControls

/-- Two sorts. -/
abbrev E : TypeExpr := .base "Expr"
abbrev L : TypeExpr := .base "Level"

/-- **A model with steps**: values are numbers, a step adds one, within a sort or from `Expr` to
`Level`; two numbers of the same parity are equal. No pattern is read. -/
abbrev model : Model where
  Val := ℕ
  ren _ v := v
  ren_id _ := rfl
  ren_comp _ _ _ := rfl
  read _ _ _ _ := none
  read_ren _ _ _ _ _ := rfl
  holds
    | .step, A, B, v, w => (A = B ∨ (A = E ∧ B = L)) ∧ w = v + 1
    | .equation, _, _, v, w => v % 2 = w % 2
  holds_ren _ _ _ _ _ _ h := h

/-- A step is one value further. -/
theorem step_succ {A B : TypeExpr} {v w : model.Val} (h : model.holds .step A B v w) :
    w = v + 1 :=
  And.right h

/-- A path never decreases the value, and with the same value it stays in its sort. -/
theorem path_mono {A B : TypeExpr} {u w : model.Val} (h : model.Path A B u w) :
    u ≤ w ∧ (u = w → A = B) := by
  induction h with
  | refl v => exact ⟨Nat.le_refl v, fun _ => rfl⟩
  | tail _ hs ih =>
    have hw := step_succ hs
    obtain ⟨hle, _⟩ := ih
    refine ⟨?_, fun h => ?_⟩
    · rw [hw]
      exact Nat.le_succ_of_le hle
    · rw [h, hw] at hle
      exact absurd hle (Nat.not_succ_le_self _)

/-- Two steps make a path. -/
example : model.claim .path E E 0 2 :=
  Model.Path.tail (Model.Path.tail (Model.Path.refl (M := model) (A := E) 0)
    (And.intro (Or.inl rfl) rfl)) (And.intro (Or.inl rfl) rfl)

/-- Zero steps make a path within a sort. -/
example : model.claim .path E E 3 3 := Model.Path.refl (M := model) (A := E) 3

/-- A path between two sorts, by a step from one to the other. -/
example : model.claim .path E L 0 1 :=
  Model.Path.tail (Model.Path.refl (M := model) (A := E) 0)
    (And.intro (Or.inr (And.intro rfl rfl)) rfl)

/-- Negative: no path goes backwards. -/
example : ¬ model.claim .path E E 2 0 := fun h => absurd (path_mono h).1 (by decide)

/-- Negative: the equations relate `2` and `0`, but a path uses steps only. -/
example : model.claim (.holds .equation) E E 2 0 ∧ ¬ model.claim .path E E 2 0 :=
  And.intro (show (2 : ℕ) % 2 = 0 % 2 from rfl) (fun h => absurd (path_mono h).1 (by decide))

/-- The two numerals are distinct, even though parity equates them. -/
example : model.claim .apart E E 2 0 ∧ model.claim (.holds .equation) E E 2 0 :=
  ⟨⟨rfl, fun _ => (show (2 : ℕ) ≠ 0 by decide)⟩, rfl⟩

example : ¬ model.claim .apart E E 2 2 := fun h => Model.apart_ne h rfl

example : ¬ model.claim .apart E L 2 0 := fun h => (by decide : E ≠ L) h.1

/-- Negative: between two sorts there is no path without a step. -/
example : ¬ model.claim .path E L 0 0 := fun h => absurd ((path_mono h).2 rfl) (by decide)

/-- Negative: a path of two steps is not one step. -/
example : ¬ model.claim (.holds .step) E E 0 2 := fun h => absurd (step_succ h) (by decide)

end PathControls

end Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
