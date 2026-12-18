module

public import Mettapedia.Languages.MeTTa.Relay.InductionEquations
public import Mettapedia.Validation.MeTTa.Relay.TransparentComparison

/-!
# Replay of local induction principles and their clients

The input supplies family names and motive levels, not the types of
the operations. Reconstruct them from the declarations in the prefix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.InductionPrinciple

open Mettapedia.Languages.MeTTa.Relay
open InductionArticle SignatureFormation InductionClient
open Mettapedia.Languages.MeTTa.Relay.InductionPrinciple
open Mettapedia.Validation.MeTTa.Relay.SignatureFormation
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization
open NumbersWithIdentity

variable (config : ReviewOptions)

local notation "R" => NumbersWithIdentity.rules config.levels
local notation "S₀" => NumbersWithIdentity.setting config.levels

/-- Exact row identity is carried into the check; a constructor,
a definition or an unrelated declaration cannot act as the family. -/
abbrev Located (ds : List Item) := {q : Request // Item.family q.family ∈ ds}

def locate (name : DeclName) (level : Nat) : (ds : List Item) → Option (Located ds)
  | [] => none
  | .family d :: tail =>
      if d.name = name then some ⟨⟨d,level⟩,.head _⟩
      else (locate name level tail).map (fun q => ⟨q.val,.tail _ q.property⟩)
  | .definition _ :: tail =>
      (locate name level tail).map (fun q => ⟨q.val,.tail _ q.property⟩)

def bindOne (s : Frame) (valid : CtxFormed R s.context) (q : Request) :
    Except Stop {t : Frame // Local R s q t} :=
  if fresh : resolve s.names q.key = none then
    match gen : principle q.family q.level with
    | none => .error (.shape q.family.name)
    | some D =>
      match named : read s.names D with
      | none => .error (.unknown q.family.name)
      | some T =>
        match formation config s.context valid T with
        | none => .error (.kind q.family.name)
        | some h => .ok ⟨s.add q.key T,.intro fresh gen named h.down⟩
  else .error (.clash q.family.name)

variable {ds : List Item}

def bindAll : (s : Frame) → CtxFormed R s.context → (ops : List (Located ds)) →
    Except Stop {t : Frame // Scope R ds s (ops.map Subtype.val) t}
  | s,_,[] => .ok ⟨s,.nil⟩
  | s,h,q::qs => do
    let scopedStep ← bindOne config s h q.val
    let finish ← bindAll scopedStep.val (scopedStep.property.formed h) qs
    return ⟨finish.val,.cons q.property scopedStep.property finish.property⟩

def replay (ops : List (Located ds)) (clients : List Claim) :
    Except Stop (InductionClient.Review R ds (ops.map Subtype.val) clients) := do
  let base ← library config Frame.empty .nil ds
  have good := base.property.formed (S₀).levels .nil
  let final ← bindAll config base.val good ops
  have valid := final.property.formed good
  if ok : clients.all (fun c => (judge config final.val valid c).isSome) then
    return ⟨base.val,final.val,base.property,final.property,by
      intro c member
      exact ⟨_,(Option.get _ (List.all_eq_true.mp ok c member)).property⟩⟩
  else throw .query

theorem sound {ops : List (Located ds)} {clients : List Claim}
    (pass : (replay config ops clients).toOption.isSome = true) :
    ∃ (s : Frame), CtxFormed R s.context ∧
      (∀ q ∈ ops, ∃ D, principle q.val.family q.val.level = some D ∧ Declared s q.val.key D) ∧
      ∀ c ∈ clients, ∃ B w, read s.names c.type.erase = some B ∧ read s.names c.term.erase = some w ∧
        Typed R .nil (TelescopeAbstraction.closeTerm s.context w)
          (TelescopeAbstraction.closeType s.context B) := by
  cases h : replay config ops clients with
  | error why => simp [h,Except.toOption] at pass
  | ok reviewed =>
    exact ⟨reviewed.context,reviewed.formed (S₀).levels,
      fun q member => (reviewed.bound.lookup (List.mem_map_of_mem member)).2,
      fun _ inside => reviewed.discharge (S₀).levels inside⟩

theorem prior {n : Nat} {Γ : Ctx Tower.Head n} {A : Tm Tower.Head n}
    (good : CtxFormed R (.snoc Γ A)) : CtxFormed R Γ ∧ IsType R Γ A := by
  cases good with | snoc ok ty => exact ⟨ok,ty⟩

/-- Validate supplied constants in dependency order, checking
written domains as well as the terms used at runtime. -/
def instantiate : {n : Nat} → (Γ : Ctx Tower.Head n) → CtxFormed R Γ →
    (σ : ATm.ASub Tower.Head n 0) → Option (PLift (ASubstMor R Γ .nil σ))
  | _,.nil,_,_ => some ⟨fun i => i.elim0⟩
  | _,.snoc Γ A,good,σ => do
    let τ := fun i => σ i.succ
    let tail ← instantiate Γ (prior config good).1 τ
    let next ← ExecutableWrittenChecking.check S₀ (facts _) (roots _) (heads _)
      (algebra _) (NumbersWithIdentity.formed config.levels) (ExecutableNumbersWithIdentity.choices config.levels)
      (ExecutableNumbersWithIdentity.reducer config.levels) config.fuel .nil .nil
      (σ 0) (subst (ATm.eraseSub τ) A) ((prior config good).2.substitute tail.down.erase)
    return ⟨by
      intro i
      cases i using Fin.cases with
      | zero =>
        rw [Ctx.lookup_snoc_zero,TelescopeAbstraction.subst_prior]
        exact next.down
      | succ i =>
        rw [Ctx.lookup_snoc_succ,TelescopeAbstraction.subst_prior]
        exact tail.down i⟩

def supply (s : Frame) (vs : Supply) :
    Option {σ : ATm.ASub Tower.Head s.size 0 // Supplies s vs σ} :=
  if count : vs.length = s.size then
    let pos (i : Fin s.size) : Fin vs.reverse.length := ⟨i.val,by simp [count]⟩
    let row (i : Fin s.size) := vs.reverse.get (pos i)
    if found : ∀ i, resolve s.names (row i).1 = some (.var i) then
      some ⟨fun i => (row i).2,count,by
        intro i
        refine ⟨(row i).1,?_,found i⟩
        rw [List.getElem?_eq_getElem (pos i).isLt]
        rfl⟩
    else none
  else none

open Mettapedia.Languages.MeTTa.Relay.TransparentComparison

open Mettapedia.Languages.MeTTa.Relay.InductionEquations

def prepare (ops : List (Located ds)) (vs : Supply) :
    Except Stop (Environment R ds (ops.map Subtype.val) vs) := do
  let checked ← replay config ops []
  let some values := supply checked.context vs | throw .query
  let some typed := instantiate config checked.context.context (checked.formed (S₀).levels)
    values.val | throw .query
  return ⟨checked,values.val,values.property,typed.down⟩

variable {vs : Supply} {qs : List Request}

def test (e : Environment R ds qs vs) (c : Comparison) : Option (PLift (e.holds c)) :=
  Mettapedia.Validation.MeTTa.Relay.TransparentComparison.compare config
    e.context.context (e.context.formed (S₀).levels) (reading e.values) ⟨.nil,e.typed.erase⟩ c

def interpret (ops : List (Located ds)) (vs : Supply) (c : Comparison) :
    Except Stop (InstanceAt R ds (ops.map Subtype.val) vs c) := do
  let e ← prepare config ops vs
  let some proof := test config e c | throw .query
  return e.apply proof.down

def checkLaw (s : Frame) (valid : CtxFormed R s.context) (r : Reading s)
    (mode : r.Valid R) (q : Request) (i : Nat) :
    Option (PLift (∃ eq, law q i = some eq ∧ Agrees R s r eq.compare)) :=
  match law q i with
  | none => none
  | some eq => do
    let proof ← Mettapedia.Validation.MeTTa.Relay.TransparentComparison.compare config
      s valid r mode eq.compare
    return ⟨eq,rfl,proof.down⟩

def certify (ops : List (Located ds)) (vs : Supply) :
    Except Stop {e : Environment R ds (ops.map Subtype.val) vs // e.lawful} := do
  let e ← prepare config ops vs
  let run := checkLaw config e.context.context (e.context.formed (S₀).levels)
    (reading e.values) ⟨.nil,e.typed.erase⟩
  let requests := ops.map Subtype.val
  if valid : requests.all (fun q =>
      (List.range q.family.constructors.length).all (fun i => (run q i).isSome)) then
    return ⟨e,by
      intro q member i inside
      have each := List.all_eq_true.mp valid q member
      have tried := List.all_eq_true.mp each i (List.mem_range.mpr inside)
      exact ((run q i).get tried).down⟩
  else throw .query

def accepts (ops : List (Located ds)) (vs : Supply) (cs : List Comparison) : Bool :=
  match certify config ops vs with
  | .error _ => false
  | .ok e => cs.all (fun c => (test config e.val c).isSome)

theorem accepts_iff (ops : List (Located ds)) (vs : Supply) (cs : List Comparison) :
    accepts config ops vs cs = true ↔ accepts config ops vs [] = true ∧
      ∀ c ∈ cs, accepts config ops vs [c] = true := by
  cases h : certify config ops vs <;> simp [accepts,h,List.all_eq_true]

theorem accepts_sound {ops : List (Located ds)} {cs : List Comparison}
    (pass : accepts config ops vs cs = true) :
    ∃ e : Environment R ds (ops.map Subtype.val) vs, e.lawful ∧ ∀ c ∈ cs, e.holds c := by
  unfold accepts at pass
  cases h : certify config ops vs with
  | error why => simp [h] at pass
  | ok e =>
    rw [h] at pass
    exact ⟨e.val,e.property,fun c member => ((test config e.val c).get
      (List.all_eq_true.mp pass c member)).down⟩

theorem realizes {ops : List (Located ds)} {cs : List Comparison}
    (pass : accepts config ops vs cs = true) (c : Comparison) (inside : c ∈ cs) :
    Nonempty (Realization R ds (ops.map Subtype.val) vs c) := by
  obtain ⟨e,obeys,eqs⟩ := accepts_sound config pass
  exact ⟨e.realize obeys (eqs c inside)⟩

/-- Retain the reason for a failed signature check at the interface. -/
def compute (ops : List (Located ds)) (vs : Supply) (cs : List Comparison) : Except Stop Bool := do
  let e ← certify config ops vs
  return cs.all (fun c => (test config e.val c).isSome)

theorem compute_iff (ops : List (Located ds)) (vs : Supply) (cs : List Comparison) :
    compute config ops vs cs = .ok true ↔ accepts config ops vs cs = true := by
  cases h : certify config ops vs <;> simp [h,compute,accepts,bind,Except.bind,pure,Except.pure]

end Mettapedia.Validation.MeTTa.Relay.InductionPrinciple
