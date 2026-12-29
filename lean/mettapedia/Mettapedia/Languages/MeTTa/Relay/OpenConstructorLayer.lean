module

import all Init.Prelude

public import Mettapedia.Languages.MeTTa.Relay.ConstructorLayer
public import Mettapedia.Languages.MeTTa.Relay.ConstructorTyping
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyAccessTyping

/-!
# Opening a constructor equation under arbitrary binders

The declared methods and field plans suffice to forecast one step.
Index and field terms may depend on the caller's context. No test
for a closed arithmetic interpretation of the indices is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ConstructorLayer

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths
open InductionArticle (Article Entry Valid Term)
open InductionPrinciple (Opened next)
open InductionClient (Request)
open InductionEquations (Equation constructor shared law)

variable {n m width : Nat} {d : Article} {qs : List Shape} {body : Term n}

/-- Traverse the actual arguments, instantiating each remaining
domain in turn. Only recursive fields add method arguments. -/
def children (d : Article) (op : Term n) :
    List Shape → Term n → List (Term n) → Option (List (Term n) × List (Term n))
  | [], t, [] => do
    let args ← spine d.name t []
    return (args.drop d.params, [])
  | q :: rest, .pi A B, x :: xs => do
    let (indices, later) ← children d op rest (inst0 x B) xs
    let job := bundle d.name d.params .call q A x op
    guard (job.isSome == q.needed)
    return (indices, job.toList ++ later)
  | _, _, _ => none

private theorem next_open (f x : Term n) : subst (subst0 x) (next f) = .app f x := by
  change Tm.app (inst0 x (rename wk f)) x = _
  rw [inst0_rename_wk]

private theorem open_jobs (x : Term n) (prior : List (Term n)) (op : Term n)
    {A : Term n} {q : Shape} (fits : Fits d.name width q A) :
    let stored := bundle d.name d.params .call q (rename wk A) (.var 0) (rename wk op)
    (prior.map (rename wk) ++ stored.toList).map (subst (subst0 x)) =
      prior ++ (bundle d.name d.params .call q A x op).toList := by
  have lifted : Fits d.name width q (rename wk A) := by
    simpa using fits.substitute d.name width (renSub wk)
  have change := bundle_subst d.name d.params .call lifted (.var 0) (rename wk op) (subst0 x)
  have lower (y : Term n) : subst (subst0 x) (rename wk y) = y := inst0_rename_wk x y
  dsimp only
  rw [lower, lower, show subst (subst0 x) (.var 0) = x from rfl] at change
  rw [List.map_append, change]
  simp [Function.comp_def, lower]
  cases bundle d.name d.params .call q (rename wk A) (.var 0) (rename wk op) <;> rfl

/-- Specializing a generated law on the actual fields gives the
same left side, right side and result type as walking those fields.
The prior list records hypotheses pending from earlier fields. -/
theorem actual_fields (good : Opened d.name width qs body)
    (xs : List (Term n)) (length : xs.length = qs.length)
    (ctor motive op arm : Term n) (prior : List (Term n)) :
    ∃ eq indices calls, constructor d qs body ctor motive op arm prior = some eq ∧
      children d op qs body xs = some (indices, calls) ∧
      supply eq xs = some ⟨.app (applyArgs motive indices) (applyArgs ctor xs),
        .app (applyArgs op indices) (applyArgs ctor xs),
        applyArgs (applyArgs arm xs) (prior ++ calls)⟩ := by
  induction xs generalizing qs body ctor motive op arm prior with
  | nil =>
    cases good with
    | field => contradiction
    | target args count =>
      simp [constructor, children, spine_apply, spine, atChild_apply, supply]
  | cons x xs ih =>
    cases good with
    | target => contradiction
    | @field _ q qs A B fits rest =>
      have lifted : Fits d.name width q (rename wk A) := by
        simpa using fits.substitute d.name width (renSub wk)
      let older := prior.map (rename wk) ++
        (bundle d.name d.params .call q (rename wk A) (.var 0) (rename wk op)).toList
      obtain ⟨eq, built⟩ := Option.isSome_iff_exists.mp <|
        InductionEquations.constructor_some (d := d) rest
          (next ctor) (rename wk motive) (rename wk op) (next arm) older
      have moved := InductionEquations.constructor_subst (d := d) rest
          (subst0 x) (next ctor) (rename wk motive) (rename wk op) (next arm) older
      have lower (y : Term n) : subst (subst0 x) (rename wk y) = y := inst0_rename_wk x y
      have jobs := open_jobs (d := d) x prior op fits
      rw [built, Option.map_some, next_open, next_open, lower, lower] at moved
      unfold older at moved
      rw [jobs] at moved
      let extra := bundle d.name d.params .call q A x op
      obtain ⟨eq', indices, calls, built', measured, opened⟩ :=
        ih (rest.substitute (subst0 x)) (Nat.succ.inj length)
          (.app ctor x) motive op (.app arm x) (prior ++ extra.toList)
      obtain rfl := Option.some.inj (built'.symm.trans moved)
      refine ⟨eq.bind A, indices, extra.toList ++ calls, ?_, ?_, ?_⟩
      · unfold older at built
        simp [constructor, bundle_some d.name d.params .call lifted, built]
      · change children d op qs (inst0 x B) xs = _ at measured
        simp [children, measured, extra, bundle_some d.name d.params .call fits]
      · rw [supply]
        change supply (eq.change (subst0 x)) xs = _
        rw [opened, applyArgs_cons, applyArgs_cons, List.append_assoc]

/-- Specialize an actual declared equation at any ambient scope. The
type of the opened constructor supplies the indices and the pending
calls; the case body comes from the same labelled method vector.
This is a substitution theorem, not an admission test on the inputs. -/
theorem at_constructor {q : Request} (ok : Valid q.family)
    (tag : Fin q.family.constructors.length) (header fields : List (Term n))
    (length : header.length = q.family.params + 1 + q.family.constructors.length)
    (count : fields.length = q.family.constructors[tag].printed.length) :
    let row := q.family.constructors[tag]
    let ps := header.take q.family.params
    let op := applyArgs (.const q.key) header
    let subject := applyArgs (.const row.label) (ps ++ fields)
    ∃ eq tail motive arm indices calls,
      law q tag.val = some eq ∧
      InductionPrinciple.specialize (liftClosed row.body) ps = some tail ∧
      header[q.family.params]? = some motive ∧ header[q.family.params+1+tag.val]? = some arm ∧
      children q.family op row.printed tail fields = some (indices, calls) ∧
      supply (eq.change Fin.elim0) (header ++ fields) = some
        ⟨.app (applyArgs motive indices) subject, .app (applyArgs op indices) subject,
          applyArgs arm (fields ++ calls)⟩ := by
  intro row ps op subject
  have pm : q.family.params < header.length := by omega
  have am : q.family.params + 1 + tag.val < header.length := by omega
  have size : ps.length = q.family.params := by
    rw [List.length_take]; omega
  obtain ⟨eq, h, start⟩ := at_position_in ok tag header length
  obtain ⟨w, _, _, _, _, entries⟩ := ok
  have raw := Opened.of_decl (entries row (List.getElem_mem tag.isLt)).2
  have lifted : Opened q.family.name w (List.replicate ps.length .data ++ row.printed)
      (liftClosed row.body : Term n) := by
    rw [size]
    simpa only [subst_renSub, liftClosed] using
      raw.substitute (renSub (Fin.elim0 : Ren 0 n))
  obtain ⟨tail, openTail, ready⟩ := lifted.supply ps
  obtain ⟨arms, indices, calls, built, jobs, read⟩ :=
    actual_fields (d := q.family) ready fields count (applyArgs (.const row.label) ps)
      header[q.family.params] op header[q.family.params+1+tag.val] []
  refine ⟨eq, tail, _, _, indices, calls, h, openTail, List.getElem?_eq_getElem pm,
    List.getElem?_eq_getElem am, jobs, ?_⟩
  have staged : supply (eq.change Fin.elim0) header = some arms := by
    rw [← start, shared]
    simp [List.getElem?_eq_getElem pm, List.getElem?_eq_getElem am]
    exact Option.bind_eq_some_iff.mpr ⟨tail, openTail, built⟩
  rw [supply_append, staged, Option.bind_some, read]
  simp only [subject, more, List.nil_append]

open SignatureFormation (sortAt)
open InductionEquations (Arguments)
open TypedEquality TypedEquality.Normalization
open ConstantSubstitution
open ProductRecursion (send)

variable {S : Setting Tower.Head Nat} {Γ : Ctx Tower.Head m}
    {v : Values Tower.Head m} {ρ : Sub Tower.Head n m}

/-- The equality observer in a fixed interpretation of the named
operations and variables. The interpretation need not be closed. -/
def EquationAt (R : Rules Tower.Head) (Δ : Ctx Tower.Head m)
    (env : Values Tower.Head m) (locals : Sub Tower.Head n m) (eq : Equation n) :=
  Equal R Δ (send sortAt env locals eq.left) (send sortAt env locals eq.right)
    (send sortAt env locals eq.type)

theorem supply_agrees (facts : FormFacts S.R S.roles) (wf : CtxFormed S.R Γ)
    {eq result : Equation n} {xs : List (Term n)} {A : Tm Tower.Head m}
    (lawful : EquationAt S.R Γ v ρ eq)
    (typed : Arguments S.R Γ (send sortAt v ρ eq.type)
      (xs.map (send sortAt v ρ)) (xs.map (send sortAt v ρ)) A)
    (applied : supply eq xs = some result) :
    send sortAt v ρ result.type = A ∧ EquationAt S.R Γ v ρ result := by
  induction xs generalizing eq with
  | nil =>
    cases applied
    have empty {U V} (h : Arguments S.R Γ U [] [] V) : U = V := by cases h; rfl
    exact ⟨empty typed, lawful⟩
  | cons x xs ih =>
    rw [supply] at applied
    obtain ⟨T, l, r⟩ := eq
    cases T <;> try contradiction
    cases l <;> try contradiction
    cases r <;> try contradiction
    rename_i a t b c
    let next : Equation n := ⟨inst0 x t, inst0 x b, inst0 x c⟩
    simp only [send, Tm.mapHead, interpret, List.map_cons] at typed
    cases typed with
    | cons h tail =>
      refine ih (eq := next) ?_ ?_ applied
      · simp only [EquationAt, send, Tm.mapHead, Tm.mapHead_inst0,
          interpret, interpret_inst0, next] at lawful ⊢
        have pair := Derivable.appCong lawful h
        obtain ⟨left, right⟩ := Equal.typed (S := S) pair wf
        exact .trans (.symm (Typed.beta_preserve facts wf left).2)
          (.trans pair (Typed.beta_preserve facts wf right).2)
      · simpa only [next, send, Tm.mapHead_inst0, interpret_inst0] using tail

open SignatureFormation (Frame)
open TransparentComparison (Reading Agrees)

/-- Interpret names through the same module reading as the checked
equation, then through an ordinary typed substitution to the client.
Only names resolved in that equation are consulted. -/
def meaning {s : Frame} (r : Reading s) (θ : Sub Tower.Head r.size m) :
    Values Tower.Head m :=
  fun key => subst (subComp θ r.assign) (ConstructorTyping.lookup s.names key)

theorem at_reading {s : Frame} {r : Reading s} {θ : Sub Tower.Head r.size m}
    {eq : Equation 0} (ok : Agrees S.R s r eq.compare)
    (env : SubstMor S.R r.target Γ θ) (locals : Sub Tower.Head n m) :
    EquationAt S.R Γ (meaning r θ) locals (eq.change Fin.elim0) := by
  obtain ⟨x,y,T,l,k,u,h⟩ := ok.specialize env
  simp only [Equation.compare, ATm.erase_ofTm] at l k u
  have agree {a : Term 0} {z : Tm Tower.Head s.size}
      (read : SignatureFormation.read s.names a = some z) :
      send sortAt (meaning r θ) locals (subst Fin.elim0 a) = subst (subComp θ r.assign) z := by
    have same := ConstructorTyping.resolved_closed read
    change send sortAt (ConstructorTyping.lookup s.names) Fin.elim0 a = z at same
    rw [← same, send, send, Tm.mapHead_subst, interpret_subst, subst_interpret]
    unfold meaning
    congr 1
    funext i
    exact i.elim0
  unfold EquationAt
  simp only [Equation.change, agree l, agree k, agree u]
  exact h

open InductionEquations (Respects)

/-- One equation for each declared constructor suffices for arbitrary
open applications in any typed interpretation of the original reading.
In particular no assumption about the answer at a particular child is
needed. The typing premise is for the ordered arguments of the law. -/
theorem interpreted_layer {s : Frame} {r : Reading s} {θ : Sub Tower.Head r.size m}
    {q : Request} (facts : FormFacts S.R S.roles) (wf : CtxFormed S.R Γ)
    (env : SubstMor S.R r.target Γ θ)
    (ok : Valid q.family) (laws : Respects S.R s r q)
    (tag : Fin q.family.constructors.length) (header fields : List (Term n))
    (length : header.length = q.family.params + 1 + q.family.constructors.length)
    (count : fields.length = q.family.constructors[tag].printed.length) :
    let row := q.family.constructors[tag]
    let ps := header.take q.family.params
    let op := applyArgs (.const q.key) header
    let subject := applyArgs (.const row.label) (ps ++ fields)
    let read := send sortAt (meaning r θ) ρ
    ∃ eq tail motive arm indices calls,
      law q tag.val = some eq ∧
      InductionPrinciple.specialize (liftClosed row.body) ps = some tail ∧
      header[q.family.params]? = some motive ∧ header[q.family.params+1+tag.val]? = some arm ∧
      children q.family op row.printed tail fields = some (indices, calls) ∧
      ∀ A, let args := (header ++ fields).map read
           Arguments S.R Γ (read (eq.change Fin.elim0).type) args args A →
           read (.app (applyArgs motive indices) subject) = A ∧
           Equal S.R Γ (read (.app (applyArgs op indices) subject))
             (read (applyArgs arm (fields ++ calls))) A := by
  intro row ps op subject read
  obtain ⟨eq, tail, motive, arm, indices, calls, built, specialized, i, j, computation, applied⟩ :=
    at_constructor ok tag header fields length count
  obtain ⟨other, stored, valid⟩ := laws tag.val tag.isLt
  obtain rfl := Option.some.inj (built.symm.trans stored)
  refine ⟨eq, tail, motive, arm, indices, calls, built, specialized, i, j, computation, ?_⟩
  intro A args typed
  have interpreted := at_reading (S := S) valid env ρ
  obtain ⟨same, step⟩ := supply_agrees facts wf interpreted typed applied
  exact ⟨same, same ▸ step⟩

/-- Change the varying coordinates of a call by typed equalities.
The operation with its fixed arguments and the subject are unchanged.
The resulting comparison is at the original instantiated fibre. -/
theorem reindex_call {R : Rules Tower.Head} {Γ : Ctx Tower.Head n}
    {f A D t answer : Tm Tower.Head n} {B : Tm Tower.Head (n+1)}
    {indices other : List (Tm Tower.Head n)}
    (op : Typed R Γ f A) (args : Arguments R Γ A indices other (.pi D B))
    (major : Typed R Γ t D)
    (step : Equal R Γ (.app (applyArgs f indices) t) answer (inst0 t B)) :
    Equal R Γ (.app (applyArgs f other) t) answer (inst0 t B) :=
  .trans (.symm (.appCong (args.apply (.refl op)) (.refl major))) step

namespace Horizon

def reply (a i : Term n) : Term n := .app (.app (.const `Reply) a) i
def nat : Term n := .const `Nat
def leaf : Entry :=
  ⟨`leaf, .pi (.head 0) (.pi nat (.pi (.var 1) (reply (.var 2) (.var 1)))),
   [.data, .data]⟩

def fork (plan : Shape) : Entry :=
  ⟨`fork, .pi (.head 0) (.pi nat (.pi (.pi nat (.sigma nat (reply (.var 3) (.var 0))))
    (reply (.var 2) (.app (.const `succ) (.var 1))))), [.data, plan]⟩

def declaration (plan : Shape) : Article :=
  ⟨`Reply, 1, .pi (.head 0) (.pi nat (.head 0)), [leaf, fork plan]⟩

def family := declaration (.each (.split .data .child))
def request : Request := ⟨family, 0⟩
def header : List (Term 2) := [nat, .const `P, .const `base, .const `step]
def arguments : List (Term 2) := [.var 1, .var 0]
def operation : Term 2 := applyArgs (.const request.key) header

def pending : Term 2 :=
  let chosen : Term 3 := .app (.var 1) (.var 0)
  .lam (.app (.app (rename wk operation) (.fst chosen)) (.snd chosen))

local instance {k : Nat} : DecidableEq (Equation k) := fun x y =>
  decidable_of_iff ((x.type, x.left, x.right) = (y.type, y.left, y.right)) (by
    cases x; cases y; simp)

theorem selected_side :
    InductionArticle.verify family = true ∧
    InductionArticle.verify (declaration (.each (.split .child .data))) = false := by
  decide +kernel

/-- Neither the parent horizon nor the field function has been supplied
a closed value. The method receives a function returning the child's
answer at the horizon in the first component of its reply. -/
theorem suspended :
    (law request 1).bind (fun eq => supply (eq.change Fin.elim0) (header ++ arguments)) =
    some (let x : Term 2 := .app (.const `succ) (.var 1)
          let subject := applyArgs (.const `fork) (nat :: arguments)
          ⟨.app (.app (.const `P) x) subject, .app (.app operation x) subject,
            applyArgs (.const `step) (arguments ++ [pending])⟩) := by
  decide +kernel

end Horizon

end Mettapedia.Languages.MeTTa.Relay.ConstructorLayer
