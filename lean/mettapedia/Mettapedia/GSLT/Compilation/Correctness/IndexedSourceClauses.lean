module

public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceTerms

/-!
# Certified boundary and premise types at each indexed source position

An equation requires a common display. A directed step may change its
index and therefore has two displays. Each premise uses the same open
rule telescope. An executable search proposes the telescope and proofs.
The acceptance test replays the proofs on the original endpoints.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.MeTTaIL.Syntax (RewriteRule Equation)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentFormation.Standard (Evidence)
open ModuleSource (ApplicationPolicy ModuleData)
open ModuleSource.ReplacementOccurrences (asRule)

inductive Kind
  | step
  | equation
  deriving DecidableEq, Repr

structure Receipt (n : Nat) where
  leftType : Expr n
  rightType : Expr n
  left : Evidence n
  right : Evidence n

variable {n m : Nat} (e : Entry) (Γ : Tower.Ctx n) (kind : Kind)

def verify (p : Pair n) (c : Receipt n) : Bool :=
  decide (kind = .equation → c.leftType = c.rightType) &&
    e.verify Γ p.left c.leftType c.left && e.verify Γ p.right c.rightType c.right

def Formed (p : Pair n) : Prop :=
  ∃ a b, (kind = .equation → a = b) ∧ FormationSensitive.Judgment e.rules Γ p.left a ∧
    FormationSensitive.Judgment e.rules Γ p.right b

theorem verify_iff (p : Pair n) : (∃ h, verify e Γ kind p h) ↔ Formed e Γ kind p := by
  constructor
  · rintro ⟨h,ok⟩
    obtain ⟨⟨same,l⟩,r⟩ := by simpa only [verify,Bool.and_eq_true,decide_eq_true_eq] using ok
    exact ⟨h.leftType,h.rightType,same,e.sound l,e.sound r⟩
  · rintro ⟨a,b,same,l,r⟩
    obtain ⟨hl,yes⟩ := (e.verify_iff _ _ _).mpr l
    obtain ⟨hr,ok⟩ := (e.verify_iff _ _ _).mpr r
    exact ⟨⟨a,b,hl,hr⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true same,yes⟩,ok⟩⟩

structure Edge where
  endpoints : Pair n
  receipt : Receipt n
  checked : verify e Γ kind endpoints receipt

namespace Edge

variable {e Γ kind} (a : Edge e Γ kind)

theorem declarations :
    (kind = .equation → a.receipt.leftType = a.receipt.rightType) ∧
    FormationSensitive.Judgment e.rules Γ a.endpoints.left a.receipt.leftType ∧
    FormationSensitive.Judgment e.rules Γ a.endpoints.right a.receipt.rightType := by
  have h := a.checked
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,e.sound h.1.2,e.sound h.2⟩

/-- Every checked invocation transports both endpoint proofs to the
caller's actual arguments. The right index can depend on the reply. -/
theorem instantiate {Δ : Tower.Ctx m} {σ : Sub Tower.Head n m}
    (formed : FormationSensitive.ContextFormation e.rules Δ)
    (args : FormationSensitive.CtxMor e.rules Γ Δ σ) :
    (∃ h, e.verify Δ (subst σ a.endpoints.left) (subst σ a.receipt.leftType) h) ∧
    (∃ h, e.verify Δ (subst σ a.endpoints.right) (subst σ a.receipt.rightType) h) := by
  obtain ⟨_,l,r⟩ := a.declarations
  exact ⟨(e.verify_iff _ _ _).mpr ⟨formed,l.typing.substitute args⟩,
    (e.verify_iff _ _ _).mpr ⟨formed,r.typing.substitute args⟩⟩

end Edge

def display (fuel : Nat) (p : Pair n) (left : Expr n) : Except String (Expr n) :=
  match kind with
    | .equation =>
      if DependentFormation.mismatchAt e.registration p.right left then
        throw "unequal rigid equation indices"
      else pure left
    | .step =>
      match e.infer fuel Γ p.right with
      | some r => pure r.type
      | none => throw "unresolved right endpoint"

def propose (fuel : Nat) (p : Pair n) : Except String (Edge e Γ kind) := do
  let some left := e.infer fuel Γ p.left | throw "unresolved left endpoint"
  let rightType ← display e Γ kind fuel p left.type
  let some l := e.prove fuel Γ p.left left.type | throw "unresolved left typing"
  let some r := e.prove fuel Γ p.right rightType | throw "unresolved right typing"
  let packet := Receipt.mk left.type rightType l r
  if ok : verify e Γ kind p packet then return ⟨p,packet,ok⟩
  else throw "endpoint evidence refused"

theorem proposed {fuel : Nat} {p : Pair n} {a : Edge e Γ kind}
    (ok : propose e Γ kind fuel p = .ok a) : a.endpoints = p := by
  unfold propose at ok
  split at ok
  swap
  · cases ok
  obtain ⟨_,_,last⟩ := Except.bind_eq_ok ok
  dsimp only at last
  repeat' split at last
  all_goals cases last
  rfl

variable (forms : Notation) (fuel : Nat)

structure Rule where
  written : RewriteRule
  clause : Clause
  selected : elaborate e forms written fuel = .ok clause
  result : Edge e clause.frame.context kind
  conclusion : result.endpoints = clause.terms.result
  calls : List (Edge e clause.frame.context .step)
  children : calls.map Edge.endpoints = clause.terms.premises

theorem proposed_calls {ps : List (Pair n)} {ds : List (Edge e Γ .step)}
    (ok : ps.mapM (propose e Γ .step fuel) = .ok ds) :
    ds.map Edge.endpoints = ps := by
  have pairs := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ ok
  clear ok
  induction pairs with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons (proposed e Γ .step h) ih

def issue (r : RewriteRule) : Except String (Rule e kind forms fuel) :=
  match selected : elaborate e forms r fuel with
  | .error msg => .error s!"{r.name}: {msg}"
  | .ok c =>
    match conclusion : propose e c.frame.context kind fuel c.terms.result with
    | .error msg => .error s!"{r.name}: {msg}"
    | .ok edge =>
      match calls : c.terms.premises.mapM (propose e c.frame.context .step fuel) with
      | .error msg => .error s!"{r.name} premise: {msg}"
      | .ok children => .ok ⟨r,c,selected,edge,proposed _ _ _ conclusion,children,
          proposed_calls _ _ _ calls⟩

theorem issued {r : RewriteRule} {out : Rule e kind forms fuel}
    (ok : issue e kind forms fuel r = .ok out) : out.written = r := by
  unfold issue at ok
  repeat' split at ok
  all_goals cases ok
  rfl

theorem inventory {rs : List RewriteRule} {out : List (Rule e kind forms fuel)}
    (ok : rs.mapM (issue e kind forms fuel) = .ok out) :
    out.map Rule.written = rs := by
  have pairs := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ ok
  clear ok
  induction pairs with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons (issued _ _ _ _ h) ih

namespace Rule

variable {e forms kind fuel} (r : Rule e kind forms fuel)

theorem source : body e forms r.clause.frame r.written = .ok r.clause.terms :=
  elaborated _ _ r.selected

theorem premise_order :
    List.Forall₂ (fun p a => premise e forms r.clause.frame.scope p = .ok a.endpoints)
      r.written.premises r.calls := by
  have reading := r.source
  unfold body at reading
  split at reading
  · cases reading
  obtain ⟨_,_,later⟩ := Except.bind_eq_ok reading
  obtain ⟨_,_,later⟩ := Except.bind_eq_ok later
  obtain ⟨ps,ordered,done⟩ := Except.bind_eq_ok later
  have same := congrArg Body.premises (Except.ok.inj done)
  change ps = r.clause.terms.premises at same
  rw [← r.children] at same
  subst ps
  have pairs := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ ordered
  exact (List.forall₂_map_right_iff (R := fun p a =>
    premise e forms r.clause.frame.scope p = .ok a) (f := Edge.endpoints)).mp pairs

theorem count : r.calls.length = r.written.premises.length :=
  r.premise_order.length_eq.symm

end Rule

structure Program where
  entry : Entry
  forms : Notation
  fuel : Nat
  notationOK : forms.permitted entry
  complete : entry.accepted fuel
  rewrites : List (Rule entry .step forms fuel)
  equations : List (Rule entry .equation forms fuel)
  originalSteps : rewrites.map Rule.written = entry.language.rewrites
  originalLaws : equations.map Rule.written = entry.language.equations.map asRule

def compile : Except String Program :=
  if syntaxOK : forms.permitted e then
    if all : e.accepted fuel then
      match steps : e.language.rewrites.mapM (issue e .step forms fuel) with
      | .error msg => .error msg
      | .ok rs =>
        match laws : (e.language.equations.map asRule).mapM (issue e .equation forms fuel) with
        | .error msg => .error msg
        | .ok es => .ok ⟨e,forms,fuel,syntaxOK,all,rs,es,inventory _ _ _ _ steps,inventory _ _ _ _ laws⟩
    else .error "unfinished dependent declaration formation"
  else .error "notation overlaps a declaration or repeats a head"

theorem compiled {p : Program} (ok : compile e forms fuel = .ok p) :
    p.entry = e ∧ p.forms = forms ∧ p.fuel = fuel := by
  unfold compile at ok
  repeat' split at ok
  all_goals cases ok
  exact ⟨rfl,rfl,rfl⟩

namespace Program

variable (p : Program)

theorem counts :
    p.rewrites.length = p.entry.language.rewrites.length ∧
    p.equations.length = p.entry.language.equations.length := by
  simpa only [List.length_map] using And.intro (congrArg List.length p.originalSteps)
    (congrArg List.length p.originalLaws)

theorem rewrite_at (i : Fin p.entry.language.rewrites.length) :
    (p.rewrites.get (i.cast p.counts.1.symm)).written = p.entry.language.rewrites.get i := by
  have eq := congrArg (fun rs => rs[i.val]?) p.originalSteps
  simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (i.isLt.trans_eq p.counts.1.symm),Option.map_some] at eq
  exact Option.some.inj eq

theorem equation_at (i : Fin p.entry.language.equations.length) :
    (p.equations.get (i.cast p.counts.2.symm)).written = asRule (p.entry.language.equations.get i) := by
  have eq := congrArg (fun rs => rs[i.val]?) p.originalLaws
  simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (i.isLt.trans_eq p.counts.2.symm),Option.map_some] at eq
  exact Option.some.inj eq

end Program

#print axioms verify_iff
#print axioms Edge.instantiate
#print axioms Rule.premise_order
#print axioms Program.rewrite_at
#print axioms Program.equation_at

end Mettapedia.GSLT.Compilation.Correctness.IndexedSource
