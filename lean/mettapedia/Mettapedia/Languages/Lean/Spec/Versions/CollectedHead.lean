module

public import Mettapedia.Machines.DelayedCollection
public import Mettapedia.Languages.Lean.Spec.Versions.HeadStability

/-!
# Resuming a compacted Lean head computation

Clear an unused slot while keeping its index. Stack arguments retain
their own live environments. The same proof covers collection on
suspension and repeated collection after every transition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Head

open HeadMachine Expr
open Mettapedia.Machines Delayed
open _root_.Lean (DefinitionSafety)

def support : Support language where
  reads := hasLooseBVar
  var := by
    intro e i shape
    cases e <;> try contradiction
    cases shape
    simp [hasLooseBVar]
  fn := by
    intro e f a i shape yes
    cases e <;> try contradiction
    cases shape
    simp [hasLooseBVar,yes]
  arg := by
    intro e f a i shape yes
    cases e <;> try contradiction
    cases shape
    simp [hasLooseBVar,yes]
  binder := by
    intro e b i shape yes
    cases e <;> try contradiction
    cases shape
    simp [hasLooseBVar,yes]
  value := by
    intro e v b i shape yes
    cases e <;> try contradiction
    cases shape
    simp [hasLooseBVar,yes]
  body := by
    intro e v b i shape yes
    cases e <;> try contradiction
    cases shape
    simp [hasLooseBVar,yes]
  fill := by
    intro e xs ys size same
    let l (i : Fin xs.length) := xs[i.val]
    let r (i : Fin xs.length) := ys[i.val]'(by omega)
    have hl := Demand.fill_eq (ρ := l) (σ := xs) rfl
      (fun i => List.getElem?_eq_getElem i.isLt) e 0
    have hr := Demand.fill_eq (ρ := r) (σ := ys) size.symm
      (fun _ => List.getElem?_eq_getElem (by omega)) e 0
    refine hl.symm.trans ((Demand.congr ?_).trans hr)
    intro i used
    rw [Nat.zero_add] at used
    exact Option.some.inj ((List.getElem?_eq_getElem i.isLt).symm.trans
      ((same i.val used).trans (List.getElem?_eq_getElem (by omega))))

variable {t u : Theory} {U : Nat} {s : DefinitionSafety} {q r : Residual} {n : Nat}

theorem status_same (same : Option.Rel support.Paired q r) (fuel paid : Nat) :
    status fuel (q,paid) = status fuel (r,paid) := by
  cases same with
  | none => rfl
  | some h => simp only [status,Demand.answer_eq,h.readback]

def cleaned (blank : Expr) (q : Residual) := q.map (support.collect blank)

def compactRun (t : Theory) (U : Nat) (s : DefinitionSafety)
    (budget : Nat) (blank : Expr) (q : Residual) :=
  (Support.collecting service support blank).observe (symbol t U s) budget (cleaned blank q)

theorem equivalent (t : Theory) (U : Nat) (s : DefinitionSafety)
    (budget : Nat) (blank : Expr) (q : Residual) :
    let original := observe t U s budget q
    let current := compactRun t U s budget blank q
    original.reads = current.reads ∧ original.answer.2 = current.answer.2 ∧
      Option.Rel support.Paired original.answer.1 current.answer.1 :=
  Support.always service (symbol t U s) blank (Support.retained support blank) budget

/-- All three statuses, including failure and exhaustion, are unchanged.
The read trace is also unchanged, so the same validation test applies. -/
theorem compact_answer (t : Theory) (U : Nat) (s : DefinitionSafety)
    (budget : Nat) (blank : Expr) (q : Residual) :
    answer t U s budget q = status budget (compactRun t U s budget blank q).answer := by
  obtain ⟨_,paid,pair⟩ := equivalent t U s budget blank q
  exact (status_same pair budget _).trans (congrArg
    (fun c => status budget ((compactRun t U s budget blank q).answer.1,c)) paid)

/-- A saved computation may be collected before checking its dependencies.
Reuse still requires an unchanged answer for every observed query.
The continuation consults the edited theory. -/
theorem compact_resume (blank : Expr)
    (ok : validate u U s (compactRun t U s n blank q)) (extra : Nat) :
    answer u U s (n+extra) q =
      let before := (compactRun t U s n blank q).answer
      let later := (compactRun u U s extra blank before.1).answer
      status (n+extra) (later.1,before.2+later.2) := by
  obtain ⟨reads,cost,pair⟩ := equivalent t U s n blank q
  rw [validate,← reads] at ok
  have move := resume (t := t) (u := u) (n := n) (q := q) ok extra
  obtain ⟨_,paid,final⟩ := Support.always service (symbol u U s) blank
    (Support.collect_later pair blank) extra
  rw [answer,move]
  exact (status_same final (n+extra) _).trans (congrArg
    (fun c => status (n+extra) ((compactRun u U s extra blank
      (compactRun t U s n blank q).answer.1).answer.1,c)) (congrArg₂ Nat.add cost paid))

end Mettapedia.Languages.Lean.Spec.Revision.Head
