module

public import Mettapedia.Machines.DelayedServices
public import Mettapedia.Languages.Lean.Spec.Versions.ConversionReuse
public import Mettapedia.Languages.Lean.Spec.Versions.DemandReadback

/-!
# Resumable head evaluation under an editable signature

The language service asks whether a constant is available at its
levels and safety and, if so, what body it has. A body can be opaque.
A missing or ill-scoped head is an operational refusal. An observed
answer is a reduction candidate. To use it as an equality, check both
endpoints at the required type with the ordinary cached checker.

The machine can stop at an eliminator, projection or neutral head.
Its source semantics here is beta, zeta and permitted delta only.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Head

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean HeadMachine
open Mettapedia.Machines Delayed

abbrev Key := Name × List VLevel
abbrev Residual := Option (State Expr)
abbrev Slice := ReadOnlyQuery.Observation Key (Reply Expr) (Residual × Nat)

def key : Expr → Option Key
  | .const n ls => some (n,ls)
  | _ => none

def service : Service language Key where
  key := key
  stable := by
    intro e σ h
    cases e <;> first | contradiction | rfl

def symbol (t : Theory) (U : Nat) (s : DefinitionSafety) (k : Key) : Reply Expr :=
  match Check.constJ t.visible U s k.1 k.2 k.2 with
  | none => .absent
  | some _ =>
    match Check.deltaJ t.visible U s k.1 k.2 with
    | none => .sealed
    | some (b,_) => .body b

variable {t u : Theory} {U : Nat} {s : DefinitionSafety} {k : Key}
    {x y T : Expr} {Γ : List LocalDecl} {n m : Nat} {q : Residual}

theorem body_checked (reply : symbol t U s k = .body y) (Γ : List LocalDecl) :
    ∃ B, Derives t U s Γ (.const k.1 k.2) y B := by
  unfold symbol at reply
  split at reply
  · contradiction
  · split at reply
    · contradiction
    · rename_i b B h
      cases reply
      exact ⟨B,Core.lift (Check.deltaJ_sound h)⟩

theorem sealed_checked (reply : symbol t U s k = .sealed) (Γ : List LocalDecl) :
    ∃ B, Derives t U s Γ (.const k.1 k.2) (.const k.1 k.2) B := by
  unfold symbol at reply
  split at reply
  · contradiction
  · rename_i B h
    exact ⟨B,Core.lift (Check.constJ_sound h)⟩

def observe (t : Theory) (U : Nat) (s : DefinitionSafety) (budget : Nat) (q : Residual) :=
  service.machine.observe (symbol t U s) budget q

def validate (u : Theory) (U : Nat) (s : DefinitionSafety) (seen : Slice) : Bool :=
  ReadOnlyQuery.checkReads (symbol u U s) seen.reads

def status (budget : Nat) (r : Residual × Nat) : Check.Res Expr :=
  if r.2 < budget then
    match r.1 with
    | none => .no
    | some state => .ok (Demand.answer state)
  else .out

def answer (t : Theory) (U : Nat) (s : DefinitionSafety) (budget : Nat) (q : Residual) :=
  status budget (observe t U s budget q).answer

def begin (x : Expr) : Residual := some (load x)

theorem enough :
    answer t U s n q ≠ .out ↔ (observe t U s n q).answer.2 < n := by
  unfold answer status
  split
  · rename_i final
    split <;> simp [final]
  · rename_i full
    simp [full]

theorem validate_iff :
    validate u U s (observe t U s n q) = true ↔
      ReadOnlyQuery.Agrees (symbol u U s) (observe t U s n q).reads :=
  ReadOnlyQuery.checkReads_iff ..

theorem fresh (ok : validate u U s (observe t U s n q)) :
    observe u U s n q = observe t U s n q :=
  service.machine.validated (validate_iff.mp ok)

/-- A replacement definition consulted after the checkpoint can change
the result. Only the captured prefix is replayed by the certificate. -/
theorem resume (ok : validate u U s (observe t U s n q)) (extra : Nat) :
    (observe u U s (n+extra) q).answer =
      let before := (observe t U s n q).answer
      let later := (observe u U s extra before.1).answer
      (later.1,before.2 + later.2) :=
  service.machine.resume extra (validate_iff.mp ok)

theorem stable (ok : validate u U s (observe t U s n q))
    (final : answer t U s n q ≠ .out) (more : n ≤ m) :
    answer u U s m q = answer t U s n q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le more
  have done := enough.mp final
  have same : (observe u U s (n+k) q).answer = (observe t U s n q).answer :=
    service.machine.stable k (validate_iff.mp ok) done
  rw [answer,answer,same,status,status,ite_eq_left done,ite_eq_left (by omega)]

theorem no (ok : validate u U s (observe t U s n q))
    (refused : answer t U s n q = .no) (more : n ≤ m) :
    answer u U s m q = .no :=
  (stable ok (by rw [refused]; intro h; cases h) more).trans refused

theorem out (ok : validate u U s (observe t U s n q))
    (stopped : answer t U s n q = .out) (less : m ≤ n) :
    answer u U s m q = .out := by
  have full : (observe u U s n q).answer.2 = n := by
    rw [fresh ok]
    have before := (service.implementation (symbol t U s)).runSlice_used_le n q
    rw [← service.machine.exact] at before
    exact Nat.le_antisymm before (Nat.le_of_not_gt fun h => enough.mpr h stopped)
  have short : (observe u U s m q).answer.2 = m :=
    service.machine.exhausts_prefix (symbol u U s) less full
  simp [answer,status,short]

def finalResult : Option Expr → Check.Res Expr
  | none => .no
  | some e => .ok e

private theorem answered {fuel : Nat} {r : Residual × Nat} {a : Option Expr} :
    status fuel r = finalResult a ↔ r.2 < fuel ∧ r.1.map language.readback = a := by
  obtain ⟨_|state,cost⟩ := r <;> cases a <;>
    by_cases stopped : cost < fuel <;>
    simp [status,finalResult,stopped,Demand.answer_eq]

/-- Completion in either direction, including operational refusal. -/
theorem exact_result (t : Theory) (U : Nat) (s : DefinitionSafety) (x : Expr) (a : Option Expr) :
    (∃ fuel, answer t U s fuel (begin x) = finalResult a) ↔
    (∃ n, ((service.source (symbol t U s)).runSlice n (some x)).1 = a) ∧
      (service.source (symbol t U s)).step a = none := by
  simp only [answer,answered,observe]
  have result := service.terminal_iff (symbol t U s) (begin x) a
  simpa only [begin,Option.map_some,Language.read_load] using result

/-- A head machine is a proposal procedure. Recheck its answer at the
requested type, including every argument discarded by the weak-head
path. A resource stop or a refusal of either stage cannot issue a fact. -/
def checked (t : Theory) (eqL : List Equation) (U : Nat) (s : DefinitionSafety)
    (Γ : List LocalDecl) (x T : Expr) (budget depth : Nat) : Check.Res Expr :=
  (answer t U s budget (begin x)).bind fun y =>
    (Conversion.ask t eqL ⟨U,s,Γ,x,y,T⟩ depth).map (fun _ => y)

variable {eqL : List Equation} {budget depth : Nat}

theorem checked_iff :
    checked t eqL U s Γ x T budget depth = .ok y ↔
      answer t U s budget (begin x) = .ok y ∧
      Conversion.ask t eqL ⟨U,s,Γ,x,y,T⟩ depth = .ok () := by
  constructor
  · intro yes
    obtain ⟨z,reduced,accepted⟩ := Check.Res.bind_eq_ok yes
    obtain ⟨_,typed,eq⟩ := Check.Res.map_eq_ok accepted
    cases eq
    exact ⟨reduced,typed⟩
  · rintro ⟨h,k⟩
    rw [checked,h,Check.Res.bind,k]
    rfl

theorem sound (table : Core.Complete t eqL)
    (yes : checked t eqL U s Γ x T budget depth = .ok y) : Derives t U s Γ x y T :=
  Conversion.typed table.laws (checked_iff.mp yes).2

/-- One artifact answers two questions. Revalidating the operational
reads preserves the candidate. A separate finite support preserves
its typed meaning, even after an unrelated edit. -/
theorem transport (table : Core.Complete t eqL)
    (yes : checked t eqL U s Γ x T budget depth = .ok y) :
    ∃ deps, Evidence.validate t eqL s deps = true ∧
      ∀ u es, Evidence.SameProfile t u → Core.Complete u es →
        Evidence.validate u es s deps = true →
        Derives u U s Γ x y T ∧
        (validate u U s (observe t U s budget (begin x)) →
          ∀ m, budget ≤ m → answer u U s m (begin x) = .ok y) := by
  obtain ⟨reduced,typed⟩ := checked_iff.mp yes
  obtain ⟨deps,first,move⟩ := Conversion.cached_transport table typed
  refine ⟨deps,first,?_⟩
  intro u es same next valid
  refine ⟨move u es same next valid,fun agree m enoughFuel => ?_⟩
  exact (stable agree (by rw [reduced]; intro h; cases h) enoughFuel).trans reduced

end Mettapedia.Languages.Lean.Spec.Revision.Head
