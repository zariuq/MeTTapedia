module

public import Mettapedia.Logic.TierZero.Adequacy.LeanCheckedDeclaration
public import Mettapedia.Languages.Lean.KernelModule.Verdict

/-!
# From a source admission to Tier-0 proofs of its declaration claims

Emit one proof with implicit arguments per claim, in order. The second list uses the
environment extended by the type formers or mutual definitions. The logical
checker can replay the two lists without running the fuel-based checker.
The owner additionally checks declaration side conditions. The source link
records which declaration was translated and what it installs.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExt.Owner

open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec hiding Env EnvClosed
open Lean4Lean
open LeanCore (levels nilT)

open Check
open NatLitArith (NatOp)
open KernelModule

structure Packet where
  request : LeanDecl
  initial : List Certificate
  extended : List Certificate

namespace Packet

def replayAll (ext : Bool) (pg : ProjGuardPolicy) (E : Spec.Env) (eqs : Equation → Prop)
    [DecidablePred eqs] (fr : Frame) : List DeclClaim → List Certificate → Bool
  | [], [] => true
  | c :: cs, b :: bs => b.replay ext pg E eqs fr c && replayAll ext pg E eqs fr cs bs
  | _, _ => false

def replay (ext : Bool) (pg : ProjGuardPolicy) (E : Spec.Env) (eqs : Equation → Prop)
    [DecidablePred eqs] (fr : Frame) (p : Packet) : Bool :=
  replayAll ext pg E eqs fr p.request.claims p.initial &&
  replayAll ext pg (p.request.typesEnv E) eqs fr p.request.typeClaims p.extended

variable {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
  {E : Spec.Env} {eqs : Equation → Prop} [DecidablePred eqs]
  {eqL : List Equation} {ops : List NatOp} {f : ℕ} {d : Decl} {fr : Frame}

theorem claims_accepted {cs : List DeclClaim} {bs : List Certificate}
    (h : replayAll ext pg E eqs fr cs bs = true) :
    ∀ c ∈ cs, Accepted ext pg E eqs fr c := by
  induction cs generalizing bs with
  | nil => simp
  | cons c cs ih =>
    cases bs with
    | nil => cases h
    | cons b bs =>
      rw [replayAll, Bool.and_eq_true] at h
      exact List.forall_mem_cons.mpr
        ⟨Certificate.accepted_iff_replay.mpr ⟨b,h.1⟩, ih h.2⟩

/-- The owner may rely on replay in the two scopes, together with its own checks. -/
theorem owner {p : Packet} (checks : p.request.Checks policy E eqs)
    (ok : p.replay ext pg E eqs fr = true) :
    OwnerStep ext pg policy fr (E, eqs) (p.request.install E eqs) := by
  rw [replay, Bool.and_eq_true] at ok
  exact .admit _ checks (claims_accepted ok.1) (claims_accepted ok.2)

def buildAll : (cs : List DeclClaim) → (∀ c ∈ cs, Accepted ext pg E eqs fr c) →
    {bs // replayAll ext pg E eqs fr cs bs = true}
  | [], _ => ⟨[], rfl⟩
  | c :: cs, h =>
    let b := Certificate.produce (h c List.mem_cons_self)
    let bs := buildAll cs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    Subtype.mk (b.val :: bs.val) ((Bool.and_eq_true _ _).mpr ⟨b.property, bs.property⟩)

/-- The original declaration fixes the request and its effect on the environment.
The owner conditions and replay equation are evidence on the computed packet. -/
structure Verified (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) (fr : Frame)
    (E : Spec.Env) (eqs : Equation → Prop) [DecidablePred eqs] (eqL : List Equation)
    (ops : List NatOp) (f : ℕ) (d : Decl) (p : Packet) : Prop where
  translated : prepare ext pg E eqL ops f d = some p.request
  installs : p.request.install E eqs = (d.env E, d.eqs eqs)
  conditions : p.request.Checks policy E eqs
  checked : p.replay ext pg E eqs fr = true

theorem Verified.step {p : Packet} (v : Verified ext pg policy fr E eqs eqL ops f d p) :
    OwnerStep ext pg policy fr (E, eqs) (d.env E, d.eqs eqs) :=
  v.installs ▸ owner v.conditions v.checked

theorem Verified.sound {p : Packet} (v : Verified ext pg policy fr E eqs eqL ops f d p)
    (closed : Spec.EnvClosed E eqs) :
    TypedDeclStep ext pg policy (E, eqs) (d.env E, d.eqs eqs) :=
  (OwnerStep.iff_typedDeclStep closed _).mp v.step

omit [DecidablePred eqs] in
theorem get_prepared (fr : Frame) (closed : Spec.EnvClosed E eqs)
    (hL : ∀ df ∈ eqL, eqs df) (hA : ∀ U s, ∀ op ∈ ops, op.Family ext pg E eqs U s)
    (ok : checkDecl ext pg policy E eqL ops f d = true) :
    (prepare ext pg E eqL ops f d).isSome = true := by
  obtain ⟨p,hp,_⟩ := prepare_checked (fr := fr) closed hL hA ok
  rw [hp]; rfl

/-- Produce proof data for a successful executable check. Use the actual
computed request even if other requests install the same declarations. -/
def emit (fr : Frame) (closed : Spec.EnvClosed E eqs)
    (hL : ∀ df ∈ eqL, eqs df) (hA : ∀ U s, ∀ op ∈ ops, op.Family ext pg E eqs U s)
    (ok : checkDecl ext pg policy E eqL ops f d = true) :
    {p // Verified ext pg policy fr E eqs eqL ops f d p} :=
  let r := (prepare ext pg E eqL ops f d).get (get_prepared fr closed hL hA ok)
  have hr : Prepared ext pg policy fr E eqs eqL ops f d r := by
    obtain ⟨q,hq⟩ := prepare_checked (fr := fr) closed hL hA ok
    have e : q = r := Option.some.inj (hq.1.symm.trans (Option.some_get _).symm)
    exact e ▸ hq
  let bs := buildAll r.claims hr.2.2.2.1
  let ts := buildAll r.typeClaims hr.2.2.2.2
  Subtype.mk ⟨r, bs.val, ts.val⟩
    ⟨hr.1, hr.2.1, hr.2.2.1, (Bool.and_eq_true _ _).mpr ⟨bs.property, ts.property⟩⟩

/-- A positive answer of the authored module suffices to produce the two
Tier-0 proof lists. The derivation is a proposition. The computation uses
the decoded request, the environment and its decidable equation table. -/
def fromSource (fr : Frame) {facts : Facts} {h : Host} {r : Request}
    (host : HostOK (hostRelations h) facts)
    (rd : Request.Reads h r ext pg policy E eqL ops f d)
    (run : Returns facts "decl.check" r.inputs (.atom "bool.t"))
    (closed : Spec.EnvClosed E eqs)
    (hL : ∀ df ∈ eqL, eqs df) (hA : ∀ U s, ∀ op ∈ ops, op.Family ext pg E eqs U s) :
    {p // Verified ext pg policy fr E eqs eqL ops f d p} :=
  emit fr closed hL hA (verdict_ok_iff.mp (Request.verdict_eq host rd (.admitted run)))

#print axioms Verified.sound
#print axioms fromSource

end Packet
end Mettapedia.Logic.TierZero.Adequacy.LeanExt.Owner
