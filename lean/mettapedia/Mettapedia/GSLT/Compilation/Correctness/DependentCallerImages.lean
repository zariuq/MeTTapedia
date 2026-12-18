module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMapReplay

/-!
# Explicit callers of dependent sequents

A point gives a call in its original telescope, a route interpreting that
language and values for the original parameters in the receiving context.
A further interpretation acts on the route and the values. The check of
the original call, including the names in its environment, stays in place.

One request can collect points from different origins. A successful direct
transfer replays the transported instructions against that very request.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

structure CallerPoint (L : Language) (n : Nat) where
  origin : Language
  caller : Environment
  claim : Call origin.judgments caller.size
  route : Templates origin.judgments L.judgments
  values : Assignment caller.size n

namespace CallerPoint

variable {L K J : Language} {n : Nat} (p : CallerPoint L n)
  (f : Templates L.judgments K.judgments) (g : Templates K.judgments J.judgments)

def call : Call L.judgments n := (p.route.call p.claim).atSub p.values

def push : CallerPoint K n :=
  ⟨p.origin, p.caller, p.claim, p.route.thenMap f, f.arguments p.values⟩

theorem push_call : (p.push f).call = f.call p.call := by
  simp only [call, push, Templates.composite, Templates.atSub]

theorem push_id : p.push (Templates.identity L.judgments) = p := by
  unfold push
  rw [Templates.identity_right]
  have same : (Templates.identity L.judgments).arguments p.values = p.values :=
    funext fun i => Tm.mapConst_id (p.values i)
  rw [same]

theorem push_comp : (p.push f).push g = p.push (f.thenMap g) := by
  unfold push
  rw [Templates.associative]
  have values : g.arguments (f.arguments p.values) = (f.thenMap g).arguments p.values :=
    funext fun i => Tm.mapConst_mapConst f.names g.names (p.values i)
  rw [values]

/-- Every variable must have a typed value, even if the call ignores it. -/
structure Fits (Γ : Context n) : Prop where
  original : Valid p.origin.entry (p.claim.requirements p.caller.context)
  sends : Typed (L := p.origin) (K := L) p.route
  supplied : Valid L.entry (slots (p.caller.context.mapConst p.route.names) Γ p.values)

variable {Γ : Context n}

theorem Fits.call {p : CallerPoint L n} (h : p.Fits Γ) :
    Valid L.entry (p.call.requirements Γ) := by
  obtain ⟨_, fields⟩ := (slots_iff _ _ _ _).mp h.original
  obtain ⟨formed, values⟩ := (slots_iff _ _ _ _).mp h.supplied
  exact (slots_iff _ _ _ _).mpr ⟨formed, typedSubstitution (h.sends.fields_at fields) values⟩

theorem Fits.push {p : CallerPoint L n} (h : p.Fits Γ)
    {f : Templates L.judgments K.judgments} (typed : Typed (L := L) (K := K) f) :
    (p.push f).Fits (Γ.mapConst f.names) := by
  refine ⟨h.original, h.sends.compose typed, (slots_iff _ _ _ _).mpr ?_⟩
  obtain ⟨formed, values⟩ := (slots_iff _ _ _ _).mp h.supplied
  refine ⟨formed.mapConst typed.constants, ?_⟩
  have mapped := values.mapConst typed.constants
  rw [Ctx.mapConst_mapConst] at mapped
  exact mapped

def request (Γ : Context n) (hs : List (CallerPoint L n)) : Request L.judgments :=
  ⟨n, Γ, hs.map call, p.call⟩

variable (hs : List (CallerPoint L n))

theorem push_request :
    (p.push f).request (Γ.mapConst f.names) (hs.map (push · f)) = f.request (p.request Γ hs) := by
  simp only [request, Templates.request, List.map_map, Function.comp_def, push_call]

theorem preserves (h : Realizes (L := L) (K := K) f) (proof : Derives L (p.request Γ hs)) :
    Derives K ((p.push f).request (Γ.mapConst f.names) (hs.map (push · f))) := by
  rw [push_request]
  exact h.preserves proof

/-- A checked transfer supplies the actual image log, including each
citation, in the context of the pushed points. The converse is not
claimed for an independently chosen proof of the same conclusion. -/
theorem transferred (d : Direct L K) {fuel : Nat} {source target} {log result}
    (points : ∀ q ∈ p :: hs, q.Fits Γ)
    (ok : d.transfer fuel (p.request Γ hs) source target log = some result) :
    (∀ q ∈ p :: hs, (q.push d.templates).Fits (Γ.mapConst d.templates.names)) ∧
    List.Forall₂ (fun old new => d.move fuel old = some new) log result ∧
    accept K ((p.push d.templates).request (Γ.mapConst d.templates.names)
      (hs.map (push · d.templates))) target result := by
  have typed := (d.transferred ok).1.toTyped
  refine ⟨fun q mem => (points q mem).push typed, ?_⟩
  rw [push_request]
  have hits : accept L (p.request Γ hs) source log ∧ d.check fuel ∧
      d.transport fuel log = some result ∧
      accept K (d.templates.request (p.request Γ hs)) target result := by
    simpa [Direct.transfer, Option.bind_eq_some_iff] using ok
  exact ⟨List.mapM_eq_some_iff_forall₂.mp hits.2.2.1, hits.2.2.2⟩

/-- All supplied callers and the ordered assumptions move together.
After a common finite rank the receiver accepts the interpretation
of the submitted record itself. -/
theorem transfer_complete (d : Direct L K) {source target} {log}
    (points : ∀ q ∈ p :: hs, q.Fits Γ) (ok : d.Approved)
    (given : accept L (p.request Γ hs) source log)
    (registered : replay K.entry K.declarations target) :
    (∀ q ∈ p :: hs, (q.push d.templates).Fits (Γ.mapConst d.templates.names)) ∧
    ∃ k, ∀ n ≥ k, ∃ result,
      List.Forall₂ (fun old new => d.move n old = some new) log result ∧
      accept K ((p.push d.templates).request (Γ.mapConst d.templates.names)
        (hs.map (push · d.templates))) target result := by
  obtain ⟨k,ready⟩ := d.transfer_complete ok given registered
  refine ⟨fun q mem => (points q mem).push ok.typed,k,fun n le => ?_⟩
  obtain ⟨out,h⟩ := ready n le
  exact ⟨out,(p.transferred hs d points h).2⟩

#print axioms transfer_complete

#print axioms push_id
#print axioms push_comp
#print axioms Fits.call
#print axioms Fits.push
#print axioms push_request
#print axioms preserves
#print axioms transferred

end CallerPoint
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
