module

public import Mettapedia.Languages.MeTTa.PeTTa.ValuePatternOverlap
public import Mettapedia.Logic.LP.UnificationRestriction

/-! # A rejected head order needs no open caller as a counterexample
Origin metavariables are allowed in matched values as data, but the
constructed separating call is always ground. No caller binding or
mutable constraint store is needed to reproduce a reported overlap. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.PeTTa.ValuePatternLanguage
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open Mettapedia.Logic.LP.UnificationRestriction

private def allowed : Leaf → Bool | .quotedVar _ => false | _ => true
private abbrev Clean (t : T) := Respect (fun l => allowed l=true) t

private theorem cell_clean {a b : T} (x : Clean a) (y : Clean b) : Clean (cell a b) := by
  intro i; fin_cases i <;> first | exact x | exact y
mutual
private theorem clean_pattern (s : Bool) (p : Atom) : Clean (pattern s p) := by
  cases p with
  | var _ => trivial
  | symbol _ | grounded _ => rfl
  | expression ps =>
    by_cases special : ∃ a t, ps=[.symbol "cons",a,t]
    · obtain ⟨a,t,rfl⟩ := special
      rw [pattern]; exact cell_clean (clean_pattern s a) (clean_pattern s t)
    · rw [ordinary _ _ (fun a => not_exists.mp (not_exists.mp special a))]
      exact clean_patterns s ps
  termination_by sizeOf p
private theorem clean_patterns (s : Bool) (ps : List Atom) : Clean (patterns s ps) := by
  cases ps with
  | nil => rfl
  | cons p ps => exact cell_clean (clean_pattern s p) (clean_patterns s ps)
  termination_by sizeOf ps
end

private theorem applying (d : Env) (bound : ∀ n, Clean (d n)) (t : T) (ok : Clean t) : Clean (d.applyTerm t) := by
  induction t with
  | var v => exact bound v
  | const _ => exact ok
  | app _ _ ih => exact fun i => ih i (ok i)

private theorem ground_read (t : T) (valid : Clean t) (v : Atom) (ok : read t=some v) : isGroundAtom v=true := by
  induction t generalizing v with
  | var _ => cases ok; rfl
  | const l =>
    cases l with
    | nil | name _ | scalar _ => cases ok; rfl
    | quotedVar _ => cases valid
  | app _ ps ih =>
    rw [read] at ok
    obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨t,ht,tail⟩ := Option.bind_eq_some_iff.mp rest
    cases t with
    | var _ | symbol _ | grounded _ => cases tail
    | expression vs =>
      cases tail
      exact Bool.and_eq_true_iff.mpr ⟨ih 0 (valid 0) _ hx,ih 1 (valid 1) _ ht⟩

theorem witness_ground {ps qs vs} (ok : overlap ps qs=some vs) : isGroundAtom (.expression vs)=true := by
  simp only [overlap,Mettapedia.Logic.LP.unifyTotalStructural_eq_unifyTotal] at ok
  obtain ⟨d,hu,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,hv,finish⟩ := Option.bind_eq_some_iff.mp rest
  cases v with
  | var _ | symbol _ | grounded _ => cases finish
  | expression xs =>
    cases finish
    have bound := unifyTotal_respects (σ:=sig) (fun l => allowed l=true) .nil rfl _ d hu (by
      intro e hem; obtain rfl := List.mem_singleton.mp hem
      exact ⟨clean_patterns false ps,clean_patterns true qs⟩)
    exact ground_read _ (applying d bound _ (clean_patterns false ps)) _ hv

theorem ground_overlap_iff (ps qs : List Atom) :
    (overlap ps qs).isSome=true ↔ ∃ vs, isGroundAtom (.expression vs)=true ∧ Both ps qs vs := by
  constructor
  · intro yes; obtain ⟨vs,h⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨vs,witness_ground h,overlap_sound h⟩
  · rintro ⟨vs,_,h⟩; exact (overlap_iff ps qs).mpr ⟨vs,h⟩

end Mettapedia.Languages.MeTTa.PeTTa.ValuePatternLanguage

