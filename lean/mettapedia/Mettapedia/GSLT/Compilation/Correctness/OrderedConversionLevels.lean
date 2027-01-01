module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConversionCertificates

/-!
# Computing the stratum of a conversion proof

An equation generator increases the depth by one. Chaining proofs
uses the maximum of their depths. Ordered conditions, including all
members of a quantified premise, keep their original comparison level.
The depth is computed from the actual proof that was supplied.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting.Proof

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Engine (RelationEnv)
open EngineCoded.Schematic.Uniform Conversion
open EquationClosure (level)

mutual
def depth : Proof → ℕ
  | .infer l ps => depthList ps + l.cost

def depthList : List Proof → ℕ
  | [] => 0
  | p :: ps => max p.depth (depthList ps)
end

variable (env : RelationEnv) (lang : LanguageDef.Source)

def Within (n : ℕ) (q : Claim) := ∃ p : Proof, p.verify env lang q ∧ p.depth ≤ n

mutual
theorem sound_at : ∀ (p : Proof) {q : Claim} {n : ℕ},
    p.verify env lang q → p.depth ≤ n → q.HoldsAt env lang (level .schematic env lang n)
  | .infer l ps,q,n,ok,limit => by
    rw [verify] at ok
    rw [depth] at limit
    split at ok
    · contradiction
    · rename_i qs rule
      have bound : depthList ps ≤ n - l.cost := by omega
      have premises := list_at ps ok bound
      have holds := rules_at env lang rule premises
      rw [Label.advance_level,Nat.sub_add_cancel (by omega)] at holds
      exact holds

theorem list_at : ∀ (ps : List Proof) {qs : List Claim} {n : ℕ},
    verifyList env lang qs ps → depthList ps ≤ n →
      ∀ q ∈ qs, q.HoldsAt env lang (level .schematic env lang n)
  | [],qs,_,ok,_ => by
    cases qs with
    | nil => exact fun _ h => nomatch h
    | cons => contradiction
  | p::ps,qs,_,ok,limit => by
    cases qs with
    | nil => contradiction
    | cons q qs =>
      rw [verifyList,Bool.and_eq_true] at ok
      rw [depthList,max_le_iff] at limit
      exact List.forall_mem_cons.mpr ⟨sound_at p ok.1 limit.1,list_at ps ok.2 limit.2⟩
end

theorem together_at (n : ℕ) (qs : List Claim) (each : ∀ q ∈ qs, Within env lang n q) :
    ∃ ps, verifyList env lang qs ps ∧ depthList ps ≤ n := by
  induction qs with
  | nil => exact ⟨[],rfl,Nat.zero_le _⟩
  | cons q qs ih =>
    obtain ⟨p,hp,limit⟩ := each q List.mem_cons_self
    obtain ⟨ps,tail,bound⟩ := ih (fun _ m => each _ (List.mem_cons_of_mem _ m))
    exact ⟨p::ps,by rw [verifyList,hp,tail];rfl,max_le limit bound⟩

theorem assemble {n : ℕ} {l : Label} {q : Claim} {qs : List Claim}
    (ruled : rules env (dataOf lang) q l = some qs) (each : ∀ t ∈ qs, Within env lang n t) :
    Within env lang (n + l.cost) q := by
  obtain ⟨ps,ok,bound⟩ := together_at env lang n qs each
  exact ⟨.infer l ps,by rw [verify,ruled];exact ok,Nat.add_le_add_right bound _⟩

theorem inside (n : ℕ) : Internal env lang (Within env lang n) := by
  intro l zero q qs rule each
  have yes := assemble env lang rule each
  rwa [zero] at yes

theorem exact_at (p : Proof) {q : Claim} (ok : p.verify env lang q) :
    q.HoldsAt env lang (level .schematic env lang p.depth) :=
  sound_at env lang p ok le_rfl

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting.Proof
