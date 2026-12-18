module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleReplay

/-!
# Completing the local context of a firing

A successful lookup supplies a typed value. An absent lookup still
needs an inhabitant of its declared sort in its own telescope. This
distinction matters even for variables absent from both endpoints.
Only the final substitution must be total. A premise can still supply
a variable that the initial match left open.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences

open Mettapedia.OSLF.MeTTaIL Syntax Match
open OpenTypingSearch (Test)

variable (judge : Typing) (Γ : List TypeExpr) (ctx : Context) (bs : Bindings)

/-- Actual values must survive completion, including values supplied
by a caller that are outside the current declaration. -/
def Completion : Prop :=
  ∃ full : Bindings, (∀ x t, bs.lookup x = some t → full.lookup x = some t) ∧
    ∀ x Δ a, (x,Δ,a) ∈ ctx → ∃ t, full.lookup x = some t ∧ judge (Δ ++ Γ) t a

variable {judge Γ ctx bs}

theorem Completion.assigned (ok : Completion judge Γ ctx bs) : WithTyping.Assigned judge Γ ctx bs := by
  obtain ⟨_,kept,total⟩ := ok
  intro x Δ a h t found
  obtain ⟨u,seen,typed⟩ := total x Δ a h
  exact Option.some.inj (seen.symm.trans (kept x t found)) ▸ typed

theorem Completion.residual (ok : Completion judge Γ ctx bs) : Residual judge Γ ctx bs := by
  obtain ⟨_,_,total⟩ := ok
  intro x Δ a h _
  obtain ⟨t,_,typed⟩ := total x Δ a h
  exact ⟨t,typed⟩

private theorem lookup_other (x y : String) (different : y ≠ x) (t : Pattern) (values : Bindings) :
    Bindings.lookup ((x,t) :: values) y = values.lookup y := by
  simp [Bindings.lookup, Ne.symm different]

/-- Independently inhabiting the missing domains suffices when each
parameter has a unique declaration. The completion is simultaneous. -/
theorem completion_iff (unique : (ctx.map Prod.fst).Nodup) :
    Completion judge Γ ctx bs ↔ WithTyping.Assigned judge Γ ctx bs ∧ Residual judge Γ ctx bs := by
  refine ⟨fun ok => ⟨ok.assigned,ok.residual⟩,?_⟩
  induction ctx with
  | nil => exact fun _ => ⟨bs,fun _ _ h => h,by simp⟩
  | cons row rest ih =>
    obtain ⟨x,Δ,a⟩ := row
    rw [List.map_cons,List.nodup_cons] at unique
    rintro ⟨given,needs⟩
    obtain ⟨full,kept,total⟩ := ih unique.2
      ⟨fun _ _ _ h => given _ _ _ (List.mem_cons_of_mem _ h),
       fun _ _ _ h => needs _ _ _ (List.mem_cons_of_mem _ h)⟩
    cases seen : bs.lookup x with
    | some t =>
      refine ⟨full,kept,?_⟩
      intro y Ω b here
      rcases List.mem_cons.mp here with eq | later
      · cases eq
        exact ⟨t,kept _ _ seen,given _ _ _ (by simp) _ seen⟩
      · exact total _ _ _ later
    | none =>
      obtain ⟨t,typed⟩ := needs x Δ a (by simp) seen
      refine ⟨(x,t) :: full,?_,?_⟩
      · intro y u original
        have different : y ≠ x := by rintro rfl; rw [seen] at original; contradiction
        rw [lookup_other x y different]
        exact kept y u original
      · intro y Ω b here
        rcases List.mem_cons.mp here with eq | later
        · cases eq
          exact ⟨t,by simp [Bindings.lookup],typed⟩
        · have different : y ≠ x := fun eq =>
            unique.1 (List.mem_map.mpr ⟨(y,Ω,b),later,eq⟩)
          rw [lookup_other x y different]
          exact total y Ω b later

/-- When all the domains have witnesses already, partial checking
alone is exact. The witnesses can depend on the ambient context. -/
theorem completion_of_inhabitants (unique : (ctx.map Prod.fst).Nodup)
    (available : ∀ x Δ a, (x,Δ,a) ∈ ctx → ∃ t, judge (Δ ++ Γ) t a) :
    Completion judge Γ ctx bs ↔ WithTyping.Assigned judge Γ ctx bs := by
  rw [completion_iff unique]
  exact and_iff_left (fun x Δ a h _ => available x Δ a h)

variable (inspect : ∀ Δ p a, Test (judge Δ p a))

def completionTest (Γ : List TypeExpr) (bs : Bindings) (ctx : Context)
    (unique : (ctx.map Prod.fst).Nodup) : Test (Completion judge Γ ctx bs) :=
  ((ModuleReplay.bindings inspect Γ bs ctx).both
    (residualTest inspect Γ bs ctx)).via (completion_iff unique).symm

theorem completion_eventual (unique : (ctx.map Prod.fst).Nodup) :
    (∃ n, (completionTest inspect Γ bs ctx unique).run n = true) ↔
      Completion judge Γ ctx bs := by
  constructor
  · rintro ⟨n,h⟩
    exact (completionTest inspect Γ bs ctx unique).sound n h
  · intro h
    obtain ⟨n,ok⟩ := (completionTest inspect Γ bs ctx unique).complete h
    exact ⟨n,ok n le_rfl⟩

/-- Reaching the end of the actual instruction sequence supplies the
remaining parameters, even when the last instruction emitted no value. -/
theorem exit_domains {n : Nat} {P : TypedFirings.Program n}
    {cmds ds ws after ids}
    (steps : TypedFirings.Sequence P judge Γ ctx bs cmds ds ws after ids) :
    Residual judge Γ ctx after := by
  induction ws generalizing bs cmds ds ids with
  | nil => cases steps with | nil filled => exact filled
  | cons _ _ ih =>
    cases steps with
    | cons _ _ rest => exact ih rest

/-- An accepted compiled step extends the actual returns from every
premise to one typed substitution. No assumption of globally inhabited
sorts is needed. -/
theorem firing_completion {n : Nat} {P : TypedFirings.Program n}
    {a b s t i ws ids} {k : P.Site}
    (used : TypedFirings.Fires P judge Γ a b s (.rule i bs ws) t (k :: ids))
    (unique : ((P.formation k).locals.map Prod.fst).Nodup) :
    Completion judge Γ (P.formation k).locals (ModuleReplay.finish bs ws) := by
  obtain ⟨_,_,_,initial,steps,_⟩ := ModuleReplay.rule_iff.mp used
  exact (completion_iff unique).mpr
    ⟨ModuleReplay.finalAvailable P initial steps,exit_domains steps⟩

#print axioms firing_completion

#print axioms completion_iff
#print axioms completion_eventual

end Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences
