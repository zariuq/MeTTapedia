module

public import Mettapedia.Languages.Lean.KernelModule.HostSupport
public import Mettapedia.Languages.Lean.KernelModule.NameAlignment

/-!
# Replaying a comparison in another environment

A comparison has two kinds of finite support. Its syntax, including the
proof operands, consults a dictionary of names and text. Its derivation
also uses facts about the host. A common numbering handles the first.
For the second, the receiving environment must justify the actual answers
used by the derivation. It can otherwise have different declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule.CheckedCalls

open Mettapedia.Languages.Lean.Spec
open Host (FiniteRead ctx_read expr_read name_read)
open Host.FiniteRead (combine)

/-- Include every context, type and intermediate expression in a certificate,
including those that do not occur in its conclusion. -/
theorem formation_finite (p : KVal) : FiniteRead (fun h => Formed h p) := by
  induction p using Formed.induct with
  | case1 _ | case2 _ _ | case3 _ _ _ =>
    exact ⟨∅, ∅, by simp only [Formed, implies_true]⟩
  | case4 p ip => simpa only [Formed] using ip
  | case5 v p q ip iq | case10 v p q ip iq | case17 v p q ip iq =>
    simpa only [Formed] using
      (combine (expr_read v) (combine ip iq)).map
        (fun ⟨e, a, b⟩ => ∃ m, e = some m ∧ a ∧ b)
  | case6 a u p q ip iq =>
    simpa only [Formed] using
      (combine (expr_read a) (combine ip iq)).map
        (fun ⟨e, h, k⟩ => ∃ A l, e = some A ∧ Read.level u = some l ∧ h ∧ k)
  | case7 a b p q ip iq =>
    simpa only [Formed] using
      (combine (expr_read a) (combine (expr_read b) (combine ip iq))).map
        (fun ⟨d, e, h, k⟩ => ∃ A B, d = some A ∧ e = some B ∧ h ∧ k)
  | case8 u p q ip iq =>
    simpa only [Formed] using
      (combine ip iq).map (fun ⟨a, b⟩ => ∃ l, Read.level u = some l ∧ a ∧ b)
  | case9 u v p q ip iq =>
    simpa only [Formed] using
      (combine ip iq).map
        (fun ⟨a, b⟩ => ∃ l m, Read.level u = some l ∧ Read.level v = some m ∧ a ∧ b)
  | case11 c ls i =>
    simpa only [Formed] using
      (name_read c).map
        (fun n => ∃ C us j, n = some C ∧ Read.levels ls = some us ∧ Read.nat i = some j)
  | case12 p q r ip iq ir =>
    simpa only [Formed] using
      (combine ip (combine iq ir)).map (fun ⟨a, b, c⟩ => a ∧ b ∧ c)
  | case13 a f p ip =>
    simpa only [Formed] using
      (combine (expr_read a) ip).map
        (fun ⟨e, h⟩ => ∃ A n, e = some A ∧ Read.num f = some n ∧ h)
  | case14 f p q ip iq =>
    simpa only [Formed] using
      (combine ip iq).map (fun ⟨a, b⟩ => ∃ n, Read.num f = some n ∧ a ∧ b)
  | case15 s p ip =>
    simpa only [Formed] using (combine (ctx_read s) ip).map (fun ⟨c, h⟩ => ∃ Γ, c = some Γ ∧ h)
  | case16 u t p q r ip iq ir =>
    simpa only [Formed] using
      (combine (expr_read t) (combine ip (combine iq ir))).map
        (fun ⟨e, a, b, c⟩ => ∃ l T, Read.level u = some l ∧ e = some T ∧ a ∧ b ∧ c)
  | case18 t a b c d e f g i k l m n o p q r s =>
    exact ⟨∅, ∅, fun h j _ _ =>
      (Formed.eq_18 h t a b c d e f g i k l m n o p q r s).trans
        (Formed.eq_18 j t a b c d e f g i k l m n o p q r s).symm⟩

/-- Only the environment and equation list are supplied by the receiver. -/
def hostSetting (ext pg ops u safety : KVal) : KVal :=
  KVal.spine "kx" [ext, pg, .atom "env.host", .atom "eqns.host", ops, u, safety]

theorem read_hostSetting {h : Host} {ext pg ops u safety : KVal} {K : Setting}
    (read : Read.kx h (hostSetting ext pg ops u safety) = some K) (j : Host) :
    Read.kx j (hostSetting ext pg ops u safety) = some { K with E := j.env, eqL := j.eqns } := by
  simp only [hostSetting, KVal.spine, List.foldl_cons, List.foldl_nil, Read.kx, Read.env,
    Read.eqns, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at read ⊢
  obtain ⟨x, hx, g, hg, E, rfl, L, rfl, a, ha, n, hn, s, hs, rfl⟩ := read
  exact ⟨x, hx, g, hg, _, rfl, _, rfl, a, ha, n, hn, s, hs, rfl⟩

/-- A proof of an open comparison can be replayed after changing the host.
Only finitely many original facts are needed. The receiving host can
interpret their common name codes by one permutation. The replay still
observes the original endpoints and type in the original telescope. -/
theorem comparison_replay {facts : SourceFacts} {h : Host} {K : Setting}
    {ext pg ops u safety g a b t p : KVal} {Γ : List LocalDecl} {x y A : Expr}
    (answer : Observed facts "compare"
      [hostSetting ext pg ops u safety, g, a, b, t, p] (.atom "yes"))
    (setting : Read.kx h (hostSetting ext pg ops u safety) = some K)
    (scope : Read.ctx h g = some Γ)
    (left : Read.expr h a = some x) (right : Read.expr h b = some y)
    (type : Read.expr h t = some A) (proof : Formed h p) :
    ∃ support : SourceFacts, support.Finite ∧ support ⊆ facts ∧
      Observed support "compare" [hostSetting ext pg ops u safety, g, a, b, t, p] (.atom "yes") ∧
      ∃ (N : Finset (List Bool)) (S : Finset String), ∀ j : Host,
        (∀ i ∈ N, ∃ d, j.name d = h.name i) →
        (∀ i ∈ S, h.text i = j.text i) →
        ∃ (σ : Equiv.Perm (List Bool)) (fixed : σ [] = []),
          ObservedComparison support (j.relabel σ fixed)
            { K with E := j.env, eqL := j.eqns } Γ x y A := by
  obtain ⟨ts, w, derivation, input, output⟩ := answer
  obtain ⟨support, finite, included, derivation⟩ := HostSupport.finite_support derivation
  have operands := combine (ctx_read g)
    (combine (expr_read a) (combine (expr_read b) (combine (expr_read t) (formation_finite p))))
  obtain ⟨N, S, align⟩ := operands.align
  refine ⟨support, finite, included, ⟨ts, w, derivation, input, output⟩, N, S, ?_⟩
  intro j names texts
  obtain ⟨σ, fixed, aligned⟩ := align h j names texts
  simp only [Prod.mk.injEq] at aligned
  obtain ⟨hg, ha, hb, ht, hp⟩ := aligned
  exact ⟨σ, fixed, _, g, a, b, t, p, ⟨ts, w, derivation, input, output⟩,
    read_hostSetting setting (j.relabel σ fixed), hg.symm.trans scope, ha.symm.trans left,
    hb.symm.trans right, ht.symm.trans type, hp.mp proof⟩

/-- If the equality fails with the new declarations and licensed equations,
at least one individual host answer used by the comparison fails there. -/
theorem ObservedComparison.failed_read {h : Host} {K : Setting} {facts : SourceFacts}
    {Γ : List LocalDecl} {x y A : Expr} {eqs : Equation → Prop}
    (observed : ObservedComparison facts h K Γ x y A)
    (rules : ∀ df ∈ K.eqL, eqs df)
    (ops : ∀ op ∈ K.arithL, op.Family K.ext K.pg K.E eqs K.U K.safety)
    (lost : ¬TypedDefEq K.ext K.pg K.E eqs K.U K.safety Γ x y A) :
    ∃ atom ∈ facts, ¬HostOK (hostRelations h) {atom} := by
  by_contra! same
  apply lost
  apply observed.sound _ rules ops
  exact fun a ha => same a ha a (Set.mem_singleton _)

#print axioms formation_finite
#print axioms comparison_replay
#print axioms ObservedComparison.failed_read
#print axioms read_hostSetting

end Mettapedia.Languages.Lean.KernelModule.CheckedCalls
