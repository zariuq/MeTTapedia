module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceAdmission
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrefixExchangeOrbit

/-! # Exchanges checked at the state reached by the actual prefix
A successful check must license two *successful* concrete paths.
Merely comparing endpoints, or finding that both paths fail, is not
a certificate. Agreement of successful observations must last through
the suffix the caller still intends to execute. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrefixExchange
open TraceFrontiers JointRound
variable {I S V : Type} {fire : S → I → Option S} {obs : S → V} {region : S → Prop}

structure LocalLicence (cert : S → I → I → Bool) (fire : S → I → Option S) (obs : S → V)
    (region : S → Prop) : Prop extends Observation fire obs region where
  swap : ∀ {s}, region s → ∀ {a b}, cert s a b = true →
    ∃ l r, run fire s [a,b] = some l ∧ run fire s [b,a] = some r ∧ obs l = obs r

def atPrefix (fire : S → I → Option S) (cert : S → I → I → Bool) (s : S) : Oracle I :=
  fun pre a b => (run fire s pre).any (fun t => cert t a b)

theorem atPrefix_symm {cert : S → I → I → Bool} (sym : ∀ s a b, cert s a b = cert s b a)
    (s : S) (pre : List I) (a b : I) : atPrefix fire cert s pre a b = atPrefix fire cert s pre b a := by
  cases h : run fire s pre <;> simp [atPrefix,h,sym _ a b]

variable {cert : S → I → I → Bool}

theorem edge_preserves (law : LocalLicence cert fire obs region) {s now : S} {pre l r : List I}
    (edge : Edge (atPrefix fire cert s) pre l r) (prefixRun : run fire s pre = some now) (ok : region now) :
    (run fire now l).map obs = (run fire now r).map obs := by
  induction edge generalizing now with
  | here pre a b suffix certifies =>
    have valid : cert now a b = true := by simpa [atPrefix,prefixRun] using certifies
    obtain ⟨afterL,afterR,first,second,agree⟩ := law.swap ok valid
    change (run fire now ([a,b]++suffix)).map obs = (run fire now ([b,a]++suffix)).map obs
    rw [run_append,run_append,first,second]; simp only [Option.bind_some]
    exact same_future law.toObservation (inside law.toObservation ok _ first)
      (inside law.toObservation ok _ second) agree suffix
  | next pre a _ ih =>
    cases h : fire now a with
    | none => simp [run,h]
    | some t =>
      have next : run fire s (pre++[a]) = some t := by simp [run_append,prefixRun,run,h]
      simpa [run,h] using ih next (law.closed ok h)

theorem class_preserves (law : LocalLicence cert fire obs region) {s : S} (ok : region s) {l r : List I}
    (path : Reach (atPrefix fire cert s) l r) : (run fire s l).map obs = (run fire s r).map obs := by
  induction path with
  | refl => rfl
  | tail _ step ih => exact ih.trans (edge_preserves law step rfl ok)

theorem reference_observation [LinearOrder I] (law : LocalLicence cert fire obs region)
    (sym : ∀ s a b, cert s a b = cert s b a) (s : S) (rs : region s) (w : List I) :
    let rep := representative (atPrefix fire cert s) w
    (run fire s rep).map obs = (run fire s w).map obs := by
  intro rep
  apply class_preserves law rs
  apply reaches_symm (atPrefix_symm sym s)
  apply (orbit_exact ..).mp
  exact Finset.min'_mem ..

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrefixExchange
