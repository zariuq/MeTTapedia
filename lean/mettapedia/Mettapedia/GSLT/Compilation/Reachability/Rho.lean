module

public import Mettapedia.GSLT.Compilation.Reachability.Coherent
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RhoDriverReading

/-!
# Evaluation of reflective ρ

The original reflective GSLT supplies the process relation. Its
native reading uses the typed equations on processes, names and
continuations, and the reflective interpretation of communication.
The existing coherence theorem permits a single canonical spelling.
A completed queue decides whether a particular class contains a
reachable process with no communication left.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.GSLT.Compilation.Correctness
open BottomUp.ReferenceSearch (Row Search)

open Relation
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefSemanticAgreement
  (rhoReflectiveGSLT)

/-- Change of representation for the normal-form predicate. The image
condition rules out a spurious step to an unrepresentable result. -/
theorem normalForm_iff_of_encoding {X : Type*} (step : X → X → Prop)
    (encode : X → Pattern) (S : NativeStructure Pattern)
    (agree : ∀ a b, S.step (encode a) .any (encode b) ↔ step a b)
    (image : ∀ a y, S.step (encode a) .any y → ∃ b, encode b = y)
    (s : X) (t : Pattern) :
    S.sat Env.closed (normalForm t) (encode s) ↔
      ∃ z, ReflTransGen step s z ∧ S.named (encode z) t ∧ ¬∃ u, step z u := by
  constructor
  · intro holds
    refine holds {x | ∀ a, encode a = x →
        ∃ z, ReflTransGen step a z ∧ S.named (encode z) t ∧ ¬∃ u, step z u} ?_ s rfl
    rintro x (⟨named,quiet⟩ | ⟨y,e,rest⟩) a rfl
    · exact ⟨a,.refl,named,fun ⟨u,h⟩ => quiet _ ((agree _ _).mpr h)⟩
    · obtain ⟨b,rfl⟩ := image a y e
      obtain ⟨z,path,named,quiet⟩ := rest b rfl
      exact ⟨z,.head ((agree a b).mp e) path,named,quiet⟩
  · rintro ⟨z,path,named,quiet⟩ closed prefixed
    induction path using ReflTransGen.head_induction_on with
    | refl =>
      refine prefixed _ (.inl ⟨named,?_⟩)
      intro y e
      obtain ⟨u,rfl⟩ := image z y e
      exact quiet ⟨u,(agree _ _).mp e⟩
    | head e _ ih => exact prefixed _ (.inr ⟨_,(agree _ _).mpr e,ih⟩)

namespace RhoSearch

open Rho (reading forms process domain)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LexCanonical (lexCanon)
variable (env : RelationEnv) (s : rhoReflectiveGSLT.Term)

/-- Domain closure is derived from the typed ρ step theorem. -/
theorem stays :
    ∀ x, Reached env rhoCalc reading s.1 x → domain x = true := by
  intro x path
  suffices ∃ p : rhoReflectiveGSLT.Term, p.1 = x by
    obtain ⟨p,rfl⟩ := this
    exact Rho.domain_of_process (Rho.admitted_term p)
  induction path with
  | refl => exact ⟨s,rfl⟩
  | @tail x y _ hop ih =>
    obtain ⟨p,rfl⟩ := ih
    obtain ⟨label,own,e⟩ := hop
    exact Rho.image p label y own e

def evaluate (visits : ℕ) := CoherentSearch.evaluate (forms env) visits s.1

def Result (t : Pattern) :=
  ∃ z, ReflTransGen rhoReflectiveGSLT.Step s z ∧
    ObjectEquivalent env rhoCalc reading z.1 t ∧ ¬∃ u, rhoReflectiveGSLT.Step z u

theorem predicate (t : Pattern) :
    (referenceStructure env rhoCalc reading).sat Env.closed (normalForm t) s.1 ↔ Result env s t := by
  rw [normalForm_iff_of_encoding rhoReflectiveGSLT.Step (fun p => p.1)
    (referenceStructure env rhoCalc reading) (Rho.step_iff (relEnv := env))
    (fun p y => Rho.image p .any y rfl) s t]
  apply exists_congr
  intro z
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun named => named.2, fun eq => ⟨(Rho.state_of_admitted (Rho.admitted_term z)).2,eq⟩⟩

theorem reported {visits : ℕ} {t : Pattern} (target : process t = true)
    (seen : lexCanon t ∈ (evaluate env s visits).forms) : Result env s t :=
  (predicate env s t).mp (CoherentSearch.reported (forms env) (stays env s)
    (Rho.domain_of_process target) seen)

theorem decides {visits : ℕ} {runnable : Bool}
    (done : status (evaluate env s visits) runnable = .complete) {t : Pattern} (target : process t = true) :
    lexCanon t ∈ (evaluate env s visits).forms ↔ Result env s t :=
  (CoherentSearch.decides (forms env) (stays env s) done (Rho.domain_of_process target)).trans
    (predicate env s t)

end RhoSearch
end Mettapedia.GSLT.Compilation.Reachability
