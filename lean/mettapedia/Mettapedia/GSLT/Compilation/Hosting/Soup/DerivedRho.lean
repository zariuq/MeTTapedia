module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Derivation
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Renaming
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Correspondence

/-!
# The program derived from the reflective calculus is the native placement

`derive` reads the paper's reflective calculus with the reflective profile into a presentation whose one reaction
has the unknowns `n`, `p`, `q`, indexed by `Fin 3` in the order the derivation finds them (`rhoDerived`,
`rho_derived`). Its members are the members of the hand-written placement with the unknowns renamed
(`rhoCommRenaming`). So:

* **the derived program has the steps of `ByInstantiation.program`** (`rho_derived_succ`), firing for firing,
  with the same results;
* **it hosts the reflective calculus modulo its equations** (`rhoDerivedHosting`): a `WeakCorrespondence` with
  every class hosted (`derived_hosts_every_class`) and no added divergence (`rhoDerivedHosting_terminates`).

The program is computed from the presentation; the hand-written placement is the same program up to the names of
its unknowns.
-/


@[expose] public section

set_option autoImplicit false

universe uS uT

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.GSLT
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus
open ByInstantiation (sig commArity commInput commOutput commMade inputT outputT quoteT)
open Mettapedia.GSLT.LanguageDef.ReflectionExtension (rhoReflectionProfile)

/-- The recognizer reads the reflective calculus as `rhoShape`. -/
theorem recognize_rho : recognize Mettapedia.GSLT.Corpus.rho = .ok rhoShape := by
  have accepted := rho_accepted
  unfold verdict at accepted
  cases h : recognize Mettapedia.GSLT.Corpus.rho with
  | ok shape =>
      rw [h] at accepted
      cases accepted
      rfl
  | error reason =>
      rw [h] at accepted
      cases accepted

/-! ## The derived presentation -/

/-- The unknowns of communication as the derivation finds them: the channel, the continuation under the input's
abstraction (open in a name and its twin), the payload. -/
def rhoSites : List (String × MetaArity sig) :=
  [("n", ([], .nm)), ("p", ([.nm, .pr], .pr)), ("q", ([], .pr))]

/-- Their arities, by position. -/
def rhoDerivedArity : Fin 3 → MetaArity sig := fun i => (rhoSites.get i).2

/-- **The derived communication**: take `input(n, p⟨y, ŷ⟩)` and `output(n, q)`, make `p⟨@q, q⟩`. -/
def rhoDerivedComm : Reaction sig rhoFormer.proc where
  frame := ⟨Fin 3, rhoDerivedArity⟩
  take := [inputT (generator rhoDerivedArity 0) (generator rhoDerivedArity 1),
    outputT (generator rhoDerivedArity 0) (generator rhoDerivedArity 2)]
  make := [.op (.inr (Operator.mk (declaration := rhoDerivedArity) 1))
    (.cons (quoteT (generator rhoDerivedArity 2)) (.cons (generator rhoDerivedArity 2) .nil))]
  spelling i := (rhoSites.get i).1

/-- **The derived presentation of the reflective calculus.** -/
def rhoDerived : Presentation sig where
  former := rhoFormer
  reactions := [rhoDerivedComm]
  similarity := rhoSimilarity

/-- **The derivation computes it** from the paper's presentation and the reflective profile. -/
theorem rho_derived :
    derive rhoLexicon Mettapedia.GSLT.Corpus.rho rhoReflectionProfile rhoSimilarity = some rhoDerived := by
  rw [derive, readAll, recognize_rho]
  rfl

/-! ## The hand-written placement, renamed -/

/-- The hand-written unknowns at the derived positions. -/
def rhoForth : Assignment commArity rhoDerivedArity
  | .channel => generator rhoDerivedArity 0
  | .body => generator rhoDerivedArity 1
  | .payload => generator rhoDerivedArity 2

/-- The derived positions as the hand-written unknowns. -/
def rhoBack : Assignment rhoDerivedArity commArity
  | ⟨0, _⟩ => generator commArity .channel
  | ⟨1, _⟩ => generator commArity .body
  | ⟨2, _⟩ => generator commArity .payload
  | ⟨n + 3, h⟩ => absurd h (by omega)

/-- **The derived communication is the hand-written one, renamed.** -/
def rhoCommRenaming : Renaming rhoComm rhoDerivedComm where
  forth := rhoForth
  back := rhoBack
  take := rfl
  make := rfl
  inverse := by
    intro t member
    rcases List.mem_append.mp member with taken | made
    · rcases List.mem_cons.mp taken with rfl | taken
      · rfl
      · rcases List.mem_cons.mp taken with rfl | absent
        · rfl
        · exact absurd absent List.not_mem_nil
    · rcases List.mem_cons.mp made with rfl | absent
      · rfl
      · exact absurd absent List.not_mem_nil

/-! ## The same steps, the same hosting -/

/-- **The derived program has the steps of the native placement**, firing for firing. -/
theorem rho_derived_succ (s s' : ByInstantiation.State) :
    LogicOverTheStep.StepSpan.Succ (stepOf rhoDerived).toStep s s' ↔
      LogicOverTheStep.StepSpan.Succ (stepOf rhoTyped).toStep s s' :=
  succ_iff_of_renamings rhoFormer rhoSimilarity (rs := [rhoComm]) (rs' := [rhoDerivedComm])
    (fun r' member => by
      obtain rfl := List.mem_singleton.mp member
      exact ⟨rhoComm, List.mem_singleton_self _, ⟨rhoCommRenaming⟩⟩)
    (fun r member => by
      obtain rfl := List.mem_singleton.mp member
      exact ⟨rhoDerivedComm, List.mem_singleton_self _, ⟨rhoCommRenaming⟩⟩)
    s s'

/-- A run of silent steps along one transition relation is a run along any relation with the same transitions. -/
theorem silent_along {source : GSLT.{uS}} {α : Type uT} {R R' : α → α → Prop} (same : ∀ t t', R' t t' ↔ R t t')
    {related : source.Term → α → Prop} {potential : source.Term → α → ℕ} {a : source.Term} {t t₁ : α}
    (run : Relation.ReflTransGen
      (RuleSyntax.Representation.Hosting.SilentStep (equalityGSLT α R) related potential a) t t₁) :
    Relation.ReflTransGen
      (RuleSyntax.Representation.Hosting.SilentStep (equalityGSLT α R') related potential a) t t₁ := by
  induction run with
  | refl => exact .refl
  | tail _ silent ih => exact ih.tail ⟨(same _ _).mpr silent.1, silent.2⟩

/-- **A weak correspondence into a target with the same states and the same steps.** -/
def hostingAlongSteps {source : GSLT.{uS}} {α : Type uT} {R R' : α → α → Prop} (same : ∀ t t', R' t t' ↔ R t t')
    (C : WeakCorrespondence source (equalityGSLT α R)) : WeakCorrespondence source (equalityGSLT α R') where
  related := C.related
  shows := C.shows
  shows_unique := C.shows_unique
  potential := C.potential
  readStep := fun hosted stepped => C.readStep hosted ((same _ _).mp stepped)
  forward := fun hosted stepped => by
    obtain ⟨t₁, t₂, run, fires, related, shown⟩ := C.forward hosted stepped
    exact ⟨t₁, t₂, silent_along same run, (same _ _).mpr fires, related, shown⟩

/-- **The target of the derived program**: its states, a transition being an admitted firing. -/
abbrev rhoDerivedTarget : GSLT :=
  equalityGSLT ByInstantiation.State (LogicOverTheStep.StepSpan.Succ (stepOf rhoDerived).toStep)

/-- **The derived program hosts the reflective calculus modulo its equations.** -/
noncomputable def rhoDerivedHosting : WeakCorrespondence rhoSource rhoDerivedTarget :=
  hostingAlongSteps rho_derived_succ rhoHosting

/-- **Every class is hosted by the derived program.** -/
theorem derived_hosts_every_class (a : rhoSource.Term) : ∃ s, rhoDerivedHosting.related a s :=
  hosts_every_class a

/-- **No added divergence**: from a state hosting a class of a terminating source state, the derived program has
no infinite run. -/
theorem rhoDerivedHosting_terminates {a : rhoSource.Term} {t : ByInstantiation.State}
    (hosted : rhoDerivedHosting.related a t)
    (accessible : Acc (fun after before => rhoSource.Step before after) a) :
    Acc (fun after before => rhoDerivedTarget.Step before after) t :=
  rhoDerivedHosting.acc_of_acc accessible hosted

#print axioms rho_derived
#print axioms rhoCommRenaming
#print axioms rho_derived_succ
#print axioms rhoDerivedHosting
#print axioms derived_hosts_every_class
#print axioms rhoDerivedHosting_terminates

end Mettapedia.GSLT.Compilation.Hosting.Soup
