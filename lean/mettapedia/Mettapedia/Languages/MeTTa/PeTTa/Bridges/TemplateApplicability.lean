module

public import Mettapedia.GSLT.Dynamics.RegionPortfolio
public import Mettapedia.GSLT.Dynamics.CollapsePublication
public import Mettapedia.Languages.MeTTa.PeTTa.ActivationReadsThroughFrame

/-!
# Admitting retained PeTTa templates and value publication

An eligible template is revalidated and entered under the frame of each
firing. Equal syntax in different firings does not identify their answers.
The later publication rule concerns a materialized occurrence stream.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Bridges.TemplateApplicability

open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability
open Mettapedia.GSLT.Dynamics.RegionObservations
open Mettapedia.GSLT.Dynamics.Collapse
open Mettapedia.Machines.CallabilityTranslation (Source Plan)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (Subst)
open LibTransform (Search)
open ActivationReadsThroughFrame

/-- Each prefix supplies its own effects and alternatives. A saved translation
is applicable for every permitted observation of the resulting search, even
when a later firing enters a different world. -/
theorem retained_template {World A B : Type} (calls : World → String → Bool)
    (firing : A → Nat) (saved : A → World) (body : A → Source String Atom)
    (execute : A → Plan String (Subst → Atom) → Search World B)
    (observe : Family.{0, 0, 0} (Search World B)) (prefixes : Set (Search World A)) :
    saved ∈ available
      (fun (prior : A → World) (start : Search World A) =>
        start.bind fun a => enterActivated calls (firing a) (prior a) (body a) (execute a))
      (fun start =>
        start.bind fun a => enterFreshened calls (firing a) (body a) (execute a))
      observe prefixes := by
  intro start _ q
  exact congrArg (observe.read q) (bind_activated_eq_freshened start calls firing saved body execute)

/-- A collector that only sees materialized values permits any change of
receipt type. The observation can retain order, multiplicities and the
entire list. A client reading an unresolved variable fails this premise. -/
theorem publish_materialized {Answer Receipt Export : Type} (project : Receipt → Export)
    (observe : Family.{0, 0, 0} (List Answer))
    (streams : Set (List (Obs Answer Receipt))) :
    project ∈ available
      (fun (f : Receipt → Export) xs =>
        collapseWith (Collect Answer Export) (Publication.mapReceipts f xs))
      (collapseWith (Collect Answer Receipt)) observe streams := by
  intro stream _ q
  exact congrArg (observe.read q) (Publication.collect_mapReceipts project stream)

#print axioms retained_template
#print axioms publish_materialized

end Mettapedia.Languages.MeTTa.PeTTa.Bridges.TemplateApplicability
