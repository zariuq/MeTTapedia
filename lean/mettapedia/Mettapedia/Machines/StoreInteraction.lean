module

public import Mettapedia.Machines.StoreInteraction.AtomicObservation
public import Mettapedia.Machines.StoreInteraction.BranchWorlds
public import Mettapedia.Machines.StoreInteraction.ReactivePolicies
public import Mettapedia.Machines.StoreInteraction.ReadDelivery
public import Mettapedia.Machines.StoreInteraction.ReferenceOrder
public import Mettapedia.Machines.StoreInteraction.TokenPolicies
public import Mettapedia.Machines.StoreInteraction.ValidationChoices
public import Mettapedia.Machines.StoreInteraction.ValidationCost
public import Mettapedia.Machines.Cursor.ReadAdmissionProfiles
public import Mettapedia.Machines.Cursor.ReadScopeComposition
public import Mettapedia.Machines.Cursor.JoinOrderProfiles
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.AtomicFusion
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.StaticFootprints
public import Mettapedia.GSLT.OpenEnded.ChaoticIteration

/-!
# Qualified mathematical comparisons for mutable-store interaction protocols

Read scope, historical versus current dependencies, delivery, commit size,
branch isolation, scheduling and reactive triggering are separate decisions.
The imported occurrence models supply validation and serializability laws;
the new controls separate choices that final-store or complete-bag equality
alone cannot identify. No source-language default or native refinement is
selected by this module.
-/

@[expose] public section
