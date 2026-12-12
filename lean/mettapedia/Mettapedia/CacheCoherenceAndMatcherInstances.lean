module

public import Mettapedia.GSLT.Dynamics.CacheCoherence
public import Mettapedia.GSLT.Dynamics.CacheCoherenceContract
public import Mettapedia.Machines.OrderedDependencyCacheKeys
public import Mettapedia.Languages.MeTTa.HE.ModuleCacheKeys
public import Mettapedia.Languages.MM0.ServiceInferenceCache
public import Mettapedia.Computability.RegularLanguages.PrioritizedSpanFactorization

/-!
# Index: scoped cache coherence and span-aware matching

The shared cache-coherence core and its bridge to reused computed evidence;
its instances for ordered dependency stores, HE module observations and the
MM0 service's inference cache; and the factorization of prioritized,
span-aware matching through consumer letters, assertion bits and UTF-8
boundaries.
-/

@[expose] public section
