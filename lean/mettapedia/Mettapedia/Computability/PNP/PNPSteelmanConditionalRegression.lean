module

public import Mettapedia.Computability.PNP.PNPSteelmanConditional

/-!
# Regression checks for the PNP steelman conditional
-/

@[expose] public section

namespace Mettapedia.Computability.PNP

set_option autoImplicit false

#check kernelFlip_exactNeutrality_card
#check toyKernelFlip_exactNeutrality_card
#check noThreadingLemma
#check noThreading_neutral_sufficient_blocks_nontrivial_bit
#check pnpSteelmanFrameworkPremiseBundleAudit_exact
#check pnp_steelman_starSW_frameworkBundle_conditional
#check toy_pnp_steelman_conditional_nonvacuous

#print axioms kernelFlip_exactNeutrality_card
#print axioms toyKernelFlip_exactNeutrality_card
#print axioms noThreadingLemma
#print axioms noThreading_neutral_sufficient_blocks_nontrivial_bit
#print axioms pnpSteelmanFrameworkPremiseBundleAudit_exact
#print axioms pnp_steelman_starSW_frameworkBundle_conditional
#print axioms toy_pnp_steelman_conditional_nonvacuous

end Mettapedia.Computability.PNP
