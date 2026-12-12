module

public import Mettapedia.ProbabilityTheory.MarkovChain.Restart
public import Mettapedia.ProbabilityTheory.MarkovChain.SuccessorRepresentation

/-! Kernel dependencies of finite restart-walk bounds. -/

@[expose] public section
#print axioms Mettapedia.ProbabilityTheory.MarkovChain.Restart.l1_sub_comm
#print axioms Mettapedia.ProbabilityTheory.MarkovChain.Restart.l1_triangle_sub
#print axioms Mettapedia.ProbabilityTheory.MarkovChain.Restart.abs_coordinate_le_l1
#print axioms Mettapedia.ProbabilityTheory.MarkovChain.Restart.RestartWalk.error_le_change
#print axioms Mettapedia.ProbabilityTheory.MarkovChain.Restart.RestartWalk.next_error_le
#print axioms Mettapedia.ProbabilityTheory.MarkovChain.Restart.RestartWalk.outside_mass_le_leakage
#print axioms Mettapedia.ProbabilityTheory.MarkovChain.Restart.RestartWalk.ppr_ge_depth
#print axioms Mettapedia.ProbabilityTheory.MarkovChain.Restart.RestartWalk.l1_pow_mulVec_le
#print axioms Mettapedia.ProbabilityTheory.MarkovChain.Restart.RestartWalk.smul_occupancy
#print axioms Mettapedia.ProbabilityTheory.MarkovChain.Restart.RestartWalk.occupancy_error
#print axioms Mettapedia.ProbabilityTheory.MarkovChain.Restart.RestartWalk.tendsto_occupancy_ppr
