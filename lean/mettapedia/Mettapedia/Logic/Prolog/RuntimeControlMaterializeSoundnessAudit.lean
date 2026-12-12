module

public import Mettapedia.Logic.Prolog.RuntimeControlMaterializeSoundness
public import Mettapedia.Logic.Prolog.RuntimeControlBranchInvariant

/-! Trusted-base audit for typed Prolog materialization on the canonical heap. -/


@[expose] public section

#print axioms Mettapedia.Logic.Prolog.RuntimeControl.materializeGoalAux_extends
#print axioms Mettapedia.Logic.Prolog.RuntimeControl.materializeGoal_extends
#print axioms Mettapedia.Logic.Prolog.RuntimeControl.materializeClauseAux_extends
#print axioms Mettapedia.Logic.Prolog.RuntimeControl.materializeClause_extends
#print axioms Mettapedia.Logic.Prolog.RuntimeControl.clauseMaterializer_extends
#print axioms Mettapedia.Logic.Prolog.RuntimeControl.BranchCheckpoint.advance_clause_materialization
#print axioms Mettapedia.Logic.Prolog.RuntimeControl.typedBranchClauseThenUnify
