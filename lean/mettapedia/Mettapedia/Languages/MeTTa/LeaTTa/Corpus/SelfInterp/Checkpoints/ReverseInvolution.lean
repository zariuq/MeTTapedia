module

public import Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints.IndexedEvaluation
public meta import Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints.IndexedEvaluation
public import Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints.KernelEvalReplay

@[expose] public section

namespace Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints.ReverseInvolution
open MeTTaIL

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem evaluated : eval pMI 2600 (miEval rulesRev (miRev (miRev miList012)) (fuel 40)) =
    MIDone miList012 := by
  kernel_replay_eval 100 using evalSelfInterp_eq

theorem normal : IsNormal pMI (MIDone miList012) := by rfl

end Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints.ReverseInvolution
