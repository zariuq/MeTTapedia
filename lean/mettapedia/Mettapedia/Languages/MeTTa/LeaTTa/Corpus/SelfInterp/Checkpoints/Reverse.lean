module

public import Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints.IndexedEvaluation
public meta import Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints.IndexedEvaluation
public import Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints.KernelEvalReplay

@[expose] public section

namespace Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints.Reverse
open MeTTaIL

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem evaluated : eval pMI 1500 (miRun rulesRev (miRev miList012) (fuel 40)) =
    Cons (S (S Z)) (Cons (S Z) (Cons Z Nil)) := by
  kernel_replay_eval 100 using evalSelfInterp_eq

theorem normal : IsNormal pMI (Cons (S (S Z)) (Cons (S Z) (Cons Z Nil))) := by rfl

end Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints.Reverse
