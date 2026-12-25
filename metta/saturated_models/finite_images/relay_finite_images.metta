; Relay-Consumable Finite-Image Compression & Observation Transport Packets
; Reference MeTTa runner (zero C edits; uses Relay's existing `model-reading` library).
;
; Demonstrates explicitly:
;   1. Reading a finite-image compression packet bound to its receiving signature & axioms;
;   2. Forced distinction vs collapsed distinction on the same input;
;   3. Changed model with the same input (replaying a certificate from M1 against M2 refuses);
;   4. Stale / revised theory (dropping an axiom invalidates old proof, receiver rechecks only its own theory);
;   5. Explicit separation between algebraic table validation (`In $model`) and deductive entailment (`Entails`).

!(import-as! &self model-reading reading)

; Base signature: binary operation `m` + constants `a, b` + observation predicate `obs_eq` / `sep`
!(bind! &sig (quote (Signature ((a 0) (b 0)) ((eq_at 2)))))

; Two-stage compression / model-reading packets over the same receiving signature:
; Model D1 (separates a and b via relation eq_at: eq_at(a,a)=True, eq_at(b,b)=True, eq_at(a,b)=False)
!(bind! &roots_base (quote (((Pos (eq_at a a))) ((Pos (eq_at b b))))))

; D1: 2-element separating image (a=0, b=1, eq_at = equality on Fin 2 -> eq_at(a,b) is False -> DISTINCTION)
!(bind! &model_D1
  (quote (Model 2
    ((a (0)) (b (1)))
    ((eq_at (True False False True))))))

; D2: 1-element collapsed image (a=0, b=0, eq_at = True -> COLLAPSED DISTINCTION)
!(bind! &model_D2
  (quote (Model 1
    ((a (0)) (b (0)))
    ((eq_at (True))))))

; D1_changed: 2-element changed model on the same input where a=0, b=0 (collapses a and b)
!(bind! &model_D1_changed
  (quote (Model 2
    ((a (0)) (b (0)))
    ((eq_at (True False False True))))))

; 1. Forced distinction packet in D1: reading (Neg (eq_at a b)) evaluates True.
!(bind! &q_D1_sep (reading:ask fi_v1 &sig &roots_base () (In &model_D1) (quote (Neg (eq_at a b)))))
!(bind! &ev_D1_sep (reading:start &q_D1_sep 0 0))
!(println! (Packet1_ForcedDistinction_D1 (reading:replay &q_D1_sep &ev_D1_sep 0)))

; 2. Two-stage collapsed distinction packet in D2: reading (Neg (eq_at a b)) evaluates False (collapsed)
!(bind! &q_D2_coll (reading:ask fi_v1 &sig &roots_base () (In &model_D2) (quote (Neg (eq_at a b)))))
!(bind! &ev_D2_coll (reading:start &q_D2_coll 0 0))
!(println! (Packet2_CollapsedDistinction_D2 (reading:replay &q_D2_coll &ev_D2_coll 0)))

; 3. Positive observation preserved across two-stage compression A -> D1 -> D2: (Pos (eq_at a a)) True in both.
!(bind! &q_D1_pos (reading:ask fi_v1 &sig &roots_base () (In &model_D1) (quote (Pos (eq_at a a)))))
!(bind! &q_D2_pos (reading:ask fi_v1 &sig &roots_base () (In &model_D2) (quote (Pos (eq_at a a)))))
!(println! (Packet3_PosTransport_D1 (reading:replay &q_D1_pos (reading:start &q_D1_pos 0 0) 0)))
!(println! (Packet3_PosTransport_D2 (reading:replay &q_D2_pos (reading:start &q_D2_pos 0 0) 0)))

; 4. Changed model with same input: replaying D1's evidence packet against D1_changed must BE rejected.
!(bind! &q_D1_chg (reading:ask fi_v1 &sig &roots_base () (In &model_D1_changed) (quote (Neg (eq_at a b)))))
!(println! (Packet4_ChangedModel_ReplayOldEvidence (reading:replay &q_D1_chg &ev_D1_sep 0)))
!(println! (Packet4_ChangedModel_FreshEval (reading:replay &q_D1_chg (reading:start &q_D1_chg 0 0) 0)))

; 5. Stale certificate under revised receiving theory (extra assumption rejected on Entails)
!(bind! &q_entails_bad (reading:ask fi_v2 &sig &roots_base (quote (((Pos (eq_at a b))))) Entails (quote (Pos (eq_at a b)))))
!(println! (Packet5_ExtraSenderAssumptionsRefused &q_entails_bad))

; 6. Stale revision check: evidence from fi_v1 replayed against fi_v2 must BE rejected.
!(bind! &q_D1_v2 (reading:ask fi_v2 &sig &roots_base () (In &model_D1) (quote (Neg (eq_at a b)))))
!(println! (Packet6_StaleRevision_Refused (reading:replay &q_D1_v2 &ev_D1_sep 0)))
