; Executable PeTTa replay examples: ordered models, ground queries,
; finite-carrier obstructions and a productive cycle. The checks use
; the same authored libraries as the STAMP replay driver.
; Load trs_model, ordered_completion_cert, finite_bijectivity_cert and
; quotient_cardinality before evaluating the examples below.

; --- 1. STAMP 477_1426: Certified Model Half (History-Free Ordered Completion) ---
!(println! "=== 1. STAMP 477_1426: Certified Infinite Model (occ:verify-certificate) ===")
!(occ:verify-certificate
  (Problem
    (Sig (a) ((m 2)))
    ((Eq (Var X)
         (App m ((Var Y) (App m ((Var X) (App m ((Var Y) (App m ((Var Y) (Var Y)))))))))))
    ((Neq (Const a)
          (App m ((App m ((Const a) (Const a)))
                  (App m ((Const a) (App m ((Const a) (Const a))))))))))
  (OrderedCompletionCert
    (Sig (a) ((m 2)))
    (KBOSpec 1 ((a 1) (m 1)) (m a))
    ((Eq (App m ((Var Y) (App m ((Var X) (App m ((Var Y) (App m ((Var Y) (Var Y)))))))))
         (Var X)))
    ()
    ((GJDirectJoin 50))
    50))

; --- 2. Live Ground Queries Inside the Certified 477_1426 Infinite Model ---
!(println! "=== 2. STAMP 477_1426: Live Ground Queries (occ:query-nf / occ:query-eq) ===")
!(occ:query-eq
  (Sig (a) ((m 2)))
  (KBOSpec 1 ((a 1) (m 1)) (m a))
  ((Eq (App m ((Var Y) (App m ((Var X) (App m ((Var Y) (App m ((Var Y) (Var Y)))))))))
       (Var X)))
  50
  (Const a)
  (App m ((App m ((Const a) (Const a)))
          (App m ((Const a) (App m ((Const a) (Const a))))))))

!(occ:query-nf
  (Sig (a) ((m 2)))
  (KBOSpec 1 ((a 1) (m 1)) (m a))
  ((Eq (App m ((Var Y) (App m ((Var X) (App m ((Var Y) (App m ((Var Y) (Var Y)))))))))
       (Var X)))
  50
  (App m ((Const a) (App m ((Const a) (App m ((Const a) (App m ((Const a) (Const a))))))))))

; --- 3. STAMP 477_1426: Certified Finite-Impossibility Half (FiniteEqProof) ---
; Together with (1), this independently certifies `InfiniteOnly` in pure MeTTa.
!(println! "=== 3. STAMP 477_1426: Certified NoFiniteModel (fbij:verify-no-finite-model) ===")
!(fbij:verify-no-finite-model
  (FOLProblem
    (FOLSig (a) ((m 2)) ())
    (((Pos (Eq (Var X)
               (App m ((Var Y) (App m ((Var X) (App m ((Var Y) (App m ((Var Y) (Var Y))))))))))))
     ((Neg (Eq (Const a)
               (App m ((App m ((Const a) (Const a)))
                       (App m ((Const a) (App m ((Const a) (Const a))))))))))))
  (FiniteEqRefutation
    1
    (FEqSubst ((X (Const a)) (Y (Const a)))
      (FEqRotate X
        (App m ((Var Y) (Var X)))
        (App m ((Var X) (App m ((Var Y) (App m ((Var Y) (Var Y)))))))
        (FEqSymm (FEqAxiom 0))))))

; --- 4. Exact Left-Linear NF-DTA Productive Cycle (Associative Semigroup) ---
!(println! "=== 4. Exact Left-Linear NF-DTA Productive Cycle (qcard:verify-left-linear-nfdta) ===")
!(qcard:verify-left-linear-nfdta
  (Sig (a b) ((m 2)))
  ((Rule (App m ((App m ((Var X) (Var Y))) (Var Z)))
         (App m ((Var X) (App m ((Var Y) (Var Z)))))))
  (ProductiveCycle (App m ((Const a) (Hole))) (App m ((Const a) (Const a)))))

; --- 5. Negative Control: Forged Finite Rotation must Be Rejected ---
!(println! "=== 5. Negative Control: Forged FiniteEqRefutation Rejected ===")
!(fbij:verify-no-finite-model
  (FOLProblem
    (FOLSig (a) ((m 2)) ())
    (((Pos (Eq (Var X)
               (App m ((Var Y) (App m ((Var X) (App m ((Var Y) (App m ((Var Y) (Var Y))))))))))))
     ((Neg (Eq (Const a) (App m ((Const a) (Const a))))))))
  (FiniteEqRefutation
    1
    (FEqSubst ((X (Const a)) (Y (Const a)))
      (FEqRotate X
        (App m ((Var Y) (Var X)))
        (App m ((Var X) (App m ((Var Y) (App m ((Var Y) (Var Y)))))))
        (FEqSymm (FEqAxiom 0))))))
