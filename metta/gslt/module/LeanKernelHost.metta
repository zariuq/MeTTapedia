; The host relations of LeanKernel.module, with their modes and their realization on CeTTa's
; PeTTa lane.
;   (env-const NAME OPT)   the host environment's record of NAME: (opt.some CI) or (opt.none)
;   (lean-name KEY OPT)    the name the logic refers to by KEY, when the environment has one
;   (quot-init BOOL)       (bool.t) when the host environment's quotient is initialized
;   (text-eq A B FLAG)     (bool.t) when the two literal texts are equal, else (bool.f)
;   (text-codes TEXT CODES) the codes of TEXT's characters in order, each a binary natural:
;                          (nums.cons C CS) or (nums.nil)
;   (rec-name TYPE K NAME) the name of the recursor of the type former TYPE: TYPE.rec at K = 0,
;                          TYPE.rec_K above
;   (eqns-for NAME EQNS)   the equations the host holds whose left side, under its abstractions,
;                          has the head constant NAME, in the order of their admission:
;                          (eqns.cons D DS) or (eqns.nil)
; Each realization asks a function of the host (lkhost:env-const, lkhost:lean-name,
; lkhost:quot-init, lkhost:text-eq, lkhost:text-codes, lkhost:rec-name, lkhost:eqns-for), which
; the program that runs the kernel defines.
(gslt-presentation-v1 LeanKernelHostV1
  (signature
    (operator env-const 2)
    (operator lean-name 2)
    (operator quot-init 1)
    (operator text-eq 3)
    (operator text-codes 2)
    (operator rec-name 3)
    (operator eqns-for 2)
    (operator gslt:env-const 1)
    (operator gslt:lean-name 1)
    (operator gslt:quot-init 1)
    (operator gslt:text-eq 1)
    (operator gslt:text-codes 1)
    (operator gslt:rec-name 1)
    (operator gslt:eqns-for 1)
    (operator lkhost:env-const 1)
    (operator lkhost:lean-name 1)
    (operator lkhost:quot-init 0)
    (operator lkhost:text-eq 2)
    (operator lkhost:text-codes 1)
    (operator lkhost:rec-name 2)
    (operator lkhost:eqns-for 1)
    (operator oslf-external-relation-decl-v1 2)
    (operator oslf-external-relation-modes-v1 2)
    (operator metta-equation 2)
    (operator let 3)
    (operator quote 1))
  (equations)
  (rewrites
    (rule env-const-capability (head (oslf-external-relation-decl-v1 env-const 2)) (body))
    (rule env-const-modes (head (oslf-external-relation-modes-v1 env-const "10")) (body))
    (rule env-const-petta
      (head (metta-equation (gslt:env-const (env-const ?n ?o))
                            (let ?r (lkhost:env-const ?n) (quote (env-const ?n ?r)))))
      (body))
    (rule lean-name-capability (head (oslf-external-relation-decl-v1 lean-name 2)) (body))
    (rule lean-name-modes (head (oslf-external-relation-modes-v1 lean-name "10")) (body))
    (rule lean-name-petta
      (head (metta-equation (gslt:lean-name (lean-name ?k ?o))
                            (let ?r (lkhost:lean-name ?k) (quote (lean-name ?k ?r)))))
      (body))
    (rule quot-init-capability (head (oslf-external-relation-decl-v1 quot-init 1)) (body))
    (rule quot-init-modes (head (oslf-external-relation-modes-v1 quot-init "0")) (body))
    (rule quot-init-petta
      (head (metta-equation (gslt:quot-init (quot-init ?q))
                            (let ?r (lkhost:quot-init) (quote (quot-init ?r)))))
      (body))
    (rule text-eq-capability (head (oslf-external-relation-decl-v1 text-eq 3)) (body))
    (rule text-eq-modes (head (oslf-external-relation-modes-v1 text-eq "110")) (body))
    (rule text-eq-petta
      (head (metta-equation (gslt:text-eq (text-eq ?a ?b ?f))
                            (let ?r (lkhost:text-eq ?a ?b) (quote (text-eq ?a ?b ?r)))))
      (body))
    (rule text-codes-capability (head (oslf-external-relation-decl-v1 text-codes 2)) (body))
    (rule text-codes-modes (head (oslf-external-relation-modes-v1 text-codes "10")) (body))
    (rule text-codes-petta
      (head (metta-equation (gslt:text-codes (text-codes ?t ?c))
                            (let ?r (lkhost:text-codes ?t) (quote (text-codes ?t ?r)))))
      (body))
    (rule rec-name-capability (head (oslf-external-relation-decl-v1 rec-name 3)) (body))
    (rule rec-name-modes (head (oslf-external-relation-modes-v1 rec-name "110")) (body))
    (rule rec-name-petta
      (head (metta-equation (gslt:rec-name (rec-name ?t ?k ?n))
                            (let ?r (lkhost:rec-name ?t ?k) (quote (rec-name ?t ?k ?r)))))
      (body))
    (rule eqns-for-capability (head (oslf-external-relation-decl-v1 eqns-for 2)) (body))
    (rule eqns-for-modes (head (oslf-external-relation-modes-v1 eqns-for "10")) (body))
    (rule eqns-for-petta
      (head (metta-equation (gslt:eqns-for (eqns-for ?n ?d))
                            (let ?r (lkhost:eqns-for ?n) (quote (eqns-for ?n ?r)))))
      (body))))
