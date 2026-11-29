; The Megalodon images of the rules of Lean's kernel.
;
; Lean's kernel derives three judgments: a term has a type (HasType), two terms are
; definitionally equal (IsDefEq), and a declaration extends the environment
; (ValidDeclStep).  Each rule of the specification is given one image: an Egal theorem,
; proved once and checked by Megalodon and by mg-check, whose instance proves the reading
; of the rule's conclusion from the readings of its premises.
;
;   (LeanRuleImage RULE IMAGE ARGUMENTS)
;
; RULE names the specification's rule.  IMAGE is a theorem, or a theorem the reader writes
; for a declaration: (declaration typing C) is C's typing theorem (C_In) and
; (declaration unfolding C) is C's unfolding equation (C_unfold).  (hypothesis X) is the
; membership hypothesis of the local X, introduced where its binder was opened.
;
; ARGUMENTS instantiate the theorem's binders in order, its membership and implication
; hypotheses included:
;   (read T)               the reading of the term T
;   (read-body B)          fun x => the reading of B, its loose bound variable read as x
;   (read-local X T)       fun x => the reading of T, the local X read as x
;   (level U)              the reading of the level U, a natural number
;   (level-nat U)          the proof that it is one
;   (levels LS)            each level of LS and its proof, in order
;   (premise I)            the image of the rule's I-th judgment premise
;   (premise-under I X)    fun x Hx => the image of premise I, the local X read as x with
;                          membership hypothesis Hx
;   (THEOREM ARGUMENT ...) an image built from a theorem
; A rule's judgment premises are counted in the specification's order; side conditions
; (freshness of a local, a lookup, a level's scope) are not premises.
;
; (needs FACT) marks an argument the rule's premises do not supply: the derivation must
; provide it from the typing of the terms the rule relates.
;
; Rules without an image yet: (LeanRuleImageMissing RULE REASON).

; ---- typing

(LeanRuleImage (HasType sort) LeanSort_In_LeanSort ((level u) (level-nat u)))
(LeanRuleImage (HasType fvar) (hypothesis fid) ())
(LeanRuleImage (HasType const) (declaration typing nm) ((levels ls)))
(LeanRuleImage (HasType app) LeanApp
  ((read dType) (read-body body) (read f) (premise 0) (read a)
   (In_eq_r (read a) (read aType) (read dType) (premise 2) (premise 1))))
(LeanRuleImage (HasType lam) LeanLam
  ((read dom) (read-local fid bodyTy) (read-body body) (premise-under 1 fid)))
(LeanRuleImage (HasType forallE) LeanPi_LeanSort_In
  ((level u) (level-nat u) (level v) (level-nat v) (read dom) (premise 0)
   (read-body body) (premise-under 1 fid)))
(LeanRuleImage (HasType conv) In_eq_r
  ((read e) (read T1) (read T2) (premise 1) (premise 0)))

; ---- definitional equality

; Alpha-equivalent terms read to one set when their levels are equal as written.  Levels
; equal only in value need the level equations first.
(LeanRuleImage (IsDefEq alpha) Lean_eq_refl ((read t)))
(LeanRuleImage (IsDefEq symm) eq_sym_i ((read t) (read s) (premise 0)))
(LeanRuleImage (IsDefEq trans) eq_i_tra
  ((read t) (read m) (read s) (premise 0) (premise 1)))
(LeanRuleImage (IsDefEq appCong) Lean_app_cong
  ((read f1) (read f2) (read a1) (read a2) (premise 0) (premise 1)))
(LeanRuleImage (IsDefEq beta) LeanBeta
  ((read ty) (read-body body) (read arg) (needs (HasType arg ty))))
(LeanRuleImage (IsDefEq delta) (declaration unfolding nm) ((levels ls)))
(LeanRuleImage (IsDefEq lamCong) lam_ext
  ((read d2) (read-body b1) (read-body b2) (premise-under 1 fid)))
(LeanRuleImage (IsDefEq forallCong) Pi_family_eq
  ((read d2) (read-body b1) (read-body b2) (premise-under 1 fid)))
(LeanRuleImage (IsDefEq proofIrrel) LeanProp_proof_irrelevant
  ((read P) (In_eq_r (read P) (read (sort zero)) LeanProp LeanSort_0 (premise 2))
   (read t) (premise 0) (read s) (premise 1)))

; lamCong and forallCong relate binders over d1 and d2; their images first rewrite d1 to d2
; by premise 0, the domains' equation.
(LeanRuleImageRewrite (IsDefEq lamCong) (premise 0))
(LeanRuleImageRewrite (IsDefEq forallCong) (premise 0))

(LeanRuleImageMissing (IsDefEq iota) "the reader's recursor equations, one per constructor, are not indexed here yet")
(LeanRuleImageMissing (IsDefEq projRed) "the reader's projection equations, one per structure field, are not indexed here yet")
(LeanRuleImageMissing (HasType proj) "a projection's typing is per structure and not indexed here yet")
(LeanRuleImageMissing (HasType natLit) "a numeral's typing has no single theorem yet")
(LeanRuleImageMissing (IsDefEq natLitZero) "the numerals' digits have no single theorem yet")
(LeanRuleImageMissing (IsDefEq natLitSucc) "the numerals' digits have no single theorem yet")
(LeanRuleImageMissing (IsDefEq natLitOp) "the numerals' arithmetic has no single theorem yet")
(LeanRuleImageMissing (HasType letE) "not written yet")
(LeanRuleImageMissing (HasType strLit) "not written yet")
(LeanRuleImageMissing (IsDefEq zetaLet) "not written yet: the reading of a let")
(LeanRuleImageMissing (IsDefEq zetaFVar) "not written yet: a let-bound local's value")
(LeanRuleImageMissing (IsDefEq letCong) "not written yet")
(LeanRuleImageMissing (IsDefEq projCong) "not written yet")
(LeanRuleImageMissing (IsDefEq kRule) "not written yet")
(LeanRuleImageMissing (IsDefEq quotLift) "not written yet")
(LeanRuleImageMissing (IsDefEq quotInd) "not written yet")
(LeanRuleImageMissing (IsDefEq etaFun) "not written yet")
(LeanRuleImageMissing (IsDefEq etaStruct) "not written yet")
(LeanRuleImageMissing (IsDefEq etaUnit) "not written yet")
(LeanRuleImageMissing (IsDefEq strLit) "not written yet")
(LeanRuleImageMissing (ValidDeclStep any) "admission is the reader's declaration block, not one theorem")
