module

public import Mettapedia.Languages.Lean.ConLecheModel.Upstream.Syntax

/-!
# con-leche reads our computation rules as we generate them

con-leche's model states a recursor's computation rules as equations read off the recursor's own
type and rule (`ConLeche.iotaEqOf`): the rule prefix is the type's first binders (parameters,
motives, minor premises), the fields are the first binders of the minor premise the rule reads,
the indices are read off that minor premise's conclusion, and the constructor's levels and
parameters off the major premise's type.

For the records a block generates (`Block.recInfo`), this reading is exactly the specification's
computation rule (`InductDecl.iotaRule`): the binders are the rule's binders, the left side is the
recursor applied to them, to the constructor's indices and to the constructor, and the right side
is the rule's right side applied to the binders (`iotaEqOf_recInfo`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel.Upstream

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Expr

/-! ## Telescopes of the specification -/

theorem liftN_forallTel (n : Nat) : ∀ (Δ : List Expr) (B : Expr) (k : Nat),
    (forallTel Δ B).liftN n k = forallTel (liftTel n k Δ) (B.liftN n (k + Δ.length))
  | [], B, k => by simp [forallTel, liftTel]
  | A :: Δ, B, k => by
    simp only [forallTel, Expr.liftN, liftTel, liftN_forallTel n Δ B (k + 1), List.length_cons]
    congr 3
    omega

theorem liftTel_append (n : Nat) : ∀ (k : Nat) (A B : List Expr),
    liftTel n k (A ++ B) = liftTel n k A ++ liftTel n (k + A.length) B
  | k, [], B => by simp [liftTel]
  | k, a :: A, B => by
    simp only [List.cons_append, liftTel, List.length_cons]
    rw [liftTel_append n (k + 1) A B, show k + 1 + A.length = k + (A.length + 1) by omega]

theorem liftTel_liftTel (a b : Nat) : ∀ (k : Nat) (Δ : List Expr),
    liftTel a k (liftTel b k Δ) = liftTel (b + a) k Δ
  | _, [] => rfl
  | k, A :: Δ => by
    simp only [liftTel, liftTel_liftTel a b (k + 1) Δ,
      liftN_liftN_merge A b a k k (Nat.le_refl k) (Nat.le_add_right k b)]

theorem getElem_liftTel (n : Nat) : ∀ (k : Nat) (Δ : List Expr) (j : Nat) (h : j < Δ.length),
    (liftTel n k Δ)[j]'(by simpa using h) = Δ[j].liftN n (k + j)
  | _, [], _, h => absurd h (by simp)
  | k, A :: Δ, 0, _ => by simp [liftTel]
  | k, A :: Δ, j + 1, h => by
    simp only [liftTel, List.getElem_cons_succ]
    rw [getElem_liftTel n (k + 1) Δ j (by simpa using h)]
    congr 1
    omega

theorem getElem_indepTel : ∀ (k : Nat) (Ms : List Expr) (j : Nat) (h : j < Ms.length),
    (indepTel k Ms)[j]'(by simpa using h) = Ms[j].liftN (k + j)
  | _, [], _, h => absurd h (by simp)
  | k, M :: Ms, 0, _ => by simp [indepTel]
  | k, M :: Ms, j + 1, h => by
    simp only [indepTel, List.getElem_cons_succ]
    rw [getElem_indepTel (k + 1) Ms j (by simpa using h)]
    congr 1
    omega

theorem bvarsFrom_append (k : Nat) : ∀ (n m : Nat),
    bvarsFrom (k + n) m ++ bvarsFrom k n = bvarsFrom k (n + m)
  | n, 0 => by simp
  | n, m + 1 => by
    rw [bvarsFrom_succ, List.cons_append, bvarsFrom_append k n m,
      show n + (m + 1) = (n + m) + 1 by omega, bvarsFrom_succ]
    congr 2
    omega

/-! ## con-leche's telescopes -/

theorem foldr_forallE_append (A B : List CExpr) (b : CExpr) :
    (A ++ B).foldr .forallE b = A.foldr .forallE (B.foldr .forallE b) := List.foldr_append

theorem getAppFn_app (f a : CExpr) : (ConLeche.Expr.app f a).getAppFn = f.getAppFn := rfl

theorem getAppArgs_app (f a : CExpr) :
    (ConLeche.Expr.app f a).getAppArgs = f.getAppArgs ++ [a] := rfl

theorem mapIdx_map_expr (n : Nat) : ∀ (k : Nat) (Δ : List Expr),
    (Δ.map expr).mapIdx (fun j x => x.liftLooseBVars n (k + j)) = (liftTel n k Δ).map expr
  | _, [] => rfl
  | k, A :: Δ => by
    simp only [List.map_cons, List.mapIdx_cons, liftTel, Nat.add_zero, expr_liftN]
    congr 1
    rw [← mapIdx_map_expr n (k + 1) Δ]
    congr 1
    funext j x
    congr 1
    omega

/-! ## The recursor's frame -/

section Frame

variable (D : InductDecl) (d : Nat)

/-- The parameters, motives and minor premises of a recursor's type: its rule prefix. -/
def recPrefix : List Expr := D.params.map D.toRec ++ D.motives ++ D.minors

/-- The index binders of the `d`-th recursor's type, after its rule prefix. -/
def recIndices : List Expr :=
  liftTel (D.ntypes + D.nminors) 0 ((D.indicesOf d).map D.toRec)

/-- The type of the `d`-th recursor's major premise. -/
def recMajor : Expr :=
  D.toRec (D.typeApp d ((D.indicesOf d).length + D.nminors + D.ntypes)
    (bvarsFrom 0 (D.indicesOf d).length))

/-- The body of the `d`-th recursor's type: its motive at the indices and the major premise. -/
def recBody : Expr :=
  .app (appN (.bvar (1 + (D.indicesOf d).length + D.nminors + (D.ntypes - 1 - d)))
    (bvarsFrom 1 (D.indicesOf d).length)) (.bvar 0)

theorem recType_eq : D.recType d =
    forallTel (recPrefix D) (forallTel (recIndices D d) (.forallE (recMajor D d) (recBody D d))) := by
  simp only [InductDecl.recType, recPrefix, recIndices, recMajor, recBody, forallTel_append,
    List.length_map]

theorem recPrefix_length :
    (recPrefix D).length = D.nparams + D.ntypes + D.nminors := by
  simp [recPrefix, InductDecl.motives_length, InductDecl.minors_length, InductDecl.nparams]
  omega

theorem recIndices_length : (recIndices D d).length = (D.indicesOf d).length := by
  simp [recIndices]

/-- **The recursor's frame**: its rule prefix, its index and major binders, and its body. -/
theorem iotaFrame_recType :
    ConLeche.iotaFrame (constVal (D.recNameOf d) D.recUvars (D.recType d))
      (D.nparams + D.ntypes + D.nminors + (D.indicesOf d).length)
      (D.nparams + D.ntypes + D.nminors) =
    some ((recPrefix D).map expr, (recIndices D d ++ [recMajor D d]).map expr, expr (recBody D d)) := by
  have hB : ∃ B : CExpr, B = ((recIndices D d ++ [recMajor D d]).map expr).foldr
      ConLeche.Expr.forallE (expr (recBody D d)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ := hB
  have hty : (constVal (D.recNameOf d) D.recUvars (D.recType d)).type =
      ((recPrefix D).map expr).foldr .forallE B := by
    simp only [constVal, recType_eq, expr_forallTel, List.map_append, List.map_cons, List.map_nil,
      foldr_forallE_append, List.foldr_cons, List.foldr_nil, expr, hB]
  have h1 : ConLeche.Expr.stripPis (D.nparams + D.ntypes + D.nminors)
      (((recPrefix D).map expr).foldr .forallE B) = some ((recPrefix D).map expr, B) := by
    have := ConLeche.Model.stripPis_foldr ((recPrefix D).map expr) B
    rwa [List.length_map, recPrefix_length] at this
  have h2 : ConLeche.Expr.stripPis
      (D.nparams + D.ntypes + D.nminors + (D.indicesOf d).length -
        (D.nparams + D.ntypes + D.nminors) + 1) B =
      some ((recIndices D d ++ [recMajor D d]).map expr, expr (recBody D d)) := by
    have := ConLeche.Model.stripPis_foldr ((recIndices D d ++ [recMajor D d]).map expr)
      (expr (recBody D d))
    rw [List.length_map, List.length_append, recIndices_length, List.length_singleton] at this
    rw [hB, show D.nparams + D.ntypes + D.nminors + (D.indicesOf d).length -
      (D.nparams + D.ntypes + D.nminors) + 1 = (D.indicesOf d).length + 1 by omega]
    exact this
  simp only [ConLeche.iotaFrame, hty, h1, Option.bind_eq_bind, Option.bind_some, h2]
  rfl

end Frame

/-! ## The minor premises of a recursor's type -/

section Minors

variable (D : InductDecl)

/-- The field binders of a minor premise. -/
def minorFields (c : Constructor) : List Expr :=
  liftTel D.ntypes 0 (c.fields.map fun f => D.toRec f.type)

/-- The induction hypothesis binders of a minor premise. -/
def minorIhs (c : Constructor) : List Expr :=
  indepTel 0 ((InductDecl.recFields c.fields).map (D.ihType c.fields.length))

/-- The conclusion of a minor premise: the motive at the constructor's indices and the
constructor. -/
def minorConcl (d : Nat) (c : Constructor) : Expr :=
  .app (appN (.bvar ((InductDecl.recFields c.fields).length + c.fields.length + (D.ntypes - 1 - d)))
      ((c.ret.map D.toRec).map fun e =>
        (e.liftN D.ntypes c.fields.length).liftN (InductDecl.recFields c.fields).length))
    (D.toRec (D.ctorApp d c ((InductDecl.recFields c.fields).length + c.fields.length + D.ntypes)
      (bvarsFrom (InductDecl.recFields c.fields).length c.fields.length)))

theorem minorType_eq (d : Nat) (c : Constructor) :
    D.minorType d c = forallTel (minorFields D c ++ minorIhs D c) (minorConcl D d c) := by
  simp only [InductDecl.minorType, minorFields, minorIhs, minorConcl, forallTel_append]

theorem minorFields_length (c : Constructor) : (minorFields D c).length = c.fields.length := by
  simp [minorFields]

theorem minorIhs_length (c : Constructor) :
    (minorIhs D c).length = (InductDecl.recFields c.fields).length := by
  simp [minorIhs]

/-- The `∀`-spine of a lifted minor premise: its fields and hypotheses, then its conclusion. -/
theorem piTele_minor (j d : Nat) (c : Constructor) :
    (expr ((D.minorType d c).liftN j)).piTele =
      (c.fields.length + (InductDecl.recFields c.fields).length,
        expr ((minorConcl D d c).liftN j
          (c.fields.length + (InductDecl.recFields c.fields).length))) := by
  rw [minorType_eq, liftN_forallTel, expr_forallTel, piTele_foldr]
  simp only [List.length_map, length_liftTel, List.length_append, minorFields_length,
    minorIhs_length, Nat.zero_add]
  rw [piTele_of_not_forall (by intro A B h; simp [minorConcl, Expr.liftN, expr] at h)]
  rfl

theorem getAppFn_minorConcl (j d : Nat) (c : Constructor) :
    (expr ((minorConcl D d c).liftN j
        (c.fields.length + (InductDecl.recFields c.fields).length))).getAppFn =
      .bvar (j + ((InductDecl.recFields c.fields).length + c.fields.length + (D.ntypes - 1 - d))) := by
  simp only [minorConcl, Expr.liftN, liftN_appN, expr, expr_appN, getAppFn_app, getAppFn_mkAppN,
    liftVar]
  have : ¬ ((InductDecl.recFields c.fields).length + c.fields.length + (D.ntypes - 1 - d) <
      c.fields.length + (InductDecl.recFields c.fields).length) := by omega
  simp only [this, ite_false]
  rfl

/-- The motive premises end in a sort. -/
theorem piTele_motive (j n : Nat) :
    (expr ((D.motiveType j).liftN n)).piTele.2 = expr D.elimSort := by
  have hsort : ∀ k, D.elimSort.liftN n k = D.elimSort := by
    intro k
    unfold InductDecl.elimSort
    split <;> rfl
  simp only [InductDecl.motiveType]
  rw [show ∀ (is : List Expr) (T : Expr), forallTel is (.forallE T D.elimSort) =
      forallTel (is ++ [T]) D.elimSort from fun is T => by rw [forallTel_append]; rfl]
  rw [liftN_forallTel, hsort, expr_forallTel, piTele_foldr]
  rw [piTele_of_not_forall (by
    intro A B h
    unfold InductDecl.elimSort at h
    split at h <;> simp [expr] at h)]

theorem getAppFn_elimSort : ∀ m : Nat,
    (match (expr D.elimSort).getAppFn with
      | .bvar k => decide (m < 0) && k == 0
      | _ => false) = false := by
  intro m
  unfold InductDecl.elimSort
  split <;> rfl

end Minors

/-! ## Which prefix binders are a type former's minor premises -/

section MinorsOf

variable (D : InductDecl)

theorem recPrefix_getElem?_motive {j : Nat} (hj : j < D.ntypes) :
    ((recPrefix D).map expr)[D.nparams + j]? = some (expr ((D.motiveType j).liftN j)) := by
  have hm : j < D.motives.length := by rw [InductDecl.motives_length]; exact hj
  simp only [recPrefix, List.getElem?_map]
  rw [List.getElem?_append_left (by simp [InductDecl.nparams]; omega),
    List.getElem?_append_right (by simp [InductDecl.nparams]),
    show D.nparams + j - (D.params.map D.toRec).length = j by simp [InductDecl.nparams],
    List.getElem?_eq_getElem hm]
  simp only [InductDecl.motives, Option.map_some]
  rw [getElem_indepTel 0 _ j (by simpa using hj)]
  simp [Nat.zero_add]

theorem recPrefix_getElem?_minor {j : Nat} (hj : j < D.ctors.length) :
    ((recPrefix D).map expr)[D.nparams + D.ntypes + j]? =
      some (expr ((D.minorType D.ctors[j].1 D.ctors[j].2).liftN j)) := by
  have hm : j < D.minors.length := by
    rw [InductDecl.minors_length, InductDecl.nminors]; exact hj
  simp only [recPrefix, List.getElem?_map]
  rw [List.getElem?_append_right (by simp [InductDecl.nparams, InductDecl.motives_length]),
    show D.nparams + D.ntypes + j - (D.params.map D.toRec ++ D.motives).length = j by
      simp [InductDecl.nparams, InductDecl.motives_length],
    List.getElem?_eq_getElem hm]
  simp only [InductDecl.minors, Option.map_some]
  rw [getElem_indepTel 0 _ j (by simpa using hj)]
  simp [Nat.zero_add]

theorem getAppFn_expr_elimSort :
    ∃ l, (expr D.elimSort).getAppFn = .sort l := by
  unfold InductDecl.elimSort
  split <;> exact ⟨_, rfl⟩

private theorem filter_range_nil {n : Nat} {p : Nat → Bool} (h : ∀ q, q < n → p q = false) :
    (List.range n).filter p = [] :=
  List.filter_eq_nil_iff.mpr fun q hq => by
    simp only [List.mem_range] at hq
    simp [h q hq]

/-- **The minor premises of the `d`-th type former**, among the rule prefix's binders: the
positions of its constructors' minor premises, in order. -/
theorem minorsOf_recPrefix {d : Nat} (hd : d < D.ntypes) :
    ConLeche.minorsOf ((recPrefix D).map expr) (D.nparams + d) =
      ((List.range D.ctors.length).filter fun j => decide (D.ctors[j]?.map (·.1) = some d)).map
        (D.nparams + D.ntypes + ·) := by
  unfold ConLeche.minorsOf
  rw [List.length_map, recPrefix_length, InductDecl.nminors, List.range_add, List.range_add,
    List.filter_append, List.filter_append, List.filter_map, List.filter_map]
  rw [filter_range_nil (n := D.nparams) (fun q hq => by
    split
    · have : ¬ D.nparams + d < q := by omega
      simp [this]
    · rfl)]
  rw [filter_range_nil (n := D.ntypes) (fun j hj => by
    simp only [Function.comp_def, List.getD_eq_getElem?_getD, recPrefix_getElem?_motive D hj,
      Option.getD_some, piTele_motive]
    obtain ⟨l, hl⟩ := getAppFn_expr_elimSort D
    rw [hl])]
  rw [List.nil_append, List.map_nil, List.nil_append]
  congr 1
  apply List.filter_congr
  intro j hj
  simp only [List.mem_range] at hj
  have hdj : D.ctors[j].1 < D.ntypes :=
    InductDecl.lt_ntypes_of_mem_ctors (c := D.ctors[j].2) (List.getElem_mem hj)
  simp only [Function.comp_def, List.getD_eq_getElem?_getD, recPrefix_getElem?_minor D hj,
    Option.getD_some, piTele_minor, getAppFn_minorConcl, List.getElem?_eq_getElem hj,
    Option.map_some, Option.some.injEq]
  by_cases h : D.ctors[j].1 = d
  · have h1 : D.nparams + d < D.nparams + D.ntypes + j := by omega
    simp only [h, decide_true, h1, Bool.true_and, beq_iff_eq]
    omega
  · have hne : j + ((InductDecl.recFields D.ctors[j].2.fields).length + D.ctors[j].2.fields.length +
        (D.ntypes - 1 - D.ctors[j].1)) ≠ D.ctors[j].2.fields.length +
        (InductDecl.recFields D.ctors[j].2.fields).length +
        (D.nparams + D.ntypes + j - 1 - (D.nparams + d)) := by omega
    simp [h, hne]

private theorem filter_range'_zipIdx {α β : Type} [DecidableEq β] (f : α → β) (a : β) :
    ∀ (l : List α) (k : Nat),
      (List.range' k l.length).filter (fun j => decide ((l[j - k]?).map f = some a)) =
        ((l.zipIdx k).filter fun p => decide (f p.1 = a)).map (·.2)
  | [], _ => rfl
  | x :: l, k => by
    rw [List.length_cons, List.range'_succ, List.zipIdx_cons, List.filter_cons, List.filter_cons]
    have ih := filter_range'_zipIdx f a l (k + 1)
    have hcongr : (List.range' (k + 1) l.length).filter
        (fun j => decide (((x :: l)[j - k]?).map f = some a)) =
        (List.range' (k + 1) l.length).filter (fun j => decide ((l[j - (k + 1)]?).map f = some a)) := by
      apply List.filter_congr
      intro j hj
      simp only [List.mem_range'_1] at hj
      rw [show j - k = (j - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.map_some, Option.some.injEq]
    rw [hcongr, ih]
    split <;> simp_all

theorem filter_range_zipIdx {α β : Type} [DecidableEq β] (f : α → β) (a : β) (l : List α) :
    (List.range l.length).filter (fun j => decide ((l[j]?).map f = some a)) =
      (l.zipIdx.filter fun p => decide (f p.1 = a)).map (·.2) := by
  have := filter_range'_zipIdx f a l 0
  simpa [List.range_eq_range'] using this

/-- **The minor premise a rule reads**: the `i`-th rule of the `d`-th recursor reads the minor
premise of the `i`-th constructor of the `d`-th type former. -/
theorem minorsOf_recPrefix_getElem? {d i m : Nat} {c : Constructor} (hd : d < D.ntypes)
    (hi : (D.ctors.zipIdx.filter fun p => decide (p.1.1 = d))[i]? = some ((d, c), m)) :
    (ConLeche.minorsOf ((recPrefix D).map expr) (D.nparams + d))[i]? =
      some (D.nparams + D.ntypes + m) := by
  rw [minorsOf_recPrefix D hd, filter_range_zipIdx (·.1) d D.ctors, List.map_map,
    List.getElem?_map, hi]
  rfl

end MinorsOf

/-! ## The parts of a rule -/

section Parts

variable (D : InductDecl) {d m : Nat} {c : Constructor}

theorem ctors_getElem_of_filter {i : Nat}
    (hi : (D.ctors.zipIdx.filter fun p => decide (p.1.1 = d))[i]? = some ((d, c), m)) :
    ∃ hm : m < D.ctors.length, D.ctors[m] = (d, c) := by
  have hmem := (List.mem_filter.mp (List.mem_of_getElem? hi)).1
  obtain ⟨-, hlt, heq⟩ := List.mem_zipIdx hmem
  simp only [Nat.zero_add, Nat.sub_zero] at hlt heq
  exact ⟨hlt, heq.symm⟩

/-- The minor premise at its prefix position. -/
theorem pre_getD_minor (hm : m < D.ctors.length) (hc : D.ctors[m] = (d, c)) :
    ((recPrefix D).map expr).getD (D.nparams + D.ntypes + m) default =
      expr ((D.minorType d c).liftN m) := by
  rw [List.getD_eq_getElem?_getD, recPrefix_getElem?_minor D hm, hc]
  rfl

/-- **The fields of the minor premise**, and what follows them. -/
theorem stripPis_minor :
    (expr ((D.minorType d c).liftN m)).stripPis c.fields.length =
      some ((liftTel m 0 (minorFields D c)).map expr,
        ((liftTel m c.fields.length (minorIhs D c)).map expr).foldr .forallE
          (expr ((minorConcl D d c).liftN m
            (c.fields.length + (InductDecl.recFields c.fields).length)))) := by
  rw [minorType_eq, liftN_forallTel, liftTel_append, expr_forallTel, List.map_append,
    foldr_forallE_append]
  have hlen : ((liftTel m 0 (minorFields D c)).map expr).length = c.fields.length := by
    simp [minorFields_length]
  have h0 : 0 + (minorFields D c ++ minorIhs D c).length =
      c.fields.length + (InductDecl.recFields c.fields).length := by
    simp [minorFields_length, minorIhs_length]
  have h1 : 0 + (minorFields D c).length = c.fields.length := by simp [minorFields_length]
  rw [h0, h1, ← hlen, ConLeche.Model.stripPis_foldr]

/-- **The fields' domains**, in the context of the rule prefix: the rule's field binders. -/
theorem fieldDoms_eq (hm : m ≤ D.nminors) :
    ((liftTel m 0 (minorFields D c)).map expr).mapIdx
        (fun j x => x.liftLooseBVars (D.nminors - m) j) =
      (liftTel (D.ntypes + D.nminors) 0 (c.fields.map fun f => D.toRec f.type)).map expr := by
  have h := mapIdx_map_expr (D.nminors - m) 0 (liftTel m 0 (minorFields D c))
  simp only [Nat.zero_add] at h
  rw [h, minorFields, liftTel_liftTel, liftTel_liftTel]
  congr 2
  omega

/-- What follows a minor premise's fields: its hypotheses, then its conclusion. -/
def minorInner (D : InductDecl) (m d : Nat) (c : Constructor) : CExpr :=
  ((liftTel m c.fields.length (minorIhs D c)).map expr).foldr .forallE
    (expr ((minorConcl D d c).liftN m (c.fields.length + (InductDecl.recFields c.fields).length)))

theorem minorInner_piTele :
    (minorInner D m d c).piTele = ((InductDecl.recFields c.fields).length,
      expr ((minorConcl D d c).liftN m
        (c.fields.length + (InductDecl.recFields c.fields).length))) := by
  rw [minorInner, piTele_foldr, piTele_of_not_forall (by
    intro A B h; simp [minorConcl, Expr.liftN, expr] at h)]
  simp [minorIhs_length]

/-- **The indices a rule reads**, in the context of the rule's binders: the constructor's. -/
theorem idx_eq (hret : c.ret.length = (D.indicesOf d).length) (hm : m ≤ D.nminors) :
    (((minorInner D m d c).piTele.2.getAppArgs.take (D.indicesOf d).length).map fun a =>
        (a.dropVars (minorInner D m d c).piTele.1).liftLooseBVars (D.nminors - m)
          c.fields.length) = (D.ruleRet c).map expr := by
  rw [minorInner_piTele]
  simp only [minorConcl, Expr.liftN, liftN_appN, expr, expr_appN, getAppArgs_app,
    getAppArgs_mkAppN]
  rw [show ∀ i : Nat, (ConLeche.Expr.bvar i).getAppArgs = [] from fun _ => rfl, List.nil_append,
    List.take_left' (by simp [hret])]
  simp only [List.map_map, InductDecl.ruleRet]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_def]
  rw [liftN_liftN_comm _ _ _ 0 _ (Nat.zero_le _), expr_liftN, dropVars_liftLooseBVars_self,
    ← expr_liftN,
    liftN_liftN_merge _ _ _ c.fields.length c.fields.length (Nat.le_refl _) (Nat.le_add_right _ _),
    liftN_liftN_merge _ _ _ c.fields.length c.fields.length (Nat.le_refl _) (Nat.le_add_right _ _)]
  congr 2
  omega

theorem map_liftN_bvarsFrom (a k : Nat) : ∀ n : Nat,
    (bvarsFrom k n).map (·.liftN a) = bvarsFrom (a + k) n
  | 0 => rfl
  | n + 1 => by
    simp only [bvarsFrom_succ, List.map_cons, map_liftN_bvarsFrom a k n, liftN_bvar]
    congr 2
    simp only [Nat.not_lt_zero, ite_false]
    omega

theorem map_expr_map_liftN (a : Nat) (l : List Expr) :
    (l.map (·.liftN a)).map expr = (l.map expr).map (·.liftLooseBVars a 0) := by
  simp [List.map_map, Function.comp_def, expr_liftN]

theorem dropVars_map_lift (n a : Nat) (l : List CExpr) :
    (l.map (·.liftLooseBVars (n + a) 0)).map (·.dropVars n) = l.map (·.liftLooseBVars a 0) := by
  simp only [List.map_map, Function.comp_def, dropVars_liftLooseBVars]

theorem rangeVars_eq (n : Nat) :
    (List.range n).map (fun j => ConLeche.Expr.bvar (n - 1 - j)) = (bvarsFrom 0 n).map expr := by
  rw [map_expr_bvarsFrom]
  simp

theorem expr_const (n : Lean.Name) (ls : List VLevel) :
    expr (.const n ls) = .const (name n) (ls.map level) := rfl

theorem getAppArgs_cconst (n : ConLeche.Name) (us : List ConLeche.Level) :
    (ConLeche.Expr.const n us).getAppArgs = [] := rfl

/-- The major premise's type and the rule's constructor, as con-leche reads them. -/
theorem recMajor_none (D : InductDecl) (d : Nat) (hC : D.containerOf d = none) :
    expr (recMajor D d) = ConLeche.Expr.mkAppN
      (.const (name (D.typeName d)) (((VLevel.params D.uvars).map (VLevel.inst D.blockLevels)).map level))
      ((bvarsFrom ((D.indicesOf d).length + D.nminors + D.ntypes) D.nparams).map expr ++
        (bvarsFrom 0 (D.indicesOf d).length).map expr) := by
  simp only [recMajor, InductDecl.toRec, InductDecl.typeApp, hC, instL_appN, expr_appN,
    Expr.instL, List.map_append, map_instL_bvarsFrom, expr_const]

theorem recMajor_some (D : InductDecl) (d : Nat) {C : Container} (hC : D.containerOf d = some C) :
    expr (recMajor D d) = ConLeche.Expr.mkAppN
      (.const (name C.name) ((C.levels.map (VLevel.inst D.blockLevels)).map level))
      ((C.args.map fun A => (expr (A.instL D.blockLevels)).liftLooseBVars
          ((D.indicesOf d).length + D.nminors + D.ntypes) 0) ++
        (bvarsFrom 0 (D.indicesOf d).length).map expr) := by
  simp only [recMajor, InductDecl.toRec, InductDecl.typeApp, hC, instL_appN, expr_appN,
    Expr.instL, List.map_append, map_instL_bvarsFrom, expr_const, List.map_map,
    Function.comp_def, instL_liftN, expr_liftN]

theorem ruleCtorApp_none (D : InductDecl) (d : Nat) (c : Constructor) (hC : D.containerOf d = none) :
    expr (D.ruleCtorApp d c) = ConLeche.Expr.mkAppN
      (.const (name c.name) (((VLevel.params D.uvars).map (VLevel.inst D.blockLevels)).map level))
      ((bvarsFrom (c.fields.length + D.nminors + D.ntypes) D.nparams).map expr ++
        (bvarsFrom 0 c.fields.length).map expr) := by
  simp only [InductDecl.ruleCtorApp, InductDecl.toRec, InductDecl.ctorApp, hC, instL_appN,
    expr_appN, Expr.instL, List.map_append, map_instL_bvarsFrom, expr_const]

theorem ruleCtorApp_some (D : InductDecl) (d : Nat) (c : Constructor) {C : Container}
    (hC : D.containerOf d = some C) :
    expr (D.ruleCtorApp d c) = ConLeche.Expr.mkAppN
      (.const (name c.name) ((C.levels.map (VLevel.inst D.blockLevels)).map level))
      ((C.args.map fun A => (expr (A.instL D.blockLevels)).liftLooseBVars
          (c.fields.length + D.nminors + D.ntypes) 0) ++
        (bvarsFrom 0 c.fields.length).map expr) := by
  simp only [InductDecl.ruleCtorApp, InductDecl.toRec, InductDecl.ctorApp, hC, instL_appN,
    expr_appN, Expr.instL, List.map_append, map_instL_bvarsFrom, expr_const, List.map_map,
    Function.comp_def, instL_liftN, expr_liftN]

/-- **The major premise's type**: its head is a constant at some levels, and the constructor
applied at those levels to the parameters it reads, then to the fields, is the rule's
constructor. -/
theorem major_parts (D : InductDecl) (d : Nat) (c : Constructor) :
    ∃ (n : Lean.Name) (us : List ConLeche.Level) (ps : List CExpr),
      (expr (recMajor D d)).getAppFn = .const (name n) us ∧
      ((expr (recMajor D d)).getAppArgs.take
          ((expr (recMajor D d)).getAppArgs.length - (D.indicesOf d).length)).map
          (·.dropVars (D.indicesOf d).length) = ps ∧
      ConLeche.Expr.mkAppN (.const (name c.name) us)
          (ps.map (·.liftLooseBVars c.fields.length 0) ++
            (List.range c.fields.length).map (fun j => .bvar (c.fields.length - 1 - j))) =
        expr (D.ruleCtorApp d c) := by
  cases hC : D.containerOf d with
  | none =>
    refine ⟨D.typeName d, ((VLevel.params D.uvars).map (VLevel.inst D.blockLevels)).map level,
      (bvarsFrom (D.nminors + D.ntypes) D.nparams).map expr, ?_, ?_, ?_⟩
    · rw [recMajor_none D d hC, getAppFn_mkAppN]
      rfl
    · rw [recMajor_none D d hC, getAppArgs_mkAppN, getAppArgs_cconst, List.nil_append,
        List.length_append, List.length_map, List.length_map, length_bvarsFrom, length_bvarsFrom,
        Nat.add_sub_cancel, List.take_left' (by simp),
        show (D.indicesOf d).length + D.nminors + D.ntypes =
          (D.indicesOf d).length + (D.nminors + D.ntypes) by omega,
        ← map_liftN_bvarsFrom, map_expr_map_liftN, List.map_map]
      simp only [Function.comp_def, dropVars_liftLooseBVars_self, List.map_id']
    · rw [ruleCtorApp_none D d c hC, rangeVars_eq, ← map_expr_map_liftN, map_liftN_bvarsFrom,
        show c.fields.length + (D.nminors + D.ntypes) = c.fields.length + D.nminors + D.ntypes by
          omega]
  | some C =>
    refine ⟨C.name, (C.levels.map (VLevel.inst D.blockLevels)).map level,
      C.args.map fun A => (expr (A.instL D.blockLevels)).liftLooseBVars (D.nminors + D.ntypes) 0,
      ?_, ?_, ?_⟩
    · rw [recMajor_some D d hC, getAppFn_mkAppN]
      rfl
    · rw [recMajor_some D d hC, getAppArgs_mkAppN, getAppArgs_cconst, List.nil_append,
        List.length_append, List.length_map, List.length_map, length_bvarsFrom,
        Nat.add_sub_cancel, List.take_left' (by simp), List.map_map]
      apply List.map_congr_left
      intro A _
      simp only [Function.comp_def]
      rw [show (D.indicesOf d).length + D.nminors + D.ntypes =
        (D.indicesOf d).length + (D.nminors + D.ntypes) by omega, dropVars_liftLooseBVars]
    · rw [ruleCtorApp_some D d c hC, rangeVars_eq]
      congr 2
      rw [List.map_map]
      apply List.map_congr_left
      intro A _
      simp only [Function.comp_def]
      rw [← expr_liftN, ← expr_liftN, ← expr_liftN,
        liftN_liftN_merge _ _ _ 0 0 (Nat.le_refl 0) (Nat.zero_le _)]
      congr 2
      omega

end Parts

/-! ## The reading of a rule -/

theorem expr_app (f a : Expr) : expr (.app f a) = .app (expr f) (expr a) := rfl

theorem getAppFn_recBody (D : InductDecl) (d : Nat) :
    (expr (recBody D d)).getAppFn =
      .bvar (1 + (D.indicesOf d).length + D.nminors + (D.ntypes - 1 - d)) := by
  simp only [recBody, expr, expr_appN, getAppFn_app, getAppFn_mkAppN]
  rfl

theorem doms_getD_major (D : InductDecl) (d : Nat) :
    ((recIndices D d ++ [recMajor D d]).map expr).getD (D.indicesOf d).length default =
      expr (recMajor D d) := by
  rw [List.getD_eq_getElem?_getD, List.map_append, List.getElem?_append_right (by
    simp [recIndices_length])]
  simp [recIndices_length]

theorem params_level (n : Nat) :
    (VLevel.params n).map level = (paramNames n).map ConLeche.Level.param := by
  simp [VLevel.params, paramNames, List.map_map, Function.comp_def, level]

theorem recHead_vars (D : InductDecl) (nf : Nat) :
    (bvarsFrom (0 + nf + D.nminors + D.ntypes) D.nparams ++
        bvarsFrom (0 + nf + D.nminors) D.ntypes ++ bvarsFrom (0 + nf) D.nminors).map expr =
      (List.range (D.nparams + D.ntypes + D.nminors)).map
        (fun j => ConLeche.Expr.bvar (D.nparams + D.ntypes + D.nminors + nf - 1 - j)) := by
  simp only [Nat.zero_add]
  rw [List.append_assoc, bvarsFrom_append nf D.nminors D.ntypes,
    show nf + D.nminors + D.ntypes = nf + (D.nminors + D.ntypes) by omega,
    bvarsFrom_append nf (D.nminors + D.ntypes) D.nparams, map_expr_bvarsFrom]
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    congr 1
    omega

/-- **con-leche reads the generated computation rule**: the `i`-th rule of the `d`-th recursor,
for the `i`-th constructor `c` of the `d`-th type former (the `m`-th of the block), has the
rule's binders, the recursor applied to them, to the constructor's indices and to the constructor
as its left side, and the rule's right side applied to the binders as its right side. -/
theorem iotaEqOf_recInfo (D : InductDecl) {d i m : Nat} {c : Constructor} (hd : d < D.ntypes)
    (hi : (D.ctors.zipIdx.filter fun p => decide (p.1.1 = d))[i]? = some ((d, c), m))
    (hret : c.ret.length = (D.indicesOf d).length) :
    ConLeche.iotaEqOf (constVal (D.recNameOf d) D.recUvars (D.recType d))
        (D.nparams + D.ntypes + D.nminors + (D.indicesOf d).length)
        (D.nparams + D.ntypes + D.nminors) i
        (rule ⟨c.name, c.fields.length, (D.iotaRule m d c).rhs⟩) =
      some ⟨(D.ruleBinders c).map expr,
        expr (.app ((D.recHead c.fields.length 0 d).appN (D.ruleRet c)) (D.ruleCtorApp d c)),
        (expr (D.iotaRule m d c).rhs).mkAppN
          ((List.range (D.nparams + D.ntypes + D.nminors)).map
              (fun j => .bvar (D.nparams + D.ntypes + D.nminors + c.fields.length - 1 - j)) ++
            (List.range c.fields.length).map (fun j => .bvar (c.fields.length - 1 - j)))⟩ := by
  obtain ⟨hm, hc⟩ := ctors_getElem_of_filter D hi
  have hmn : m ≤ D.nminors := by rw [InductDecl.nminors]; omega
  obtain ⟨hn, us, ps, hfn, hps, hmaj⟩ := major_parts D d c
  have hsub : D.nparams + D.ntypes + D.nminors + (D.indicesOf d).length -
      (D.nparams + D.ntypes + D.nminors) = (D.indicesOf d).length := by omega
  have hmot : D.nparams + D.ntypes + D.nminors + (D.indicesOf d).length -
      (1 + (D.indicesOf d).length + D.nminors + (D.ntypes - 1 - d)) = D.nparams + d := by omega
  have hq : D.nparams + D.ntypes + D.nminors - (D.nparams + D.ntypes + m) = D.nminors - m := by
    omega
  simp only [ConLeche.iotaEqOf, ConLeche.iotaPartsOf, iotaFrame_recType, Option.bind_eq_bind,
    Option.bind_some, getAppFn_recBody, hsub, hmot, minorsOf_recPrefix_getElem? D hd hi,
    pre_getD_minor D hm hc, rule, stripPis_minor, doms_getD_major, hfn, hps, hq]
  simp only [ConLeche.iotaEqMk, Option.pure_def, Option.bind_some]
  congr 1
  congr 1
  · rw [fieldDoms_eq D hmn, InductDecl.ruleBinders, recPrefix]
    simp only [List.map_append]
  · rw [hmaj, ← minorInner, idx_eq D hret hmn, expr_app, expr_appN, InductDecl.recHead,
      InductDecl.recConst, expr_appN, recHead_vars, expr_const, params_level]
    simp only [constVal, mkAppN_append, ConLeche.Expr.mkAppN]

end Mettapedia.Languages.Lean.ConLecheModel.Upstream
