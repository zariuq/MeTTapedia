module

public import Mettapedia.Languages.Lean.Spec.Diagnose

/-!
# Finality of declaration checks

The Boolean checker and the diagnosis observe the same searches. More fuel
can change the pair only when checking failed and a search ran out. This also
covers short-circuited checks, where a failed side condition can precede
an unfinished search. A final refusal is a result of this procedure. The
converse of declaration soundness would require completeness.
-/

@[expose] public section
set_option autoImplicit false
open Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.Spec.Check

open NatLitArith (NatOp)

def Diagnosis.exhausted : Diagnosis → Bool
  | .typeOut | .valueOut | .blockOut => true
  | _ => false

/-- Distinguish an exhausted search from a final negative answer. -/
def verdict (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy)
    (E : Env) (eqL : List Equation) (arithL : List NatOp) (fuel : Nat) (d : Decl) : Res Unit :=
  if checkDecl ext pg policy E eqL arithL fuel d then .ok ()
  else if (diagnose ext pg E eqL arithL fuel d).exhausted then .out else .no

variable {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
  {E ET : Env} {eqL : List Equation} {arithL : List NatOp} {f g U : Nat} {s : DefinitionSafety}

namespace Finality

def Stable (a b : Bool) (d e : Diagnosis) : Prop :=
  (a = false ∧ d.exhausted = true) ∨ (a = b ∧ d = e)

theorem Stable.left {a b d e} (h : Stable a b d e) (c : Bool) :
    Stable (c && a) (c && b) d e := by
  rcases h with ⟨rfl, hd⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨Bool.and_false _, hd⟩
  · exact .inr ⟨rfl, rfl⟩

theorem Stable.right {a b d e} (h : Stable a b d e) (c : Bool) :
    Stable (a && c) (b && c) d e := by
  rcases h with ⟨rfl, hd⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, hd⟩
  · exact .inr ⟨rfl, rfl⟩

theorem Stable.same (b d) : Stable b b d d := .inr ⟨rfl, rfl⟩

/-- A type followed by an optional value. The theorem check also tests the
sort itself. The environments for the two searches may differ. -/
theorem single (le : f ≤ g) (ty : Expr) (value : Option Expr) (test : Option VLevel → Bool)
    (empty : test none = false) :
    let a := fun k => sortRes ext pg E eqL arithL U s k ty
    let ok := fun k => test (a k).toOption &&
      value.all (fun v => check ext pg ET eqL arithL U s k [] v v ty)
    let dg := fun k => diagSort ext pg ET eqL arithL U s k ty (a k) value
    Stable (ok f) (ok g) (dg f) (dg g) := by
  dsimp only
  cases hs : sortRes ext pg E eqL arithL U s f ty with
  | out => exact .inl ⟨by simp [Res.toOption, empty], rfl⟩
  | no =>
    rw [sortRes_mono le (by rw [hs]; nofun), hs]
    simp only [Res.toOption, empty, Bool.false_and]
    exact .same _ _
  | ok l =>
    rw [sortRes_mono le (by rw [hs]; nofun), hs]
    cases value with
    | none => exact .same _ _
    | some v =>
      simp only [Option.all_some, check, diagSort]
      by_cases h : checkRes ext pg ET eqL arithL U s f [] v v ty = .out
      · rw [h]; exact .inl ⟨Bool.and_false _, rfl⟩
      · rw [checkRes_mono le h]; exact .same _ _

abbrev Defs := List (Name × Expr × Expr)

theorem values (le : f ≤ g) (ds : Defs) :
    let ok := fun k => ds.all fun d => check ext pg E eqL arithL U s k [] d.2.2 d.2.2 d.2.1
    let dg := fun k => diagValues ext pg E eqL arithL U s k ds
    Stable (ok f) (ok g) (dg f) (dg g) := by
  induction ds with
  | nil => exact .same _ _
  | cons d ds ih =>
    obtain ⟨n,ty,v⟩ := d
    simp only [List.all_cons, diagValues, check]
    by_cases h : checkRes ext pg E eqL arithL U s f [] v v ty = .out
    · rw [h]; exact .inl ⟨rfl, rfl⟩
    rw [checkRes_mono le h]
    cases hv : checkRes ext pg E eqL arithL U s f [] v v ty with
    | out => exact (h hv).elim
    | no => exact .same _ _
    | ok => exact ih

theorem sorts (le : f ≤ g) (all ds : Defs) (guardD : Name × Expr × Expr → Bool) (nd : Bool) :
    let ok := fun k =>
      (ds.all fun d => guardD d && (sortChecked ext pg E eqL arithL U s k d.2.1).isSome) &&
        nd && all.all fun d => check ext pg ET eqL arithL U s k [] d.2.2 d.2.2 d.2.1
    let dg := fun k => diagSorts ext pg E ET eqL arithL U s k all ds
    Stable (ok f) (ok g) (dg f) (dg g) := by
  induction ds with
  | nil => exact (values le all).left (true && nd)
  | cons d ds ih =>
    obtain ⟨n,ty,v⟩ := d
    simp only [List.all_cons, diagSorts, sortChecked, Bool.and_assoc]
    by_cases h : sortRes ext pg E eqL arithL U s f ty = .out
    · rw [h]; exact .inl ⟨by simp [Res.toOption], rfl⟩
    rw [sortRes_mono le h]
    cases hs : sortRes ext pg E eqL arithL U s f ty with
    | out => exact (h hs).elim
    | no =>
      simp only [Res.toOption, Option.isSome_none, Bool.false_and, Bool.and_false]
      exact .same _ _
    | ok =>
      simp only [Res.toOption, Option.isSome_some, Bool.true_and]
      simpa only [Bool.and_assoc, sortChecked, Res.toOption] using ih.left (guardD (n,ty,v))

theorem allAnswered (cs : List Block.Claim) :
    anyClaimOut ext pg E eqL s f cs = false ↔ ∀ c ∈ cs, claimRes ext pg E eqL s f c ≠ .out := by
  induction cs with
  | nil => simp [anyClaimOut]
  | cons c cs ih =>
    simp only [anyClaimOut, Bool.or_eq_false_iff, ih, List.forall_mem_cons]
    apply and_congr_left
    intro _
    cases claimRes ext pg E eqL s f c <;> simp [Res.isOut]

theorem claims (le : f ≤ g) (d : InductDecl) :
    let ok := fun k => checkB ext pg E ET eqL s k d
    let dg := fun k => if ok k then Diagnosis.side else
      diagClaims ext pg E ET eqL s k
        (Block.blockClaims (sortOf ext pg E eqL s k) (fieldOracle ext pg ET eqL s k) d
          (decide (s = .unsafe)))
    Stable (ok f) (ok g) (dg f) (dg g) := by
  dsimp only
  by_cases b : checkB ext pg E ET eqL s f d = true
  · simp only [checkB_true_mono le b, b, ite_true]; exact .same _ _
  simp only [Bool.not_eq_true _ |>.mp b, Bool.false_eq_true, ite_false]
  cases h : Block.blockClaims (sortOf ext pg E eqL s f) (fieldOracle ext pg ET eqL s f) d
          (decide (s = .unsafe)) with
  | out => exact .inl ⟨rfl, rfl⟩
  | no =>
    simp [checkB_eq_false_of_no le h, blockClaims_no_mono le h, diagClaims]
    exact .same _ _
  | ok p =>
    obtain ⟨cs,ct⟩ := p
    simp only [diagClaims]
    split
    · exact .inl ⟨rfl, rfl⟩
    next hx =>
      have hn := Bool.or_eq_false_iff.mp (Bool.not_eq_true _ |>.mp hx)
      have hc := (allAnswered _).mp hn.1
      have ht := (allAnswered _).mp hn.2
      have lift : ∀ {V : Env} {xs : List Block.Claim},
          (∀ c ∈ xs, claimRes ext pg V eqL s f c ≠ .out) →
          anyClaimOut ext pg V eqL s g xs = false :=
        fun hx => (allAnswered _).mpr fun c mem => by
          unfold claimRes; rw [checkRes_mono le (hx c mem)]; exact hx c mem
      simp [checkB_mono le h hc ht, blockClaims_mono le (by rw [h]; nofun), h, b, lift hc, lift ht]
      exact .same _ _

/-- Soundness of the diagnostic for arbitrary declarations, including
mutual blocks with distinct checking environments for types and bodies. -/
theorem declaration (le : f ≤ g) (d : Decl) :
    Stable (checkDecl ext pg policy E eqL arithL f d)
      (checkDecl ext pg policy E eqL arithL g d)
      (diagnose ext pg E eqL arithL f d) (diagnose ext pg E eqL arithL g d) := by
  cases d with
  | quotDecl => exact .same _ _
  | inductDecl u d => exact (claims le d).left _
  | mutualDecl U s ds =>
    let guardD := fun d : Name × Expr × Expr =>
      !quotNameB d.1 && (E.lookup d.1).isNone && levelWFB U d.2.1 &&
        levelWFB U d.2.2 && decide (d.2.2.ClosedN 0)
    let nd := namesNodupB (ds.map Prod.fst)
    let c := !ds.isEmpty && decide (s ≠ .safe) && safetyAllowedB policy s
    simpa only [checkDecl, diagnose, Bool.and_assoc, c, guardD, nd] using
      (sorts (E := E) (ET := (mutualRecords U s ds).foldl extendN E)
        (ext := ext) (pg := pg) (U := U) (s := s) (eqL := eqL) (arithL := arithL)
        le ds ds guardD nd).left c
  | axiomDecl n U ty u =>
    apply Stable.left
    simpa only [Option.all_none, Bool.and_true, sortChecked, diagnose] using
      (single (ext := ext) (pg := pg) (E := E) (ET := E) (eqL := eqL) (arithL := arithL)
        (U := U) (s := if u then .unsafe else .safe) le ty none Option.isSome rfl)
  | defnDecl n U ty v s =>
    cases s <;> simp only [checkDecl, diagnose, reduceCtorEq, ite_false, ite_true, Bool.and_assoc]
    all_goals
      repeat apply Stable.left
      exact single le ty (some v) Option.isSome rfl
  | opaqueDecl n U ty v u =>
    simp only [checkDecl, diagnose, Bool.and_assoc]
    repeat apply Stable.left
    exact single le ty (some v) Option.isSome rfl
  | thmDecl n U ty v =>
    simp only [checkDecl, diagnose, Bool.and_assoc]
    repeat apply Stable.left
    exact single le ty (some v) (fun u => match u with
      | some l => decide (l ≈ .zero)
      | none => false) rfl

end Finality

variable {d : Decl}

theorem checkDecl_mono (le : f ≤ g)
    (h : checkDecl ext pg policy E eqL arithL f d = true) :
    checkDecl ext pg policy E eqL arithL g d = true := by
  rcases Finality.declaration (ext := ext) (pg := pg) (policy := policy) (E := E) (eqL := eqL)
    (arithL := arithL) le d with ⟨hb, _⟩ | ⟨hb, _⟩
  · simp [h] at hb
  · exact hb.symm.trans h

theorem verdict_mono (le : f ≤ g) :
    (verdict ext pg policy E eqL arithL f d).Le (verdict ext pg policy E eqL arithL g d) := by
  rcases Finality.declaration (ext := ext) (pg := pg) (policy := policy) (E := E) (eqL := eqL)
    (arithL := arithL) le d with ⟨hb, hd⟩ | ⟨hb, hd⟩
  · exact .inl (by simp [verdict, hb, hd])
  · exact .inr (by simp only [verdict, hb, hd])

/-- A final answer has a finite witness. No requirement that every search settles. -/
def Res.Final {α : Type} (search : Nat → Res α) (answer : Res α) : Prop :=
  answer ≠ .out ∧ ∃ k, search k = answer

theorem Res.Final.unique {α : Type} {search : Nat → Res α}
    (mono : ∀ {i j}, i ≤ j → (search i).Le (search j)) {a b : Res α}
    (ha : Res.Final search a) (hb : Res.Final search b) : a = b := by
  obtain ⟨na, i, rfl⟩ := ha
  obtain ⟨nb, j, rfl⟩ := hb
  exact ((mono (Nat.le_max_left i j)).eq na).symm.trans ((mono (Nat.le_max_right i j)).eq nb)

theorem final_unique {a b : Res Unit}
    (ha : Res.Final (fun k => verdict ext pg policy E eqL arithL k d) a)
    (hb : Res.Final (fun k => verdict ext pg policy E eqL arithL k d) b) : a = b :=
  Res.Final.unique (fun h => verdict_mono h) ha hb

theorem verdict_ok_iff : verdict ext pg policy E eqL arithL f d = .ok () ↔
    checkDecl ext pg policy E eqL arithL f d = true := by
  unfold verdict
  split <;> simp_all
  split <;> simp

theorem final_ok_sound {eqs : Equation → Prop} (hL : ∀ df ∈ eqL, eqs df)
    (hA : ∀ U s, ∀ op ∈ arithL, op.Family ext pg E eqs U s)
    (h : Res.Final (fun k => verdict ext pg policy E eqL arithL k d) (.ok ()))
    (written : d.parametersB = true) :
    TypedDeclStep ext pg policy (E, eqs) (d.env E, d.eqs eqs) := by
  obtain ⟨_, k, hk⟩ := h
  exact checkDecl_sound hL hA (verdict_ok_iff.mp hk) written

/-- A final answer is exactly a non-exhausted answer on a whole tail of the search. -/
theorem final_iff_eventually {a : Res Unit} :
    Res.Final (fun k => verdict ext pg policy E eqL arithL k d) a ↔
      a ≠ .out ∧ ∃ k, ∀ n ≥ k, verdict ext pg policy E eqL arithL n d = a := by
  constructor
  · rintro ⟨ha, k, hk⟩
    change verdict ext pg policy E eqL arithL k d = a at hk
    exact ⟨ha, k, fun n hn => ((verdict_mono hn).eq (show verdict ext pg policy E eqL arithL k d ≠ .out by rw [hk]; exact ha)).trans hk⟩
  · rintro ⟨ha, k, hk⟩
    exact ⟨ha, k, hk k (Nat.le_refl k)⟩

/-- After a settled refusal, no fuel, including a smaller one, can admit this declaration. -/
theorem no_admission (hn : verdict ext pg policy E eqL arithL f d = .no) (n : Nat) :
    checkDecl ext pg policy E eqL arithL n d = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have bad : (Res.no : Res Unit) = .ok () :=
    final_unique (d := d) (policy := policy) (ext := ext) (pg := pg)
      (E := E) (eqL := eqL) (arithL := arithL)
      ⟨by nofun, f, hn⟩ ⟨by nofun, n, verdict_ok_iff.mpr ok⟩
  contradiction

/-- Each declaration may finish at its own fuel in its own prefix environment. The parameters of an
inductive block are written in the type of its first type former. -/
def AdmittedInOrder (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    List ConstInfo → Bool → List Equation → List Decl → Prop
  | _, _, _, [] => True
  | rcis, q, eqL, d :: ds =>
    (Res.Final (fun k => verdict ext pg policy (envOf rcis q) eqL [] k d) (.ok ()) ∧
      d.parametersB = true) ∧
    AdmittedInOrder ext pg policy (d.infos.reverse ++ rcis) (q || d.isQuot) (eqL ++ d.eqns) ds

theorem checkDecls_mono (le : f ≤ g) {rcis : List ConstInfo} {q : Bool} {ds : List Decl}
    (h : checkDecls ext pg policy f rcis q eqL ds = true) :
    checkDecls ext pg policy g rcis q eqL ds = true := by
  induction ds generalizing rcis q eqL with
  | nil => rfl
  | cons d ds ih =>
    simp only [checkDecls, Bool.and_eq_true] at h ⊢
    exact ⟨⟨checkDecl_mono le h.1.1, h.1.2⟩, ih h.2⟩

/-- A finite sequence admits one common fuel exactly when all its members
eventually succeed. No global fuel bound is required. -/
theorem admittedInOrder_iff {rcis : List ConstInfo} {q : Bool} {ds : List Decl} :
    AdmittedInOrder ext pg policy rcis q eqL ds ↔
      ∃ k, checkDecls ext pg policy k rcis q eqL ds = true := by
  induction ds generalizing rcis q eqL with
  | nil => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => trivial⟩
  | cons d ds ih =>
    simp only [AdmittedInOrder, ih, Res.Final, checkDecls, Bool.and_eq_true, verdict_ok_iff]
    constructor
    · rintro ⟨⟨⟨_, i, hi⟩, written⟩, j, hj⟩
      exact ⟨max i j, ⟨checkDecl_mono (Nat.le_max_left _ _) hi, written⟩,
        checkDecls_mono (Nat.le_max_right _ _) hj⟩
    · rintro ⟨k, ⟨hd, written⟩, ht⟩
      exact ⟨⟨⟨by nofun, k, hd⟩, written⟩, k, ht⟩

namespace Controls

def propDecl := Decl.axiomDecl `P 0 (.sort .zero) false

theorem exhausted : verdict true .semEqZero {} Env.empty [] [] 0 propDecl = .out := by
  rfl

theorem admitted : verdict true .semEqZero {} Env.empty [] [] 8 propDecl = .ok () := by
  rfl

theorem refused : verdict true .semEqZero {} Env.empty [] [] 8 .quotDecl = .no := by
  rfl

theorem quotient_without_eq (k : Nat) :
    checkDecl true .semEqZero {} Env.empty [] [] k .quotDecl = false :=
  no_admission refused k

end Controls

#print axioms verdict_mono
#print axioms final_unique
#print axioms final_ok_sound
#print axioms admittedInOrder_iff

end Mettapedia.Languages.Lean.Spec.Check
