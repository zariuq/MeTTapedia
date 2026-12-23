module

public import Lean4Lean.Theory.Typing.Rules
public import Lean4Lean.Theory.Typing.Pattern

@[expose] public section

/-!
# Computation rules as pattern rules under their telescope

A computation rule that `VEnv.addInduct` installs abstracts both of its sides over one telescope,
the rule's binders, so no first-order `Pattern` matches its left side. Under the telescope,
however, its left body is an instance of the ι pattern of its recursor and constructor
(`SimplePattern.iota`), and the rule's own right side, applied to the variables of the telescope,
which are pattern variables of that instance, β-reduces to its right body. This is the form the
Church–Rosser development (`VEnv.Params.extra_pat`) asks of the equations of an environment; the
right-hand side and the pattern do not depend on the universe instantiation.
-/

namespace Lean4Lean
open VExpr

namespace Pattern

/-- The paths to the arguments of the spine `p` applied to `n` pattern variables, from the last
argument inwards. -/
def varNPathsRev (p : Pattern) : (n : Nat) → List (p.varN n).Path
  | 0 => []
  | n+1 => (none :: (varNPathsRev p n).map some : List (Option (p.varN n).Path))

/-- The paths to the arguments of the spine `p` applied to `n` pattern variables, from the head
outwards. -/
def varNPaths (p : Pattern) (n : Nat) : List (p.varN n).Path := (p.varNPathsRev n).reverse

theorem map_map_some {α β : Type} (f : Option β → α) (l : List β) :
    (l.map some).map f = l.map fun y => f (some y) := by
  rw [List.map_map]; rfl

/-- A constant applied to `n` arguments matches the spine pattern with `n` pattern variables; the
arguments are the values of its paths. -/
theorem matches_varN_appN (c : Name) (ls : List VLevel) : ∀ (n : Nat) (xs : List VExpr),
    xs.length = n →
    ∃ m2, (Pattern.varN (.const c) n).Matches (appN (.const c ls) xs) ls m2 ∧
      ((Pattern.const c).varNPaths n).map m2 = xs := by
  suffices ∀ (n : Nat) (xs : List VExpr), xs.length = n →
      ∃ m2, (Pattern.varN (.const c) n).Matches (appN (.const c ls) xs) ls m2 ∧
        ((Pattern.const c).varNPathsRev n).map m2 = xs.reverse by
    intro n xs hl
    obtain ⟨m2, h1, h2⟩ := this n xs hl
    exact ⟨m2, h1, by rw [varNPaths, List.map_reverse, h2, List.reverse_reverse]⟩
  intro n
  induction n with
  | zero => intro xs hl; cases xs with | nil => exact ⟨nofun, .const, rfl⟩ | cons => simp at hl
  | succ n ih =>
    intro xs hl
    have hne : xs ≠ [] := by rintro rfl; simp at hl
    obtain ⟨xs₀, x, rfl⟩ : ∃ xs₀ x, xs = xs₀ ++ [x] :=
      ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
    have hl' : xs₀.length = n := by simpa using hl
    obtain ⟨g, hg, hgm⟩ := ih xs₀ hl'
    refine ⟨(·.elim x g), ?_, ?_⟩
    · rw [appN_append]; exact .var hg
    · show List.map (fun y : Option _ => y.elim x g) (none :: (varNPathsRev _ n).map some) = _
      rw [List.map_cons, map_map_some, List.reverse_append]
      exact congrArg (x :: ·) hgm

/-- Pattern right-hand sides applied in turn to a head. -/
def RHS.appNs {p : Pattern} (f : p.RHS) : List p.RHS → p.RHS
  | [] => f
  | a :: as => RHS.appNs (.app f a) as

theorem RHS.appNs_apply {p : Pattern} (m1 : List VLevel) (m2 : p.Path → VExpr) :
    ∀ (f : p.RHS) (as : List p.RHS),
    (f.appNs as).apply m1 m2 = appN (f.apply m1 m2) (as.map (·.apply m1 m2))
  | _, [] => rfl
  | f, a :: as => RHS.appNs_apply m1 m2 (.app f a) as

theorem RHS.appNs_var_apply {p : Pattern} (m1 : List VLevel) (m2 : p.Path → VExpr) (f : p.RHS)
    (L : List p.Path) : (f.appNs (L.map RHS.var)).apply m1 m2 = appN (f.apply m1 m2) (L.map m2) := by
  rw [RHS.appNs_apply, List.map_map]; rfl

end Pattern

namespace VInductDecl
variable {decl : VInductDecl}

theorem ruleCtorApp_spine (d : Nat) (c : VConstructor) : ∃ lvls pre,
    decl.ruleCtorApp d c = appN (.const c.name lvls) (pre ++ bvarsFrom 0 c.fields.length) := by
  unfold ruleCtorApp ctorApp toRec
  split
  · simp only [instL_appN, List.map_append, map_instL_bvarsFrom, instL]; exact ⟨_, _, rfl⟩
  · simp only [instL_appN, List.map_append, map_instL_bvarsFrom, instL]; exact ⟨_, _, rfl⟩

/-- The binders of a computation rule: parameters, motives, minor premises and fields. -/
theorem ruleBinders_length (c : VConstructor) :
    (decl.ruleBinders c).length = decl.nparams + decl.ntypes + decl.nminors + c.fields.length := by
  simp [ruleBinders, motives_length, minors_length, nparams]; omega

theorem closedN_lamTel_body : ∀ {Δ : List VExpr} {b : VExpr} {k : Nat},
    (lamTel Δ b).ClosedN k → b.ClosedN (k + Δ.length)
  | [], _, _, h => h
  | _ :: Δ, _, k, h => by
    have := closedN_lamTel_body (Δ := Δ) h.2
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem substArgs_bvarsFrom_of_closedN {e : VExpr} {n : Nat} (he : e.ClosedN n) :
    substArgs e (bvarsFrom 0 n) = e := by
  have h := substArgs_liftN_bvarsFrom e n
  rwa [he.liftN_eq (Nat.le_refl _)] at h

/-- **A computation rule is a pattern rule under its telescope.** For the computation rule of the
`m`-th constructor there are an ι pattern and a pattern right-hand side, both independent of the
universe instantiation, such that at every instantiation the rule's sides abstract two bodies over
one telescope, the left body matches the pattern, and the right-hand side at the match is the rule's
right side applied to the telescope's variables, which β-reduces to the right body. -/
theorem iotaRule_patternForm {m d : Nat} {c : VConstructor}
    (hcl : (decl.iotaRule m d c).rhs.Closed) :
    ∃ (sp : SimplePattern) (rhs : sp.toPattern.RHS), ∀ ls : List VLevel,
      ls.length = decl.recUvars →
      ∃ Δ L R m2, (decl.iotaRule m d c).lhs.instL ls = lamTel Δ L ∧
        (decl.iotaRule m d c).rhs.instL ls = lamTel Δ R ∧
        sp.toPattern.Matches L ls m2 ∧
        rhs.apply ls m2 = appN (lamTel Δ R) (bvarsFrom 0 Δ.length) ∧
        substArgs R (bvarsFrom 0 Δ.length) = R := by
  obtain ⟨lvls, pre, hctor⟩ := ruleCtorApp_spine (decl := decl) d c
  obtain ⟨nf, hnf⟩ : ∃ nf, nf = c.fields.length := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ n0, n0 = decl.nparams + decl.ntypes + decl.nminors := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = n0 + (decl.ruleRet c).length := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = pre.length + nf := ⟨_, rfl⟩
  have hlen : (decl.ruleBinders c).length = n0 + nf := by rw [ruleBinders_length]; omega
  -- the telescope's variables, outermost first: the first `n0` arguments of the recursor, then
  -- the last `nf` arguments of the constructor
  let paths : List (((Pattern.const (decl.recNameOf d)).varN M).Path ⊕
      ((Pattern.const c.name).varN N).Path) :=
    (((Pattern.const _).varNPaths M).take n0).map Sum.inl ++
    (((Pattern.const _).varNPaths N).drop pre.length).map Sum.inr
  refine ⟨.iota (decl.recNameOf d) M c.name N,
    (Pattern.RHS.fixed _ hcl).appNs (paths.map Pattern.RHS.var), fun ls hls => ?_⟩
  have hrec : (decl.recConst d).instL ls = .const (decl.recNameOf d) ls := by
    simp [recConst, instL, VLevel.inst_map_id hls]
  -- the left body: the recursor's spine applied to the constructor's spine
  have hL : (VExpr.app (appN (decl.recHead c.fields.length 0 d) (decl.ruleRet c))
      (decl.ruleCtorApp d c)).instL ls =
      .app (appN (.const (decl.recNameOf d) ls)
        (bvarsFrom nf n0 ++ (decl.ruleRet c).map (·.instL ls)))
        (appN (.const c.name (lvls.map (VLevel.inst ls))) (pre.map (·.instL ls) ++ bvarsFrom 0 nf)) := by
    rw [recHead_eq, hctor, hnf, hn0]
    simp only [instL, instL_appN, map_instL_bvarsFrom, hrec, appN_append, Nat.zero_add]
  have hra : (bvarsFrom nf n0 ++ (decl.ruleRet c).map (·.instL ls)).length = M := by simp [hM]
  have hca : (pre.map (·.instL ls) ++ bvarsFrom 0 nf).length = N := by simp [hN]
  obtain ⟨g1, hg1, hg1m⟩ := Pattern.matches_varN_appN (decl.recNameOf d) ls M _ hra
  obtain ⟨g2, hg2, hg2m⟩ := Pattern.matches_varN_appN c.name (lvls.map (VLevel.inst ls)) N _ hca
  refine ⟨_, _, _, Sum.elim g1 g2, instL_lamTel .., instL_lamTel .., ?_, ?_, ?_⟩
  · rw [hL]
    exact .app hg1 hg2
  · -- the right-hand side picks out the telescope's variables
    have hvars : paths.map (Sum.elim g1 g2) = bvarsFrom 0 (n0 + nf) := by
      rw [bvarsFrom_add, Nat.zero_add]
      simp only [paths, List.map_append, List.map_map]
      congr 1
      · show ((Pattern.const _).varNPaths M |>.take n0).map g1 = _
        rw [List.map_take, hg1m, List.take_left' (by simp)]
      · show ((Pattern.const _).varNPaths N |>.drop pre.length).map g2 = _
        rw [List.map_drop, hg2m, List.drop_left' (by simp)]
    have key := Pattern.RHS.appNs_var_apply
      (p := (SimplePattern.iota (decl.recNameOf d) M c.name N).toPattern)
      ls (Sum.elim g1 g2) (.fixed _ hcl) paths
    rw [key]
    erw [hvars]
    simp only [Pattern.RHS.apply, List.length_map, hlen, iotaRule, instL_lamTel]
  · -- the right body is closed beyond the telescope
    have h0 := hcl.instL (ls := ls)
    rw [show (decl.iotaRule m d c).rhs = lamTel (decl.ruleBinders c) _ from rfl, instL_lamTel] at h0
    have h1 := closedN_lamTel_body (k := 0) h0
    rw [Nat.zero_add] at h1
    exact substArgs_bvarsFrom_of_closedN h1

end VInductDecl
end Lean4Lean
