module

public import Mettapedia.Languages.Lean.Spec.Admission
public import Mettapedia.Languages.Lean.Spec.StandardAxioms
import all Lean.Level

/-!
# Quotient signatures across kernel revisions

The relation, constructor, lift, induction principle and computation
equation are shared. The sort of the quotient changes. The equality
inside the statement of `Quot.sound` must use precisely this sort.
The original quotient admission is recovered on the earlier revision.
-/

open Lean (Name)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

/-- A named combination of kernel rules, independent of how a file is encoded. -/
inductive Revision
  | v436
  | v438
  deriving DecidableEq, Repr

namespace Revision

def quotSort : Revision → VLevel → VLevel
  | .v436, u => u
  | .v438, u => .max (.succ .zero) u

/-- The exact domain over which the two sort rules agree. -/
theorem quotSort_agreement (u : VLevel) :
    quotSort .v438 u ≈ quotSort .v436 u ↔ u.IsNeverZero := by
  rw [VLevel.equiv_def]
  constructor
  · intro h ρ hzero
    have result := h ρ
    simp [quotSort,VLevel.eval,hzero] at result
  · intro h ρ
    exact Nat.max_eq_right (Nat.one_le_iff_ne_zero.mpr (h ρ))

theorem quotSort_never_prop (u : VLevel) : (quotSort .v438 u).IsNeverZero :=
  fun ρ => Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 (u.eval ρ)))

theorem quotSort_inst (v : Revision) (u : VLevel) (us : List VLevel) :
    (v.quotSort u).inst us = v.quotSort (u.inst us) := by cases v <;> rfl

theorem quotSort_prop :
    ¬ quotSort .v438 .zero ≈ quotSort .v436 .zero :=
  fun h => (quotSort_agreement _).mp h [] rfl

variable (v : Revision)

def quotientType : Expr :=
  .forallE (.sort (.param 0))
    (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
      (.sort (v.quotSort (.param 0))))

def soundType : Expr :=
  let α := Expr.sort (.param 0)
  let rel := Expr.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))
  let related := Expr.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)
  let q := Expr.app (.app (.const quotName [.param 0]) (.bvar 4)) (.bvar 3)
  let mk := Expr.app (.app (.const quotMkName [.param 0]) (.bvar 4)) (.bvar 3)
  let eq := Expr.app (.const eqName [v.quotSort (.param 0)]) q
  Expr.forallTel [α,rel,.bvar 1,.bvar 2,related]
    (.app (.app eq (.app mk (.bvar 2))) (.app mk (.bvar 1)))

/-- The common tail contains no occurrence of the sort of the quotient. -/
def quotientConstants : List ConstInfo :=
  .quotInfo quotName 1 v.quotientType .type :: quotInfos.tail

def install (E : Env) : Env := { v.quotientConstants.foldl Env.extend E with quotInit := true }

def Installed (E : Env) : Prop :=
  E.quotInit = true ∧ EqInstalled E ∧
    ∀ ci ∈ v.quotientConstants, E.lookup ci.name = some ci

/-- The local preconditions for a first quotient declaration. -/
def Ready (E : Env) : Prop :=
  E.quotInit = false ∧ EqInstalled E ∧ ∀ ci ∈ v.quotientConstants, E.lookup ci.name = none

def SoundStatement (E : Env) (u : Nat) (type : Expr) : Prop :=
  u = 1 ∧ type = v.soundType ∧ v.Installed E

variable {E E' : Env} {v w : Revision}

theorem fresh_iff (v : Revision) :
    (∀ ci ∈ v.quotientConstants, E.lookup ci.name = none) ↔
      ∀ ci ∈ quotInfos, E.lookup ci.name = none := by
  simp [quotientConstants,quotInfos,ConstInfo.name]

theorem ready_iff (v w : Revision) : v.Ready E ↔ w.Ready E := by
  rw [Ready,Ready,fresh_iff,fresh_iff]

theorem distinct (v : Revision) : (v.quotientConstants.map ConstInfo.name).Nodup := by
  change (quotInfos.map ConstInfo.name).Nodup
  exact quotInfos_nodup

theorem Ready.grows (r : v.Ready E) : E.LE (v.install E) :=
  ⟨(Env.LE.foldl_extend r.2.2 (distinct v)).lookup, fun _ => rfl⟩

theorem Ready.installed (r : v.Ready E) : v.Installed (v.install E) :=
  ⟨rfl,r.2.1.mono r.grows,fun _ h => Env.lookup_foldl_extend_of_mem (distinct v) h⟩

theorem Installed.mono (h : v.Installed E) (step : E.LE E') : v.Installed E' :=
  ⟨step.quotInit h.1, h.2.1.mono step, fun ci mem => step.lookup (h.2.2 ci mem)⟩

theorem Installed.same_revision (a : v.Installed E) (b : w.Installed E) : v = w := by
  have va : E.lookup quotName = some (.quotInfo quotName 1 v.quotientType .type) :=
    a.2.2 _ List.mem_cons_self
  have vb : E.lookup quotName = some (.quotInfo quotName 1 w.quotientType .type) :=
    b.2.2 _ List.mem_cons_self
  have same := Option.some.inj (va.symm.trans vb)
  cases v <;> cases w <;> simp [quotientType,quotSort] at same ⊢

theorem install_unchanged (v w : Revision) (E : Env) {n : Name} (ne : n ≠ quotName) :
    (v.install E).lookup n = (w.install E).lookup n := by
  suffices common : ∀ (cs : List ConstInfo) (l r : Env), l.lookup n = r.lookup n →
      (cs.foldl Env.extend l).lookup n = (cs.foldl Env.extend r).lookup n from
    common quotInfos.tail (E.extend (.quotInfo quotName 1 v.quotientType .type))
      (E.extend (.quotInfo quotName 1 w.quotientType .type))
      ((Env.lookup_extend_ne _ _ ne).trans (Env.lookup_extend_ne _ _ ne).symm)
  intro cs
  induction cs with
  | nil => exact fun _ _ h => h
  | cons ci cs ih =>
    intro l r same
    apply ih
    rw [Env.lookup_extend,Env.lookup_extend,same]

theorem installed_closed (v : Revision) (E : Env) {eqs : Equation → Prop}
    (h : EnvClosed E eqs) : EnvClosed (v.install E) (fun d => eqs d ∨ d = quotEqn) := by
  have types : ∀ ci ∈ v.quotientConstants, ci.type.ClosedN 0 := by
    intro ci mem
    rcases List.mem_cons.mp mem with rfl | m
    · simp [ConstInfo.type,quotientType,Expr.ClosedN]
    · exact quotInfos_closed ci (List.mem_cons_of_mem _ m)
  have ex := h.foldl_extend types (fun ci m => by
    simp only [quotientConstants,quotInfos,List.tail_cons,List.mem_cons,List.mem_nil_iff,or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> rfl)
  exact ⟨ex.type_closed,ex.value_closed,fun {d} hd =>
    hd.elim ex.eqn_closed fun same => same ▸ quotEqn_closed⟩

theorem Ready.legacy_step (r : Ready .v436 E) {ext pg policy} (eqs : Equation → Prop) :
    TypedDeclStep ext pg policy (E, eqs)
      (install .v436 E, fun df => eqs df ∨ df = quotEqn) :=
  .addQuot r.1 r.2.1 ((fresh_iff .v436).mp r.2.2)

theorem legacy_sound_iff (E : Env) (u : Nat) (ty : Expr) :
    SoundStatement .v436 E u ty ↔ StdAxiomCanonical E quotSoundName u ty := by
  rw [quotSound_canonical_iff]
  rfl

theorem SoundStatement.unique {u : Nat} {ty : Expr}
    (a : v.SoundStatement E u ty) (b : w.SoundStatement E' u ty) : v = w := by
  have same := a.2.1.symm.trans b.2.1
  cases v <;> cases w <;> first | rfl | contradiction

/-- A direct executable test. A declaration using the old equality
universe and the new environment cannot pass either test. -/
def checkSound (v : Revision) (E : Env) (u : Nat) (ty : Expr) : Bool :=
  u == 1 && ty.eqB v.soundType && E.quotInit && Check.eqInstalledB E &&
    v.quotientConstants.all fun ci => Check.foundB (E.lookup ci.name) ci

theorem checkSound_iff {u : Nat} {ty : Expr} :
    v.checkSound E u ty = true ↔ v.SoundStatement E u ty := by
  simp only [checkSound, SoundStatement, Installed, Bool.and_eq_true, beq_iff_eq,
    Expr.eqB_iff, Check.eqInstalledB_iff, List.all_eq_true, Check.foundB_iff, and_assoc]

theorem checkSound_legacy (E : Env) (u : Nat) (ty : Expr) :
    checkSound .v436 E u ty = Check.stdCanonicalB E quotSoundName u ty := by
  rw [Bool.eq_iff_iff,checkSound_iff,Check.stdCanonicalB_iff,legacy_sound_iff]

theorem Installed.checkSound_exact (env : v.Installed E) {ty : Expr} {u : Nat} :
    w.checkSound E u ty = true ↔ w = v ∧ u = 1 ∧ ty = v.soundType := by
  rw [checkSound_iff]
  constructor
  · rintro ⟨rfl,rfl,observed⟩
    cases observed.same_revision env
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,env⟩

/-- After an ordinary declaration extends the environment, the sort
of the installed quotient still pins the revision. -/
theorem Installed.no_switch (env : v.Installed E) (step : E.LE E') (ne : w ≠ v) (ty : Expr) :
    w.checkSound E' 1 ty = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact ne (((env.mono step).checkSound_exact.mp ok).1)

end Revision

end Mettapedia.Languages.Lean.Spec
