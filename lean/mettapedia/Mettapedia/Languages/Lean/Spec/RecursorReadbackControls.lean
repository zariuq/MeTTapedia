module

public import Mettapedia.Languages.Lean.Spec.RecursorReadback
public import Mettapedia.Languages.Lean.Spec.Versions.SharedBinders
public import Mettapedia.Languages.Lean.Spec.NatWeakHead
public import Mettapedia.Languages.Lean.Spec.JudgmentSupport

/-!
# A sufficient formation test and the need for exact comparison

The revised test checks the input data, layout, policy and the supplied
records. It never submits a generated recursor type or a generated right
side for additional type search. Its success entails admission.

A modified successor equation illustrates the danger of doing untyped
beta reduction before comparing the submitted record. The modification
is inside the recursive argument. It leaves even the selected method
and the number of arguments to that method unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RecursorReadback

open Revision Block Check
open Revision.Layout (Request Formation)
open Recursors (Policy)

variable {policy : AxiomPolicy} {t : Theory} {r : Request} {eqL : List Equation}
    {fuel : Nat} {prior : List Request}

/-- Sufficient test in the common fragment of the revised specification.
A failed bounded search yields no typing or rejection theorem. -/
def inputs (policy : AxiomPolicy) (t : Theory) (eqL : List Equation)
    (fuel : Nat) (r : Request) (prior : List Request := []) : Bool :=
  r.agrees .v438 && r.inheritedB t.index && (!r.isUnsafe || policy.allowUnsafe) &&
  r.records.all (fun ci => !quotNameB ci.name && (t.env.lookup ci.name).isNone) &&
  namesNodupB (r.records.map ConstInfo.name) &&
  laidOutB (Core.present t eqL r.safety prior) (prior.map Request.d) r.d &&
  Core.stages t (Core.insert t (typeInfos r.d r.isUnsafe)) eqL r.safety prior fuel r.d

/-- Every success of the original bounded checker passes the shorter
test at precisely the same fuel. No converse for its search budget
is needed for soundness. -/
theorem full_implies (yes : Core.checkBlock policy t eqL fuel r prior = true) :
    inputs policy t eqL fuel r prior = true := by
  simp only [Core.checkBlock,Core.checkFamily,inputs,Bool.and_eq_true] at yes ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨shape,copies⟩,_⟩,safe⟩,names⟩,nd⟩,laid⟩,stages⟩,_⟩,_⟩ := yes
  exact ⟨⟨⟨⟨⟨⟨shape,copies⟩,safe⟩,names⟩,nd⟩,laid⟩,stages⟩

theorem sufficient (laws : ∀ df ∈ eqL, t.equations df)
    (ok : inputs policy t eqL fuel r prior = true) : FamilyBasis.Basis policy t r := by
  simp only [inputs,Bool.and_eq_true,Request.agrees_iff,Request.inherited_iff,
    Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,Option.isNone_iff_eq_none,
    Core.insert_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨shape,copies⟩,allowed⟩,names⟩,distinct⟩,laid⟩,stages⟩ := ok
  have fresh (ci) (m : ci ∈ r.records) := (names ci m).2
  have nd := nodup_of_namesNodupB distinct
  have heads := HeaderStage.subset shape
  have growth := Theory.grows_append (t := t) (fun ci m => fresh ci (heads.subset m))
    (nd.sublist (heads.map ConstInfo.name))
  refine ⟨shape,copies,fun h => allowed.resolve_left (by simp [h]),fresh,nd,
    fun ci m => (isQuotFamily_eq ci.name).trans (names ci m).1,?_,
    laidOut_of_B (Core.present_sound laws) laid⟩
  have formed : Formation .v438 _ _ _ _ _ := Core.stages_sound laws stages
  rw [r.marked] at formed
  refine formed.mono (fun _ _ _ _ _ proof => Core.lift proof) (fun _ => id) ?_
  intro U Γ x y T h
  exact Core.lift (TypedDefEq.ofView (Env.View.refl _) (fun _ a => growth.laws a) h)

theorem sound (valid : t.Valid) (laws : ∀ df ∈ eqL, t.equations df)
    (ok : inputs policy t eqL fuel r prior = true) :
    Step policy t (addFamily t r) ∧
      ∃ q : Policy, r.recs = (List.range r.d.ntypes).map (q.record r.d r.isUnsafe) ∧
        Typed (t.append r.base) (t.append r.records) r q := by
  have basis := sufficient laws ok
  exact ⟨basis.step valid,reconstruct valid.hidden valid.active
    (Request.agrees_iff.mpr basis.shape) basis.fresh basis.distinct basis.formed⟩

/-- The extra recursor headers can already be visible during the check.
Weakening the data-only derivation does not add any computation rules. -/
theorem installed_headers (valid : t.Valid) (laws : ∀ df ∈ eqL, t.equations df)
    (ok : inputs policy t eqL fuel r prior = true) :
    ∀ ci ∈ r.recs, ci.type.LevelWF ci.uvars ∧
      ∃ u, Derives (t.append r.records) ci.uvars r.safety [] ci.type ci.type (.sort u) := by
  have b := sufficient laws ok
  have more := ConstructorStage.subtheory (cs := r.base)
    (List.sublist_append_left _ _) b.fresh b.distinct
  intro ci m
  obtain ⟨level,u,typed⟩ := (b.family valid).recursors ci m
  exact ⟨level,u,typed.weakenTheory more⟩

namespace Controls

open Revision.HistoryControls (largeNat)
open NatWeakHead (natRecInfo natRecType natRecZeroEq natRecSuccEq)
open _root_.Lean (Name)

def accepts (r : Request) := inputs .standard Theory.empty [] 60 r

set_option maxHeartbeats 1500000 in
theorem natural : accepts largeNat = true := by decide +kernel

theorem typed_nat :
    Step .standard Theory.empty (addFamily Theory.empty largeNat) ∧
    ∃ q : Policy, largeNat.recs = (List.range largeNat.d.ntypes).map (q.record largeNat.d false) ∧
      Typed (Theory.empty.append largeNat.base) (Theory.empty.append largeNat.records) largeNat q :=
  sound Theory.init (eqL := []) (fun _ h => nomatch h) natural

/-- Recover the stored successor method's dependent type without
assuming the recursor has been typed or installed by an earlier test. -/
theorem successor :
    Derives (Theory.empty.append largeNat.records) 1 .safe []
      natRecSuccEq.rhs natRecSuccEq.rhs natRecSuccEq.type := by
  have b := sufficient (t := Theory.empty) (eqL := []) (fun _ m => nomatch m) natural
  have stage := RecursorFormation.stage Theory.init.hidden Theory.init.active b.shape
    b.fresh b.distinct b.formed
  let q := Recursors.declared { HistoryControls.plain with large := true }
  have records : largeNat.recs = (List.range largeNat.d.ntypes).map
      (q.record largeNat.d largeNat.isUnsafe) := rfl
  have checked := read b.shape records stage
    (install Theory.init.hidden Theory.init.active b.shape records b.fresh b.distinct stage)
  obtain ⟨ty,c,atType,atCtor,_,_,_,_,_,_,_,proof⟩ :=
    checked.entry (j := 0) (k := 1) (ci := natRecInfo)
      (a := ⟨natSuccName,1,natRecSuccEq.rhs⟩) rfl rfl
  obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp atType
  obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp atCtor
  exact proof

def missing : Name := `Missing

/-- Wrap only the final argument of the method application. -/
def corrupt : Expr → Expr
  | .lam A b => .lam A (corrupt b)
  | .app f x => .app f (.app (.lam (.sort .zero) (x.liftN 1)) (.const missing []))
  | x => x

def contract : Expr → Expr
  | .lam A b => .lam A (contract b)
  | .app f (.app (.lam A b) x) => .app f (Check.betaN (.lam A b) [x])
  | x => x

private theorem singleton (A b x : Expr) : Check.betaN (.lam A b) [x] = b.inst x := by
  rw [Check.betaN]
  cases b.inst x <;> rfl

theorem hidden (e : Expr) : contract (corrupt e) = e := by
  induction e with
  | lam A b _ ih => rw [corrupt,contract,ih]
  | app f x => rw [corrupt,contract,singleton,Expr.inst_lift_self]
  | _ => rfl

def second (f : Expr → Expr) : ConstInfo → ConstInfo
  | .recInfo n u A names p i m k (a::b::cs) flag risk =>
    .recInfo n u A names p i m k (a::{b with rhs := f b.rhs}::cs) flag risk
  | ci => ci

def edit (f : Expr → Expr) (r : Request) :=
  {r with recs := r.recs.map (second f)}

def forged := edit corrupt largeNat
def submitted := corrupt natRecSuccEq.rhs

theorem restored : edit contract forged = largeNat := by
  have same (ci : ConstInfo) : second contract (second corrupt ci) = ci := by
    cases ci with
    | recInfo n u A names p i m k rules flag risk =>
      rcases rules with _|⟨a,_|⟨b,cs⟩⟩ <;> simp [second,hidden]
    | _ => rfl
  change { largeNat with recs := (largeNat.recs.map (second corrupt)).map (second contract) } = _
  rw [List.map_map,show second contract ∘ second corrupt = id from funext same,List.map_id]

theorem actual_row :
    forged.recs = [second corrupt natRecInfo] ∧
    stored (second corrupt natRecInfo) =
      [⟨natZeroName,0,natRecZeroEq.rhs⟩,⟨natSuccName,1,submitted⟩] :=
  ⟨rfl,rfl⟩

theorem weak_tests :
    submitted.ClosedN 0 ∧ submitted.LevelWF 1 ∧
    Recursors.shared 3 natRecType submitted = true ∧
    Recursors.selected 4 submitted = some 1 ∧
    Recursors.fullCall 3 1 natRecType submitted = true := by decide +kernel

theorem separates :
    accepts (edit contract forged) = true ∧ forged.agrees .v438 = false ∧ accepts forged = false := by
  rw [restored,natural]
  decide +kernel

/-- The temporary signature includes the altered recursor itself.
Its new equation has not been installed. -/
def trial := Theory.empty.append forged.records

private theorem different {c : Name} (denied : nameEqB c missing = false) : c ≠ missing := by
  intro eq
  have same := nameEqB_iff.mpr eq
  rw [denied] at same
  contradiction

private theorem lookup {c : Name} {ci : ConstInfo}
    (hit : trial.visible.lookup c = some ci) :
    ci.type.ClosedN 0 ∧ ci.deltaValue? = none ∧ c ≠ missing ∧
      ci.type.NamesIn (· ≠ missing) := by
  change (trial.env.lookup c).map ConstInfo.hideProof = some ci at hit
  obtain ⟨raw,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  change (forged.records.foldl Env.extend Env.empty).lookup c = some raw at found
  rcases Env.lookup_foldl_extend found with ⟨mem,rfl⟩ | absent
  · change raw ∈ [natInductInfo,natZeroInfo,natSuccInfo,second corrupt natRecInfo] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact ⟨by decide +kernel,rfl,different (by decide +kernel),trivial⟩
    · exact ⟨by decide +kernel,rfl,different (by decide +kernel),different (c := natName) (by decide +kernel)⟩
    · refine ⟨by decide +kernel,rfl,different (by decide +kernel),?_⟩
      have diff := different (c := natName) (by decide +kernel)
      exact ⟨diff,diff⟩
    · refine ⟨by decide +kernel,rfl,different (by decide +kernel),?_⟩
      change natRecType.NamesIn (· ≠ missing)
      have N := different (c := natName) (by decide +kernel)
      have Z := different (c := natZeroName) (by decide +kernel)
      have S := different (c := natSuccName) (by decide +kernel)
      simp only [natRecType,Expr.NamesIn]
      exact ⟨⟨N,trivial⟩,⟨trivial,Z⟩,⟨N,⟨trivial,trivial⟩,trivial,S,trivial⟩,
        N,trivial,trivial⟩
  · cases absent

private theorem closed : EnvClosed trial.visible trial.equations where
  type_closed hit := (lookup hit).1
  value_closed hit value := by rw [(lookup hit).2.1] at value; contradiction
  eqn_closed := by rintro _ ⟨_,bad,_⟩; cases bad

private theorem names : NameSources (· ≠ missing) trial.visible trial.equations .safe where
  constant hit _ := (lookup hit).2.2
  value hit _ value := by rw [(lookup hit).2.1] at value; contradiction
  equation := by rintro _ ⟨_,bad,_⟩; cases bad

/-- No type can be assigned to this row, despite agreement after
contraction and the other successful observations. -/
theorem impossible (T : Expr) : ¬ Derives trial 1 .safe [] submitted submitted T := by
  intro h
  have known := (h.forget (fun _ => closed)).namesIn names trivial
  have absent : missing ≠ missing := known.1.2.2.2.2.2.2
  exact absent rfl

end Controls

end Mettapedia.Languages.Lean.Spec.RecursorReadback
