module

public import Mettapedia.CategoryTheory.RepresentativeSubstitution
public import Mettapedia.Languages.MeTTa.PrimeComparisons.NativeResultConversion

/-!
# Substitution choices for a native data interface

A port may expose either a typed variable or a literal wire. Plain
substitution must preserve this presentation. Substitution followed by
checked conversion may land anywhere in the represented classes. The
two requirements differ even for one typed projection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.NativeDataRepresentatives

open _root_.CategoryTheory Opposite
open Mettapedia.CategoryTheory.RepresentativeSubstitution
open Mettapedia.CategoryTheory.OccurrenceGraphs
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment DeclarationBased
open Presentation FormationSensitiveContextual ScopedComputation
open NativeWireData NativeWireRelatorReflection
open NativeResultTrinity (C Logic)
open NativeResultConversion (regular collapseMeaning)
open ReviewPresheaf (source closed fill byProjection)

variable {Γ Δ : C} {n : ℕ}

inductive Form : Tower.Tm n → Prop where
  | variableAt (i : Fin n) : Form (.var i)
  | literal (x : Wire) : Form (encode x)

open NativeRelatorConversionParallel

theorem Form.rigid {x y : Tower.Tm n} (fx : Form x) (steps : ParStar x y) : y = x := by
  cases fx with
  | literal x => exact reduced_literal x steps
  | variableAt i =>
    induction steps with
    | refl => rfl
    | tail _ step ih => rw [ih] at step; cases step; rfl

theorem Form.unique {x y : Tower.Tm n} (fx : Form x) (fy : Form y)
    (conv : Conv common.rules.headEq x y common.rules.computation) : x = y := by
  obtain ⟨_, hx, hy⟩ := conversion_join
    ((OpaqueRelatorExtension.conversion_iff HOLNativeRelatorCompatibility.opacity).mp conv)
  exact (fx.rigid hx).symm.trans (fy.rigid hy)

def Chosen (Γ : C) (a : Answers Γ) : Prop :=
  a.type = dataType ∧ ∃ x, Form x ∧ a.rows = [x]

def give (Γ : C) (x : Tower.Tm Γ.arity)
    (ok : FormationSensitive.Typing common.rules Γ.raw x dataType) :
    Answers Γ := ⟨dataType,[x],by simp,fun _ h => List.mem_singleton.mp h ▸ ok⟩

theorem singleton_cover (x y : Tower.Tm Γ.arity) :
    Answers.Covered Γ (graph [(dataType,x)]) (graph [(dataType,y)]) ↔
      Conv common.rules.headEq x y common.rules.computation := by
  constructor
  · intro test
    obtain ⟨p,h,rel⟩ := test 0 (dataType,x) rfl
    change some (dataType,y) = some p at h
    obtain rfl := Option.some.inj h
    exact rel.2
  · rintro rel (_|i) p mem
    · change some (dataType,x) = some p at mem
      obtain rfl := Option.some.inj mem
      exact ⟨(dataType,y),rfl,.refl _,rel⟩
    · change [(dataType,x)][i+1]? = some p at mem
      simp at mem

theorem same_iff (a b : Answers Γ) (x y : Tower.Tm Γ.arity)
    (ax : a.type = dataType) (by' : b.type = dataType)
    (ra : a.rows = [x]) (rb : b.rows = [y]) :
    collapseMeaning.app (op Γ) a = collapseMeaning.app (op Γ) b ↔
      Conv common.rules.headEq x y common.rules.computation := by
  refine (Answers.equality_iff regular a b).trans ?_
  simp only [Answers.entries,ax,by',ra,rb,List.map_singleton,singleton_cover]
  exact ⟨And.left,fun h => ⟨h,h.symm⟩⟩

def ports : Chart collapseMeaning where
  chosen Γ := {a | Chosen Γ a}
  faithful Γ := by
    rintro a ⟨ax,x,hx,ra⟩ b ⟨by',y,hy,rb⟩ eq
    have same := hx.unique hy ((same_iff a b x y ax by' ra rb).mp eq)
    exact Answers.ext (ax.trans by'.symm) (by rw [ra,rb,same])

def Data (Γ : C) (x : Tower.Tm Γ.arity) :=
  FormationSensitive.Typing common.rules Γ.raw x dataType

def Already (f : Δ ⟶ Γ) :=
  ∀ i, Data Γ (.var i) → Form (f.substitution i)

def CanRepair (f : Δ ⟶ Γ) :=
  ∀ i, Data Γ (.var i) → ∃ y, Data Δ y ∧ Form y ∧
    Conv common.rules.headEq (f.substitution i) y common.rules.computation

theorem chosen_data {a : Answers Γ} {x : Tower.Tm Γ.arity}
    (type : a.type = dataType) (rows : a.rows = [x]) : Data Γ x :=
  by unfold Data; rw [← type]; exact a.typed x (by rw [rows]; simp)

theorem strict_iff (f : Δ ⟶ Γ) : ports.Strict f ↔ Already f := by
  constructor
  · intro test i typed
    have result : Chosen Δ ((give Γ (.var i) typed).reindex f) :=
      test (show Chosen Γ (give Γ (.var i) typed) from ⟨rfl,_,.variableAt i,rfl⟩)
    obtain ⟨_,x,h,e⟩ := result
    change Form (subst f.substitution (.var i))
    rw [(List.cons.inj e).1]
    exact h
  · rintro pass a ⟨type,x,h,rows⟩
    change Chosen Δ (Answers.reindex a f)
    have closed : Form (subst f.substitution x) := by
      cases h with
      | variableAt i => exact pass i (chosen_data type rows)
      | literal x => rw [subst_encode]; exact .literal x
    refine ⟨?_,_,closed,?_⟩
    · exact congrArg (subst f.substitution) type
    · simp [Answers.reindex,rows]

theorem reindexed (f : Δ ⟶ Γ) (a : Answers Γ) (x : Tower.Tm Γ.arity)
    (type : a.type = dataType) (rows : a.rows = [x]) :
    (a.reindex f).type = dataType ∧ (a.reindex f).rows = [subst f.substitution x] :=
  ⟨congrArg (subst f.substitution) type,by simp [Answers.reindex,rows]⟩

theorem allowed_iff (f : Δ ⟶ Γ) : ports.Allowed f ↔ CanRepair f := by
  constructor
  · intro test i typed
    let a : Answers Γ := give Γ (.var i) typed
    let x : ports.Raw Γ := ⟨a,rfl,_,.variableAt i,rfl⟩
    let y := ports.repair f test x
    obtain ⟨T, t, form, rows⟩ := y.property
    have same := ports.correct f test x
    exact ⟨t, chosen_data T rows, form, (same_iff (a.reindex f) y.val
      (f.substitution i) t rfl T rfl rows).mp same.symm⟩
  · rintro pass _ ⟨a,⟨ty,x,h,rows⟩,rfl⟩
    have target : ∃ t, Data Δ t ∧ Form t ∧
        Conv common.rules.headEq (subst f.substitution x) t common.rules.computation := by
      cases h with
      | variableAt i => exact pass i (chosen_data ty rows)
      | literal val =>
        rw [subst_encode]
        exact ⟨encode val,HOLNativeRelatorCompatibility.wire_typing (encode_typing _ _),
          .literal val,.refl _⟩
    obtain ⟨t,ok,form,eq⟩ := target
    obtain ⟨T,rs⟩ := reindexed f a x ty rows
    refine ⟨give Δ t ok,⟨rfl,t,form,rfl⟩,?_⟩
    refine Eq.trans ?_ (NatTrans.naturality_apply collapseMeaning f.op a)
    exact (same_iff (give Δ t ok) (a.reindex f) t _ rfl T rfl rs).mpr eq.symm

theorem closed_iff (f : closed ⟶ Γ) :
    ports.Allowed f ↔
      ∀ i, Data Γ (.var i) → ∃ a, (read (f.substitution i) a).isSome = true := by
  rw [allowed_iff]
  constructor
  · intro test i hi
    obtain ⟨y,_,form,conv⟩ := test i hi
    cases form with
    | variableAt j => exact Fin.elim0 j
    | literal x =>
      obtain ⟨a,ok⟩ := (read_iff _ _).mpr
        ((OpaqueRelatorExtension.conversion_iff HOLNativeRelatorCompatibility.opacity).mp conv)
      exact ⟨a,by rw [ok]; rfl⟩
  · intro test i hi
    obtain ⟨a,ok⟩ := test i hi
    obtain ⟨x,h⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨encode x,HOLNativeRelatorCompatibility.wire_typing (encode_typing _ _),
      .literal _, (OpaqueRelatorExtension.conversion_iff HOLNativeRelatorCompatibility.opacity).mpr
        (read_sound h)⟩

theorem literal_strict (x : Wire) : ports.Strict (fill x) := by
  apply (strict_iff _).mpr
  intro i
  exact Fin.cases (fun _ => Form.literal x) (fun j => Fin.elim0 j) i

theorem projection_allowed (x : Wire) : ports.Allowed (byProjection x) := by
  apply (closed_iff _).mpr
  intro i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  intro _
  obtain ⟨a,h⟩ := CertifiedReview.projecting_certificate x
  exact ⟨a,by rw [h]; rfl⟩

theorem projection_not_strict (x : Wire) : ¬ports.Strict (byProjection x) := by
  intro h
  have candidate := (strict_iff _).mp h 0 (.var 0)
  change Form (.snd (HOLNativeRelatorCompatibility.mixedPayload x) : Tower.Tm 0) at candidate
  have decodes {t : Tower.Tm 0} (f : Form t) : (decode t).isSome = true := by
    cases f with
    | variableAt i => exact Fin.elim0 i
    | literal a => rw [decode_encode]; rfl
  have contradiction := decodes candidate
  simp [decode] at contradiction

def head (x : ports.Raw Γ) := x.val.rows.head x.val.live

theorem single (x : ports.Raw Γ) : x.val.rows = [head x] := by
  obtain ⟨_,y,_,rows⟩ := x.property
  have h : head x = y := by unfold head; simp [rows]
  exact rows.trans (congrArg (fun z => [z]) h.symm)

def variablePort (Γ : C) (i : Fin Γ.arity) (h : Data Γ (.var i)) : ports.Raw Γ :=
  ⟨give Γ _ h,rfl,_,.variableAt i,rfl⟩

def literalPort (x : Wire) : ports.Raw closed :=
  ⟨NativeResultConversion.literal x,rfl,_,.literal x,rfl⟩

def execute (f : closed ⟶ Γ) (x : ports.Raw Γ) (a : Claim 0) : Option (ports.Raw closed) :=
  (read (subst f.substitution (head x)) a).map literalPort

theorem repaired_conv (f : Δ ⟶ Γ) (ok : ports.Allowed f) (x : ports.Raw Γ) :
    Conv common.rules.headEq (subst f.substitution (head x))
      (head (ports.repair f ok x)) common.rules.computation := by
  have atEntry := reindexed f x.val (head x) x.property.1 (single x)
  exact (same_iff _ _ _ _ atEntry.1 (ports.repair f ok x).property.1 atEntry.2
    (single _)).mp (ports.correct f ok x).symm

theorem literal_of_closed (y : ports.Raw closed) : ∃ t, y = literalPort t := by
  obtain ⟨ty,z,h,rows⟩ := y.property
  cases h with
  | variableAt i => exact Fin.elim0 i
  | literal a => exact ⟨a,Subtype.ext (Answers.ext ty rows)⟩

/-- At a closed destination a supplied finite certificate realizes
exactly the repaired semantic action. There is no search premise. -/
theorem execute_iff (f : closed ⟶ Γ) (ok : ports.Allowed f) (x : ports.Raw Γ)
    (y : ports.Raw closed) :
    (∃ a, execute f x a = some y) ↔ ports.repair f ok x = y := by
  obtain ⟨t,eq⟩ := literal_of_closed (ports.repair f ok x)
  have conv := repaired_conv f ok x
  rw [eq] at conv
  obtain ⟨b,hb⟩ := (read_iff (subst f.substitution (head x)) t).mpr
    ((OpaqueRelatorExtension.conversion_iff HOLNativeRelatorCompatibility.opacity).mp conv)
  rw [eq]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp ha
    exact congrArg literalPort (same_wire (.refl _) hb hz)
  · rintro rfl
    exact ⟨b,Option.map_eq_some_iff.mpr ⟨t,hb,rfl⟩⟩

abbrev openPort := variablePort source 0 (.var 0)

def projectionProof (x : Wire) : Claim 0 :=
  ⟨x,.single (.betaSigmaSnd HOLNativeRelatorCompatibility.holSequenceSingleton (encode x))⟩

theorem projection_exec (x : Wire) :
    execute (byProjection x) openPort (projectionProof x) = some (literalPort x) :=
  Option.map_eq_some_iff.mpr ⟨x, projected HOLNativeRelatorCompatibility.holSequenceSingleton x,rfl⟩

theorem projection_repaired (x : Wire) :
    ports.repair (byProjection x) (projection_allowed x) openPort = literalPort x :=
  (execute_iff ..).mp ⟨projectionProof x,projection_exec x⟩

theorem cannot_repair_terminator : ¬ports.Allowed CertifiedReview.terminator := by
  intro valid
  obtain ⟨a,h⟩ := (closed_iff _).mp valid 0 (.var 0)
  change (read (.const nilName) a).isSome = true at h
  rw [no_nil_claim] at h
  contradiction

theorem wrong_certificate (x y : Wire) (h : x ≠ y) :
    execute (byProjection x) openPort (projectionProof y) = none := by
  have bad := wrong_literal (n := 0) HOLNativeRelatorCompatibility.holSequenceSingleton x y h (projectionProof y)
  unfold execute
  change (read (Tm.snd (HOLNativeRelatorCompatibility.mixedPayload x)) (projectionProof y)).map _ = _
  unfold NativeWireRelatorReflection.read
  split
  · rename_i valid
    unfold HOLNativeRelatorCompatibility.mixedPayload at valid
    exact (bad (by unfold NativeWireRelatorReflection.read; rw [ite_eq_left valid]; rfl)).elim
  · rfl

end Mettapedia.Languages.MeTTa.PrimeComparisons.NativeDataRepresentatives
