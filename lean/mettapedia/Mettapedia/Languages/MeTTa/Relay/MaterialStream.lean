module

public import Mettapedia.Languages.MeTTa.Relay.MaterialFormation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyAssembly
public import Mettapedia.Coalgebra.MaterialStream

/-!
# State and behavior of a declared stream

The stream declaration stores a type code, a seed and a transition.
Its material carrier remembers the choice of state object. Neither
the function of positions nor the decorated transition graph does.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.MaterialStream

open Mettapedia.TypeTheory
open Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths IndexedSource
open MaterialSets.Hypersets MaterialFormation
open Mettapedia.Coalgebra.StreamFinality

def source : InductionArticle.Article :=
  ⟨`Stream,1,.pi (.head 0) (.head 1),[
    ⟨`Unfold,.pi (.head 0) (.pi (.head 0) (.pi (.var 0)
      (.pi (.pi (.var 1) (.sigma (.var 3) (.var 3)))
        (.app (.const `Stream) (.var 3))))),[.data,.data,.data]⟩]⟩

def header : Header 1 :=
  ⟨.bind (.head 0) .endAt,fun _ => none,.sort 1⟩

def declaration : Row [] header.roles.context :=
  .bind (.plain .codes)
    (.bind (.plain (.decoded 0 rfl))
      (.bind (.each (.decoded 1 rfl)
        (.pair (.plain (.parameter 3 0 rfl)) (.plain (.decoded 3 rfl))))
        (.endAt .done)))

theorem structural : InductionArticle.verify source = true := by
  simp [InductionArticle.verify,source,InductionArticle.arity,absent,InductionArticle.checkRow,
    InductionArticle.agrees,fields,scan,terminal,full,uniform,spine,Shape.join,Shape.pointwise]

def compiled : Compiled source where
  inputs := header
  rows := fun _ => declaration
  checked := structural
  header := by
    apply written_kind.mpr
    refine ⟨Block.read_iff.mpr ⟨?_,?_⟩,rfl⟩
    · intro i j h; contradiction
    · intro i; change Fin 1 at i; fin_cases i; rfl
  recovered := by
    intro i
    apply written_roundtrip
    · change Fin 1 at i; fin_cases i; decide
    · exact fun _ => Nat.zero_lt_one
    · change Fin 1 at i
      fin_cases i; rfl
  positions := by intro i; change Fin 1 at i; fin_cases i; rfl

theorem accepted : compile source = some compiled := complete compiled

universe u

variable {A : Type u} (D : PresentedType A) (U : Catalogue.{u})

structure Machine (A : Type u) (U : Catalogue.{u}) where
  code : U.codes.carrier
  seed : (U.decode code).carrier
  step : (U.decode code).carrier → A × (U.decode code).carrier

def input : Base.{u} 1 := .plain (fun _ => ⟨A,D⟩) U

def star := PUnit.unit.{u+1}

noncomputable def model := compiled.model (input D U) star

abbrev Supply := Rows.Supplied (input D U) compiled.rows star

abbrev Body (A : Type u) (U : Catalogue.{u}) :=
  Σ key : U.codes.carrier, Σ _ : (U.decode key).carrier,
    Σ _ : ((U.decode key).carrier → Σ _ : A, (U.decode key).carrier), PUnit.{u+1}

def unpacked (m : Machine A U) : Body A U :=
  ⟨m.code,m.seed,fun x => ⟨(m.step x).1,(m.step x).2⟩,PUnit.unit⟩

def onlyTag : Case source := ⟨0,by decide⟩

noncomputable def pack (m : Machine A U) : Supply D U :=
  ⟨onlyTag,⟨unpacked U m,rfl⟩⟩

noncomputable def unpack (m : Supply D U) : Machine A U :=
  ⟨m.2.val.1,m.2.val.2.1,fun x => ((m.2.val.2.2.1 x).1,(m.2.val.2.2.1 x).2)⟩

noncomputable def assembly : Machine A U ≃ Supply D U where
  toFun := pack D U
  invFun := unpack D U
  left_inv _ := rfl
  right_inv m := by
    rcases m with ⟨j,a⟩
    change Fin 1 at j
    fin_cases j
    rfl

abbrev Member := {z // z ∈ (model D U).carrier}

noncomputable def store : Machine A U ≃ Member D U :=
  (assembly D U).trans (Rows.members (input D U) compiled.rows star)

variable {U}

def machine {U : Catalogue.{u}} : Coalgebra.{u,u} A where
  Carrier := Machine A U
  observe m := (m.step m.seed).1
  next m := {m with seed := (m.step m.seed).2}

abbrev produces (m : Machine A U) : ℕ → A := unfold (machine (U := U)) m

theorem survives_step (m : Machine A U) :
    (store D U).symm (store D U ((machine (U := U)).next m)) =
      {m with seed := (m.step m.seed).2} :=
  (store D U).symm_apply_apply _

def instanceMachine (m : Machine A U) : Coalgebra.{u,u} A where
  Carrier := (U.decode m.code).carrier
  observe s := (m.step s).1
  next s := (m.step s).2

def enter (m : Machine A U) : Hom (instanceMachine m) (machine (U := U)) where
  toFun s := {m with seed := s}
  observe_preserved _ := rfl
  next_preserved _ := rfl

theorem signal (m : Machine A U) : produces m = unfold (instanceMachine m) m.seed := by
  funext n
  induction n generalizing m with
  | zero => rfl
  | succ n ih => exact ih {m with seed := (m.step m.seed).2}

open Mettapedia.Coalgebra.StreamGSLT (advance stateGSLT)
open Mettapedia.Coalgebra.MaterialStream (graph circular graph_exact circular_exact)

theorem comparison (m n : Machine A U) :
    graph (instanceMachine m) D m.seed = graph (instanceMachine n) D n.seed ↔
      circular (machine (U := U)) D m = circular (machine (U := U)) D n := by
  erw [graph_exact (instanceMachine m) D (instanceMachine n),circular_exact]
  exact (congrArg₂ Eq (signal m) (signal n)).symm.to_iff

theorem correspondence (m : Machine A U) (x : HSet.{u}) (k : ℕ) :
    HSet.kpair (NaturalOrdinalModel.ordinal k) x ∈ graph (instanceMachine m) D m.seed ↔
      D.value ((machine (U := U)).observe (advance machine k m)) = x := by
  erw [Mettapedia.Coalgebra.MaterialStream.graph_iff,← signal,
    ← Mettapedia.Coalgebra.MaterialStream.observes]

noncomputable def constant (a : A) (n : ℕ) : Machine A Catalogue.finite :=
  ⟨⟨n+1⟩,⟨⟨0,Nat.succ_pos _⟩⟩,fun i => (a,i)⟩

theorem constant_signal (a : A) (n : ℕ) : produces (constant a n) = fun _ => a := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem different_machines (a : A) (i j : ℕ) (different : i ≠ j) :
    let m := constant a i
    let n := constant a j
    (store D Catalogue.finite m).val ≠ (store D Catalogue.finite n).val ∧
    graph (instanceMachine m) D m.seed = graph (instanceMachine n) D n.seed ∧
    circular machine D m = circular machine D n := by
  intro m n
  have same : unfold machine m = unfold machine n :=
    (constant_signal a i).trans (constant_signal a j).symm
  have read := (circular_exact machine D machine m n).mpr same
  refine ⟨?_,(comparison D m n).mpr read,read⟩
  intro equal
  have eq := (store D Catalogue.finite).injective (Subtype.ext equal)
  exact different (Nat.succ.inj (congrArg (fun x : Machine A Catalogue.finite =>
    ULift.down x.code) eq))

section Numbers

noncomputable def counter (n : ℕ) : Machine (ULift.{1} ℕ) Catalogue.successor.{0} :=
  let d := PresentedType.ordinals.{0}
  ⟨d.carrier,d.decode.symm ⟨n⟩,fun i =>
    (⟨(d.decode i).down⟩,d.decode.symm ⟨(d.decode i).down + 1⟩)⟩

theorem counter_head (n : ℕ) :
    (machine (U := Catalogue.successor.{0})).observe (counter n) = ⟨n⟩ := by
  change ULift.up (PresentedType.ordinals.{0}.decode
    (PresentedType.ordinals.decode.symm ⟨n⟩)).down = _
  rw [Equiv.apply_symm_apply]

theorem counter_next (n : ℕ) :
    (machine (U := Catalogue.successor.{0})).next (counter n) = counter (n+1) := by
  dsimp only [counter,machine]
  rw [Equiv.apply_symm_apply]

theorem after (n k : ℕ) :
    advance machine k (counter n) = counter (n+k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change advance machine k ((machine (U := Catalogue.successor.{0})).next (counter n)) = _
    rw [counter_next,ih,Nat.add_right_comm]; rfl

theorem counter_graph (n k r : ℕ) :
    let m := counter n
    HSet.kpair (NaturalOrdinalModel.ordinal k) (NaturalOrdinalModel.ordinal r) ∈
      graph (instanceMachine m) PresentedType.ordinals m.seed ↔ n+k = r := by
  intro m
  rw [correspondence]
  dsimp only [m]
  rw [after,counter_head,PresentedType.ordinals_value]
  exact NaturalOrdinalModel.ordinal_injective.eq_iff

theorem counter_circular (n : ℕ) :
    circular machine PresentedType.ordinals (counter n) = HSet.fromStream n := by
  apply Mettapedia.Coalgebra.MaterialStream.counter_value
  intro i
  erw [Mettapedia.Coalgebra.MaterialStream.observes,after,counter_head]

theorem counter_not_well_founded (n : ℕ) :
    ¬(circular machine PresentedType.ordinals (counter n)).WF := by
  erw [counter_circular]
  exact HSet.fromStream_not_wf n

theorem counter_reaches (n r : ℕ) :
    (stateGSLT machine).MultiStep (counter n) (counter r) ↔ n ≤ r := by
  erw [Mettapedia.Coalgebra.StreamGSLT.multiStep_iff_advance]
  constructor
  · rintro ⟨k,e⟩
    erw [after] at e
    have same := congrArg (fun m => (machine (U := Catalogue.successor.{0})).observe m) e
    erw [counter_head,counter_head] at same
    have := congrArg ULift.down same
    change r = n + k at this
    omega
  · intro h
    exact ⟨r-n,by erw [after,Nat.add_sub_of_le h]⟩

end Numbers

end Mettapedia.Languages.MeTTa.Relay.MaterialStream
