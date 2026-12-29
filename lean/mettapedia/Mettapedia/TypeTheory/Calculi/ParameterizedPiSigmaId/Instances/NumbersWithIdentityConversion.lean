module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ClosedIdentity
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Algorithmic.NeutralArguments
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Algorithmic.Decidability
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableNumbersWithIdentity
import all Init.Prelude

/-!
# Conversion for natural recursion and based identity elimination together

The levels of natural recursion, the path carrier, and the path motive
are independent. Completeness is for derivations, not a fuel bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.NumbersWithIdentity

variable (l : Levels)

theorem algorithmicConstants : SemanticConstants (algorithmicSetting (setting l)) :=
  constantsAt l (algorithmicSetting_laws (S := setting l)
    (laws l) (constants l) (roots l) (heads l) (algebra l))

theorem complete : AlgorithmicComplete (rules l) roles :=
  AlgorithmicComplete.ofSemantic (S := setting l) (laws l) (constants l)
    (roots l) (heads l) (algebra l) (algorithmicConstants l)


variable {n : Nat} {Γ : Ctx Tower.Head n} {t s T : Tm Tower.Head n}

theorem algorithm_iff (wf : CtxFormed (rules l) Γ)
    (left : Typed (rules l) Γ t T) (right : Typed (rules l) Γ s T) :
    Algorithm (rules l) (.compare Γ t s T) ↔ Equal (rules l) Γ t s T :=
  algorithm_iff_equal (S := setting l) (facts l) (roots l) (heads l) (algebra l)
    (complete l) wf left right

theorem decideHeads (u v : Tower.Head) :
    HeadSame (rules l) u v ∨ ¬ HeadSame (rules l) u v := by
  exact Decidable.em (u = v ∨ Tower.HeadEq u v)

theorem decided (wf : CtxFormed (rules l) Γ)
    (left : Typed (rules l) Γ t T) (right : Typed (rules l) Γ s T) :
    Equal (rules l) Γ t s T ∨ ¬ Equal (rules l) Γ t s T :=
  Equal.decide (S := setting l) (facts l) (roots l) (heads l) (algebra l)
    (decideHeads l) (complete l) wf left right


theorem no_rigid : ClosedIdentity.NoRigid (rules l) roles := by
  intro c D known rigid
  change (if c = J then some _ else TowerNumbersModel.constantType _ _) = _ at known
  unfold roles at rigid
  split at rigid
  · contradiction
  · rename_i h
    rw [ite_eq_right h] at known
    unfold TowerNumbersModel.roles at rigid
    unfold TowerNumbersModel.constantType at known
    split_ifs at rigid
    split_ifs at known


open TowerNumbersModel (num zero succ numRec)

theorem identity_iff {A a b : Tm Tower.Head 0} :
    (∃ p, Typed (rules l) .nil p (.id A a b)) ↔ Equal (rules l) .nil a b A :=
  ClosedIdentity.inhabited_iff (S := setting l) (laws l) (constants l) (no_rigid l)

theorem identity_decided {A a b : Tm Tower.Head 0}
    (ta : Typed (rules l) .nil a A) (tb : Typed (rules l) .nil b A) :
    (∃ p, Typed (rules l) .nil p (.id A a b)) ∨ ¬∃ p, Typed (rules l) .nil p (.id A a b) := by
  rw [identity_iff]
  exact decided l .nil ta tb

theorem zero_ne_succ {p k : Tm Tower.Head 0} :
    ¬ Typed (rules l) .nil p (.id (.const num) (.const zero) (.app (.const succ) k)) := by
  intro t
  have wrong := (identity_iff l).mp ⟨p,t⟩
  exact Equal.ctor_discrimination (S := setting l) (laws l) (constants l) .nil
    (T := num) (ctors := TowerNumbersModel.ctors) numbers_role
    TowerNumbersModel.mem_zero TowerNumbersModel.mem_succ
    TowerNumbersModel.zero_ne_succ (as := []) (bs := [k]) wrong


namespace Examples

abbrev N : Tm Tower.Head n := .const num
abbrev Z : Tm Tower.Head n := .const zero
abbrev O : Tm Tower.Head n := .app (.const succ) Z
abbrev emptyId : Tm Tower.Head n := .id N Z O

theorem numeral_type : Typed (rules l) Γ N (.head TowerNumbersModel.u) :=
  TowerNumbersModel.num_typed LevelTower.HeadTyping.sort LevelTower.IsUniverse.sort
    ((numbers l).constantType (TowerNumbersModel.declaredNum l.number))

theorem zero_intro : Typed (rules l) Γ Z N :=
  .const ((numbers l).constantType (TowerNumbersModel.declaredZero l.number))
    (numeral_type l) (.sort _)

theorem one_intro : Typed (rules l) Γ O N :=
  .appElim (.const ((numbers l).constantType (TowerNumbersModel.declaredSucc l.number))
    (.piForm (numeral_type l) (.sort _) (numeral_type l) (.sort _) (.sorts _ _))
    (.sort _)) (zero_intro l)

theorem empty_formed : Typed (rules l) Γ emptyId (.head TowerNumbersModel.u) :=
  .idForm (numeral_type l) (.sort _) (zero_intro l) (one_intro l)

theorem consistency {p : Tm Tower.Head 0} (k : UniverseLevel.LevelExpr Nat) :
    ¬ Typed (rules l) .nil p (.pi (.head (.sort k)) (.var 0)) := by
  intro t
  have emptyAt : Typed (rules l) .nil emptyId (.head (.sort k)) :=
    .cumul (empty_formed l) (fun _ => Nat.zero_le _)
  exact zero_ne_succ l (p := .app p emptyId) (k := Z) (.appElim t emptyAt)

/-- In an open context even two witnesses of the same identity can
remain distinguishable: the names are distinct neutral heads. -/
theorem two_paths :
    let A : Tm Tower.Head 2 := .id N Z Z
    let Δ : Ctx Tower.Head 2 := .snoc (.snoc .nil (.id N Z Z)) (.id N Z Z)
    CtxFormed (rules l) Δ ∧ Typed (rules l) Δ (.var 1) A ∧ Typed (rules l) Δ (.var 0) A ∧
      ¬ Equal (rules l) Δ (.var 1) (.var 0) A := by
  have level : ∀ {i} {Θ : Ctx Tower.Head i}, IsType (rules l) Θ (.id N Z Z) :=
    ⟨_,.sort _,.idForm (numeral_type l) (.sort _) (zero_intro l) (zero_intro l)⟩
  let Δ : Ctx Tower.Head 2 := .snoc (.snoc .nil (.id N Z Z)) (.id N Z Z)
  have wf : CtxFormed (rules l) Δ := .snoc (.snoc .nil level) level
  exact ⟨wf,.var 1,.var 0, not_equal_of_neutral_heads (S := setting l)
    (complete l) wf (.var 1) (.var 0) (fun bad => absurd (Tm.var.inj bad) (by decide))⟩


abbrev fold (P z step a : Tm Tower.Head n) :=
  appSpine (.const numRec) [P,z,step,a]

theorem blocked (P z step : Tm Tower.Head n) (i : Fin n) :
    Neutral roles (fold P z step (.var i)) :=
  Neutral.stuck_single (before := [P,z,step]) (after := []) recursion_role rfl (.var i)

/-- The two step methods are variables. A comparison may introduce
new variables, but cannot merge the original two. -/
theorem step_matters (wf : CtxFormed (rules l) Γ)
    (P z : Tm Tower.Head n) (i j k : Fin n) (distinct : i ≠ j) :
    ¬ Equal (rules l) Γ (fold P z (.var i) (.var k)) (fold P z (.var j) (.var k)) T := by
  intro eq
  obtain ⟨_,m,Δ,ρ,D,U,good,_,inj,_,_,proof⟩ :=
    NeutralArguments.neutral_inputs (S := setting l)
      (facts l) (roots l) (heads l) (algebra l) (complete l)
      wf (blocked _ _ _ k) (blocked _ _ _ k) eq
  have all := NeutralArguments.arguments proof
  simp only [List.map_cons,List.map_nil,rename] at all
  cases all with
  | cons _ rest => cases rest with
    | cons _ later => cases later with
      | cons atStep _ =>
        obtain ⟨A,same⟩ := atStep
        exact not_equal_of_neutral_heads (S := setting l) (complete l) good
          (.var (ρ i)) (.var (ρ j)) (fun bad => distinct (inj (Tm.var.inj bad))) same


theorem unused_step (wf : CtxFormed (rules l) Γ) {P z f g : Tm Tower.Head n}
    (a : Typed (rules l) Γ (fold P z f Z) T) (b : Typed (rules l) Γ (fold P z g Z) T) :
    Equal (rules l) Γ (fold P z f Z) (fold P z g Z) T := by
  have fire (method : Tm Tower.Head n) : Reduces (rules l) (fold P z method Z) z :=
    Relation.ReflTransGen.single (.root (.inl
      ⟨P,[z,method],0,zero,[],[],z,rfl,rfl,rfl,rfl,rfl,rfl⟩))
  exact .trans (preservation l wf (fire f) a).2 (.symm (preservation l wf (fire g) b).2)

def levels0 : Levels := ⟨.const 0,.const 0,.const 0⟩
def method : Tm Tower.Head n := .pi N (.pi N N)
def desk : Ctx Tower.Head 3 := .snoc (.snoc (.snoc .nil method) method) N

theorem desk_formed : CtxFormed (rules levels0) desk := by
  have M : ∀ {i} {Θ : Ctx Tower.Head i}, IsType (rules levels0) Θ method :=
    ⟨_, .sort _, .piForm (numeral_type levels0) (.sort _)
      (.piForm (numeral_type levels0) (.sort _) (numeral_type levels0) (.sort _) (.sorts _ _))
        (.sort _) (.sorts _ _)⟩
  exact .snoc (.snoc (.snoc .nil M) M) ⟨_, .sort _,numeral_type levels0⟩

private theorem checked {a : Tm Tower.Head 3} (h : ExecutableChecking.accepts
    (setting levels0).R (ExecutableNumbersWithIdentity.choices levels0)
      (ExecutableNumbersWithIdentity.reducer levels0) 48 desk a N) :
    Typed (rules levels0) desk a N :=
  ExecutableChecking.accepts_sound (S := setting levels0)
    (facts _) (roots _) (heads _) (algebra _) (formed _)
    (ExecutableNumbersWithIdentity.choices levels0)
    (ExecutableNumbersWithIdentity.reducer levels0) h


def use (i : Fin 3) (a : Tm Tower.Head 3) := fold (.lam N) Z (.var i) a

/-- The same two methods, same motive and same context. Only the
scrutinee changes. All four calls check independently. -/
theorem wait_and_fire :
    Typed (rules levels0) desk (use 2 (.var 0)) N ∧
    Typed (rules levels0) desk (use 1 (.var 0)) N ∧
    ¬ Equal (rules levels0) desk (use 2 (.var 0)) (use 1 (.var 0)) N ∧
    Equal (rules levels0) desk (use 2 Z) (use 1 Z) N := by
  refine ⟨checked (by decide +kernel),checked (by decide +kernel),?_,?_⟩
  · exact step_matters levels0 desk_formed (.lam N) Z 2 1 0 (by decide)
  · exact unused_step levels0 desk_formed
      (f := .var 2) (g := .var 1) (P := .lam N) (z := Z)
      (checked (by decide +kernel)) (checked (by decide +kernel))


def inspect (p : Tm Tower.Head n) :=
  appSpine (.const J) [N,Z,.lam (.lam N),Z,Z,p]

theorem inspect_neutral (i : Fin n) : Neutral roles (inspect (.var i)) :=
  Neutral.stuck_single (before := [N,Z,.lam (.lam N),Z,Z]) (after := [])
    identity_role rfl (.var i)

theorem path_matters (wf : CtxFormed (rules l) Γ) (i j : Fin n) (distinct : i ≠ j) :
    ¬ Equal (rules l) Γ (inspect (.var i)) (inspect (.var j)) T := by
  intro eq
  obtain ⟨_,m,Δ,ρ,D,U,good,_,inj,_,_,proof⟩ :=
    NeutralArguments.neutral_inputs (S := setting l)
      (facts l) (roots l) (heads l) (algebra l) (complete l)
      wf (inspect_neutral i) (inspect_neutral j) eq
  have all := NeutralArguments.arguments proof
  simp only [List.map_cons,List.map_nil,rename,List.forall₂_cons] at all
  obtain ⟨_,_,_,_,_,⟨_,same⟩,_⟩ := all
  exact not_equal_of_neutral_heads (S := setting l) (complete l) good
    (.var (ρ i)) (.var (ρ j)) (fun bad => distinct (inj (Tm.var.inj bad))) same


def witnesses : Ctx Tower.Head 2 := .snoc (.snoc .nil (.id N Z Z)) (.id N Z Z)

theorem two_inspections :
    Typed (rules levels0) witnesses (inspect (.var 1)) N ∧
    Typed (rules levels0) witnesses (inspect (.var 0)) N ∧
    ¬ Equal (rules levels0) witnesses (inspect (.var 1)) (inspect (.var 0)) N := by
  have ctx : CtxFormed (rules levels0) witnesses := (two_paths levels0).1
  refine ⟨?_,?_,path_matters levels0 ctx 1 0 (by decide)⟩ <;>
    apply ExecutableChecking.accepts_sound (S := setting levels0)
      (facts _) (roots _) (heads _) (algebra _) (formed _)
      (ExecutableNumbersWithIdentity.choices levels0)
      (ExecutableNumbersWithIdentity.reducer levels0) (fuel := 48) <;>
    decide +kernel

end Examples

namespace Arithmetic

open Examples (N Z fold)

/-- Natural literals and addition in an arbitrary context. The first
argument is inspected, so an open sum can block on that argument. -/
def literal : Nat → Tm Tower.Head n
  | 0 => Z
  | k+1 => .app (.const succ) (literal k)

def increment : Tm Tower.Head n := .lam (.lam (.app (.const succ) (.var 0)))

def plus (a b : Tm Tower.Head n) := fold (.lam N) b increment a

theorem literal_typed (k : Nat) : Typed (rules l) Γ (literal k) N := by
  induction k with
  | zero => exact Examples.zero_intro l
  | succ k ih =>
    exact .appElim (.const ((numbers l).constantType (TowerNumbersModel.declaredSucc l.number))
      (.piForm (Examples.numeral_type l) (.sort _) (Examples.numeral_type l) (.sort _)
        (.sorts _ _)) (.sort _)) ih

/-- A constant natural motive can be used at every recursor level.
After applying it, four beta steps expose the ordinary fold type. -/
theorem plus_template :
    Typed (rules l) .nil (.app (.const numRec) (.lam N))
      (.pi N (.pi (.pi N (.pi N N)) (.pi N N))) := by
  have motive : Typed (rules l) .nil (.lam N) (.pi N (.head (.sort l.number))) :=
    .lamIntro (.piForm (Examples.numeral_type l) (.sort _)
      (.headType (.sort _)) (.sort _) (.sorts _ _)) (.sort _)
      (.cumul (Examples.numeral_type l) (fun _ => Nat.zero_le _))
  have recursor : Typed (rules l) .nil (.const numRec)
      (.pi (.pi N (.head (.sort l.number)))
        (.pi (.app (.var 0) Z)
          (.pi (.pi N (.pi (.app (.var 2) (.var 0))
                            (.app (.var 3) (.app (.const succ) (.var 1)))))
               (.pi N (.app (.var 3) (.var 0)))))) :=
    (natural l).toRecursor.rec_typing
  have given := Derivable.appElim recursor motive
  obtain ⟨_,u,formedType⟩ := Typed.isType (S := setting l) given .nil
  refine .conv given (preservation l .nil ?_ formedType).2 u
  refine .head (.congPiDom (.betaPi _ _)) ?_
  refine .head (.congPiCod (.congPiDom (.congPiCod (.congPiDom (.betaPi _ _))))) ?_
  refine .head (.congPiCod (.congPiDom (.congPiCod (.congPiCod (.betaPi _ _))))) ?_
  exact .single (.congPiCod (.congPiCod (.congPiCod (.betaPi _ _))))

theorem plus_typed {a b : Tm Tower.Head n} (left : Typed (rules l) Γ a N)
    (right : Typed (rules l) Γ b N) :
    Typed (rules l) Γ (plus a b) N := by
  have empty : SubstMor (rules l) .nil Γ (fun i => i.elim0) := fun i => i.elim0
  have foldType : Typed (rules l) Γ (.app (.const numRec) (.lam N))
      (.pi N (.pi (.pi N (.pi N N)) (.pi N N))) := (plus_template l).substitute empty
  have curve {m : Nat} {Δ : Ctx Tower.Head m} :
      Typed (rules l) Δ (.pi N N) (.head (.sort (.max (.const 0) (.const 0)))) :=
    .piForm (Examples.numeral_type l) (.sort _) (Examples.numeral_type l) (.sort _) (.sorts _ _)
  have step : Typed (rules l) Γ increment (.pi N (.pi N N)) :=
    .lamIntro (.piForm (Examples.numeral_type l) (.sort _) curve (.sort _) (.sorts _ _))
      (.sort _) (.lamIntro curve (.sort _)
        (.appElim (.const ((numbers l).constantType (TowerNumbersModel.declaredSucc l.number))
          curve (.sort _)) (.var 0)))
  exact .appElim (.appElim (.appElim foldType right) step) left

theorem plus_zero (b : Tm Tower.Head n) :
    Reduces (rules l) (plus Z b) b :=
  .single (.root (.inl ⟨.lam N, [b, increment], 0, zero, [], [], b,
    rfl, rfl, rfl, rfl, rfl, rfl⟩))

theorem plus_succ (a b : Tm Tower.Head n) :
    Reduces (rules l) (plus (.app (.const succ) a) b) (.app (.const succ) (plus a b)) := by
  have fire : Reduces (rules l) (plus (.app (.const succ) a) b)
      (.app (.app increment a) (plus a b)) :=
    .single (.root (.inl ⟨.lam N, [b, increment], 1, succ, [.recursive], [a], increment,
      rfl, rfl, rfl, rfl, rfl, rfl⟩))
  refine fire.trans (.head (.congAppFun (.betaPi _ _)) ?_)
  exact .single (.betaPi _ _)

theorem sum (a b : Nat) :
    Reduces (rules l) (plus (literal a) (literal b) : Tm Tower.Head n) (literal (a+b)) := by
  induction a with
  | zero => rw [Nat.zero_add]; exact plus_zero l _
  | succ a ih =>
    rw [Nat.succ_add, literal, literal]
    exact (plus_succ l _ _).trans (ih.lift (fun t => Tm.app (.const succ) t)
      (fun _ _ h => StepCore.congAppArg h))

theorem literal_injective {a b : Nat}
    (e : Equal (rules l) .nil (literal a) (literal b) N) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => exact (zero_ne_succ l (k := literal b) ((identity_iff l).mpr e).choose_spec).elim
  | succ a ih =>
    cases b with
    | zero => exact (zero_ne_succ l (k := literal a) ((identity_iff l).mpr (.symm e)).choose_spec).elim
    | succ b =>
      obtain ⟨_, _, fields⟩ := Equal.ctor_injective (S := setting l)
        (laws l) (constants l) .nil (T := num) (ctors := TowerNumbersModel.ctors)
        numbers_role TowerNumbersModel.mem_succ
        TowerNumbersModel.mem_succ (as := [literal a]) (bs := [literal b]) e
      cases fields with
      | cons h _ => exact congrArg Nat.succ (ih h)

/-- On closed sums the comparison algorithm and existence of an identity
proof both decide the arithmetic equality. -/
theorem sum_iff (a b c : Nat) :
    let t : Tm Tower.Head 0 := plus (literal a) (literal b)
    (Algorithm (rules l) (.compare .nil t (literal c) N) ↔ a+b = c) ∧
      ((∃ p, Typed (rules l) .nil p (.id N t (literal c))) ↔ a+b = c) := by
  intro t
  have typed : Typed (rules l) .nil t N :=
    plus_typed l (literal_typed _ a) (literal_typed _ b)
  have same := (preservation l .nil (sum l a b) typed).2
  rw [algorithm_iff l .nil typed (literal_typed _ c), identity_iff]
  have criterion : Equal (rules l) .nil t (literal c) N ↔ a+b = c :=
    ⟨fun h => literal_injective l (.trans (.symm same) h), fun h => h ▸ same⟩
  exact ⟨criterion, criterion⟩

end Arithmetic

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.NumbersWithIdentity
