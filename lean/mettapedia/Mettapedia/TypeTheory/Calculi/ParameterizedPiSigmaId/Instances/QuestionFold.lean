module

import all Init.Prelude
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ComputedProducts
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableWrittenChecking

/-!
# A type-valued fold with indexed questions

At successor k the next question asks for an identity witness at k.
No constructor inspection under the new product is necessary. A
calculation that asks for all the answers can use them immediately;
a partial one retains the unevaluated fold at the remaining depth.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.QuestionFold

open ProductExposure ComputedProducts TowerNumbersModel LateArguments

variable {n m : Nat}

def numberAt : Nat → Term n
  | 0 => .const zero
  | k+1 => .app (.const succ) (numberAt k)

def witnessAt (k : Nat) : Term n :=
  .id (.const num) (numberAt k) (numberAt k)

def shape (x : Term n) : Term n :=
  .app (recursor (.lamBare (.head u)) (.const num)
    (.lamBare (.lamBare (.pi (.id (.const num) (.var (Fin.succ 0)) (.var (Fin.succ 0))) (.var (Fin.succ 0)))))) x

def remaining (k : Nat) : Term n := shape (numberAt k)

def answers : Nat → List (Term n)
  | 0 => []
  | k+1 => .refl (numberAt k) :: answers k

def requests : Nat → List (Need Tower.Head n)
  | 0 => []
  | k+1 => (.refl (numberAt k),witnessAt k) :: requests k

@[simp] theorem number_rename (ρ : Ren n m) (k) :
    ATm.rename ρ (numberAt k) = numberAt k := by
  induction k <;> simp [numberAt,ATm.rename, *]

@[simp] theorem number_subst (σ : ATm.ASub Tower.Head n m) (k) :
    ATm.subst σ (numberAt k) = numberAt k := by
  induction k <;> simp [numberAt,ATm.subst, *]

@[simp] theorem enter (x : Term n) (k) : ATm.inst0 x (remaining k) = remaining k := by
  simp only [ATm.inst0,remaining,shape,recursor,ATm.subst,number_subst]
  rfl

variable (d : ScopedPrefix.Table Tower.Head n)

@[simp] theorem raise (ρ : Ren n m) (k) :
    ATm.rename ρ (remaining k) = remaining k := by
  simp only [remaining,shape,recursor,ATm.rename,number_rename]
  rfl

private theorem skip {p q : Focus Tower.Head n}
    (k : Nat) (head : inspect p = none) (move : next plan d p = some q)
    (quiet : reads p = []) : walk plan d (k+1) p = walk plan d k q := by
  rw [walk,head]
  cases tail : walk plan d k q <;> simp [move,quiet,tail]

/-- Four applications expose the operation; its fourth operand
is the only one put in focus. -/
theorem inspect_argument (P z s a : Term n) (fs : List (Frame Tower.Head n)) (k : Nat) :
    walk plan d (k+5) (.app (recursor P z s) a,fs) =
      walk plan d k (a,.inspectedBy (recursor P z s)::fs) := by
  refine (skip d (k+4) rfl rfl rfl).trans ?_
  refine (skip d (k+3) rfl rfl rfl).trans ?_
  refine (skip d (k+2) rfl rfl rfl).trans ?_
  refine (skip d (k+1) rfl rfl rfl).trans ?_
  exact skip d k rfl (by simp [next,plan,number,recursor]) rfl

theorem select_succ (P z s a : Term n) (fs : List (Frame Tower.Head n)) (k : Nat) :
    walk plan d (k+2) (.app (.const succ) a,.inspectedBy (recursor P z s)::fs) =
      walk plan d k (.app (.app s a) (.app (recursor P z s) a),fs) := by
  refine (skip d (k+1) rfl rfl rfl).trans ?_
  exact skip d k rfl (by simp [next,plan,number,recursor]) rfl

theorem select_zero (P z s : Term n) (fs : List (Frame Tower.Head n)) (k : Nat) :
    walk plan d (k+1) (.const zero,.inspectedBy (recursor P z s)::fs) =
      walk plan d k (z,fs) := by
  exact skip d k rfl (by simp [next,plan,number,recursor]) rfl

theorem successor (k extra : Nat) :
    walk plan d (extra+12) (remaining (k+1),[]) =
      some ([],witnessAt k,remaining k) := by
  unfold remaining shape
  rw [inspect_argument d _ _ _ _ _ (extra+7), numberAt, select_succ d _ _ _ _ _ (extra+5)]
  let v : Term n := numberAt k
  let ix := ATm.inst0 (remaining k) (ATm.rename wk v)
  change some ([],ATm.id (.const num) ix ix,ATm.rename wk (remaining (n := n) k)) = _
  simp only [ix,v,ATm.inst0,number_rename,number_subst,raise,witnessAt]
  rfl

/-- Twelve inspections suffice independently of the depth of the
remaining telescope. Eleven do not expose even the first binder. -/
theorem threshold (k fuel : Nat) :
    (walk plan d fuel (remaining (k+1),[])).isSome ↔ 12 ≤ fuel := by
  constructor
  · intro yes
    by_contra insufficient
    obtain ⟨⟨is,ab⟩,done⟩ := Option.isSome_iff_exists.mp yes
    have more := (walk_move done).2 (e := d) (fun _ _ _ a => a) (11-fuel)
    rw [show fuel + (11-fuel) = 11 by omega] at more
    unfold remaining shape at more
    rw [inspect_argument d _ _ _ _ _ 6, numberAt, select_succ d _ _ _ _ _ 4] at more
    contradiction
  · intro enough
    obtain ⟨extra,h⟩ := Nat.exists_eq_add_of_le enough
    rw [h,Nat.add_comm,successor]
    rfl

theorem done (extra : Nat) :
    expose plan d (extra+12) (remaining 0) = none := by
  unfold expose remaining shape
  rw [inspect_argument d _ _ _ _ _ (extra+7), numberAt, select_zero d _ _ _ _ (extra+6)]
  have inert : next plan d (.const num,[]) = none := by simp [next,plan,number,path]
  simp [walk,inspect,inert]

/-- Every next question has the predecessor as both endpoints. -/
theorem ordered (k extra : Nat) :
    Domains (expose plan d (extra+12)) (remaining k) (answers k) (requests k)
      (remaining 0) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    refine .pi (A := witnessAt k) (B := remaining k) ?_ ?_
    · simp [expose,successor]
    · rwa [enter]

theorem final (k extra : Nat) (test : Need Tower.Head n → Bool) :
    advance (expose plan d (extra+12)) test (remaining k) (answers k) =
        (remaining 0, []) ↔ ∀ q ∈ requests k, test q = true :=
  (ordered d k extra).recheck_iff test

open NumbersWithIdentity

def levels : Levels := ⟨.const 1,.const 0,.const 1⟩

def inhabitant : Term 0 :=
  .lamBare (.app (recursor (.lamBare (shape (.var 0))) (.const zero)
    (.lamBare (.lamBare (.lamBare (.var (Fin.succ 0)))))) (.var 0))

def signature : Term 0 := .pi (.const num) (shape (.var 0))

def accepts (t T : Term 0) :=
  ExecutableWrittenChecking.accepts (setting levels)
    (facts levels) (roots levels) (heads levels) (algebra levels) (formed levels)
    (ExecutableNumbersWithIdentity.choices levels) (ExecutableNumbersWithIdentity.reducer levels)
    96 .nil t T

theorem accepted {t T} (h : accepts t T) :
    ATyped (NumbersWithIdentity.rules levels) .nil t T.erase :=
  ExecutableWrittenChecking.accepts_sound (setting levels)
    (facts levels) (roots levels) (heads levels) (algebra levels) (formed levels)
    (ExecutableNumbersWithIdentity.choices levels) (ExecutableNumbersWithIdentity.reducer levels) h

theorem inhabitant_typed :
    ATyped (NumbersWithIdentity.rules levels) .nil inhabitant signature.erase :=
  accepted (T := signature) (by decide +kernel)

abbrev theory := NumbersWithIdentity.rules levels
abbrev system := NumbersWithIdentity.setting levels

theorem numeral_typed (k : Nat) :
    ATyped theory .nil (numberAt k) (.const num) := by
  induction k with
  | zero => exact accepted (T := .const num) (t := .const zero) (by decide +kernel)
  | succ k ih =>
    have step := accepted (t := .const succ) (T := .pi (.const num) (.const num))
      (by decide +kernel)
    exact ATyped.appElim (B := .const num) step ih

theorem applied (k : Nat) :
    ATyped theory .nil (.app inhabitant (numberAt k)) (remaining k).erase := by
  have h := ATyped.appElim (A := .const num) (B := (shape (.var (0 : Fin 1))).erase)
    inhabitant_typed (numeral_typed k)
  rw [← ATm.erase_inst0] at h
  have inst : ATm.inst0 (numberAt (n := 0) k) (shape (.var 0)) = remaining k := by
    simp only [remaining,shape,recursor,ATm.inst0,ATm.subst]
    rfl
  rwa [inst] at h

theorem one {k : Nat} {f : Term 0} (typed : ATyped theory .nil f (remaining k.succ).erase) :
    ATyped theory .nil (.app f (.refl (numberAt k))) (remaining k).erase := by
  let empty : ScopedPrefix.Table Tower.Head 0 := Fin.elim0
  have red := reduces (R := theory) (σ := ids) (licensed levels) (successor empty k 0)
    (fun i => i.elim0)
  simp only [meaning,plug,subst_ids] at red
  have change := Reduces.typeEq (S := system)
    (NumbersWithIdentity.facts levels) (NumbersWithIdentity.roots levels)
    (NumbersWithIdentity.heads levels) .nil red (Typed.isType (S := system) typed.erase .nil)
  have step := ATyped.appElim (A := (witnessAt k).erase) (B := (remaining k).erase)
    (ATyped.convTypeEq typed change) (.reflIntro (numeral_typed k))
  rwa [← ATm.erase_inst0,enter] at step

private theorem base :
    theory.computation.step (remaining (n := 0) 0).erase (.const num) := by
  let s : Term 0 :=
    .lamBare (.lamBare (.pi (.id (.const num) (.var (Fin.succ 0)) (.var (Fin.succ 0)))
      (.var (Fin.succ 0))))
  exact .inl ⟨.lam (.head u),[.const num,s.erase],0,zero,[],[],.const num,
    rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem supply {k : Nat} {f : Term 0} (typed : ATyped theory .nil f (remaining k).erase) :
    ATyped theory .nil (WrittenPrefix.spine f (answers k)) (.const num) := by
  induction k generalizing f with
  | zero =>
    have red : Reduces theory (remaining (n := 0) 0).erase (.const num) :=
      Relation.ReflTransGen.single (.root base)
    have change := Reduces.typeEq (S := system)
      (NumbersWithIdentity.facts levels) (NumbersWithIdentity.roots levels)
      (NumbersWithIdentity.heads levels) .nil red (Typed.isType (S := system) typed.erase .nil)
    exact ATyped.convTypeEq typed change
  | succ k ih => exact ih (one typed)

def full (k : Nat) : Term 0 :=
  WrittenPrefix.spine (.app inhabitant (numberAt k)) (answers k)

theorem fully_typed (k : Nat) : ATyped theory .nil (full k) (.const num) :=
  supply (applied k)

private theorem disjoint (k : Nat) :
    ¬ Equal theory .nil (.const zero) (.app (.const succ) (numberAt (n := 0) k).erase) (.const num) :=
  Equal.ctor_discrimination (S := system)
    (NumbersWithIdentity.laws levels) (NumbersWithIdentity.constants levels) .nil
    (T := num) (ctors := ctors) numbers_role mem_zero mem_succ zero_ne_succ (as := []) (bs := [(numberAt k).erase])

theorem positions {j k : Nat}
    (eq : Equal theory .nil (numberAt j).erase (numberAt k).erase (.const num)) : j = k := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => exact False.elim (disjoint k eq)
  | succ j ih =>
    cases k with
    | zero => exact False.elim (disjoint j (.symm eq))
    | succ k =>
      obtain ⟨_,_,fields⟩ := Equal.ctor_injective (S := system)
        (NumbersWithIdentity.laws levels) (NumbersWithIdentity.constants levels) .nil
        (T := num) (ctors := ctors) numbers_role mem_succ mem_succ (as := [(numberAt j).erase]) (bs := [(numberAt k).erase]) eq
      cases fields with
      | cons head _ => exact congrArg Nat.succ (ih head)

/-- Even though the inhabitant does not inspect its witness, a
reflexivity at a different numeral cannot occupy the slot. -/
theorem witness_iff (j k : Nat) :
    ATyped theory .nil (.refl (numberAt j)) (witnessAt k).erase ↔ j = k := by
  constructor
  · intro typed
    have formed := Typed.isType (S := system) typed.erase .nil
    obtain ⟨A,_,below⟩ := Typed.generation typed.erase
    have eq := TypeLe.id_eq (S := system) (NumbersWithIdentity.facts levels) below formed .nil
    have sides := TypeEq.id_injective (NumbersWithIdentity.facts levels)
      (A := .const num) (a := (numberAt k).erase) (b := (numberAt k).erase) eq.symm .nil
    exact (positions sides.2.1).symm
  · rintro rfl
    exact .reflIntro (numeral_typed _)

private def questionMotive : Term 0 := .lamBare (shape (.var 0))
private def ignore : Term 0 := .lamBare (.lamBare (.lamBare (.var (Fin.succ 0))))
private def ask (k : Nat) : Term 0 :=
  .app (recursor questionMotive (.const zero) ignore) (numberAt k)

private theorem before {a b : Term 0}
    (st : StepCore theory.computation theory.headEq a.erase b.erase) (xs : List (Term 0)) :
    Reduces theory (WrittenPrefix.spine a xs).erase (WrittenPrefix.spine b xs).erase := by
  have move : StepCore theory.computation theory.headEq (subst ids a.erase) (subst ids b.erase) := by
    rwa [subst_ids,subst_ids]
  have sub := ScopedPrefix.under_suffix (R := theory) (σ := ids) (f := a) (u := b) move xs
  rw [subst_ids,subst_ids] at sub
  exact Relation.ReflTransGen.single sub

private theorem start (k : Nat) :
    Reduces theory (full k).erase (WrittenPrefix.spine (ask k) (answers k)).erase := by
  apply before (a := .app inhabitant (numberAt k))
  change StepCore _ _ (.app (.lam _) _) _
  exact .betaPi _ _

private theorem compute (k : Nat) :
    Reduces theory (WrittenPrefix.spine (ask k) (answers k)).erase (.const zero) := by
  induction k with
  | zero =>
    exact Relation.ReflTransGen.single (.root (.inl
      ⟨questionMotive.erase,[.const zero, ignore.erase],0,zero,[],[],.const zero,
       rfl,rfl,rfl,rfl,rfl,rfl⟩))
  | succ k ih =>
    let arm : Term 0 := .app (.app ignore (numberAt k)) (ask k)
    have expand : StepCore theory.computation theory.headEq (ask k.succ).erase arm.erase :=
      .root (.inl ⟨questionMotive.erase,[.const zero,ignore.erase],1,succ,[.recursive],
        [(numberAt k).erase],ignore.erase,rfl,rfl,rfl,rfl,rfl,rfl⟩)
    refine (before (a := ask k.succ) (b := arm) expand (answers k.succ)).trans ?_
    let ret : Term 0 := .lamBare (.lamBare (.var (Fin.succ 0)))
    let v : Term 0 := .refl (numberAt k)
    refine (before (a := .app ignore (numberAt k)) (b := ret)
      (.betaPi _ _) (ask k :: v :: answers k)).trans ?_
    let held := ATm.lamBare (ATm.rename wk (ask k))
    have keep : StepCore theory.computation theory.headEq (.app ret (ask k) : Term 0).erase
        held.erase := by
      simp only [held,ATm.erase,ATm.erase_rename]
      exact .betaPi _ _
    refine (before (a := .app ret (ask k)) (b := held) keep (v :: answers k)).trans ?_
    refine (before (a := .app held v) (b := ask k) ?_ (answers k)).trans ih
    simp only [held,ATm.erase,ATm.erase_rename]
    have last := StepCore.betaPi (root := theory.computation) (headEq := theory.headEq)
      (rename wk (ask k).erase) v.erase
    rwa [inst0_rename_wk] at last

theorem result (k : Nat) :
    Reduces theory (full k).erase (.const zero) ∧
    Equal theory .nil (full k).erase (.const zero) (.const num) := by
  have run := (start k).trans (compute k)
  exact ⟨run,(Reduces.preserve (S := system)
    (NumbersWithIdentity.facts levels) (NumbersWithIdentity.roots levels)
    (NumbersWithIdentity.heads levels) .nil run (fully_typed k).erase).2⟩

/-- Projecting the number out of a package inspects the package
but never its other field, whatever definitions that field mentions. -/
theorem projection (value other : Term n) (k : Nat) :
    walk plan d (k+7) (shape (.fst (.pair value other)),[]) =
      walk plan d (k+5) (shape value,[]) := by
  unfold shape
  rw [inspect_argument d _ _ _ _ _ (k+2), inspect_argument]
  refine (skip d (k+1) rfl rfl rfl).trans ?_
  exact skip d k rfl rfl rfl

theorem lookup (i : Fin n) (k extra : Nat) (atSlot : d i = some (numberAt (k+1))) :
    walk plan d (extra+13) (shape (.var i),[]) =
      some ([i],witnessAt k,remaining k) := by
  have body := successor d k extra
  unfold remaining shape at body
  rw [inspect_argument d _ _ _ _ _ (extra+7)] at body
  unfold shape
  rw [inspect_argument d _ _ _ _ _ (extra+8),walk]
  simp only [inspect,next,reads,atSlot,Option.map_some,Option.bind_eq_bind,Option.bind_some,body]
  rfl

theorem only_depth (i : Fin n) (k : Nat) (atSlot : d i = some (numberAt (k+1)))
    (keep : Fin n → Bool) (other : Term n) :
    (∃ budget, (walk plan (ScopedPrefix.restrict d keep) budget
        (shape (.fst (.pair (.var i) other)),[])).isSome) ↔ keep i = true := by
  have found :
      walk plan d 15 (shape (.fst (.pair (.var i) other)),[]) =
        some ([i],witnessAt k,remaining k) := by
    rw [projection d _ _ 8]
    exact lookup d i k 0 atSlot
  simpa using restrict_iff found keep

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.QuestionFold
