module

public import Mettapedia.Languages.MeTTa.Relay.FamilyExpansion
public import Mettapedia.Languages.MeTTa.Relay.MaterialFormation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyGroundTyping

/-!
# Typed witnesses in the context of a material family

Read primitive names in the checked signature. Constructors have
the types declared in that context. The same constructor word that
yields a material member checks at the corresponding named family
application. This is a relative judgment, not a closed inhabitant
of the context of the family itself.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ConstructorTyping

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily IndexedSource Ground
open TypedEquality TypedEquality.Normalization
open SignatureFormation InductionArticle
open ConstantSubstitution (interpret liftValues)
open ProductRecursion (send)

variable {n m : ℕ}

def lookup (env : Names m) : ConstantSubstitution.Values Tower.Head m :=
  fun key => (resolve env key).getD (.const key)

theorem under (env : Names m) : lookup (up env) = liftValues (lookup env) := by
  funext key
  simp only [lookup,IndexExpansion.up_name,liftValues]
  cases resolve env key <;> rfl

def numbers (levels : NumbersWithIdentity.Levels) (env : Names m) :
    Ground.Basis (NumbersWithIdentity.setting levels) (lookup env) where
  num := TowerNumbersModel.num
  zero := TowerNumbersModel.zero
  succ := TowerNumbersModel.succ
  recName := TowerNumbersModel.numRec
  names := by constructor <;> simp [lookup,resolve,builtin]
  type := by simp [lookup,resolve,builtin]
  natural := ⟨_,_,_,_,_,NumbersWithIdentity.natural levels⟩
  facts := NumbersWithIdentity.facts levels
  roots := NumbersWithIdentity.roots levels
  heads := NumbersWithIdentity.heads levels

theorem locals (ρ : Ren n m) :
    (fun i => (Tm.var (liftRen ρ i) : Tm Tower.Head (m+1))) =
      liftSub (fun i => .var (ρ i)) := by
  funext i; cases i using Fin.cases <;> rfl

theorem resolved {env : Names m} {ρ : Ren n m} {t : Tm Nat n} {u : Tm Tower.Head m}
    (readAt : bindNames env ρ t = some u) :
    send sortAt (lookup env) (fun i => .var (ρ i)) t = u := by
  induction t generalizing m with
  | var | head => cases readAt; rfl
  | const x =>
    change lookup env x = _
    rw [bindNames] at readAt
    simp [lookup,readAt]
  | pi _ _ l r | sigma _ _ l r =>
    simp [bindNames,Option.bind_eq_some_iff] at readAt
    obtain ⟨_,ha,_,hb,rfl⟩ := readAt
    have right := r hb
    rw [under,locals] at right
    simp only [send,Tm.mapHead,interpret]
    exact congrArg₂ _ (l ha) right
  | lam _ ih =>
    simp [bindNames,Option.bind_eq_some_iff] at readAt
    obtain ⟨_,h,rfl⟩ := readAt
    have inner := ih h
    rw [under,locals] at inner
    exact congrArg Tm.lam inner
  | app _ _ l r | pair _ _ l r =>
    simp [bindNames,Option.bind_eq_some_iff] at readAt
    obtain ⟨_,ha,_,hb,rfl⟩ := readAt
    simp only [send,Tm.mapHead,interpret]
    exact congrArg₂ _ (l ha) (r hb)
  | id _ _ _ l r s =>
    simp [bindNames,Option.bind_eq_some_iff] at readAt
    obtain ⟨_,ha,_,hb,_,hc,rfl⟩ := readAt
    simp only [send,Tm.mapHead,interpret]
    congr 1
    · exact l ha
    · exact r hb
    · exact s hc
  | fst _ ih | snd _ ih | refl _ ih =>
    simp [bindNames,Option.bind_eq_some_iff] at readAt
    obtain ⟨_,h,rfl⟩ := readAt
    simp only [send,Tm.mapHead,interpret]
    congr 1
    exact ih h

theorem resolved_closed {env : Names m} {t : Raw} {u : Tm Tower.Head m}
    (readAt : SignatureFormation.read env t = some u) :
    translated sortAt (lookup env) t = u := by
  have h := resolved readAt
  have eq : (fun i => (Tm.var ((Fin.elim0 : Ren 0 m) i) : Tm Tower.Head m)) = Fin.elim0 :=
    funext fun i => i.elim0
  rw [eq] at h
  exact h

def Visible (env : Names m) (t : Raw) : Prop :=
  SignatureFormation.read env t = some (translated sortAt (lookup env) t)

variable {env : Names m}

theorem visible_const {x : DeclName} {u : Tm Tower.Head m}
    (h : resolve env x = some u) : Visible env (.const x) := by
  change resolve env x = some (lookup env x)
  simp [lookup,h]

theorem Visible.app {x y : Raw} (hx : Visible env x) (hy : Visible env y) :
    Visible env (.app x y) := by
  unfold Visible SignatureFormation.read at *
  rw [bindNames,hx,hy]
  rfl

theorem visible_num (env : Names m) (k : ℕ) :
    Visible env (ProductRecursion.numeral k) := by
  induction k with
  | zero =>
    rw [ProductRecursion.numeral]
    exact visible_const (u := .const TowerNumbersModel.zero) (by simp [resolve,builtin])
  | succ k ih =>
    rw [ProductRecursion.numeral]
    exact (visible_const (u := .const TowerNumbersModel.succ) (by simp [resolve,builtin])).app ih

theorem Visible.args {x : Raw} {xs : List Raw}
    (hx : Visible env x) (hs : ∀ t ∈ xs, Visible env t) :
    Visible env (applyArgs x xs) := by
  induction xs generalizing x with
  | nil => exact hx
  | cons a xs ih =>
    rw [applyArgs_cons]
    exact ih (hx.app (hs _ (by simp))) (fun t h => hs t (List.mem_cons_of_mem _ h))

variable {count : ℕ} {roles : Roles 0} {axes : List (Axis 0)}
    {b : Base.{0} 0} {d : IndexedSource.Rows roles axes count} {i : Indices b axes}

theorem visible_witness (label : Fin count → DeclName)
    (known : ∀ tag, Visible env (.const (label tag))) (w : Witness b d i) :
    Visible env (w.term label) := by
  refine Witness.rec
    (motive_1 := fun _ q => Visible env (q.term label))
    (motive_2 := fun _ _ _ l => ∀ t ∈ l.terms label, Visible env t)
    ?_ ?_ ?_ ?_ w
  · intro tag _ _ ih
    rw [Witness.term]
    exact (known tag).args ih
  · intro _ _ _ _; simp [Supply.terms]
  · intro _ _ _ _ _ x rest ih
    erw [Supply.terms,List.forall_mem_cons]
    exact ⟨visible_num env x,ih⟩
  · intro _ _ _ _ _ _ x rest head tail
    rw [Supply.terms,List.forall_mem_cons]
    exact ⟨head,tail⟩

theorem no_parameters (block : Block 0 0) (t : Raw) : block.wrap t = t := by
  cases block
  rfl

variable {ls : NumbersWithIdentity.Levels} {x : DeclName} {K : Raw} {cs : List Entry}
    {before after : Frame}

local notation "Core" => NumbersWithIdentity.rules ls

def Judgment (ls : NumbersWithIdentity.Levels) (s : Frame) (t T : Raw) : Prop :=
  ∃ w A, SignatureFormation.read s.names t = some w ∧
    SignatureFormation.read s.names T = some A ∧ Typed (NumbersWithIdentity.rules ls) s.context w A

def labels (cs : List Entry) (tag : Fin cs.length) := cs[tag].label

theorem declared {s : Frame} {t : Raw} (known : Declared s x t) :
    Visible s.names (.const x) ∧
    Typed Core s.context (lookup s.names x) (translated sortAt (lookup s.names) t) := by
  obtain ⟨index,h,k⟩ := known
  refine ⟨visible_const h,?_⟩
  rw [resolved_closed k,lookup,h]
  exact .var index

theorem in_signature (ok : CtxFormed Core before.context)
    (formed : Family Core before ⟨x,0,K,cs⟩ after)
    (c : MaterialFormation.Compiled ⟨x,0,K,cs⟩)
    {j : Indices b c.inputs.axes} (w : Witness b c.rows j) :
    Judgment ls after (w.term (labels cs))
      (applyArgs (.const x) ((vector b j).map ProductRecursion.numeral)) := by
  have good := formed.formed (NumbersWithIdentity.setting ls).levels ok
  have exposes := (declared (ls := ls) formed.declared).1
  have known (tag : Fin cs.length) :
      Declared after (labels cs tag) ((c.rows tag).raw x) := by
    have eq := (c.source.2.2.2 tag).2.1
    rw [no_parameters] at eq
    erw [eq]
    cases formed with
    | intro _ _ _ _ _ _ rows =>
      exact (rows.entry (List.getElem_mem tag.isLt)).1
  have base : Constructors (lookup after.names) sortAt x (labels cs) c.rows Core after.context :=
    fun tag => (declared (known tag)).2
  have result : Visible after.names
      (applyArgs (.const x) ((vector b j).map ProductRecursion.numeral)) := by
    apply exposes.args
    intro v h
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    exact visible_num _ _
  exact ⟨_,_,visible_witness _ (fun tag => (declared (ls := ls) (known tag)).1) w,result,
    w.typed (S := NumbersWithIdentity.setting ls) good (numbers ls _) base⟩

end Mettapedia.Languages.MeTTa.Relay.ConstructorTyping
