module

public import Mettapedia.Languages.MeTTa.Relay.ConstructorDispatch
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.QuestionGroup

/-!
# Receiving dependent questions computed by declared families

The new premise beyond ordinary reduction is a constructor equation
at the supplied indices. A match determines a row. It does not by
itself provide a typed substitution into that row or justify changing
the indices of the call.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.FamilyQuestions

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths
open InductionArticle (Term Valid)
open InductionClient (Request)
open InductionEquations (Arguments Equation law)
open ConstructorFiring
open ConstructorLayer (EquationAt meaning supply supply_agrees at_constructor reindex_call)
open SignatureFormation (sortAt)
open ConstantSubstitution
open ProductRecursion (send)
open TypedEquality TypedEquality.Normalization QuestionTelescope

variable {m n : Nat} {S : Setting Tower.Head Nat}
    {Γ : Ctx Tower.Head m} {v : Values Tower.Head m} {ρ : Sub Tower.Head n m}

abbrev Target (m : Nat) := Tm Tower.Head m

/-- The extra computation rule available to a receiving theory.
Labels and parameters fix the equation; the comparison of the
indices has to hold at their successive domains. -/
inductive Use (R : Rules Tower.Head) (Γ : Ctx Tower.Head m)
    (v : Values Tower.Head m) (ρ : Sub Tower.Head n m) :
    Term n → Term n → Target m → Prop where
  | row {q : Request} {i : Fin q.family.constructors.length} {eq : Equation 0}
      {op major W result : Term n} {xs indices supplied : List (Term n)}
      {A D : Target m} {B : Target (m+1)} :
      Valid q.family → law q i.val = some eq →
      EquationAt R Γ v ρ (eq.change Fin.elim0) →
      supply (eq.change Fin.elim0) xs =
        some ⟨W,.app (applyArgs op indices) major,result⟩ →
      Typed R Γ (send sortAt v ρ op) A →
      Arguments R Γ A (indices.map (send sortAt v ρ)) (supplied.map (send sortAt v ρ)) (.pi D B) →
      Typed R Γ (send sortAt v ρ major) D →
      Arguments R Γ (send sortAt v ρ (eq.change Fin.elim0).type)
        (xs.map (send sortAt v ρ)) (xs.map (send sortAt v ρ)) (inst0 (send sortAt v ρ major) B) →
      Use R Γ v ρ (.app (applyArgs op supplied) major) result (inst0 (send sortAt v ρ major) B)

  | operator {f g x A B} : Use R Γ v ρ f g (.pi A B) →
      Typed R Γ (send sortAt v ρ x) A →
      Use R Γ v ρ (.app f x) (.app g x) (inst0 (send sortAt v ρ x) B)
  | operand {x y f A B} : Use R Γ v ρ x y A →
      Typed R Γ (send sortAt v ρ f) (.pi A B) →
      Use R Γ v ρ (.app f x) (.app f y) (inst0 (send sortAt v ρ x) B)
  | first {a b A B} : Use R Γ v ρ a b (.sigma A B) →
      Use R Γ v ρ (.fst a) (.fst b) A
  | second {a b A B} : Use R Γ v ρ a b (.sigma A B) →
      Use R Γ v ρ (.snd a) (.snd b) (inst0 (.fst (send sortAt v ρ a)) B)
  | computeType {a b A B} : Use R Γ v ρ a b A → Reduces R A B → Use R Γ v ρ a b B

variable {t u : Term n} {T : Target m}

theorem send_apps (f : Term n) (xs : List (Term n)) :
    send sortAt v ρ (applyArgs f xs) =
      applyArgs (send sortAt v ρ f) (xs.map (send sortAt v ρ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [applyArgs_cons,List.map_cons,applyArgs_cons]
    exact ih (.app f x)

theorem Use.sound (facts : FormFacts S.R S.roles)
    (roots : RootPreserving S.R) (heads : HeadPreserving S.R) (wf : CtxFormed S.R Γ)
    (step : Use S.R Γ v ρ t u T) :
    Equal S.R Γ (send sortAt v ρ t) (send sortAt v ρ u) T := by
  induction step with
  | operator _ arg ih => exact .appCong ih (.refl arg)
  | operand _ op ih => exact .appCong (.refl op) ih
  | first _ ih => exact .fstCong ih
  | second _ ih => exact .sndCong ih
  | computeType _ red ih =>
    exact Equal.convType ih (Reduces.typeEq facts roots heads wf red
      (Typed.isType (Equal.typed ih wf).1 wf))
  | @row q i eq op major W result xs indices supplied A D B ok _ equation actual head idx sub args =>
    obtain ⟨eqT,hit⟩ := supply_agrees facts wf equation args actual
    unfold EquationAt at hit
    rw [eqT] at hit
    have mapped := send_apps (v := v) (ρ := ρ) op
    simp only [send,Tm.mapHead,interpret] at mapped hit ⊢
    rw [mapped] at hit ⊢
    exact reindex_call head idx sub hit

variable {q : Request} {l : Nat} {σ : Sub Nat l n} {header : List (Term l)} {subject : Term l}

/-- Dispatch supplies the positions, field list and actual instantiated
equation. The remaining premises no longer mention dispatch, templates
or the mechanism used to find index joins. -/
theorem selected (join : Term n → Term n → Bool) (ok : Valid q.family)
    (rows : List (Fin q.family.constructors.length))
    (hit : dispatch join σ (applyArgs (.const q.key) header) subject
      (compile q rows header) = some u) :
    ∃ i ∈ rows, ∃ eq xs fields indices supplied major,
      law q i.val = some eq ∧
      List.Forall₂ (fun a b => join a b = true) supplied indices ∧
      ∀ (R : Rules Tower.Head) (Γ : Ctx Tower.Head m) (v : Values Tower.Head m)
        (ρ : Sub Tower.Head n m) (A D : Target m) (B : Target (m+1)),
        let read := send sortAt v ρ
        let args := (xs ++ fields).map read
        EquationAt R Γ v ρ (eq.change Fin.elim0) →
        Typed R Γ (read (applyArgs (.const q.key) xs)) A →
        Arguments R Γ A (indices.map read) (supplied.map read) (.pi D B) →
        Typed R Γ (read major) D →
        Arguments R Γ (read (eq.change Fin.elim0).type) args args (inst0 (read major) B) →
        Use R Γ v ρ (subst σ (.app (applyArgs (.const q.key) header) subject))
          u (inst0 (read major) B) := by
  obtain ⟨i,kept,src⟩ := (dispatch_iff join ok rows).mp hit
  obtain ⟨xs,fields,tail,arm,indices,supplied,jobs,len,count,opened,pick,seen,joins,left,rfl⟩ := src
  obtain ⟨eq,_,_,_,_,_,built,atSlot,_,chosen,computed,applied⟩ :=
    at_constructor ok i xs fields len count
  cases Option.some.inj (atSlot.symm.trans opened)
  cases Option.some.inj (chosen.symm.trans pick)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (computed.symm.trans seen))
  refine ⟨i,kept,eq,xs,fields,_,supplied,
    applyArgs (.const q.family.constructors[i].label) (xs.take q.family.params ++ fields),
    built,joins,?_⟩
  intro R Γ v ρ A D B read args eqn op idx major typed
  rw [left]
  exact .row ok built eqn applied op idx major typed

/-- A type may need any finite alternation of ordinary reduction
and the receiver's own constructor equations. No type-in-type or
unrestricted equality reflection is used. -/
inductive Opens (R : Rules Tower.Head) (Γ : Ctx Tower.Head m)
    (v : Values Tower.Head m) (ρ : Sub Tower.Head n m) : Term n → Term n → Prop where
  | basic {a b} : Reduces R (send sortAt v ρ a) (send sortAt v ρ b) → Opens R Γ v ρ a b
  | rule {a b l} : Use R Γ v ρ a b (.head l) → R.isUniverse l → Opens R Γ v ρ a b
  | more {a b c} : Opens R Γ v ρ a b → Opens R Γ v ρ b c → Opens R Γ v ρ a c

section

variable (facts : FormFacts S.R S.roles)
    (roots : RootPreserving S.R) (heads : HeadPreserving S.R) (wf : CtxFormed S.R Γ)

include facts roots heads wf

theorem Opens.sound (p : Opens S.R Γ v ρ t u)
    (start : IsType S.R Γ (send sortAt v ρ t)) :
    TypeEq S.R Γ (send sortAt v ρ t) (send sortAt v ρ u) := by
  induction p with
  | basic steps => exact Reduces.typeEq facts roots heads wf steps start
  | rule step level => exact ⟨_, level,step.sound facts roots heads wf⟩
  | more _ _ first second =>
    have mid := first start
    exact TypeEq.trans S.levels mid (second (TypeEq.isType mid wf).2)

def Holds (R : Rules Tower.Head) (Γ : Ctx Tower.Head m) (v : Values Tower.Head m)
    (ρ : Sub Tower.Head n m) (x A : Term n) :=
  Typed R Γ (send sortAt v ρ x) (send sortAt v ρ A)

abbrev Inputs (R : Rules Tower.Head) (Γ : Ctx Tower.Head m) (v : Values Tower.Head m)
    (ρ : Sub Tower.Head n m) :=
  Questions (fun T A B => Opens R Γ v ρ T (.pi A B)) (Holds R Γ v ρ)

variable {A U : Term n} {xs ds : List (Term n)}

/-- Read every operand in the actual fibre. This compares two
methods under one observation but requires evidence even for
operands ignored by both. -/
theorem apply {f g : Target m} (path : Inputs S.R Γ v ρ A xs ds U)
    (atHead : Equal S.R Γ f g (send sortAt v ρ A)) :
    Equal S.R Γ (appSpine f (xs.map (send sortAt v ρ)))
      (appSpine g (xs.map (send sortAt v ρ))) (send sortAt v ρ U) := by
  induction path generalizing f g with
  | done => exact atHead
  | @ask T x rest D B more result exposed input _ ih =>
    have change := exposed.sound facts roots heads wf
      (Typed.isType (Equal.typed atHead wf).1 wf)
    have step := Derivable.appCong (Equal.convType atHead change) (.refl input)
    apply ih
    simp only [send,Tm.mapHead_inst0,interpret_inst0] at step ⊢
    exact step

theorem inputs_typed {f : Term n} (head : Holds S.R Γ v ρ f A)
    (path : Inputs S.R Γ v ρ A xs ds U) :
    Holds S.R Γ v ρ (appSpine f xs) U ∧
      ∀ x D, (x,D) ∈ xs.zip ds → Holds S.R Γ v ρ x D := by
  have cmp := apply facts roots heads wf path (Derivable.refl head)
  have bySpine (f : Term n) (xs : List (Term n)) :
      send sortAt v ρ (appSpine f xs) =
        appSpine (send sortAt v ρ f) (xs.map (send sortAt v ρ)) := by
    induction xs generalizing f with
    | nil => rfl
    | cons x xs ih => exact ih (.app f x)
  constructor
  · rw [Holds,bySpine]
    exact (Equal.typed cmp wf).1
  · clear head cmp
    induction path with
    | done => simp
    | ask _ ok _ ih =>
      intro x D h
      rcases List.mem_cons.mp h with eq | later
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ok
      exact ih x D later

/-- Soundness of the entire readout, including the recovered cut.
The last type is not the telescope of the original method. -/
theorem observed {k : Nat} {f report : Term n}
    (seen : Observe (Holds S.R Γ v ρ) (fun T A B => Opens S.R Γ v ρ T (.pi A B))
      (Holds S.R Γ v ρ) t k f report) :
    ∃ xs ds U, xs.length = k ∧ t = appSpine f xs ∧
      unpack k report = some (ds,U) ∧ Holds S.R Γ v ρ t U ∧
      ∀ x D, (x,D) ∈ xs.zip ds → Holds S.R Γ v ρ x D := by
  obtain ⟨args,T,domains,result,len,rfl,head,path,read⟩ := observe_iff.mp seen
  exact ⟨args,domains,result,len,rfl,read,inputs_typed facts roots heads wf head path⟩

/-- All entries are checked in the same context. No well-formedness
claim is made about the paired report as a dependent type. -/
theorem jointly {f report : Term n} {q : Group.Shape}
    (seen : Group.Observations (Holds S.R Γ v ρ) (fun T A B => Opens S.R Γ v ρ T (.pi A B))
      (Holds S.R Γ v ρ) t q f report) :
    ∃ b : Group.Grouped Nat n, b.source = t ∧ b.shape = q ∧ b.heads = f ∧ b.report = report ∧
      ∀ c ∈ b.entries, Holds S.R Γ v ρ (appSpine c.head c.args) c.result ∧
        ∀ x D, (x,D) ∈ c.args.zip c.domains → Holds S.R Γ v ρ x D := by
  obtain ⟨b,src,cut,ops,reading,all⟩ := Group.recover seen
  refine ⟨b,src,cut,ops,reading,?_⟩
  intro c mem
  obtain ⟨A,ty,path⟩ := all c mem
  exact inputs_typed facts roots heads wf ty path

end

open InductionEquations (Environment)
open InductionClient (Supply reading)
open SignatureFormation (Item Family)

/-- Admission is paid once per interpretation, independently of the
future query, local scope, or selection of rows. The caller still owes
the typed operands, including the comparison of the actual indices.
A Boolean join cannot discharge this last obligation. -/
theorem admitted_dispatch {ds : List Item} {qs : List Request} {vs : Supply}
    (model : Environment S.R ds qs vs) (laws : model.lawful) (requested : q ∈ qs)
    (join : Term n → Term n → Bool) (rows : List (Fin q.family.constructors.length))
    (hit : dispatch join σ (applyArgs (.const q.key) header) subject
      (compile q rows header) = some u) :
    ∃ i ∈ rows, ∃ eq xs fields indices supplied major,
      law q i.val = some eq ∧
      List.Forall₂ (fun a b => join a b = true) supplied indices ∧
      ∀ (Γ : Ctx Tower.Head m) (ρ : Sub Tower.Head n m) (A D : Target m) (B : Target (m+1)),
        let v := meaning (reading model.values) (Fin.elim0 : Sub Tower.Head 0 m)
        let read := send sortAt v ρ
        let args := (xs ++ fields).map read
        Typed S.R Γ (read (applyArgs (.const q.key) xs)) A →
        Arguments S.R Γ A (indices.map read) (supplied.map read) (.pi D B) →
        Typed S.R Γ (read major) D →
        Arguments S.R Γ (read (eq.change Fin.elim0).type) args args (inst0 (read major) B) →
        Use S.R Γ v ρ (subst σ (.app (applyArgs (.const q.key) header) subject))
          u (inst0 (read major) B) := by
  obtain ⟨entry,_⟩ := model.context.bound.lookup requested
  obtain ⟨before,issued,ok,_⟩ := model.context.loaded.atEntry entry
  change Family S.R before q.family issued at ok
  have valid : Valid q.family := by cases ok; assumption
  obtain ⟨i,kept,eq,xs,fields,indices,supplied,major,built,joins,derive⟩ :=
    selected (m := m) join valid rows hit
  obtain ⟨saved,found,checked⟩ := laws q requested i.val i.isLt
  cases Option.some.inj (found.symm.trans built)
  refine ⟨i,kept,_,xs,fields,indices,supplied,major,built,joins,?_⟩
  intro Γ ρ A D B v read args
  exact derive S.R Γ v ρ A D B (ConstructorLayer.at_reading (S := S)
    checked (fun j => j.elim0) ρ)

end Mettapedia.Languages.MeTTa.Relay.FamilyQuestions
