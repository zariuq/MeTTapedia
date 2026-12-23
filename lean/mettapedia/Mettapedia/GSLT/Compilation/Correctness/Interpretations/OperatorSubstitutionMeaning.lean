module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitution

/-!
# Open meanings of operator images

An image uses argument positions from left to right. A dependent telescope
numbers variables from its most recent entry. The reversal takes place
once, at the boundary. An application of a literal constructor uses its
registered interpretation, including any permutation of its arguments.
Application of a function supplied as an argument uses native application.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.Control.OperatorTemplates (Rule build)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ContextSubstitution (lift substitute substituteList_eq_map)
open TelescopeAbstraction (BetaSteps)
open DependentJudgments

open CoreReduction (wrapBinders)

variable {e : Entry} {n m k : Nat} {ρ : Names n} {δ : Names m}

/-- A literal slot belongs to the surrounding context. A local binder
only weakens its meaning, independently of the binder's spelling. -/
def under (ρ : Names n) : Names (n+1) := fun x => (ρ x).map (rename wk)

/-- Open interpretation before beta reduction. Only literal slots are
read by name. All locally bound variables are read by index. -/
inductive Denotes (e : Entry) : {n : Nat} → Names n → Pattern → Term n → Prop where
  | index {n : Nat} {ρ : Names n} (i : Fin n) : Denotes e ρ (.bvar i.val) (.var i)
  | leaf {n : Nat} {ρ : Names n} {x : String} {t : Term n} (seen : ρ x = some t) : Denotes e ρ (.fvar x) t
  | head {n : Nat} {ρ : Names n} {raw : String} {xs : List Pattern} {ys : List (Term n)} {t : Term n}
      (size : xs.length = ys.length)
      (each : ∀ i (a : i < xs.length) (b : i < ys.length), Denotes e ρ xs[i] ys[i])
      (read : readHead e (Pattern.literalHead raw) ys = some t) :
      Denotes e ρ (.apply (Pattern.literalHead raw) xs) t
  | eval {n : Nat} {ρ : Names n} {p : Pattern} {f : Term n} {xs : List Pattern} {ys : List (Term n)}
      (fn : Denotes e ρ p f) (size : xs.length = ys.length)
      (each : ∀ i (a : i < xs.length) (b : i < ys.length), Denotes e ρ xs[i] ys[i]) :
      Denotes e ρ (.apply Pattern.evalHead (p :: xs)) (ys.foldl Tm.app f)
  | bind {n : Nat} {ρ : Names n} {hint : Option String} {p : Pattern} {t : Term (n+1)} (body : Denotes e (under ρ) p t) :
      Denotes e ρ (.lambda hint p) (.lam t)
  | replace {n : Nat} {ρ : Names n} {p q : Pattern} {t : Term (n+1)} {x : Term n}
      (body : Denotes e (under ρ) p t) (arg : Denotes e ρ q x) :
      Denotes e ρ (.subst p q) (inst0 x t)
  | block {n : Nat} {ρ : Names n} {count : Nat} {hints : List String} {p : Pattern} {t : Term n}
      (body : Denotes e ρ (wrapBinders count p) t) :
      Denotes e ρ (.multiLambda count hints p) t

variable {xs : List Pattern} {ys : List (Term n)} {p : Pattern} {t : Term n}

theorem Denotes.operation {raw : String} (args : List.Forall₂ (Denotes e ρ) xs ys)
    (read : readHead e (Pattern.literalHead raw) ys = some t) :
    Denotes e ρ (.apply (Pattern.literalHead raw) xs) t :=
  .head args.length_eq (fun _ a b => args.get a b) read

theorem Denotes.spine {f : Term n} (fn : Denotes e ρ p f)
    (args : List.Forall₂ (Denotes e ρ) xs ys) :
    Denotes e ρ (.apply Pattern.evalHead (p :: xs)) (ys.foldl Tm.app f) :=
  .eval fn args.length_eq (fun _ a b => args.get a b)

theorem substitute_spine (σ : Assignment n m) (ys : List (Term n)) (f : Term n) :
    (ys.map (subst σ)).foldl Tm.app (subst σ f) = subst σ (ys.foldl Tm.app f) := by
  induction ys generalizing f with
  | nil => rfl
  | cons y ys ih => exact ih (.app f y)

theorem substitute_head {label : String} (σ : Assignment n m)
    (read : readHead e label ys = some t) :
    readHead e label (ys.map (subst σ)) = some (subst σ t) := by
  cases found : constructor e label with
  | some d =>
    obtain ⟨args,rfl,rfl⟩ := (readHead_iff found _ _).mp read
    apply (readHead_iff found _ _).mpr
    refine ⟨subComp σ args,?_,?_⟩
    · simp [forward,List.map_ofFn,subComp,Function.comp_def]
    · exact (LanguageDef.DependentSignatures.ConstructorImage.natural d.name d.change args σ).symm
  | none =>
    simp only [readHead,found,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at read ⊢
    obtain ⟨head,seen,rfl⟩ := read
    exact ⟨head,seen,by simpa only [subst_liftClosed] using substitute_spine σ ys (liftClosed head)⟩

theorem substitute_wrap (σ : ContextSubstitution.Assignment) (count : Nat) (p : Pattern) :
    substitute σ (wrapBinders count p) = wrapBinders count (substitute (lift count σ) p) := by
  induction count generalizing σ with
  | zero => simp [wrapBinders]
  | succ k ih =>
    simp only [wrapBinders,substitute,ih,ContextSubstitution.lift_lift,Nat.add_comm 1]

/-- Every variable and every literal present in the domain has its
specified meaning after transport. -/
structure AssignmentMeaning (e : Entry) (ρ : Names n) (δ : Names m)
    (s : ContextSubstitution.Assignment) (σ : Assignment n m) : Prop where
  vars : ∀ i : Fin n, Denotes e δ (s i.val) (σ i)
  leaves : ∀ x t, ρ x = some t → δ x = some (subst σ t)

variable {s : ContextSubstitution.Assignment} {σ : Assignment n m}

theorem AssignmentMeaning.beneath (h : AssignmentMeaning e ρ δ s σ)
    (weaken : ∀ {p t}, Denotes e δ p t →
      Denotes e (under δ) (Substitution.liftBVars 0 1 p) (rename wk t)) :
    AssignmentMeaning e (under ρ) (under δ) (lift 1 s) (liftSub σ) where
  vars i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact .index 0
    · simpa only [Fin.val_succ,lift,Nat.not_lt_zero,Nat.succ_lt_succ_iff,ite_false,
        Nat.add_sub_cancel,liftSub_succ] using weaken (h.vars j)
  leaves x t seen := by
    obtain ⟨u,mem,rfl⟩ := Option.map_eq_some_iff.mp seen
    simp [under,h.leaves _ _ mem]

private theorem map_fields (size : xs.length = ys.length)
    {s : ContextSubstitution.Assignment} {σ : Assignment n m}
    (each : ∀ i (a : i < xs.length) (b : i < ys.length),
      Denotes e δ (substitute s xs[i]) (subst σ ys[i])) :
    List.Forall₂ (Denotes e δ) (xs.map (substitute s)) (ys.map (subst σ)) :=
  List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (List.forall₂_iff_get.mpr ⟨size,each⟩))

private theorem Denotes.transport (d : Denotes e ρ p t)
    {R : ∀ {n m : Nat}, Names n → Names m → ContextSubstitution.Assignment →
      Assignment n m → Prop}
    (real : ∀ {n m} {ρ : Names n} {δ : Names m} {s σ}, R ρ δ s σ → AssignmentMeaning e ρ δ s σ)
    (deeper : ∀ {n m} {ρ : Names n} {δ : Names m} {s σ}, R ρ δ s σ →
      R (under ρ) (under δ) (lift 1 s) (liftSub σ))
    (ok : R ρ δ s σ) :
    Denotes e δ (substitute s p) (subst σ t) := by
  induction d generalizing m s with
  | index i => exact (real ok).vars i
  | leaf seen => exact .leaf ((real ok).leaves _ _ seen)
  | head size _ read ih =>
    rw [substitute,substituteList_eq_map]
    exact .operation (map_fields size fun i a b => ih i a b ok) (substitute_head σ read)
  | eval _ size _ ihFn ih =>
    rw [substitute,substituteList_eq_map,List.map_cons,← substitute_spine]
    exact .spine (ihFn ok) (map_fields size fun i a b => ih i a b ok)
  | bind _ ih => exact .bind (ih (deeper ok))
  | replace _ _ left right =>
    rw [subst_inst0]
    exact .replace (left (deeper ok)) (right ok)
  | block _ ih =>
    rw [substitute]
    apply Denotes.block
    rw [← substitute_wrap]
    exact ih ok

private def Renaming {e : Entry} {n m : Nat} (ρ : Names n) (δ : Names m)
    (s : ContextSubstitution.Assignment) (σ : Assignment n m) : Prop :=
  AssignmentMeaning e ρ δ s σ ∧ ∀ i, ∃ j, σ i = .var j ∧ s i.val = .bvar j.val

theorem Denotes.weaken (d : Denotes e ρ p t) :
    Denotes e (under ρ) (Substitution.liftBVars 0 1 p) (rename wk t) := by
  rw [QuoteEnvironment.liftBVars_eq_substitute,← subst_renSub]
  apply d.transport (R := Renaming (e := e)) (fun h => h.1)
  · intro a b η ξ r τ h
    have vars : ∀ i : Fin (a+1), ∃ j, liftSub τ i = .var j ∧ lift 1 r i.val = .bvar j.val := by
      intro i
      refine Fin.cases ⟨0,rfl,rfl⟩ (fun u => ?_) i
      obtain ⟨v,hv,hr⟩ := h.2 u
      exact ⟨v.succ,by simp [hv,rename,wk],by simp [lift,hr,Substitution.liftBVars]⟩
    refine ⟨⟨?_,?_⟩,vars⟩
    · intro i
      obtain ⟨j,hj,hv⟩ := vars i
      rw [hj,hv]
      exact .index _
    · intro x u known
      obtain ⟨v,seen,rfl⟩ := Option.map_eq_some_iff.mp known
      simp [under,h.1.leaves _ _ seen]
  · refine ⟨⟨fun i => ?_,fun x v seen => ?_⟩,fun i => ⟨i.succ,rfl,rfl⟩⟩
    · exact .index i.succ
    · simp [under,seen]

theorem Denotes.substitution (d : Denotes e ρ p t) (h : AssignmentMeaning e ρ δ s σ) :
    Denotes e δ (substitute s p) (subst σ t) :=
  d.transport (R := AssignmentMeaning e) (fun ok => ok)
    (fun ok => ok.beneath (fun a => a.weaken)) h

theorem Denotes.instantiate {q : Pattern} {v : Term (n+1)}
    (body : Denotes e (under ρ) q v) (arg : Denotes e ρ p t) :
    Denotes e ρ (Substitution.instantiateBVar p q) (inst0 t v) := by
  rw [← ContextSubstitution.substitute_single_eq_instantiateBVar]
  apply body.substitution (σ := subst0 t)
  constructor
  · intro i
    exact Fin.cases arg (fun j => Denotes.index j) i
  · intro x a known
    obtain ⟨b,seen,rfl⟩ := Option.map_eq_some_iff.mp known
    rw [seen]
    exact congrArg some (inst0_rename_wk t b).symm

/-- A declaration in the receiving theory, read once at the generic
arguments. The resulting body has the variable order of its telescope. -/
def OpenBody (e : Entry) (op : Rule) (body : Term op.arity) : Prop :=
  ∃ raw, Denotes e (fun _ => none) op.image raw ∧ body = rename Fin.rev raw

/-- Substitution in the open dependent term and instantiation by the
syntactic operator template agree, with no restriction on occurrences. -/
theorem OpenBody.specialize {op : Rule} {body : Term op.arity} (d : OpenBody e op body)
    {args : Assignment op.arity n} (actual : List.Forall₂ (Denotes e ρ) xs (forward args)) :
    Denotes e ρ (build [op] op.symbol xs) (subst args body) := by
  obtain ⟨raw,meaning,rfl⟩ := d
  have arity : xs.length = op.arity := by simpa [forward] using actual.length_eq
  simp only [build,Control.OperatorTemplates.lookup,List.find?_cons,arity,beq_self_eq_true,
    Bool.and_true,subst_rename]
  apply meaning.substitution
  refine ⟨?_,by intros; contradiction⟩
  intro i
  have inside : i.val < xs.length := arity.symm ▸ i.isLt
  have entry := actual.get inside (by simp [forward])
  simpa only [Control.OperatorTemplates.slots,List.getElem?_eq_getElem inside,
    Option.getD_some,List.get_eq_getElem,forward,List.getElem_ofFn] using entry

#print axioms Denotes.substitution
#print axioms OpenBody.specialize

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
