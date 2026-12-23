module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StructuralInputs
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionCollections

/-!
# Changing the interpretation of a displayed judgment

An operation can become a term with binders, duplications or projections.
Preservation of computation uses substitution of its closed body. Only
the private constructors of collection literals have to be fixed.
The same reasoning applies to open templates of judgment arguments.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstantExpansion (Bodies)
open DependentJudgments
open ConstructorNames (collLit collNil collCons collNilName collConsName)

namespace DependentJudgments.Motion.Display

variable {m n : Nat} {T U : Theory} {x y : Term n} {b : Bodies Tower.Head}

def FixedHeads (b : Bodies Tower.Head) :=
  ∀ k, b (collNilName k) = .const (collNilName k) ∧
       b (collConsName k) = .const (collConsName k)

theorem FixedHeads.collection (fixed : FixedHeads b) (k : CollType) (a : Term n) (xs : List (Term n)) :
    ConstantExpansion.expand b (collLit k a xs) = collLit k (ConstantExpansion.expand b a) (xs.map (ConstantExpansion.expand b)) := by
  obtain ⟨base,cons⟩ := fixed k
  induction xs with
  | nil => simp [collLit,collNil,ConstantExpansion.expand,base,liftClosed,rename]
  | cons x xs ih =>
    rw [show collLit k a (x :: xs) = collCons k a x (collLit k a xs) from rfl, List.map_cons]
    simp only [collCons,ConstantExpansion.expand,cons,liftClosed,rename,ih]
    rfl

private theorem map_members {α β : Type} (f : α → β) {xs ys : List α}
    (mem : ∀ x, x ∈ xs ↔ x ∈ ys) : ∀ x, x ∈ xs.map f ↔ x ∈ ys.map f := by
  intro x
  simp only [List.mem_map,mem]

theorem Related.expanded (plain : plainTerms T) (fixed : FixedHeads b) (yes : Related T x y) :
    Related U (ConstantExpansion.expand b x) (ConstantExpansion.expand b y) := by
  induction yes with
  | computation proof =>
    exact .computation (ConstantExpansion.conv_expand (source := Tower.rules.computation) b
        (fun bad => bad.elim) proof)
  | same => exact .same _
  | trans _ _ l r => exact .trans l r
  | symm _ ih => exact .symm ih
  | app _ _ l r => exact .app l r
  | lam _ ih => exact .lam ih
  | bag a perm => rw [fixed.collection,fixed.collection]; exact .bag _ (perm.map _)
  | set a mem => rw [fixed.collection,fixed.collection]; exact .set _ (map_members _ mem)
  | collapse source one => simp [no_reduction plain source] at one

private theorem collection_rename (ρ : Ren n m) (k : CollType) (a : Term n) (xs : List (Term n)) :
    rename ρ (collLit k a xs) = collLit k (rename ρ a) (xs.map (rename ρ)) := by
  simpa only [show subst (renSub ρ) = (rename ρ : Term n → Term m) from funext (subst_renSub ρ)] using
    ConstructorNames.subst_collLit (renSub ρ) k a xs

theorem Related.scoped (plain : plainTerms T) (ρ : Ren n m) (yes : Related T x y) :
    Related T (rename ρ x) (rename ρ y) := by
  induction yes generalizing m with
  | computation h => exact .computation (h.renameTerms ρ)
  | same => exact .same _
  | trans _ _ l r => exact .trans (l ρ) (r ρ)
  | symm _ ih => exact .symm (ih ρ)
  | app _ _ l r => exact .app (l ρ) (r ρ)
  | lam _ ih => rw [rename,rename]; exact .lam (ih _)
  | bag a perm => rw [collection_rename,collection_rename]; exact .bag _ (perm.map _)
  | set a mem => rw [collection_rename,collection_rename]; exact .set _ (map_members _ mem)
  | collapse source one => simp [no_reduction plain source] at one

/-- Contexts built from application and abstraction are functorial in
all their arguments. Closed subterms need no further restriction. -/
def contextTerm : {n : Nat} → Term n → Bool
  | _, .var _ => true
  | _, .app f x => contextTerm f && contextTerm x
  | _, .lam b => contextTerm b
  | _, t => decide (t.support = ∅)

theorem Related.same_of_substitution {t : Term m} {σ τ : Assignment m n}
    (none : t.support = ∅) : Related T (subst σ t) (subst τ t) := by
  have eq : subst σ t = subst τ t := by
    refine (subst_eq_iff_agree_freeVariables ..).mpr fun i mem => ?_
    have bad := (Tm.mem_support t i).mpr mem
    rw [none] at bad
    contradiction
  rw [eq]
  exact .same _

theorem Related.applied (plain : plainTerms T) (v : Term m) (allowed : contextTerm v)
    {σ τ : Assignment m n} (each : ∀ i, Related T (σ i) (τ i)) :
    Related T (subst σ v) (subst τ v) := by
  induction v generalizing n with
  | var i => exact each i
  | app f x l r =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp allowed
    exact .app (l left each) (r right each)
  | lam u ih =>
    rw [subst,subst]
    refine .lam (ih allowed ?_)
    intro i
    cases i using Fin.cases with
    | zero => exact .same _
    | succ i => exact (each i).scoped plain wk
  | _ =>
    apply Related.same_of_substitution
    exact of_decide_eq_true allowed

#print axioms Related.expanded
#print axioms Related.applied

end DependentJudgments.Motion.Display

namespace FamilyReading.Receiving

open IndCompiler.Contextual
open Motion.Display (Related plainTerms contextTerm FixedHeads)

variable {A B : Program} {h : Hop} {a : ActionOf A B} {n : Nat}

def portContexts (a : ActionOf A B) :=
  (List.finRange A.root.judgments.length).all fun i =>
    (List.finRange (B.root.judgments.get (a.val.ports i).index).count).all fun j =>
      contextTerm ((a.val.ports i).values j)

structure DisplayAction (a : ActionOf A B) : Prop where
  fixed : FixedHeads a.val.symbols
  ports : ∀ i j, contextTerm ((a.val.ports i).values j)

theorem display_action (parsed : action h A B = some a.val) (yes : portContexts a) :
    DisplayAction a := by
  refine ⟨fun k => (OperatorSubstitution.collection_heads (action_iff.mp parsed).1 k).2,?_⟩
  intro i j
  exact List.all_eq_true.mp (List.all_eq_true.mp yes i (List.mem_finRange _)) j (List.mem_finRange _)

namespace Renames

theorem pairs {m : Nat} {xs ys : Assignment m n} {p : Term n × Term n} :
    p ∈ (forward xs).zip (forward ys) ↔ ∃ i, (xs i,ys i) = p := by
  constructor
  · intro inList
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp inList
    rw [List.getElem_zip] at eq
    exact ⟨(⟨i,by simpa [forward] using hi⟩ : Fin m).rev,
      by simpa only [forward,List.getElem_ofFn] using eq⟩
  · rintro ⟨i,rfl⟩
    refine List.mem_iff_getElem.mpr ⟨i.rev.val,by simpa [forward] using i.rev.isLt,?_⟩
    simp only [List.getElem_zip,forward,List.getElem_ofFn]
    change (xs i.rev.rev,ys i.rev.rev) = _
    rw [Fin.rev_rev]

end Renames

namespace DisplayAction

variable (f : DisplayAction a) (simple : plainTerms A.root)

include f simple

theorem call {x y : Call A.root.judgments n} (matched : x.index = y.index)
    (all : ∀ p ∈ (forward x.values).zip (forward y.values), Related A.root p.1 p.2) :
    ∀ p ∈ (forward (a.val.call x).values).zip (forward (a.val.call y).values),
      Related B.root p.1 p.2 := by
  obtain ⟨i,xs⟩ := x
  obtain ⟨j,ys⟩ := y
  change i = j at matched
  subst j
  intro p inList
  obtain ⟨l,rfl⟩ := Renames.pairs.mp inList
  change Related B.root
    (subst (a.val.arguments xs) ((a.val.ports i).values l))
    (subst (a.val.arguments ys) ((a.val.ports i).values l))
  refine Related.retarget simple (Related.applied simple _ (f.ports i l) ?_)
  intro slot
  exact Related.expanded simple f.fixed (all _ (Renames.pairs.mpr ⟨slot,rfl⟩))

theorem display (x y : A.Claim) (shown : Program.Shows y x) :
    Program.Shows (a.claim y) (a.claim x) := by
  obtain ⟨⟨n,Γ,hs,g⟩,ok⟩ := y
  obtain ⟨v,formed⟩ := x
  obtain ⟨fuel,seen⟩ := shown
  obtain ⟨h,ks,ps,rfl,facts,fields,all⟩ := Motion.Display.agrees_sound A.root seen
  have mapped : ∀ q, q ∈ hs.map a.val.call ↔ q ∈ ks.map a.val.call := by
    intro q
    simp only [List.mem_map,facts]
  suffices next : ∃ zs, Motion.fields (a.val.goal g) (a.val.goal h) = some zs ∧
      ∀ p ∈ zs, Related B.root p.1 p.2 by
    obtain ⟨zs,compared,each⟩ := next
    exact Motion.Display.agrees_complete _ mapped compared each
  cases g <;> cases h <;> try contradiction
  case judgment.judgment x y =>
    simp only [Motion.fields] at fields
    split at fields
    · rename_i eq
      cases fields
      have same : (a.val.call x).index = (a.val.call y).index :=
        congrArg (fun i => (a.val.ports i).index) eq
      simp only [OpenAction.goal,Motion.fields,same,↓reduceIte]
      exact ⟨_,rfl,f.call simple eq all⟩
    · contradiction
  all_goals
    simp only [Motion.fields,Option.some.injEq] at fields
    subst ps
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at all
    simp only [OpenAction.goal,OpenAction.endpoint,Motion.fields,Option.some.injEq,
      exists_eq_left',List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    repeat' apply And.intro
    all_goals (apply Related.expanded simple f.fixed; tauto)

#print axioms display

end DisplayAction
end FamilyReading.Receiving
end Mettapedia.GSLT.Compilation.Correctness
