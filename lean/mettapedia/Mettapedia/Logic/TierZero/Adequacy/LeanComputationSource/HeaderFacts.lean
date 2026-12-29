module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyBoundary
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InductiveFiles
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldSorting
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Which hypotheses an inductive header can supply

A declaration opens the levels first, then its parameters and families.
Recover the level equations at their final positions to reuse the
library lookup theorem under this actual order of binders.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace HeaderFacts

open Elimination (inside block)
open FormationSpine (Header wrap enter lift)
open Files (Names Issued)
open HeadLevels (localContext)
open FamilyBoundary (Binder)
open LevelAgreement (context hypotheses parameters)
open Mettapedia.GSLT.LanguageDef
open ParametricSource (ParameterTerms)
open LogicRange (numbers)
open SuppliedJudgments (moved moved_unit)

section
variable {K : Frame (Constructor.signature Terms Empty)}
  {Γ Δ : List (Ty H Empty)} {hs ts : Facts Judged K Γ}

/-- Keep the earlier facts in order, ignoring the implementation's
choice of where to insert the level equations. -/
def Supported (hs ts : Facts Judged K Γ) : Prop :=
  ∀ a ∈ hs, a ∈ ts ∨ ∃ x : Var Γ level, a = sameLevel (.var x) (.var x)

theorem Supported.parameter (h : Supported hs ts) (t : T K Γ expr) :
    Supported (inside hs t) (inside ts t) := by
  intro a mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact .inl (List.mem_cons_self ..)
  obtain ⟨prior,live,rfl⟩ := List.mem_map.mp rest
  rcases h prior live with kept | ⟨x,rfl⟩
  · exact .inl (List.mem_cons_of_mem _ (List.mem_map_of_mem kept))
  · exact .inr ⟨.succ x,rfl⟩

theorem Supported.former (h : Supported hs ts) (t : T K Γ expr) :
    Supported (BlockFormation.withFormer hs t) (BlockFormation.withFormer ts t) := by
  intro a mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact .inl (List.mem_cons_self ..)
  exact (h.parameter t a rest).imp (List.mem_cons_of_mem _) id

theorem Supported.enter (h : Supported hs ts) (hdr : Header K Γ Δ) :
    Supported (FormationSpine.enter hdr hs) (FormationSpine.enter hdr ts) := by
  induction hdr with
  | stop => exact h
  | parameter a _ ih => exact ih (h.parameter a)
  | former a _ ih => exact ih (h.former a)

theorem last {s a : Ty H Empty} {Ω : List (Ty H Empty)} (ne : s ≠ a) (x : Var (a :: Ω) s) :
    ∃ y : Var Ω s, x = .succ y := by
  cases x with
  | zero => exact (ne rfl).elim
  | succ y => exact ⟨y,rfl⟩

theorem extensions (hdr : Header K Γ Δ) :
    ∃ k, Δ = List.replicate k expr ++ Γ := by
  induction hdr with
  | stop => exact ⟨0,rfl⟩
  | parameter _ _ ih | former _ _ ih =>
    obtain ⟨k,eq⟩ := ih
    refine ⟨k+1,?_⟩
    rw [eq,List.replicate_succ',List.append_assoc]
    rfl

theorem extend_facts {A : ClosedJudgment Judged K → Prop} (subset : hs ⊆ ts) {j : J K Γ}
    (derived : From A ⟨Γ,hs,j⟩) : From A ⟨Γ,ts,j⟩ := by
  have stable : Instances.Stable (equality.instances (declared logicText.judgments) ⊔ Lines A : Instances LogicRange.Judged K) :=
    equality_stable.instances.sup (lines_stable A)
  have use := (pageOf logicText).derivesBy_moved stable derived Γ (unit K) ts
    (fun h mem => (moved_unit h).symm ▸ subset mem)
  rw [moved_unit] at use
  exact use
end

variable {N : Type} (M : Places N) (Δ : List (Ty H Empty)) {U : Nat}
  {hs ts : Facts LogicRange.Judged (Names N) (context Δ U)}

theorem start (N : Type) (n : Nat) : Supported (Ordinary.context N n) [] := by
  induction n with
  | zero => exact fun _ none => (List.not_mem_nil none).elim
  | succ n ih =>
    intro j h
    rcases List.mem_cons.mp h with rfl | rest
    · exact .inr ⟨.zero,rfl⟩
    obtain ⟨a,prior,rfl⟩ := List.mem_map.mp rest
    rcases ih a prior with none | ⟨x,rfl⟩
    · exact (List.not_mem_nil none).elim
    · exact .inr ⟨.succ x,rfl⟩


/-- A level variable below the original term telescope is exactly one
of the declared parameters. No extra equalities of levels are needed. -/
theorem parameter (ordinary : ∀ a ∈ Δ, a = expr) (x : Var (context Δ U) level) :
    sameLevel (.var x) (.var x) ∈ hypotheses (B := Names N) noParameters M Δ U := by
  induction Δ with
  | nil =>
    let i := CommonABT.index (S := ParameterTerms Terms (Names N)) x
    have lt : i < U := by
      have bound := CommonABT.index_lt (S := ParameterTerms Terms (Names N)) x
      simp only [context,List.nil_append,List.length_replicate] at bound
      exact bound
    have val : parameters (B := Names N) noParameters M [] U i = .var x := by
      apply (coding numbers noParameters M).tree_injective
      refine (LevelAgreement.code_parameter _ _ _ _ _).trans ?_
      rw [LevelAgreement.positions,ite_eq_left lt,List.length_nil,Nat.zero_add]
      rfl
    refine List.mem_map.mpr ⟨i,List.mem_range.mpr lt,?_⟩
    simp only [val]
    rfl
  | cons a Δ ih =>
    have ax := ordinary a (List.mem_cons_self ..)
    subst a
    obtain ⟨y,rfl⟩ := last (by decide : (level (U := Empty)) ≠ expr) x
    ·
      have here := ih (fun a mem => ordinary a (List.mem_cons_of_mem _ mem)) y
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp here
      refine List.mem_map.mpr ⟨i,hi,?_⟩
      have value : Elimination.under (parameters (B := Names N) noParameters M Δ U i) =
          parameters noParameters M (expr :: Δ) U i :=
        FieldSorting.push_parameter (B := Names N) noParameters M Δ U i
      have moved := congrArg (fun (t : J (Names N) (context Δ U)) => t.weaken [expr]) eq
      rw [← value]
      exact moved


theorem enough (hdr : Header (Names N) (Ordinary.params U) (context Δ U)) :
    enter hdr (Ordinary.context N U) ⊆ localContext M Δ (enter hdr []) := by
  obtain ⟨k,eq⟩ := extensions hdr
  unfold context Ordinary.params at eq
  rw [List.append_nil] at eq
  have shape := List.append_cancel_right eq
  have terms : ∀ a ∈ Δ, a = expr := by
    rw [shape]
    intro a mem
    exact (List.mem_replicate.mp mem).2
  intro j mem
  rcases (start N U).enter hdr j mem with term | ⟨x,rfl⟩
  · exact List.mem_append_right _ term
  · exact List.mem_append_left _ (parameter M Δ terms x)

/-- A declaration judged in the order of the file can be queried
in the level context used by the head and argument comparisons. -/
theorem regroup {A : ClosedJudgment Judged (Names N) → Prop}
    (hdr : Header (Names N) (Ordinary.params U) (context Δ U))
    (l : T (Names N) (Ordinary.params U) level)
    (e : T (Names N) (Ordinary.params U) elimination)
    (b : T (Names N) (context Δ U) block)
    (lines : ∀ j, A j → BlockFormation.Separate j)
    (ok : From A ⟨_,Ordinary.context N U,BlockFormation.formed l e (wrap hdr b)⟩) :
    From A ⟨_,localContext M Δ (enter hdr []),BlockFormation.formed (lift hdr l) (lift hdr e) b⟩ := by
  have safe := fun j h => (InductiveFiles.levels N U j h).1
  exact extend_facts (enough M Δ hdr) ((FormationSpine.formation_iff lines safe hdr l e b).mp ok).2


open HeadInstantiation (Opens inContext)
open HeadLevels (origin instanceAt)
open NamedContainer (TermAt family)
open InductiveAdmission (declaration firstAt)
open NestedWidth (Layers)
open Mettapedia.Languages.Lean
open DeclaredFeatures (recTy)
open ConstructorLookup (pos)
open FieldIndices (Scope)
open DeclarationOrder (Allows)
open Articles (Policy)
open UnseenValues (forAll)

variable (I : GuardedPremises.Interpretation (Names N))
  {lib : List (N × Files.Says N)} {name : N} {ls : List VLevel}
  {revision : Revision} {imp : Bool} {policy : Recursors.Policy}
  {n : TermAt N Δ U level} {r : TermAt N Δ U recTy} {S : Files.Says N}
  {K : List (Ty H Empty)} {d : InductDecl}
  {env : Scope (Names N) (context Δ U)}
  {h : Header (Names N) (context Δ U) K}
  {tail : T (Names N) K block} {p m : Nat}
  {k : TermAt N Δ U pos} {args : List (TermAt N Δ U expr)} {type : TermAt N Δ U expr}
  {body : T (Names N) (expr :: context Δ U) block}
  (ordered : (lib.map (·.1)).Nodup) (wf : ∀ u ∈ ls, u.WF U) (prior : (name,S) ∈ lib)
  (opened : Opens (origin M Δ U) (inContext (context Δ U) S) ls.reverse
    (declaration n (RecursorTarget.describe revision imp policy) r (wrap h tail)))
  (rendered : PublicHeader.render env d = some ⟨_,h⟩)
  (pending : Layers (Names N) tail p)
  (further : Layers (Names N) body m)
  {P : Policy} {hdr : Header (Names N) (Ordinary.params U) (context Δ U)}
  {lev : T (Names N) (Ordinary.params U) level}
  {mode : T (Names N) (Ordinary.params U) elimination}
  {recursor : T (Names N) (Ordinary.params U) recTy}

include ordered wf prior opened rendered pending further

/-- At the actual library boundary. No hypothesis about the contents
of the context is supplied by the caller. -/
theorem published (accepted : Allows I P lib (forAll U (declaration lev mode recursor
      (wrap hdr (family Δ (instanceAt M Δ U name ls) k args type body))))) :
    k = firstAt noSorts ∧ policy.k = false ∧ args.length = d.nparams ∧ d.norig ≤ m + 1 := by
  have check := ((InductiveFiles.allows_iff I _ _ _ _).mp accepted).1
  have formed := regroup M Δ hdr lev mode _ (fun j ok => (InductiveFiles.prior_lines j ok).1) check
  have localFacts := FamilyBoundary.under_header (hs := []) hdr
    (fun _ none => (List.not_mem_nil none).elim)
  exact FamilyBoundary.constraints M I Δ ordered wf prior opened rendered pending further localFacts formed

/-- Indices are not extra parameters. For example, an additional
computed index still counts as a surplus argument. -/
theorem surplus (extra : d.nparams < args.length) :
    ¬Allows I P lib (forAll U (declaration lev mode recursor
      (wrap hdr (family Δ (instanceAt M Δ U name ls) k args type body)))) := by
  intro valid
  have width := (published M Δ I ordered wf prior opened rendered pending further valid).2.2.1
  exact (Nat.ne_of_lt extra) width.symm

/-- In a mutual group the other public members must also fit. -/
theorem missing_member (short : m + 1 < d.norig) :
    ¬Allows I P lib (forAll U (declaration lev mode recursor
      (wrap hdr (family Δ (instanceAt M Δ U name ls) k args type body)))) := by
  intro valid
  have enough := (published M Δ I ordered wf prior opened rendered pending further valid).2.2.2
  exact (Nat.not_le_of_lt short) enough


open DeclarationOrder (after Library)
open Articles (publishing)

omit ordered wf prior opened rendered pending further in
theorem prefix_names [DecidableEq N] {p : Policy} {xs ys : List (publishing N p).Step} {old : Library N}
    (initial : (old.map (·.1)).Nodup)
    (names : (publishing N p).Scoped (old.map (·.1)) (xs ++ ys)) :
    ((after old xs).map (·.1)).Nodup := by
  induction xs generalizing old with
  | nil => exact initial
  | cons step xs ih =>
    cases step with
    | «lemma» _ => exact False.elim names
    | require _ => exact ih initial names.2
    | publish c s =>
      exact ih (old := (c,s) :: old) (List.nodup_cons.mpr ⟨names.1.1,initial⟩) names.2

omit ordered prior opened rendered pending further in
/-- The caller need not supply the earlier statement. Recover it and
the opened instance from the judgment at publication. -/
theorem witness (accepted : Allows I P lib (forAll U (declaration lev mode recursor
      (wrap hdr (family Δ (instanceAt M Δ U name ls) k args type body))))) :
    k = firstAt noSorts ∧ ∃ s n o r b x, (name,s) ∈ lib ∧
      Opens (origin M Δ U) (inContext (context Δ U) s) ls.reverse (declaration n o r b) ∧
      ContainerInstance.Consumes b args x := by
  have check := ((InductiveFiles.allows_iff I _ _ _ _).mp accepted).1
  have formed := regroup M Δ hdr lev mode _ (fun j ok => (InductiveFiles.prior_lines j ok).1) check
  have binders := FamilyBoundary.under_header (hs := []) hdr
    (fun _ none => (List.not_mem_nil none).elim)
  have visible := fun j h => (binders j h).separate.1
  have ambient := NamedContainer.levels M Δ visible
  have external : ∀ a, Issued lib a → BlockFormation.Clear a ∧ NestedExpansion.Clear a ∧
      ContainerInstance.Clear a := by
    rintro _ ⟨_,_,rfl⟩
    constructor
    · nofun
    · exact ⟨by nofun,by nofun⟩
  have start := (NestedExpansion.entrance (lift hdr lev) (lift hdr mode) (fun a h => (external a h).1)
    (fun a h => (ambient a h).2.2.1)).mp formed
  obtain ⟨head,n,o,r,b,x,look,args,_⟩ := NestedExpansion.first_member
    (fun a h => (external a h).2.1) (fun a h => (ambient a h).2.1)
    (lift hdr lev) (lift hdr mode) (fun a h => (external a h).2.2) (fun a h => (ambient a h).1)
    _ (instanceAt M Δ U name ls) k args type body _ start
  obtain ⟨s,inLib,instanceOf⟩ := (HeadInstantiation.obtains_iff M I Δ
    (fun a h => ⟨(visible a h).named,(visible a h).issue,(visible a h).universeFact⟩) wf).mp
    ((from_iff I _).mp look)
  exact ⟨head,s,n,o,r,b,x,inLib,instanceOf,args⟩

section
variable [DecidableEq N] {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
  {c : N} {xs ys : List (publishing N P).Step}
include I

omit ordered prior in
theorem in_file (provided : (name,S) ∈ after [] xs)
    (file : Execution.Checks F P [] (xs ++ .publish c (forAll U (declaration lev mode recursor
      (wrap hdr (family Δ (instanceAt M Δ U name ls) k args type body)))) :: ys)) :
    k = firstAt noSorts ∧ policy.k = false ∧ args.length = d.nparams ∧ d.norig ≤ m + 1 := by
  have order := prefix_names (old := []) (xs := xs) (by exact List.nodup_nil) (DeclarationOrder.scoped_steps file)
  exact published M Δ I order wf provided opened rendered pending further
    (DeclarationOrder.before_publish I M file)

omit ordered prior opened rendered pending further in
/-- A later publication is too late, even if its statement and
arity match perfectly. -/
theorem future (missing : name ∉ (after [] xs).map (·.1)) :
    ¬Execution.Checks F P [] (xs ++ .publish c (forAll U (declaration lev mode recursor
      (wrap hdr (family Δ (instanceAt M Δ U name ls) k args type body)))) :: ys) := by
  intro file
  obtain ⟨_,s,_,_,_,_,_,mem,_⟩ := witness M Δ I wf (DeclarationOrder.before_publish I M file)
  exact missing (List.mem_map.mpr ⟨(name,s),mem,rfl⟩)

end

end HeaderFacts
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
