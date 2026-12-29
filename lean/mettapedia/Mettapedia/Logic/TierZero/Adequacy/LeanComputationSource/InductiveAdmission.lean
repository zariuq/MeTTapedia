module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FormationSpine
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The inductive declaration boundary

Read the declaration clause with its fresh head and retain all three
obligations. The elimination permission and the computation of a
recursor are separate from formation of the declaration.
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

namespace InductiveAdmission
open Articles (Policy policy scheme admittedAt admitted)
open UnseenValues (head constAt operationOf secondOf)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Elimination (block ask askAt)
open ConstructorLookup (pos)
open DeclaredFeatures (recTy)
open BlockFormation (formed formedAt)

def sites : List Nat := evaluated% [names.idxOf "Declare"]
def otherSites : List Nat := evaluated%
  (["Axiom","Definition","Theorem","Opaque","Polymorphic",
    "DeclareQuotient","DeclareTexts","DeclareEncoding","DeclareRule",
    "EqualPropositions","Choice","EqualClasses"].map names.idxOf)
def declarationId : Nat := evaluated% (operationNames.idxOf "Inductive")

def elsewhere : SchemeTree → Bool
  | .node (.inl (.judgment _ _)) (.cons _ _ (.cons _ (.node (.inl (.operation i _)) _) _)) =>
    !(i == declarationId)
  | _ => false

def separateAt : Nat → Bool := Focus.testAt elsewhere otherSites
kernel_checks separate : separateAt below 12

theorem covers : Focus.Covers (judgment% "admitted") sites otherSites elsewhere where
  all := by kernel_reflexivity
  other := separate

theorem distinct (t : SchemeTree) (h : elsewhere t = true) (ss : List SortCode) (vs : List Tree) :
    (secondOf (instanceOf ss vs 0 t)).bind operationOf ≠ some declarationId := by
  match t,h with
  | .node (.inl (.judgment j js)) (.cons n p (.cons m (.node (.inl (.operation i ls)) fs) rest)), h =>
    have root : (secondOf (instanceOf ss vs 0 (.node (.inl (.judgment j js))
        (.cons n p (.cons m (.node (.inl (.operation i ls)) fs) rest))))).bind operationOf = some i :=
      by kernel_rfl
    rw [root]
    intro eq
    have ne : (!(i == declarationId)) = true := h
    simp [Option.some.inj eq] at ne

theorem goal_arity : H "Goal" = some 0 := by decide +kernel
abbrev goal {V : Type} : Ty H V := .con "Goal" [] goal_arity

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

section
variable (τ : Parameter [] → Ty H V)

def declarationAt (l : T B Γ level) (e : T B Γ elimination) (r : T B Γ recTy)
    (b : T B Γ block) : T B Γ scheme :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Inductive"),τ⟩,rfl⟩)
    (.cons l (.cons e (.cons r (.cons b .nil))))

def memberAt (h : T B Γ head) (i : T B Γ pos) : T B Γ head :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Member"),τ⟩,rfl⟩) (.cons h (.cons i .nil))

def recursorAt (d : T B Γ head) (l : T B Γ level) : T B Γ head :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Recursor"),τ⟩,rfl⟩) (.cons d (.cons l .nil))

def typeOfAt (h : T B Γ head) : T B Γ goal :=
  .op (.inl ⟨.declared ⟨.inl (operation% "TypeOf"),τ⟩,rfl⟩) (.cons h .nil)

def abstractHead {s : Ty H V} (t : T B (head :: Γ) s) : T B Γ (.arrow head s) :=
  .op (.inl ⟨.lambda head s,rfl⟩)
    (kernel! (show Args (ParametricSource.ParameterTerms Terms B) [([head],s)] Γ from .cons t .nil))

def recursionAt (h : T B Γ head) (m : T B Γ level) (i : T B Γ pos) (r : T B Γ recTy)
    (p s : T B Γ (.arrow head expr)) (j : T B Γ (.arrow head block))
    (b : T B Γ block) (g : T B Γ goal) (x y t : T B Γ expr) : J B Γ :=
  ⟨⟨.inl (judgment% "recursion"),τ⟩,.cons h (.cons m (.cons i (.cons r
    (.cons p (.cons s (.cons j (.cons b (.cons g (.cons x (.cons y (.cons t .nil)))))))))))⟩

/-- At admission the cursor starts at the first family and the motive
targets Prop. The parameter and recursor functions bind a head, while
the repeated block is constant in its extra argument. -/
def startAt (h : T B Γ head) (r : T B Γ recTy) (j : T B (head :: Γ) block)
    (b : T B Γ block) (x y t : T B Γ expr) : J B Γ :=
  recursionAt τ h (zeroAt τ) (firstAt τ) r
    (abstractHead (constAt τ (.var .zero)))
    (abstractHead (constAt τ (recursorAt τ (.var .zero) (zeroAt τ))))
    (abstractHead j) b (typeOfAt τ (memberAt τ h (firstAt τ))) x y t
end

abbrev declaration (l : T B Γ level) (e : T B Γ elimination) (r : T B Γ recTy)
    (b : T B Γ block) := declarationAt noSorts l e r b

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def declare : Rule :=
  let E := scope (names := []) [("p",policy),("l",level),("E",elimination),("r",recTy),("B",block),
    ("L",.arrow head expr),("R",.arrow head expr),("Y",.arrow head expr)]
    [("L",1),("R",1),("Y",1),("p",0),("l",0),("E",0),("r",0),("B",0),("L",0),("R",0),("Y",0)]
  let p : T (unknowns E) [] policy := .op (.inr (.mk (0 : Fin 8))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (1 : Fin 8))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (2 : Fin 8))) .nil
  let r {Ω} : T (unknowns E) Ω recTy := .op (.inr (.mk (3 : Fin 8))) .nil
  let b {Ω} : T (unknowns E) Ω block := .op (.inr (.mk (4 : Fin 8))) .nil
  let x : T (unknowns E) [head] expr := .op (.inr (.mk (5 : Fin 8))) (.cons (.var .zero) .nil)
  let y : T (unknowns E) [head] expr := .op (.inr (.mk (6 : Fin 8))) (.cons (.var .zero) .nil)
  let t : T (unknowns E) [head] expr := .op (.inr (.mk (7 : Fin 8))) (.cons (.var .zero) .nil)
  .mk [] E ([premise [] (formed l e b),premise [] (ask l b e),
    .claim ⟨[head],[],startAt noSorts (.var .zero) r b b x y t⟩],
    admitted p (declaration l e r b))

theorem read : readings (withRules logicText sourceRules) = .ok [declare] := by kernel_reflexivity

theorem present : [declare] = (part (found logicText) sites).map (·.within sourceRules) := by
  have inside : ∀ i ∈ sites, i < logicText.rules.length := by
    have result : sites.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp result i mem)
  exact Except.ok.inj (read.symm.trans (readings_part logic_coded.1 inside))

end


open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub)

abbrev shift {s : Ty H V} (t : T B Γ s) : T B (head :: Γ) s :=
  weaken (S := ParametricSource.ParameterTerms Terms B) t

/-- The extra unused head in the constant function on blocks must
not capture the outer head or a reference to the current declaration. -/
def beneathTwo {s : Ty H V} (t : T B Γ s) : T B (head :: head :: Γ) s :=
  Mettapedia.OSLF.Binding.bind (joinSub (dependencies := [])
    (argsToSub (S := ParametricSource.ParameterTerms Terms B) .nil)
    (GuardedPremises.liftCaller [head] (GuardedPremises.liftCaller [head] (unit (Δ := Γ) B)))) t

theorem beneathTwo_eq {s : Ty H V} (t : T B Γ s) : beneathTwo t = shift (shift t) := by
  simp only [shift,weaken,rename_comp]
  exact Mettapedia.OSLF.Binding.bind_var_eq_rename _ _

noncomputable def test (r : T B Γ recTy) (b : T B Γ block) (x y t : T B (head :: Γ) expr) :
    J B (head :: Γ) :=
  startAt noSorts (.var .zero) (shift r) (shift (shift b)) (shift b) x y t

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

section
variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem declare_use (θ : Given declare σ B Γ) :
    let p : T B Γ policy := kernel! θ (0 : Fin 8)
    let l : T B Γ level := kernel! θ (1 : Fin 8)
    let e : T B Γ elimination := kernel! θ (2 : Fin 8)
    let r : T B Γ recTy := kernel! θ (3 : Fin 8)
    let b : T B Γ block := kernel! θ (4 : Fin 8)
    let x : T B (head :: Γ) expr := kernel! θ (5 : Fin 8)
    let y : T B (head :: Γ) expr := kernel! θ (6 : Fin 8)
    let t : T B (head :: Γ) expr := kernel! θ (7 : Fin 8)
    Goes C D hs declare σ θ ↔
      (D ⟨Γ,hs,formed l e b⟩ ∧ D ⟨Γ,hs,ask l b e⟩ ∧
        D ⟨head :: Γ,FamilyFormation.below head hs,test r b x y t⟩ →
        D ⟨Γ,hs,admitted p (declaration l e r b)⟩) := by
  intro p l e r b x y t
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,formedAt (image σ) (written l) (written e) (written b)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,askAt (image σ) (written l) (written b) (written e)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq,written_eq])
  · exact .trans (b := ⟨head :: Γ,FamilyFormation.below head hs,startAt (image σ) (.var .zero)
      (writtenBelow head r) (beneathTwo b) (writtenBelow head b) (writtenAtVar x) (writtenAtVar y) (writtenAtVar t)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenBelow_eq,beneathTwo_eq,writtenBelow_eq,
        writtenAtVar_eq,writtenAtVar_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := admittedAt (image σ) (written p)
      (declarationAt (image σ) (written l) (written e) (written r) (written b)))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,written_eq,written_eq,written_eq])

end

/-- What the fresh-head calculation must supply. Neither a proof of
formation alone nor a positive mode test creates these witnesses. -/
def Method (D : Query Judged B → Prop) (hs : Facts Judged B Γ) (r : T B Γ recTy)
    (b : T B Γ block) : Prop :=
  ∃ x y t, D ⟨head :: Γ,FamilyFormation.below head hs,test r b x y t⟩

def Needs (D : Query Judged B → Prop) (hs : Facts Judged B Γ) (l : T B Γ level)
    (e : T B Γ elimination) (r : T B Γ recTy) (b : T B Γ block) : Prop :=
  D ⟨Γ,hs,formed l e b⟩ ∧ D ⟨Γ,hs,ask l b e⟩ ∧ Method D hs r b

def Introduces (D : Query Judged B → Prop) : Prop :=
  ∀ {Ω} {hs : Facts Judged B Ω} (p : T B Ω policy) {l e r b},
    Needs D hs l e r b → D ⟨Ω,hs,admitted p (declaration l e r b)⟩

private def eight {P : Fin 8 → Type}
    (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4) (f : P 5) (g : P 6) (h : P 7) :
    ∀ i, P i := fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | 7 => h

variable (C) in
theorem intro_iff :
    (∀ r ∈ part (found logicText) sites, r.Holds B C D) ↔ Introduces D := by
  have within : (∀ r ∈ part (found logicText) sites, r.Holds B C D) ↔
      (∀ r ∈ [declare], r.Holds B C D) := by
    rw [present,List.forall_mem_map]
    rfl
  rw [within]
  simp only [List.mem_singleton,forall_eq]
  constructor
  · rintro pass Ω hs p l e r b ⟨ready,permitted,x,y,t,witness⟩
    exact (declare_use hs noSorts (eight (kernel! p) (kernel! l) (kernel! e) (kernel! r)
      (kernel! b) (kernel! x) (kernel! y) (kernel! t))).mp (pass _ _ _ hs) ⟨ready,permitted,witness⟩
  · intro step
    exact fun _ σ θ hs => (declare_use hs σ θ).mpr (fun h => step _ ⟨h.1,h.2.1,_,_,_,h.2.2⟩)

theorem introduces (d : (pageOf logicText).Closed B D) : Introduces D := by
  obtain ⟨C⟩ := exists_interpretation B
  have known := ((closed_iff_readings (readings_found logic_coded.1) B C D).mp ((closedOf_split _ C
    (ofClaims_of_fits fits_logic) D).mp (((pageOf logicText).closed_logic B C D).mpr d))).2
  intro Ω hs p l e r b step
  exact (intro_iff C).mp (fun u mem => known u (mem_of_part mem)) p step


def Recovers (D : Query Judged B → Prop) (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, Ordinary.Clear a) →
    ∀ p l e r b, q.conclusion = admitted p (declaration l e r b) → Needs D q.hypotheses l e r b

omit [DecidableEq V] in
theorem other {q : Query Judged B} (h : Ordinary.Clear q.conclusion) : Recovers D q :=
  fun _ _ _ _ _ _ same => False.elim (h (congrArg (fun u => u.head.index) same))

theorem closed (d : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (fun q => D q ∧ Recovers D q) := by
  obtain ⟨C⟩ := exists_interpretation B
  refine covers.closed C d (fun mem hs => other (hs _ mem) hs)
    (fun q apart => other apart) ?_ ((intro_iff C).mpr ?_)
  · intro t h ss vs q shap _ p l e r b eq
    apply False.elim
    apply distinct t h ss vs
    rw [← shap,eq]
    kernel_rfl
  · rintro Ω hs p l e r b ⟨formedBlock,mode,x,y,t,h⟩
    have facts : Needs D hs l e r b := ⟨formedBlock.1,mode.1,x,y,t,h.1⟩
    refine ⟨introduces d p facts, fun _ _ _ _ _ _ same => ?_⟩
    cases same
    exact facts

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}

/-- No imported name can act as a premise admitting a fresh inductive.
The same requirements hold under the sealed and the open policy. -/
theorem declaration_iff (clean : ∀ a, A a → Ordinary.Clear a) (localFacts : ∀ a ∈ hs, Ordinary.Clear a)
    (p : T B Γ policy) (l : T B Γ level) (e : T B Γ elimination) (r : T B Γ recTy) (b : T B Γ block) :
    From A ⟨Γ,hs,admitted p (declaration l e r b)⟩ ↔ Needs (From A) hs l e r b := by
  refine ⟨fun h => ?_, introduces (pageOf logicText).derivesBy_closed p⟩
  refine (h _ (closed (D := From A) (pageOf logicText).derivesBy_closed) ?_).2 localFacts p l e r b rfl
  intro ps q rule all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), other ?_⟩
  rcases rule with law | line
  · cases law
    nofun
  · cases line with
    | line _ hit => exact clean _ hit

theorem policy_independent (clean : ∀ a, A a → Ordinary.Clear a) (localFacts : ∀ a ∈ hs, Ordinary.Clear a)
    (p q : T B Γ policy) (l : T B Γ level) (e : T B Γ elimination) (r : T B Γ recTy) (b : T B Γ block) :
    From A ⟨Γ,hs,admitted p (declaration l e r b)⟩ ↔
      From A ⟨Γ,hs,admitted q (declaration l e r b)⟩ :=
  (declaration_iff clean localFacts p l e r b).trans (declaration_iff clean localFacts q l e r b).symm

theorem levels_iff (clean : ∀ a, A a → Ordinary.Clear a) (localFacts : ∀ a ∈ hs, Ordinary.Clear a)
    (p : Policy) (n : Nat) (l : T B (List.replicate n level ++ Γ) level)
    (e : T B (List.replicate n level ++ Γ) elimination)
    (r : T B (List.replicate n level ++ Γ) recTy) (b : T B (List.replicate n level ++ Γ) block) :
    From A ⟨Γ,hs,admitted p.term (UnseenValues.forAll n (declaration l e r b))⟩ ↔
      Needs (From A) (Ordinary.withLevels (hs := hs) n) l e r b := by
  rw [Ordinary.all_iff clean localFacts]
  apply declaration_iff clean
  clear l e r b
  induction n with
  | zero => exact localFacts
  | succ n ih =>
    exact Ordinary.level_clear ih

end InductiveAdmission
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
