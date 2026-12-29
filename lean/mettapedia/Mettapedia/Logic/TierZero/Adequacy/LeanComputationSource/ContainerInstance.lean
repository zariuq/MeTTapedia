module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopeSubstitution
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndexedAdmission
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Introductions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Instantiating a container for nested recursion

Each application consumes one common parameter of the original declaration.
The argument is shifted below the abstract head and substituted into
the body of the parameter without capturing a variable.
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

namespace ContainerInstance
open ConstructorLookup (pos)
open DeclaredFeatures (recTy)
open Elimination (block paramAt)
open AppliedFamily (appAt)
open UnseenValues (head constAt saysAt const headSays)
open InductiveAdmission (abstractHead memberAt declarationAt declaration)
open Introductions (Predicate ReadingOf)

def sites : List Nat := evaluated%
  (["InstanceStart","InstanceParameter"].map names.idxOf)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

def askAt (τ : Parameter [] → Ty H V)
    (a : T B Γ expr) (g : T B Γ head) (k : T B Γ pos)
    (q : T B (head :: Γ) expr) (b : T B Γ block) : J B Γ :=
  ⟨⟨.inl (judgment% "instance"),τ⟩,
    .cons a (.cons g (.cons k (.cons (abstractHead q) (.cons b .nil))))⟩

abbrev ask (a : T B Γ expr) (g : T B Γ head) (k : T B Γ pos)
    (q : T B (head :: Γ) expr) (b : T B Γ block) := askAt noSorts a g k q b

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def start : Rule :=
  let E := scope (names := []) [("g",head),("k",pos),("l",level),("E",elimination),("r",recTy),
    ("B",block)]
  let g : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 6))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 6))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (2 : Fin 6))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (3 : Fin 6))) .nil
  let r : T (unknowns E) [] recTy := .op (.inr (.mk (4 : Fin 6))) .nil
  let b : T (unknowns E) [] block := .op (.inr (.mk (5 : Fin 6))) .nil
  .mk [] E ([premise [] (headSays g (declaration l e r b))],
    ask (const (memberAt noSorts g k)) g k (const (.var .zero)) b)

def applyParameter : Rule :=
  let E := beneath (selection := sourceRules) [("q",[head])] <|
    scope (names := []) [("F",expr),("a",expr),("g",head),("k",pos),("q",.arrow head expr),
      ("A",expr),("B",.arrow expr block)]
    [("q",1),("B",1),("q",1),("B",1),("F",0),("a",0),("g",0),("k",0),("q",0),("A",0),("B",0)]
  let f : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 7))) .nil
  let a {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (1 : Fin 7))) .nil
  let g : T (unknowns E) [] head := .op (.inr (.mk (2 : Fin 7))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (3 : Fin 7))) .nil
  let q : T (unknowns E) [head] expr := .op (.inr (.mk (4 : Fin 7))) (.cons (.var .zero) .nil)
  let t : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 7))) .nil
  let b {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (6 : Fin 7))) (.cons x .nil)
  .mk [] E ([premise [] (ask f g k q (paramAt noSorts t (b (.var .zero))))],
    ask (appAt noSorts f a) g k (appAt noSorts q a) (b a))

abbrev allSites := [start,applyParameter]

theorem read : readings (withRules logicText sourceRules) = .ok allSites := by kernel_reflexivity

end

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}
section
variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem start_use (θ : Given start σ B Γ) :
    let g : T B Γ head := kernel! θ (0 : Fin 6)
    let k : T B Γ pos := kernel! θ (1 : Fin 6)
    let l : T B Γ level := kernel! θ (2 : Fin 6)
    let e : T B Γ elimination := kernel! θ (3 : Fin 6)
    let r : T B Γ recTy := kernel! θ (4 : Fin 6)
    let b : T B Γ block := kernel! θ (5 : Fin 6)
    Goes C D hs start σ θ ↔
      (D ⟨Γ,hs,headSays g (declaration l e r b)⟩ →
       D ⟨Γ,hs,ask (const (memberAt noSorts g k)) g k (const (.var .zero)) b⟩) := by
  intro g k l e r b
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,saysAt (image σ) (written g)
      (declarationAt (image σ) (written l) (written e) (written r) (written b))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := askAt (image σ) (constAt (image σ) (memberAt (image σ) (written g) (written k)))
      (written g) (written k) (constAt (image σ) (.var .zero)) (written b))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem parameter_use (θ : Given applyParameter σ B Γ) :
    let f : T B Γ expr := kernel! θ (0 : Fin 7)
    let a : T B Γ expr := kernel! θ (1 : Fin 7)
    let g : T B Γ head := kernel! θ (2 : Fin 7)
    let k : T B Γ pos := kernel! θ (3 : Fin 7)
    let q : T B (head :: Γ) expr := kernel! θ (4 : Fin 7)
    let t : T B Γ expr := kernel! θ (5 : Fin 7)
    let b : T B (expr :: Γ) block := kernel! θ (6 : Fin 7)
    Goes C D hs applyParameter σ θ ↔
      (D ⟨Γ,hs,ask f g k q (paramAt noSorts t b)⟩ →
        D ⟨Γ,hs,ask (appAt noSorts f a) g k (appAt noSorts q (shift head a)) (substitute b a)⟩) := by
  intro f a g k q t b
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,askAt (image σ) (written f) (written g) (written k)
      (writtenAtVar q) (paramAt (image σ) (written t) (writtenAtVar b))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq])
  · exact .trans (b := askAt (image σ) (appAt (image σ) (written f) (written a))
      (written g) (written k) (appAt (image σ) (writtenAtVar q) (writtenBelow head a))
      (writtenAt (written a) b))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq,writtenBelow_eq,
        writtenAt_eq])

end


inductive Needed (D : Predicate B) : Predicate B
  | start {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {g} (k : T B Ω pos) {l e r b} :
      D ⟨Ω,hs,headSays g (declaration l e r b)⟩ →
      Needed D ⟨Ω,hs,ask (const (memberAt noSorts g k)) g k (const (.var .zero)) b⟩
  | next {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {f} (a : T B Ω expr) {g k q t b} :
      D ⟨Ω,hs,ask f g k q (paramAt noSorts t b)⟩ →
      Needed D ⟨Ω,hs,ask (appAt noSorts f a) g k (appAt noSorts q (shift head a)) (substitute b a)⟩

private def six {P : Fin 6 → Type} (a : P 0) (b : P 1) (c : P 2) (d : P 3)
    (e : P 4) (f : P 5) : ∀ i, P i := fun
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f

private def seven {P : Fin 7 → Type} (a : P 0) (b : P 1) (c : P 2) (d : P 3)
    (e : P 4) (f : P 5) (g : P 6) : ∀ i, P i := fun
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g

theorem introductions : ReadingOf (B := B) (judgment% "instance") sites Needed where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | start k h => exact .start k (lift _ h)
    | next a h => exact .next a (lift _ h)
  exactRead := by
    intro C D
    rw [Introductions.selected read (by kernel_reflexivity) C D]
    simp only [allSites,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨base,step⟩ q seen
      cases seen with
      | @start Ω hs g k l e r b found =>
        exact (start_use hs noSorts (six (kernel! g) (kernel! k) (kernel! l) (kernel! e) (kernel! r)
          (kernel! b))).mp (base _ _ _ hs) found
      | @next Ω hs f a g k q t b earlier =>
        exact (parameter_use hs noSorts (seven (kernel! f) (kernel! a) (kernel! g) (kernel! k) (kernel! q)
          (kernel! t) (kernel! b))).mp (step _ _ _ hs) earlier
    · intro step
      exact ⟨fun _ σ θ hs => (start_use hs σ θ).mpr (fun h => step (.start _ h)),
        fun _ σ θ hs => (parameter_use hs σ θ).mpr (fun h => step (.next _ h))⟩

abbrev Clear (a : J B Γ) := Introductions.Clear (judgment% "instance") a

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)

include clean quiet

theorem recovers_iff (a : T B Γ expr) (g : T B Γ head) (k : T B Γ pos)
    (q : T B (head :: Γ) expr) (b : T B Γ block) :
    From A ⟨Γ,hs,ask a g k q b⟩ ↔ Needed (From A) ⟨Γ,hs,ask a g k q b⟩ :=
  introductions.recover clean quiet rfl


theorem start_iff (g h : T B Γ head) (k i : T B Γ pos)
    (q : T B (head :: Γ) expr) (b : T B Γ block) :
    From A ⟨Γ,hs,ask (const (memberAt noSorts g k)) h i q b⟩ ↔
      g = h ∧ k = i ∧ q = const (.var .zero) ∧
        ∃ l e r, From A ⟨Γ,hs,headSays g (declaration l e r b)⟩ := by
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | start _ h => exact ⟨rfl,rfl,rfl,_,_,_,h⟩
  · rintro ⟨rfl,rfl,rfl,_,_,_,h⟩
    exact .start _ h

theorem application_iff (f a : T B Γ expr) (g : T B Γ head) (k : T B Γ pos)
    (q : T B (head :: Γ) expr) (b : T B Γ block) :
    From A ⟨Γ,hs,ask (appAt noSorts f a) g k q b⟩ ↔
      ∃ p t body, From A ⟨Γ,hs,ask f g k p (paramAt noSorts t body)⟩ ∧
        q = appAt noSorts p (shift head a) ∧ b = substitute body a := by
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | next _ h => exact ⟨_,_,_,h,rfl,rfl⟩
  · rintro ⟨_,_,_,h,rfl,rfl⟩
    exact .next _ h

noncomputable section

def applyArgs (f : T B Γ expr) (xs : List (T B Γ expr)) : T B Γ expr :=
  xs.foldl (appAt noSorts) f

def underHead (xs : List (T B Γ expr)) : T B (head :: Γ) expr :=
  applyArgs (const (.var .zero)) (xs.map (shift head))

end

/-- Eliminate parameters in declaration order. The next domain or result
can depend on every argument which has already been supplied. -/
def Consumes (input : T B Γ block) : List (T B Γ expr) → T B Γ block → Prop
  | [], result => input = result
  | x :: xs, result => ∃ a b, input = paramAt noSorts a b ∧ Consumes (substitute b x) xs result

omit clean quiet [DecidableEq V] in
theorem last (b : T B Γ block) (xs : List (T B Γ expr)) (a : T B Γ expr) (out : T B Γ block) :
    Consumes b (xs ++ [a]) out ↔
      ∃ t body, Consumes b xs (paramAt noSorts t body) ∧ out = substitute body a := by
  induction xs generalizing b with
  | nil => simp only [List.nil_append,Consumes,eq_comm (a := out)]
  | cons x xs ih =>
    rw [List.cons_append,Consumes]
    constructor
    · rintro ⟨t,c,rfl,more⟩
      obtain ⟨u,d,earlier,rfl⟩ := (ih _).mp more
      exact ⟨u,d,⟨t,c,rfl,earlier⟩,rfl⟩
    · rintro ⟨u,d,⟨t,c,rfl,earlier⟩,rfl⟩
      exact ⟨t,c,rfl,(ih _).mpr ⟨u,d,earlier,rfl⟩⟩

omit clean quiet [DecidableEq V] in
theorem specializes (xs : List (T B Γ expr)) (g : T B Γ head) :
    substitute (underHead xs) g = applyArgs (const g) xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih =>
    unfold underHead applyArgs at *
    rw [List.map_append,List.foldl_append,List.map_singleton,List.foldl_cons,List.foldl_nil,
      List.foldl_append,List.foldl_cons,List.foldl_nil]
    have app (f x : T B (head :: Γ) expr) :
        substitute (appAt noSorts f x) g = appAt noSorts (substitute f g) (substitute x g) := rfl
    rw [app,ih,show substitute (shift head a) g = a from inst_weaken _ _]


omit clean quiet [DecidableEq V] in
theorem Consumes.unique {b result other : T B Γ block} {xs : List (T B Γ expr)}
    (actual : Consumes b xs result) (again : Consumes b xs other) : result = other := by
  induction xs generalizing b with
  | nil => exact Eq.trans (Eq.symm actual) again
  | cons x xs ih =>
    obtain ⟨_,_,rfl,more⟩ := actual
    obtain ⟨_,_,eq,later⟩ := again
    cases eq
    exact ih more later

omit clean quiet [DecidableEq V] in
theorem applied_last (f : T B Γ expr) (xs : List (T B Γ expr)) (a : T B Γ expr) :
    applyArgs f (xs ++ [a]) = appAt noSorts (applyArgs f xs) a := by
  simp [applyArgs]

omit clean quiet [DecidableEq V] in
theorem head_last (xs : List (T B Γ expr)) (a : T B Γ expr) :
    underHead (xs ++ [a]) = appAt noSorts (underHead xs) (shift head a) := by
  simp [underHead,applyArgs]

/-- Every successful instance has the same head and position as the
expression being examined. Its action on constructors instantiates
exactly those arguments, in order, and no further index. -/
theorem spine_iff (g h : T B Γ head) (k i : T B Γ pos)
    (xs : List (T B Γ expr)) (q : T B (head :: Γ) expr) (b : T B Γ block) :
    From A ⟨Γ,hs,ask (applyArgs (const (memberAt noSorts g k)) xs) h i q b⟩ ↔
      g = h ∧ k = i ∧ q = underHead xs ∧
        ∃ l e r initial, From A ⟨Γ,hs,headSays g (declaration l e r initial)⟩ ∧
          Consumes initial xs b := by
  induction xs using List.reverseRecOn generalizing q b with
  | nil =>
    rw [show applyArgs (const (memberAt noSorts g k)) [] = const (memberAt noSorts g k) from rfl, start_iff clean quiet]
    simp only [Consumes,exists_eq_right]
    rfl
  | append_singleton xs a ih =>
    rw [applied_last,application_iff clean quiet,head_last]
    constructor
    · rintro ⟨p,t,body,step,rfl,rfl⟩
      obtain ⟨same,slot,rfl,l,e,r,start,first,before⟩ := (ih _ _).mp step
      exact ⟨same,slot,rfl,l,e,r,start,first,(last ..).mpr ⟨t,body,before,rfl⟩⟩
    · rintro ⟨same,slot,rfl,l,e,r,start,first,consumed⟩
      obtain ⟨t,body,before,rfl⟩ := (last ..).mp consumed
      exact ⟨_,t,body,(ih _ _).mpr ⟨same,slot,rfl,l,e,r,start,first,before⟩,rfl,rfl⟩

theorem wrong_position (g h : T B Γ head) (k i : T B Γ pos) (wrong : k ≠ i)
    (xs : List (T B Γ expr)) (q : T B (head :: Γ) expr) (b : T B Γ block) :
    ¬ From A ⟨Γ,hs,ask (applyArgs (const (memberAt noSorts g k)) xs) h i q b⟩ :=
  fun proof => wrong ((spine_iff clean quiet _ _ _ _ _ _ _).mp proof).2.1

theorem constructor_arguments (g h : T B Γ head) (k i : T B Γ pos)
    (xs : List (T B Γ expr)) (q : T B (head :: Γ) expr) (b : T B Γ block)
    (proof : From A ⟨Γ,hs,ask (applyArgs (const (memberAt noSorts g k)) xs) h i q b⟩)
    (c : T B Γ head) : substitute q c = applyArgs (const c) xs := by
  rw [((spine_iff clean quiet _ _ _ _ _ _ _).mp proof).2.2.1]
  exact specializes xs c

end ContainerInstance
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
