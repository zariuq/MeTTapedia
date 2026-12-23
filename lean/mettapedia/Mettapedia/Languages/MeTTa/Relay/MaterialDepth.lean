module

public import Mettapedia.Languages.MeTTa.Relay.MaterialFormation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyAssembly
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyReduction
public import Mettapedia.Computability.FirstStop

/-!
# A material depth family for an arbitrary arithmetic step

The constructor type uses the closed program as an index function.
Formation does not imply that a finite derivation exists at every
input. Totality will require a well-founded dependency relation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.MaterialDepth

open Mettapedia.TypeTheory
open Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths IndexedSource
open MaterialSets.Hypersets MaterialFormation IndexedPolynomial
open Mettapedia.Computability FirstStop

variable (f : ProductRecursion.Unary)

def axes : List (Axis 0) := [.number,.number]
def header : Header 0 :=
  ⟨.endAt,Fin.elim0,.more .number (.more .number (.sort 0))⟩

abbrev num {n : Nat} : IndexedSource.Term n := .const `Nat
abbrev z {n : Nat} : IndexedSource.Term n := .const `zero
def next {n} (x : IndexedSource.Term n) := Tm.app (.const `succ) x
def depth {n} (x d : IndexedSource.Term n) : IndexedSource.Term n :=
  .app (.app (.const `Depth) x) d

def source : InductionArticle.Article :=
  ⟨`Depth,0,.pi num (.pi num (.head 0)),[
    ⟨`«small-zero»,depth z z,[]⟩,
    ⟨`«small-one»,depth (next z) z,[]⟩,
    ⟨`halve,.pi num (.pi num (.pi
         (depth (.app (ProductRecursion.functionAt f 2) (next (next (.var 1)))) (.var 0))
         (depth (next (next (.var 2))) (next (.var 1))))),[.data,.data,.child]⟩]⟩

theorem absent_step (n : ℕ) :
    absent `Depth (ProductRecursion.functionAt f n) = true :=
  arithmetic_fresh (by simp) f n

theorem structural : InductionArticle.verify (source f) = true := by
  simp [InductionArticle.verify,source,InductionArticle.arity,absent,InductionArticle.checkRow,
      InductionArticle.agrees,fields,scan,terminal,full,uniform,spine,num,depth,next,z,absent_step]

def targets {n} {Γ : Context 0 n} (i k : Index Γ) : Target Γ axes :=
  .next (a := .number) i (.next (a := .number) k .done)

abbrev two := push (push header.roles.context .number) .number
abbrev three := push two .other

def later : Row axes header.roles.context :=
  .bind (.plain .nat) (.bind (.plain .nat)
    (.bind (.recursive (targets (Γ := two)
       (.compute f (.succ (.succ (.localNat (.localAt 1))))) (.localNat (.localAt 0))))
     (.endAt (targets (Γ := three) (.succ (.succ (.localNat (.localAt 2))))
        (.succ (.localNat (.localAt 1)))))))

def declarations : Rows header.roles axes 3
  | ⟨0,_⟩ => .endAt (targets .zero .zero)
  | ⟨1,_⟩ => .endAt (targets (.succ .zero) .zero)
  | ⟨2,_⟩ => later f

def compiled : Compiled (source f) where
  inputs := header
  rows := declarations f
  checked := structural f
  header := by
    apply written_kind.mpr
    refine ⟨Block.read_iff.mpr ⟨?_,?_⟩,rfl⟩ <;> intro i <;> exact i.elim0
  recovered := by
    intro i
    apply written_roundtrip
    · change Fin 3 at i; fin_cases i <;>
        simp [declarations,later,Row.fresh,Argument.fresh,Domain.raw,absent,source]
    · change Fin 3 at i; fin_cases i <;>
        simp [Permitted,declarations,later,Row.storesCode,Argument.storesCode,Domain.storesCode]
    · change Fin 3 at i; fin_cases i <;> rfl
  positions := by intro i; change Fin 3 at i; fin_cases i <;> rfl

theorem accepted : compile (source f) = some (compiled f) := complete (compiled f)

noncomputable section

def base : Base.{0} 0 := .plain Fin.elim0 Catalogue.finite
def key (n d : ℕ) : Indices base axes := ⟨⟨n⟩,⟨d⟩,.unit⟩

abbrev Tree (n d : ℕ) := (compiled f).Tree base (key n d)
abbrev DataAt (n d : ℕ) := IndexedSource.Rows.Supplied base (compiled f).rows (key n d)
def model (n d : ℕ) := (compiled f).model base (key n d)

theorem key_eq {n k m d : ℕ} : key n k = key m d ↔ n = m ∧ k = d := by
  constructor
  · intro h
    exact ⟨congrArg (fun z : Indices base axes => z.1.down) h,
           congrArg (fun z : Indices base axes => z.2.1.down) h⟩
  · rintro ⟨rfl,rfl⟩; rfl

def step := ProductRecursion.apply f

abbrev Supply :=
  Σ i : ULift.{0} ℕ, Σ k : ULift.{0} ℕ, Σ _ : Tree f (step f (i.down+2)) k.down, PUnit.{1}

inductive Layer : ℕ → ℕ → Type
  | smallZero : Layer 0 0
  | smallOne : Layer 1 0
  | advance (p k : ℕ) (previous : Tree f (step f (p+2)) k) : Layer (p+2) (k+1)

def pack : {n d : ℕ} → Layer f n d → DataAt f n d
  | _,_,.smallZero => ⟨(0 : Fin 3),⟨PUnit.unit,rfl⟩⟩
  | _,_,.smallOne => ⟨(1 : Fin 3),⟨PUnit.unit,rfl⟩⟩
  | _,_,.advance n d p =>
    ⟨(2 : Fin 3),⟨(⟨⟨n⟩,⟨d⟩,p,.unit⟩ : Supply f),rfl⟩⟩

variable {n d : ℕ}

def unpack (q : DataAt f n d) : Layer f n d := by
  rcases q with ⟨tag,a,h⟩
  change Fin 3 at tag
  rcases tag with ⟨_|(_|(_|i)),ok⟩
  · change key 0 0 = key n d at h
    obtain ⟨rfl,rfl⟩ := key_eq.mp h
    exact .smallZero
  · change key 1 0 = key n d at h
    obtain ⟨rfl,rfl⟩ := key_eq.mp h
    exact .smallOne
  · change Supply f at a
    obtain ⟨⟨p⟩,⟨k⟩,prev,_⟩ := a
    change key (p+2) (k+1) = key n d at h
    obtain ⟨rfl,rfl⟩ := key_eq.mp h
    exact .advance _ _ prev
  · omega

theorem pack_unpack (q : DataAt f n d) : pack f (unpack f q) = q := by
  rcases q with ⟨tag,a,h⟩
  change Fin 3 at tag
  rcases tag with ⟨_|(_|(_|i)),ok⟩
  · change key 0 0 = key n d at h
    obtain ⟨rfl,rfl⟩ := key_eq.mp h
    rfl
  · change key 1 0 = key n d at h
    obtain ⟨rfl,rfl⟩ := key_eq.mp h
    rfl
  · change Supply f at a
    obtain ⟨⟨p⟩,⟨k⟩,prev,_⟩ := a
    change key (p+2) (k+1) = key n d at h
    obtain ⟨rfl,rfl⟩ := key_eq.mp h
    rfl
  · omega

def layer (n d : ℕ) : Tree f n d ≃ Layer f n d :=
  (Rows.tree base (compiled f).rows (key n d)).symm.trans
    ⟨unpack f,pack f,pack_unpack f,fun t => by cases t <;> rfl⟩

def done (n : ℕ) := n ≤ 1

theorem tree_iff (n d : ℕ) :
    Nonempty (Tree f n d) ↔ At done (step f) n d := by
  induction d generalizing n with
  | zero =>
    rw [at_zero,(layer f n 0).nonempty_congr]
    constructor
    · rintro ⟨h⟩
      cases h <;> unfold done <;> decide
    · intro h
      unfold done at h
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl|rfl
      · exact ⟨.smallZero⟩
      · exact ⟨.smallOne⟩
  | succ d ih =>
    rw [at_next,(layer f n (d+1)).nonempty_congr]
    constructor
    · rintro ⟨h⟩
      cases h with
      | advance p _ prev => exact ⟨by unfold done; omega,(ih _).mp ⟨prev⟩⟩
    · rintro ⟨h,walk⟩
      unfold done at h
      obtain ⟨p,rfl⟩ : ∃ p, n = p + 2 := ⟨n-2,by omega⟩
      obtain ⟨prev⟩ := (ih _).mpr walk
      exact ⟨.advance _ _ prev⟩

def inhabited (n d : ℕ) := ∃ x, x ∈ (model f n d).carrier

theorem material_iff (n d : ℕ) :
    inhabited f n d ↔ At done (step f) n d := by
  rw [← tree_iff]
  exact ⟨fun ⟨x,h⟩ => ⟨(model f n d).decode ⟨x,h⟩⟩,
         fun ⟨t⟩ => ⟨_,(model f n d).value_mem t⟩⟩

theorem domain (n : ℕ) :
    (∃ d, inhabited f n d) ↔ Acc (Depends done (step f)) n := by
  simp only [material_iff,accessible]

theorem total_iff :
    (∀ n, ∃! d, inhabited f n d) ↔ WellFounded (Depends done (step f)) := by
  rw [FirstStop.total]
  simp only [ExistsUnique,material_iff]

/-- At each input and depth there is at most one tree. This follows
from the actual constructors, not a proof-irrelevance axiom. -/
theorem deterministic (n d : ℕ) : Subsingleton (Tree f n d) := by
  induction d generalizing n with
  | zero =>
    constructor
    intro x y
    apply (layer f n 0).injective
    generalize layer f n 0 x = a
    generalize layer f n 0 y = b
    cases a <;> cases b <;> rfl
  | succ k ih =>
    constructor
    intro x y
    apply (layer f n (k+1)).injective
    generalize layer f n (k+1) x = a
    generalize layer f n (k+1) y = b
    cases a with
    | advance p _ l =>
      cases b with
      | advance _ _ r => exact congrArg (Layer.advance _ _) ((ih _).elim l r)

theorem one_member {n k d : ℕ} {a b : HSet.{0}}
    (left : a ∈ (model f n k).carrier) (right : b ∈ (model f n d).carrier) :
    k = d ∧ a = b := by
  have eq := FirstStop.unique done (step f) n ((material_iff f n k).mp ⟨a,left⟩)
    ((material_iff f n d).mp ⟨b,right⟩)
  subst d
  exact ⟨rfl,congrArg Subtype.val
    ((model f n k).decode.injective ((deterministic f n k).elim _ _ :
       (model f n k).decode ⟨a,left⟩ = (model f n k).decode ⟨b,right⟩))⟩

/-- Formation still succeeds for the identity transition. A proof
at input two would require a smaller proof with that same input. -/
def idle : ProductRecursion.Unary := .var 0

theorem no_depth : compile (source idle) = some (compiled idle) ∧
    ∀ d, ¬inhabited idle 2 d := by
  refine ⟨accepted _,fun d h => ?_⟩
  exact FirstStop.stuck done (step idle) 2 rfl (by unfold done; decide) d ((material_iff ..).mp h)

end

end Mettapedia.Languages.MeTTa.Relay.MaterialDepth
