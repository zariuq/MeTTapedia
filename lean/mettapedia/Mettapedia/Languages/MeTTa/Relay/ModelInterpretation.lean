module

public import Mettapedia.Languages.MeTTa.Relay.GradualModels

/-!
# What a dependent proof for one region asserts

A constant is a natural, an operation takes natural arguments, and a
predicate application is asserted by an equality to one. Ground
assignments range over the original finite domain. The local hypotheses
constrain only the applications on a branch. Other applications can
return *any* natural, even one outside the domain.

The two maps below explain why such a proof suffices for all finite
completions and why the operational requests provide enough information
to construct it. They require no agreement on untouched cells.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ModelInterpretation

open Mettapedia.Logic.LP ClauseModels
open Handler AllResults RetainedAnswers PartialInterpretation TableRequests GradualModels

variable {σ : TableRequests.Signature} {n : ℕ}

structure Interpretation (σ : TableRequests.Signature) where
  constant : σ.constants → ℕ
  operation : (f : σ.functionSymbols) → (Fin (σ.functionArity f) → ℕ) → ℕ
  predicate : (p : σ.relationSymbols) → (Fin (σ.relationArity p) → ℕ) → ℕ

abbrev digits {k : ℕ} (args : Fin k → Fin n) : Fin k → ℕ := fun i => (args i).val

def atCell (I : Interpretation σ) : Cell σ n → ℕ
  | .inl c => I.constant c
  | .inr (.inl ⟨f,args⟩) => I.operation f (digits args)
  | .inr (.inr ⟨p,args⟩) => I.predicate p (digits args)

def code : (c : Cell σ n) → Reply c → ℕ
  | .inl _, x => x.val
  | .inr (.inl _), x => x.val
  | .inr (.inr _), b => b.toNat

def Honors (w : Partial σ n) (I : Interpretation σ) : Prop :=
  ∀ c v, w c = some v → atCell I c = code c v

def value (I : Interpretation σ) (ρ : σ.vars → Fin n) : Term σ → ℕ
  | .var x => (ρ x).val
  | .const c => I.constant c
  | .app f args => I.operation f (fun i => value I ρ (args i))

def check (I : Interpretation σ) (ρ : σ.vars → Fin n) : Test σ → Bool
  | .inl p => I.predicate p.symbol (fun i => value I ρ (p.args i)) == 1
  | .inr (s,t) => value I ρ s == value I ρ t

def passes (I : Interpretation σ) (ρ : σ.vars → Fin n) : Lit (Test σ) → Bool
  | .pos p => check I ρ p
  | .neg p => !check I ρ p

section Inversion
variable {Q A B : Type} {R : Q → Type} {w : Known R}
  {p : Program Q R A} {k : A → Program Q R B} {x : A} {y : B}

theorem applied (single : Probe p) (result : Returns w (continueWith k p) y) :
    ∃ a, Returns w p a ∧ Returns w (k a) y := by
  rcases single w with ⟨a,ok⟩ | ⟨q,f,_,wait⟩
  · unfold Returns at ok
    exact ⟨a,ok,by simpa only [Returns,run_continue,ok,Multiset.singleton_bind,
      RetainedAnswers.sequence] using result⟩
  · simp [Returns,run_continue,wait,RetainedAnswers.sequence] at result

theorem answered {q : Q} {v : R q} (h : Returns w (.ask q .ret) v) : w q = some v := by
  cases eq : w q <;> simp [Returns, run, eq] at h ⊢
  exact h

theorem returned {z : A} (h : Returns w (.ret x) z) : x = z := by
  simpa [Returns,run] using h

end Inversion

variable {w : Partial σ n} {I : Interpretation σ} {ρ : σ.vars → Fin n}

theorem gathered {k : ℕ} {ps : Fin k → Request σ n (Fin n)} {xs : Fin k → Fin n}
    (probes : ∀ i, Probe (ps i)) (all : Returns w (gather k ps) xs) :
    ∀ i, Returns w (ps i) (xs i) := by
  induction k with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    rw [gather] at all
    obtain ⟨x,front,next⟩ := applied (probes 0) all
    obtain ⟨rest,tail,h⟩ := applied (gather_probe _ _ (fun i => probes i.succ)) next
    obtain rfl := returned h
    intro i
    cases i using Fin.cases with
    | zero => simpa using front
    | succ j => simpa using ih (fun i => probes i.succ) tail j

theorem term_value (fixed : Honors w I) (t : Term σ) {v : Fin n}
    (h : Returns w (term ρ t) v) : value I ρ t = v.val := by
  induction t generalizing v with
  | var x => exact congrArg Fin.val (returned h)
  | const c => exact fixed (.inl c) v (answered h)
  | app f args ih =>
    rw [term] at h
    have probes := fun i => term_probe ρ (args i)
    obtain ⟨xs,bindings,last⟩ := applied (gather_probe _ _ probes) h
    have reads := gathered probes bindings
    have values : (fun i => value I ρ (args i)) = digits xs :=
      funext fun i => ih i (reads i)
    rw [value, values]
    exact fixed (.inr (.inl ⟨f,xs⟩)) v (answered last)

theorem test_value (fixed : Honors w I) (p : Test σ) {b : Bool}
    (h : Returns w (test ρ p) b) : check I ρ p = b := by
  rcases p with a | ⟨s,t⟩
  · rw [test] at h
    have probes := fun i => term_probe ρ (a.args i)
    obtain ⟨xs,bindings,last⟩ := applied (gather_probe _ _ probes) h
    have values : (fun i => value I ρ (a.args i)) = digits xs :=
      funext fun i => term_value fixed _ (gathered probes bindings i)
    have out : I.predicate a.symbol (digits xs) = b.toNat :=
      fixed (.inr (.inr ⟨a.symbol,xs⟩)) b (answered last)
    rw [check, values, out]
    cases b <;> rfl
  · rw [test] at h
    obtain ⟨x,l,next⟩ := applied (term_probe _ _) h
    obtain ⟨y,r,e⟩ := applied (term_probe _ _) next
    rw [check, term_value fixed s l, term_value fixed t r, ← returned e]
    simp [Fin.ext_iff]

theorem literal_value (fixed : Honors w I) (l : Lit (Test σ)) {b : Bool}
    (h : Returns w (literal ρ l) b) : passes I ρ l = b := by
  cases l with
  | pos p => exact test_value fixed p h
  | neg p =>
    rw [literal] at h
    obtain ⟨v,hv,eq⟩ := applied (test_probe _ _) h
    rw [passes, test_value fixed p hv, ← returned eq]


/-- Embed a finite table as total operations on the naturals. The
extension at out-of-domain indices is unobserved by the embedding. -/
def bound (pos : 0 < n) (x : ℕ) : Fin n :=
  if h : x < n then ⟨x,h⟩ else ⟨0,pos⟩

theorem digits_bound {k : ℕ} (pos : 0 < n) (args : Fin k → Fin n) :
    (fun i => bound pos (digits args i)) = args := by
  funext i
  simp [bound,digits]

def embed (pos : 0 < n) (u : Total σ n) : Interpretation σ where
  constant c := ((table u).constant c).val
  operation f args := ((table u).func f (fun i => bound pos (args i))).val
  predicate p args := ((table u).pred p (fun i => bound pos (args i))).toNat

theorem embed_honors (pos : 0 < n) (u : Total σ n) (ok : Extends w u) :
    Honors w (embed pos u) := by
  intro c v read
  have eq := ok c v read
  subst v
  rcases c with k | (⟨f,args⟩ | ⟨p,args⟩)
  · rfl
  · simp only [atCell, embed, digits_bound]
    rfl
  · simp only [atCell, embed, digits_bound]
    rfl

theorem at_table (pos : 0 < n) (u : Total σ n) (l : Lit (Test σ)) :
    passes (embed pos u) ρ l = true ↔ @TrueAt σ (Fin n) (table u).structureOf ρ l := by
  rw [literal_value (embed_honors pos u (w := full u)
    (fun _ _ h => Option.some.inj h)) l (literal_correct u ρ l)]
  exact accepts_iff _ _ _

variable [DecidableEq σ.vars] {pos : 0 < n} {cs : Problem σ}

/-- A product over the instances. A value of each factor selects
a disjunct and justifies it at the given interpretation. -/
def Matrix (pos : 0 < n) (cs : Problem σ) (I : Interpretation σ) :=
  (j : Fin cs.length) → (a : Valuation n (cs.get j)) →
    {i : Position (cs.get j) //
      passes I (extend pos (support (cs.get j)) a) ((cs.get j).get i) = true}

def Accept (pos : 0 < n) (cs : Problem σ) (w : Partial σ n) :=
  ∀ I : Interpretation σ, Honors w I → Matrix pos cs I

def Exclude (pos : 0 < n) (cs : Problem σ) (w : Partial σ n) :=
  ∀ I : Interpretation σ, Honors w I → Matrix pos cs I → Empty

def positive (yes : Affirm pos cs w) : Accept pos cs w :=
  fun _ fixed j a =>
    let pick := yes j a
    ⟨pick.1,literal_value fixed _ pick.2⟩

def negative (no : Against pos cs w) : Exclude pos cs w := by
  intro I fixed holds
  let chosen := holds no.row no.args
  have bad := literal_value fixed _ (no.defeat chosen.val)
  exact Bool.noConfusion (bad.symm.trans chosen.property)

/-- Specialization keeps the chosen occurrence at every instance.
Both maps act on positions. Truth is supplied by the comparison of
the two separate interpretations of the literal. -/
def specialize (pos : 0 < n) (cs : Problem σ) (u : Total σ n) :
    Matrix pos cs (embed pos u) ≃ Evidence pos cs u where
  toFun m j a := ⟨(m j a).val, (at_table pos u _).mp (m j a).property⟩
  invFun e j a := ⟨(e j a).val, (at_table pos u _).mpr (e j a).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def accepted (proof : Accept pos cs w) (u : Region w) : Evidence pos cs u.val :=
  specialize _ _ _ (proof _ (embed_honors pos _ u.property))

def excluded (proof : Exclude pos cs w) (u : Region w) :
    Evidence pos cs u.val → Empty :=
  fun e => proof _ (embed_honors pos _ u.property) ((specialize _ _ _).symm e)

theorem same_selection (h : Affirm pos cs w) (u : Region w) (j : Fin cs.length)
    (a : Valuation n (cs.get j)) :
    (accepted (positive h) u j a).val = (h j a).val := rfl

theorem sound (proof : Accept pos cs w) (u : Total σ n) (ok : Extends w u) :
    @Models σ cs (Fin n) (table u).structureOf :=
  (evidence_iff u pos cs).mp ⟨accepted proof ⟨u,ok⟩⟩

theorem impossible (proof : Exclude pos cs w) (u : Total σ n) (ok : Extends w u) :
    ¬ @Models σ cs (Fin n) (table u).structureOf := by
  intro model
  obtain ⟨e⟩ := (evidence_iff u pos cs).mpr model
  exact (excluded proof ⟨u,ok⟩ e).elim

end Mettapedia.Languages.MeTTa.Relay.ModelInterpretation
