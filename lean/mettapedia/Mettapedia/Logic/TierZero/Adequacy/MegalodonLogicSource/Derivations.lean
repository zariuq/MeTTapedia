module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Statements
public import Mettapedia.Logic.TierZero.Certification.Systems.MegalodonProofs

/-!
# The kernel's derivations in simply typed logic

`Theory` is a set of sequents of simply typed propositions that has the kernel's inferences for implications and
quantifiers, exchanges propositions that are convertible once all defined constants are replaced, and contains the
known theorems of the environment, at all types. The set need not say anything of the constructors of HOL that the page
does not use.

Such a set contains every theorem of the kernel (`Theory.of_proves`). A derivation of the kernel is read at simple
types for its type variables, and at one for each type quantifier in front of the conclusion of a proposition: a proof
that abstracts over a type is here one proof for each type. The hypotheses in the set need not be normal; the
kernel's hypotheses are normal forms of them (`Available`).

The theorem is about what `inferProof` accepts. Its only condition is that type arguments are types of the scope where
they stand (`TypeArguments`). `inferProof` does not check this.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic (Derives)
open Mettapedia.Logic.HOL (Ctx ClosedTerm weakenCtx instantiate)
open Mettapedia.Logic.HOL.EtaConversion (BetaEtaConv)
open Mettapedia.Logic.TierZero.Certification.Systems.MegalodonProofs (Rule sideConditions derives_iff_proposition
  proposition?)
open Mettapedia.Languages.Megalodon.ProofJudgment (Context proves_of_infer)

variable {d : Nat} {environment : Environment}

/-- Sets of sequents of simply typed propositions. -/
abbrev Sequents (environment : Environment) (d : Nat) :=
  ∀ Δ : Ctx (Fin d ⊕ Nat), List (STerm environment Δ .prop) → STerm environment Δ .prop → Prop

/-- **The simply typed logic of an environment.** The set has the inferences for implications and quantifiers,
propositions with convertible expansions are exchanged, and the known theorems hold at all types. A term that an
inference brings in uses the constructors of the page only. -/
structure Theory (environment : Environment) (E : Sequents environment d) : Prop where
  hypothesis {Δ : Ctx (Fin d ⊕ Nat)} {hs : List (STerm environment Δ .prop)} {s : STerm environment Δ .prop} :
    s ∈ hs → E Δ hs s
  conversion {Δ : Ctx (Fin d ⊕ Nat)} {hs : List (STerm environment Δ .prop)} {s s' : STerm environment Δ .prop} :
    Pure s' → E Δ hs s → BetaEtaConv (expand s) (expand s') → E Δ hs s'
  proofLam {Δ : Ctx (Fin d ⊕ Nat)} {hs : List (STerm environment Δ .prop)} {r s : STerm environment Δ .prop} :
    Pure r → E Δ (r :: hs) s → E Δ hs (.imp r s)
  proofApp {Δ : Ctx (Fin d ⊕ Nat)} {hs : List (STerm environment Δ .prop)} {r s : STerm environment Δ .prop} :
    E Δ hs (.imp r s) → E Δ hs r → E Δ hs s
  termLam {Δ : Ctx (Fin d ⊕ Nat)} {hs : List (STerm environment Δ .prop)} {a : Simple d}
      {s : STerm environment (a :: Δ) .prop} : E (a :: Δ) (hs.map HOL.weaken) s → E Δ hs (.all s)
  termApp {Δ : Ctx (Fin d ⊕ Nat)} {hs : List (STerm environment Δ .prop)} {a : Simple d}
      {s : STerm environment (a :: Δ) .prop} {r : STerm environment Δ a} :
    Pure r → E Δ hs (.all s) → E Δ hs (instantiate r s)
  known {Δ : Ctx (Fin d ⊕ Nat)} {hs : List (STerm environment Δ .prop)} {h : Name} {q : Tm} {σ : List (Simple d)}
      {s : ClosedTerm (Constant environment) .prop} : environment.lookupKnown? h = some (typeAlls σ.length q) →
    Reads environment σ [] q s → E Δ hs (weakenCtx Δ s)

/-- Conversion of a proposition to what a normalization of its expansion reaches. -/
theorem Theory.steps {E : Sequents environment d} (theory : Theory environment E) (checked : Checked environment)
    {Δ : Ctx (Fin d ⊕ Nat)} {hs : List (STerm environment Δ .prop)} {s s' : STerm environment Δ .prop}
    (pure : Pure s') (h : E Δ hs s) (steps : Many (expand s) s') : E Δ hs s' := by
  refine theory.conversion pure h ?_
  have conv := expand_conv (conv_of_many steps)
  rwa [expand_expand checked] at conv

/-! ## Hypotheses and type arguments -/

/-- The hypothesis `h` of the kernel is a hypothesis of the sequent, up to conversion. -/
def Available (environment : Environment) (σ : List (Simple d)) {Δ : Ctx (Fin d ⊕ Nat)}
    (hs : List (STerm environment Δ .prop)) (h : Tm) : Prop :=
  ∃ r r' : STerm environment Δ .prop, Reads environment σ [] h r ∧ r' ∈ hs ∧ BetaEtaConv (expand r') (expand r)

theorem Available.weaken {σ : List (Simple d)} {Δ : Ctx (Fin d ⊕ Nat)} {hs : List (STerm environment Δ .prop)}
    {h : Tm} (available : Available environment σ hs h) (b : Simple d) :
    Available environment (Δ := b :: Δ) σ (hs.map HOL.weaken) (Tm.shift 0 1 h) := by
  obtain ⟨r, r', reads, mem, conv⟩ := available
  refine ⟨HOL.weaken r, HOL.weaken r', reads.weaken b, List.mem_map_of_mem mem, ?_⟩
  rw [expand_weaken, expand_weaken]
  exact HOL.BetaEtaSubstitution.rename HOL.Rename.weaken conv

/-- The type arguments in a proof are types of the scope where they stand. -/
def TypeArguments (typeDepth : Nat) : Pf → Prop
  | .gpa _ | .hyp _ | .known _ => True
  | .termApp p _ | .proofLam _ p | .termLam _ p => TypeArguments typeDepth p
  | .proofApp p q => TypeArguments typeDepth p ∧ TypeArguments typeDepth q
  | .typeApp p a => a.plainWellFormed typeDepth = true ∧ TypeArguments typeDepth p
  | .typeLam p => TypeArguments (typeDepth + 1) p

/-- A proposition has a reading. -/
theorem exists_reading_proposition (closed : ClosedTypes environment) {n : Nat} {Θ : List Tp} {t : Tm}
    {σ : List (Simple d)} {Δ : Ctx (Fin d ⊕ Nat)} (typed : inferTerm environment n Θ t = some .prop)
    (size : σ.length = n) (fits : Fits σ Θ Δ) : ∃ s : STerm environment Δ .prop, Reads environment σ [] t s := by
  obtain ⟨_, all⟩ := exists_reading closed typed size fits
  exact all .prop

/-! ## The theorem -/

/-- The proposition `p` of the kernel, in the context `Γ`, is in the set: at all simple types for the type variables,
and at all lists of `n` types for the type quantifiers in front of its conclusion. -/
def Holds (E : Sequents environment d) (Γ : Context) (p : Tm) (n : Nat) : Prop :=
  ∀ {σ : List (Simple d)} {Δ : Ctx (Fin d ⊕ Nat)} (hs : List (STerm environment Δ .prop)), σ.length = Γ.typeDepth →
    Fits σ Γ.terms Δ → (∀ h ∈ Γ.hypotheses, Available environment σ hs h) → ∀ ts : List (Simple d), ts.length = n →
      ∃ s : STerm environment Δ .prop, States environment σ ts p s ∧ E Δ hs s

/-- **What the kernel infers from a proof is in the set.** -/
theorem Theory.of_proves {E : Sequents environment d} (theory : Theory environment E) (checked : Checked environment)
    {fuel : Nat} {Γ : Context} {proof : Pf} {p : Tm} (proves : ProofJudgment.Proves environment fuel Γ proof p)
    (arguments : TypeArguments Γ.typeDepth proof) : ∃ n, Holds E Γ p n := by
  induction proves with
  | @hyp Γ index p found =>
      refine ⟨0, fun hs _ _ available ts none => ?_⟩
      obtain rfl := List.length_eq_zero_iff.mp none
      obtain ⟨r, r', reads, mem, conv⟩ := available p (List.mem_of_getElem? found)
      exact ⟨r, .term reads, theory.conversion reads.pure (theory.hypothesis mem) conv⟩
  | @known Γ name source p found computed =>
      obtain ⟨k, q, rfl, typed⟩ := exists_typeAlls (checked.known name source found)
      refine ⟨k, fun {σ Δ} hs _ _ _ ts length => ?_⟩
      obtain ⟨s₀, reads⟩ := exists_reading_proposition checked.types typed (σ := ts.reverse) (Δ := [])
        (by simp [length]) .nil
      have states : States environment σ ts (typeAlls k q) (weakenCtx Δ s₀) := by
        have h := States.typeAlls (n := k) (ts := ts) length (σ := σ) (us := []) (.term ((reads.extend σ).inContext Δ))
        rwa [List.append_nil] at h
      obtain ⟨s, normal, steps⟩ := states.normalized checked computed
      exact ⟨s, normal, theory.steps checked normal.pure (theory.known (by simpa [length] using found) reads) steps⟩
  | @termApp Γ function argument body unfolded p a _ typed delta computed ih =>
      obtain ⟨n, ih⟩ := ih arguments
      refine ⟨n, fun {σ Δ} hs size fits available ts length => ?_⟩
      obtain ⟨s₀, states, derived⟩ := ih hs size fits available ts length
      obtain ⟨b, s₁, rfl, one, states⟩ := states.all_inv
      obtain ⟨r, reads⟩ := (exists_reading checked.types typed size fits).2 one
      have instanced := states.instantiate (fills_single (reads.expand checked delta))
      obtain ⟨s, normal, steps⟩ := instanced.normalized checked computed
      refine ⟨s, normal, theory.steps checked normal.pure (theory.termApp reads.pure derived) ?_⟩
      have same : expand (instantiate (expand r) s₁) = expand (instantiate r s₁) := by
        rw [expand_instantiate, expand_instantiate, expand_expand checked]
      exact same ▸ steps
  | @proofApp Γ function argument p q _ _ one two =>
      obtain ⟨n, one⟩ := one arguments.1
      obtain ⟨m, two⟩ := two arguments.2
      refine ⟨n, fun hs size fits available ts length => ?_⟩
      obtain ⟨s₀, states, first⟩ := one hs size fits available ts length
      obtain ⟨r, s, rfl, reads, states⟩ := states.imp_inv
      obtain ⟨r', states', second⟩ := two hs size fits available (List.replicate m .prop) (by simp)
      obtain rfl := reads.unique_at (states'.reads (states'.none reads))
      exact ⟨s, states, theory.proofApp first second⟩
  | @termLam Γ a proof body plain _ ih =>
      obtain ⟨n, ih⟩ := ih arguments
      refine ⟨n, fun {σ Δ} hs size fits available ts length => ?_⟩
      obtain ⟨b, one⟩ := TypeAt.exists_of_plain (size ▸ plain : a.plainWellFormed σ.length = true)
      obtain ⟨s, states, derived⟩ := ih (Δ := b :: Δ) (hs.map HOL.weaken) size (.cons one fits) (by
        intro h mem
        obtain ⟨h₀, member, rfl⟩ := List.mem_map.mp mem
        exact (available h₀ member).weaken b) ts length
      exact ⟨.all s, .all one states, theory.termLam derived⟩
  | @proofLam Γ source p q proof typed computed _ ih =>
      obtain ⟨n, ih⟩ := ih arguments
      refine ⟨n, fun {σ Δ} hs size fits available ts length => ?_⟩
      obtain ⟨r₀, reads⟩ := exists_reading_proposition checked.types typed size fits
      obtain ⟨r, states, -⟩ := (States.term reads).normalized checked computed
      have reads := states.reads rfl
      obtain ⟨s, states, derived⟩ := ih (r :: hs) size fits (by
        intro h mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨r, r, reads, .head _, .refl _⟩
        · obtain ⟨u, u', reads', mem, conv⟩ := available h mem
          exact ⟨u, u', reads', .tail _ mem, conv⟩) ts length
      exact ⟨.imp r s, .imp reads states, theory.proofLam reads.pure derived⟩
  | @typeApp Γ proof a body _ ih =>
      obtain ⟨n, ih⟩ := ih arguments.2
      cases n with
      | zero =>
          refine ⟨0, fun hs size fits available ts _ => ?_⟩
          obtain ⟨s, states, -⟩ := ih hs size fits available [] rfl
          obtain ⟨_, _, none, -⟩ := states.typeAll_inv
          cases none
      | succ n =>
          refine ⟨n, fun {σ Δ} hs size fits available ts length => ?_⟩
          obtain ⟨b, one⟩ := TypeAt.exists_of_plain (size ▸ arguments.1 : a.plainWellFormed σ.length = true)
          obtain ⟨s, states, derived⟩ := ih hs size fits available (b :: ts) (by simp [length])
          obtain ⟨_, _, same, states⟩ := states.typeAll_inv
          cases same
          exact ⟨s, states.typeInstantiate (puts_head one), derived⟩
  | @typeLam Γ proof body terms _ _ ih =>
      obtain ⟨n, ih⟩ := ih arguments
      refine ⟨n + 1, fun {σ Δ} hs size fits _ ts length => ?_⟩
      obtain ⟨b, ts, rfl⟩ := List.exists_cons_of_length_eq_add_one length
      have fits : Fits (b :: σ) Γ.typeBinder.terms Δ := by
        rw [terms] at fits
        exact fits.shift b
      obtain ⟨s, states, derived⟩ := ih (σ := b :: σ) hs (by simpa [Context.typeBinder] using size) fits
        (by simp [Context.typeBinder]) ts (by simpa using length)
      exact ⟨s, .typeAll states, derived⟩

theorem typeArguments_of_sideConditions {proof : Pf} : ∀ {n : Nat}, sideConditions n proof = true →
    TypeArguments n proof := by
  induction proof with
  | hyp | gpa | known => exact fun _ => trivial
  | termApp _ _ ih | proofLam _ _ ih => intro n h; exact ih (Bool.and_eq_true _ _ ▸ h).2
  | termLam _ _ ih => intro n h; exact ih h
  | proofApp _ _ one two => intro n h; exact ⟨one (Bool.and_eq_true _ _ ▸ h).1, two (Bool.and_eq_true _ _ ▸ h).2⟩
  | typeApp _ _ ih => intro n h; exact ⟨(Bool.and_eq_true _ _ ▸ h).1, ih (Bool.and_eq_true _ _ ▸ h).2⟩
  | typeLam _ ih => intro n h; exact ih h

/-- **What the kernel derives is in the set.** -/
theorem Theory.of_derives {E : Sequents environment d} (theory : Theory environment E) (checked : Checked environment)
    {fuel : Nat} {judgment : BorrowedProofCursor.Judgment} (derived : Derives (Rule environment fuel) judgment) :
    ∃ n, Holds E judgment.context judgment.proposition n := by
  obtain ⟨proof, accepted⟩ := (derives_iff_proposition judgment).mp derived
  simp only [proposition?, Option.ite_none_right_eq_some] at accepted
  exact theory.of_proves checked (proves_of_infer accepted.2) (typeArguments_of_sideConditions accepted.1)

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
