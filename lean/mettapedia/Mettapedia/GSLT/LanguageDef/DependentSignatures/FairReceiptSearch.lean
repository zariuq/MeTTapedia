import Mettapedia.GSLT.LanguageDef.DependentSignatures.ReceiptCodecs
import Mettapedia.GSLT.LanguageDef.DependentSignatures.GroundReachability
import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.PatternCodec

/-!
# A fair, computable source of typed dependent rewrite certificates

One numerical ticket decodes one finite word over the five-symbol wire
alphabet. Every valid receipt occurs at a finite ticket. Local candidate
generators can be interleaved without removing or delaying a ticket.
Each stage computes a finite checked reachability closure.
-/

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.FairReceiptSearch
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.OSLF.Binding.WireCodec Binary
open ReceiptCodecs

/-- Bijective base-five numbering, least significant symbol first. -/
def ticket : List Alphabet → Nat
  | [] => 0
  | a :: rest => (a.val + 5 * ticket rest) + 1

def wordAt : Nat → List Alphabet
  | 0 => []
  | k+1 => ⟨k % 5, Nat.mod_lt _ (by decide)⟩ :: wordAt (k / 5)
termination_by k => k
decreasing_by omega

theorem word_ticket (w : List Alphabet) : wordAt (ticket w) = w := by
  induction w with
  | nil => rw [ticket,wordAt]
  | cons a rest ih =>
    rw [ticket,wordAt]
    have bound := a.isLt
    have low : (a.val + 5 * ticket rest) % 5 = a.val := by omega
    have high : (a.val + 5 * ticket rest) / 5 = ticket rest := by omega
    rw [high,ih]
    exact congrArg (· :: rest) (Fin.ext low)

theorem ticket_word (k : Nat) : ticket (wordAt k) = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [wordAt,ticket]
    | succ k =>
      rw [wordAt,ticket,ih (k / 5) (by omega)]
      change k % 5 + 5 * (k / 5) + 1 = k + 1
      omega

variable {C : Type}
def candidate (codec : Codec C) (k : Nat) := Binary.decodeWith codec (wordAt k)

theorem at_own_ticket (codec : Codec C) (c : C) : candidate codec (ticket (Binary.encodeWith codec c)) = some c := by
  rw [candidate,word_ticket,Binary.decodeWith_encodeWith]

/-- Hints are independent finite candidate lists. The numbered word is examined
at every tick, regardless of the success or failure of hints. -/
def stages (codec : Codec C) (hint : Nat → List C) (budget : Nat) : List C :=
  (List.range (budget+1)).flatMap fun i => hint i ++ (candidate codec i).toList

theorem grows (codec : Codec C) (hint : Nat → List C) (i j : Nat) (le : i ≤ j) :
    stages codec hint i ⊆ stages codec hint j := by
  intro c found
  obtain ⟨k,hk,member⟩ := List.mem_flatMap.mp found
  exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr ((List.mem_range.mp hk).trans_le (Nat.succ_le_succ le)),member⟩

theorem published (codec : Codec C) (hint : Nat → List C) (c : C) :
    c ∈ stages codec hint (ticket (Binary.encodeWith codec c)) := by
  apply List.mem_flatMap.mpr
  refine ⟨_,List.mem_range.mpr (Nat.lt_succ_self _),List.mem_append_right _ ?_⟩
  rw [at_own_ticket]
  exact .head _

variable {H : Type} {n : Nat} {R : Rules H} [DecidableEq H]
variable [DecidableRel R.headTyping] [DecidablePred R.isUniverse] [∀ u v w, Decidable (R.join u v w)]
variable [DecidableRel R.cumulative] [DecidableRel R.headEq]
variable (D : StructuralConversionCode.RootDecoder R.computation) (atoms : Symbols H D.Code)
variable (E P : List (Schema H)) (Γ : Ctx H n) (A : Tm H n)

def endpoints (hints : Nat → List (Receipts.Move D E P Γ)) (budget : Nat) (source : Tm H n) :=
  GroundReachability.endpoints (Receipts.Move.endpoints D A)
    (stages (moveCodec D atoms E P Γ) hints budget) source

/-- Completeness is discharged by the actual decoder and fair ticket stream.
The remaining conditions concern formation and the source rules themselves. -/
theorem eventual_iff (formed : Formed R Γ A) (eqs : ∀ e ∈ E, e.Qualified R) (rules : ∀ r ∈ P, r.Qualified R)
    (hints : Nat → List (Receipts.Move D E P Γ)) (x y : (fiber R (fun e => e ∈ E) (fun p => p ∈ P) Γ A).Term) :
    (fiber R (fun e => e ∈ E) (fun p => p ∈ P) Γ A).MultiStep x y ↔
      ∃ k, ∀ j, k ≤ j → y.val ∈ endpoints D atoms E P Γ A hints j x.val := by
  let wire := moveCodec D atoms E P Γ
  apply GroundReachability.fiber_iff_eventually D E P A formed eqs rules (stages wire hints) (grows wire hints)
  intro c u v ok
  exact ⟨_,(GroundReachability.mem_checked ..).mpr ⟨c,published wire hints c,ok⟩⟩

/-- An early positive at a particular finite stage already certifies a complete
source path. A missing result at that stage leaves later evidence open. -/
theorem found_sound (formed : Formed R Γ A) (eqs : ∀ e ∈ E, e.Qualified R) (rules : ∀ r ∈ P, r.Qualified R)
    (hints : Nat → List (Receipts.Move D E P Γ)) (k : Nat) (x y : (fiber R (fun e => e ∈ E) (fun p => p ∈ P) Γ A).Term)
    (yes : y.val ∈ endpoints D atoms E P Γ A hints k x.val) :
    (fiber R (fun e => e ∈ E) (fun p => p ∈ P) Γ A).MultiStep x y := by
  apply (eventual_iff D atoms E P Γ A formed eqs rules hints x y).mpr
  exact ⟨k, fun j le => GroundReachability.endpoints_mono _ (grows _ _ k j le) _ yes⟩


/-- Before any length estimate is supplied, each raw source move in a
formed context has a specific finite ticket whose receipt makes it visible. -/
theorem step_eventual (formed : FormationSensitive.ContextFormation R Γ)
    (x y : Tm H n) (move : (modulo R (fun e => e ∈ E) (fun p => p ∈ P) Γ A).Step x y) :
    ∃ k, ∀ j, k ≤ j → y ∈ endpoints D atoms E P Γ A (fun _ => []) j x := by
  obtain ⟨c,ok⟩ := (Receipts.move_iff D E P formed A x y).mp move
  let codec := moveCodec D atoms E P Γ
  have mem := published codec (fun _ => []) c
  refine ⟨ticket (Binary.encodeWith codec c),fun j le => ?_⟩
  exact (GroundReachability.mem_endpoints ..).mpr (.step ⟨c,grows codec (fun _ => []) _ j le mem,ok⟩ (.refl _))

/-- An individual accepted instance of a single authored rule eventually
fires in the no-hint search, without having to construct its receipt by hand. -/
theorem singleton_eventual (s : Schema H) (formed : FormationSensitive.ContextFormation R Γ)
    (x y : Tm H n) (instanceAt : InstanceAt R {s} Γ A x y) :
    ∃ k, ∀ j, k ≤ j → y ∈ endpoints D atoms [] [s] Γ A (fun _ => []) j x := by
  obtain ⟨r,listed,σ,typed,l,h,conv⟩ := instanceAt
  obtain rfl : r = s := listed
  have root : InstanceAt R (fun t => t ∈ [r]) Γ A x y := ⟨r,.head _,σ,typed,l,h,conv⟩
  have move : (modulo R (fun e => e ∈ ([] : List (Schema H))) (fun t => t ∈ [r]) Γ A).Step x y :=
    ⟨x,y,.refl _,root,.refl _⟩
  exact step_eventual D atoms [] [r] Γ A formed x y move

end Mettapedia.GSLT.LanguageDef.DependentSignatures.FairReceiptSearch
