module

public import Mettapedia.Machines.Places.DeduktiApplication
public import Mettapedia.Machines.Places.ContextRemoval
public import Mettapedia.GSLT.Dedukti.Strengthening

/-!
# Inference under a smaller context in the lambda-Pi calculus modulo rewriting

An inferred type is lifted back *before* comparison. The expected type
may mention any of the omitted variables. Acceptance by this method
uses weakening. Reflecting lack of a type uses the strengthening
hypotheses of the calculus, including preservation of types. Neither
statement makes an interrupted search a negative typing judgment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.Dedukti

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx lift)
open Mettapedia.GSLT.Dedukti
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting
open ResidueSupport ContextRemoval SupportShape

/-- On an occurrence in the omitted interval this function is total
but the round trip fails. Only an admitted result may be used. -/
def shrink (cut n : Nat) : Term → Term
  | .var i => .var (if i < cut then i else i - n)
  | .con c => .con c
  | .srt s => .srt s
  | .app f x => .app (shrink cut n f) (shrink cut n x)
  | .lam a b => .lam (shrink cut n a) (shrink (cut+1) n b)
  | .pi a b => .pi (shrink cut n a) (shrink (cut+1) n b)

theorem shrink_encode (cut n : Nat) (t : Term) :
    encode (shrink cut n t) = SharedTerms.lower cut n (encode t) := by
  induction t generalizing cut with
  | var i => simp only [shrink,encode,SharedTerms.lower]; split <;> rfl
  | srt | con => rfl
  | app _ _ ih jh | pi _ _ ih jh | lam _ _ ih jh =>
    simp only [shrink,encode,SharedTerms.lower,SharedTerms.fieldsLower,Nat.add_zero,ih,jh]

variable {Γ : Ctx} {t u A B : Term} {n : Nat} {theory : Theory}

theorem peeled (t u : Term) (n : Nat) :
    lift n 0 u = t ↔ Skips n (support (encode t)) ∧ shrink 0 n t = u := by
  rw [← injective.eq_iff,encode_lift,exact_at,← shrink_encode,injective.eq_iff]

theorem greatest (t : Term) (n cap : Nat) :
    n ≤ maximum cap (encode t) ↔ n ≤ cap ∧ lift n 0 (shrink 0 n t) = t := by
  rw [maximum_iff,exists_iff,peeled,and_iff_left rfl]

theorem measured {width high cap : Nat} {bits : Nat → Bool}
    (info : Describes width high bits (support (encode t)))
    (room : n ≤ depth cap high bits) : lift n 0 (shrink 0 n t) = t :=
  (peeled ..).mpr ⟨guarantee room info,rfl⟩

theorem origin_checked {State : Type} (memo : ImageAgreement.History View State)
    (safe : memo.hits ⊆ Delayed.BindingTrees.Images.machine.earlyRegion)
    {space fuel : Nat}
    (hit : Delayed.BindingTrees.Images.machine.attempt memo space fuel
      (ContextRemoval.raised n (encode u)) (ContextRemoval.raised 0 (encode t)) = true) :
    lift n 0 u = t ∧ u = shrink 0 n t := by
  have eq := ContextRemoval.hint memo safe hit
  rw [← encode_lift] at eq
  exact ⟨injective eq,((peeled ..).mp (injective eq)).2.symm⟩

/-- A success can be moved even for a presentation where general
strengthening has not been established. -/
theorem accepts {profile : LFProfile.Profile} {s : Srt}
    (bodies : theory.ClosedBodies) (types : theory.ClosedTypes)
    (front : Ctx) (peel : lift front.length 0 u = t)
    (base : HasType profile theory Γ u A)
    (agreement : Conv theory (lift front.length 0 A) B)
    (target : HasType profile theory (front ++ Γ) B (.srt s)) :
    HasType profile theory (front ++ Γ) t B := by
  subst t
  exact .conv (base.weaken_many bodies types front) agreement target

variable (T : StepsKeepTypes theory theory)
include T

/-- Recover some type for the smaller term. Its actual representative
is free to differ from the expected one. -/
theorem before_many (front : Ctx)
    (formed : WellFormedCtx LFProfile.standardLF theory (front ++ Γ))
    (typed : LambdaPiModulo theory (front ++ Γ) (lift front.length 0 u) B) :
    ∃ A, LambdaPiModulo theory Γ u A ∧ Conv theory (lift front.length 0 A) B := by
  induction front generalizing B with
  | nil =>
    simp only [List.nil_append,List.length_nil,lift_zero] at typed ⊢
    exact ⟨B,typed,.refl _⟩
  | cons h rest ih =>
    let ins := Inserted.here h (rest ++ Γ)
    have well := T.formed_before ins formed
    have given : LambdaPiModulo theory (h :: (rest ++ Γ))
        (inst _root_.Mettapedia.GSLT.Dedukti.raised (lift rest.length 0 u)) B := by
      rw [inst_raised,lift_next]
      exact typed
    obtain ⟨mid,hm,eq⟩ := T.typed_before _ ins well formed given
    obtain ⟨A,small,rel⟩ := ih well hm
    rw [inst_raised] at eq
    refine ⟨A,small,?_⟩
    rw [List.length_cons,← lift_next]
    exact .trans _ _ _ (rel.lift T.bodies 1 0) eq

theorem has_type_iff (front : Ctx)
    (formed : WellFormedCtx LFProfile.standardLF theory (front ++ Γ))
    (peel : lift front.length 0 u = t) :
    (∃ B, LambdaPiModulo theory (front ++ Γ) t B) ↔
      ∃ A, LambdaPiModulo theory Γ u A := by
  subst t
  constructor
  · rintro ⟨B,typed⟩
    obtain ⟨A,small,_⟩ := before_many T front formed typed
    exact ⟨_,small⟩
  · rintro ⟨A,typed⟩
    exact ⟨_,typed.weaken_many T.bodies T.types front⟩

/-- When checking against a formed expected type, *any* smaller
inferred type suffices to decide both directions by conversion. -/
theorem compare_iff {s : Srt} (front : Ctx)
    (peel : lift front.length 0 u = t) (base : LambdaPiModulo theory Γ u A)
    (target : LambdaPiModulo theory (front ++ Γ) B (.srt s)) :
    LambdaPiModulo theory (front ++ Γ) t B ↔ Conv theory (lift front.length 0 A) B := by
  refine ⟨?_,fun eq => accepts T.bodies T.types front peel base eq target⟩
  subst t
  exact T.unique (base.weaken_many T.bodies T.types front)

theorem refuses_iff {s : Srt} (front : Ctx)
    (formed : WellFormedCtx LFProfile.standardLF theory (front ++ Γ))
    (peel : lift front.length 0 u = t)
    (target : LambdaPiModulo theory (front ++ Γ) B (.srt s)) :
    ¬ LambdaPiModulo theory (front ++ Γ) t B ↔
      ∀ A, LambdaPiModulo theory Γ u A → ¬ Conv theory (lift front.length 0 A) B := by
  constructor
  · exact fun refused _ base eq => refused (accepts T.bodies T.types front peel base eq target)
  · intro no typed
    obtain ⟨A,base⟩ := (has_type_iff T front formed peel).mp ⟨_,typed⟩
    exact no _ base ((compare_iff T front peel base target).mp typed)

end Mettapedia.Machines.Places.Dedukti
