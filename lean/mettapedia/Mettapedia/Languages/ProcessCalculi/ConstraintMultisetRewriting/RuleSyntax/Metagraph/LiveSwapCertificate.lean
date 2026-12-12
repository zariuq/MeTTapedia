module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrefixSwapCertificate
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveTraceAdmission

/-! # Check the selected adjacent pair during a single prefix traversal
Do not build the chronological prefix with repeated list appends and then
interpret it again. Thread its entry state; stop immediately on refusal.
The unvisited suffix is shared. Each new swap starts from the original
entry state because it checks a different proposed order. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrefixExchange
open JointRound
variable {I S : Type}
variable (fire : S → I → Option S) (cert : S → I → I → Bool)

def liveSwap (s : S) : Nat → List I → Option (List I)
  | 0,a::b::xs => if cert s a b then some (b::a::xs) else none
  | i+1,a::xs => do
    let next ← fire s a
    (liveSwap next i xs).map (a::·)
  | _,_ => none

theorem prefix_agreement (entry : S) (pre : List I) (index : Nat) (xs : List I) :
    swapAt (atPrefix fire cert entry) pre index xs =
      (run fire entry pre).bind (fun s => liveSwap fire cert s index xs) := by
  induction index generalizing pre xs with
  | zero =>
    cases xs with
    | nil => cases h : run fire entry pre <;> rfl
    | cons a xs =>
      cases xs with
      | nil => cases h : run fire entry pre <;> rfl
      | cons b tail => cases h : run fire entry pre <;> simp [swapAt,atPrefix,liveSwap,h]
  | succ i ih =>
    cases xs with
    | nil => cases h : run fire entry pre <;> rfl
    | cons a xs =>
      rw [swapAt,ih,run_append]
      cases h : run fire entry pre with
      | none => rfl
      | some mid => cases f : fire mid a <;> simp [run,liveSwap,f]

/-- The selected position denotes an actual decomposition. A success
uses exactly the prefix of this length and consults the oracle there. -/
theorem liveSwap_exact (s : S) (i : Nat) (xs ys : List I) :
    liveSwap fire cert s i xs = some ys ↔ ∃ pre a b tail now,
      pre.length = i ∧ xs = pre ++ a::b::tail ∧ ys = pre ++ b::a::tail ∧
      run fire s pre = some now ∧ cert now a b = true := by
  induction i generalizing s xs ys with
  | zero =>
    constructor
    · intro ok
      cases xs with
      | nil => cases ok
      | cons a xs =>
        cases xs with
        | nil => cases ok
        | cons b tail =>
          cases yes : cert s a b <;> simp [liveSwap,yes] at ok
          exact ⟨[],a,b,tail,s,rfl,rfl,ok.symm,rfl,yes⟩
    · rintro ⟨pre,a,b,tail,now,len,rfl,rfl,path,yes⟩
      obtain rfl := List.length_eq_zero_iff.mp len
      obtain rfl := Option.some.inj path
      simp [liveSwap,yes]
  | succ i ih =>
    constructor
    · intro ok
      cases xs with
      | nil => cases ok
      | cons x xs =>
        cases f : fire s x with
        | none => simp [liveSwap,f] at ok
        | some reached =>
          obtain ⟨res,go,rfl⟩ := Option.map_eq_some_iff.mp (by simpa [liveSwap,f] using ok)
          obtain ⟨pre,a,b,tail,now,len,rfl,rfl,path,yes⟩ := (ih _ _ _).mp go
          exact ⟨x::pre,a,b,tail,now,by simp [len],rfl,rfl,by simp [run,f,path],yes⟩
    · rintro ⟨pre,a,b,tail,now,len,rfl,rfl,path,yes⟩
      cases pre with
      | nil => cases len
      | cons x pre =>
        cases f : fire s x with
        | none => simp [run,f] at path
        | some reached =>
          have next := (ih reached _ _).mpr ⟨pre,a,b,tail,now,Nat.succ.inj len,rfl,rfl,by simpa [run,f] using path,yes⟩
          simp [liveSwap,f,next]

def liveCertificate (entry : S) (xs : List I) : List Nat → Option (List I)
  | [] => some xs
  | i::steps => (liveSwap fire cert entry i xs).bind (fun ys => liveCertificate entry ys steps)

theorem live_certificate_eq (entry : S) (xs : List I) (steps : List Nat) :
    liveCertificate fire cert entry xs steps = certificate (atPrefix fire cert entry) xs steps := by
  induction steps generalizing xs with
  | nil => rfl
  | cons i steps ih =>
    rw [liveCertificate,certificate,prefix_agreement]
    change _ = (liveSwap fire cert entry i xs).bind _
    cases liveSwap fire cert entry i xs <;> simp [ih]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrefixExchange

