module

public import Mettapedia.GSLT.Compilation.Correctness.FieldRefutation
public import Mettapedia.GSLT.Compilation.Correctness.OpenTypingSearch
public import Mettapedia.GSLT.Control.ApproximatingSearch

/-!
# Generating a dependent application from left to right

Read the next domain from the declaration with just the preceding
arguments substituted. A candidate field produces one typing request
and extends the assignment for the next field. These requests are the
original ordered slot checks, including when a collection literal needs
its element type before it can even be read.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Arguments

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open DependentFormation (Answers)

variable {j k n : Nat}

/-- The next domain can be asked for before offering any candidate. -/
def expected (Δ : Context k) (prior : Assignment j n) :=
  (slotTypeAt Δ j).map (subst prior)

variable (e : Entry) (Γ : Context n) (Δ : Context k) (prior : Assignment j n)

def advance (x : Pattern) : Option (Assignment (j+1) n × Check) := do
  let a ← expected Δ prior
  let v ← expressionAt e (some a) (fun _ => none) x
  return (Fin.cases v prior, .field Γ v a)

private theorem forward_snoc (σ : Assignment (k+1) n) :
    forward σ = forward (fun i => σ i.succ : Assignment k n) ++ [σ 0] := by
  rw [forward,List.ofFn_succ',List.concat_eq_append]
  simp only [Fin.rev_castSucc,Fin.rev_last]
  rfl

private theorem forward_extend (x : Term n) :
    forward (Fin.cases x prior : Assignment (j+1) n) = forward prior ++ [x] := by
  rw [forward_snoc]
  rfl

theorem forward_injective : Function.Injective (forward (k := k) (n := n)) := by
  intro σ τ eq
  have first := (vector_iff (forward σ) σ).mpr rfl
  have second := (vector_iff (forward σ) τ).mpr eq
  exact Option.some.inj (first.symm.trans second)

private theorem slots_snoc (u : Term k) (σ : Assignment (k+1) n) :
    slots (.snoc Δ u) Γ σ =
      slots Δ Γ (fun i => σ i.succ) ++ [.field Γ (σ 0) (subst (fun i => σ i.succ) u)] := by
  rw [slots,List.ofFn_succ',List.concat_eq_append]
  simp only [Fin.rev_castSucc,Fin.rev_last,Ctx.lookup_snoc_zero,Ctx.lookup_snoc_succ,subst_rename]
  rfl

/-- At any completion of the prefix, both the value and the domain
at this position are determined without consulting the later fields. -/
theorem slot {σ : Assignment k n} {v : Term n} {vs : List (Term n)}
    (actual : forward σ = forward prior ++ v :: vs) :
    ∃ a, expected Δ prior = some a ∧ (slots Δ Γ σ)[j+1]? = some (.field Γ v a) := by
  induction Δ generalizing vs with
  | nil => simp [forward] at actual
  | @snoc k Δ u ih =>
    rw [forward_snoc] at actual
    induction vs using List.reverseRecOn with
    | nil =>
      obtain ⟨earlier,final⟩ := List.append_inj' actual (by simp)
      have size := congrArg List.length earlier
      simp only [forward,List.length_ofFn] at size
      subst j
      obtain rfl := forward_injective earlier
      obtain rfl := List.singleton_inj.mp final
      refine ⟨subst (fun i => σ i.succ) u,by simp [expected,slotTypeAt],?_⟩
      rw [slots_snoc,List.getElem?_append_right (by simp [slots])]
      simp [slots]
    | append_singleton vs last _ =>
      rw [← List.cons_append, ← List.append_assoc] at actual
      have earlier := List.append_inj_left' actual (by simp)
      have length := congrArg List.length earlier
      simp only [List.length_append,forward,List.length_ofFn,List.length_cons] at length
      have shorter : j < k := by omega
      obtain ⟨d,next,position⟩ := ih earlier
      refine ⟨d,by simpa [expected,slotTypeAt,shorter.ne] using next,?_⟩
      rw [slots_snoc,List.getElem?_append_left (by simp [slots,shorter])]
      exact position

/-- Obligations still to be discharged after reading a prefix. The
completion `σ` is an output, independent of the current proposal. -/
def Remaining (xs : List Pattern) (σ : Assignment k n) : Prop :=
  ∃ vs, readTelescope e (fun _ => none) Δ prior xs = some vs ∧
    forward σ = forward prior ++ vs ∧ Valid e ((slots Δ Γ σ).drop (j+1))

theorem start (xs : List Pattern) (σ : Assignment k n) :
    (readTelescope e (fun _ => none) Δ Fin.elim0 xs = some (forward σ) ∧ Valid e (slots Δ Γ σ)) ↔
      FormationSensitive.ContextFormation (rules e) Γ ∧ Remaining e Γ Δ Fin.elim0 xs σ := by
  have scope : Answers (program e) (Check.scope Γ).answer ↔
      FormationSensitive.ContextFormation (rules e) Γ := DependentFormation.answers_iff ..
  change (readTelescope _ _ _ _ _ = _ ∧ Valid _ (.scope Γ :: _)) ↔ _
  simp [Remaining, Valid, slots, forward, scope, and_left_comm]

theorem finish (σ : Assignment k n) :
    Remaining e Γ Δ prior [] σ ↔ forward σ = forward prior := by
  constructor
  · rintro ⟨vs,read,done,_⟩
    cases read
    simpa using done
  · intro done
    have length := congrArg List.length done
    simp only [forward,List.length_ofFn] at length
    refine ⟨[],rfl,by simpa using done,?_⟩
    rw [List.drop_eq_nil_of_le (by simp [slots,length])]
    exact fun _ h => nomatch h

private theorem next_check {σ : Assignment k n} {v a : Term n} {vs : List (Term n)}
    (actual : forward σ = forward prior ++ v :: vs) (known : expected Δ prior = some a) :
    Valid e ((slots Δ Γ σ).drop (j+1)) ↔
      Answers (program e) (Check.field Γ v a).answer ∧ Valid e ((slots Δ Γ σ).drop (j+2)) := by
  obtain ⟨_,eq,position⟩ := slot Γ Δ prior actual
  cases Option.some.inj (eq.symm.trans known)
  obtain ⟨inside,atIndex⟩ := List.getElem?_eq_some_iff.mp position
  rw [List.drop_eq_getElem_cons inside,atIndex]
  exact List.forall_mem_cons

/-- In either direction, the next child is exactly the displayed check,
and the rest of the application uses the extended assignment. -/
theorem step (x : Pattern) (xs : List Pattern) (σ : Assignment k n) :
    Remaining e Γ Δ prior (x :: xs) σ ↔
      ∃ next q, advance e Γ Δ prior x = some (next,q) ∧
        Answers (program e) q.answer ∧ Remaining e Γ Δ next xs σ := by
  constructor
  · rintro ⟨vs,read,actual,checks⟩
    simp only [readTelescope,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at read
    obtain ⟨v,hv,tail,readTail,rfl⟩ := read
    obtain ⟨a,known,_⟩ := slot Γ Δ prior actual
    obtain ⟨first,rest⟩ := (next_check e Γ Δ prior actual known).mp checks
    change expressionAt _ (expected Δ prior) _ _ = _ at hv
    refine ⟨Fin.cases v prior,.field Γ v a,?_,first,tail,readTail,?_,rest⟩
    · rw [known] at hv
      simp only [advance,known,bind,Option.bind_some,hv]
      rfl
    · rw [forward_extend, List.append_assoc]
      exact actual
  · rintro ⟨next,q,one,first,tail,readTail,actual,rest⟩
    simp only [advance,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at one
    obtain ⟨a,known,v,hv,rfl,rfl⟩ := one
    rw [forward_extend,List.append_assoc,List.singleton_append] at actual
    refine ⟨v::tail,?_,actual,(next_check e Γ Δ prior actual known).mpr ⟨first,rest⟩⟩
    unfold expected at known
    rw [readTelescope]
    simp only [known,bind,Option.bind_some,hv,readTail]
    rfl

#print axioms slot
#print axioms start
#print axioms step
#print axioms finish

open Control.FairOccurrenceEnumeration (Enumerates)
open Mettapedia.OSLF.MeTTaIL.PatternEnumeration (initial covered)
open scoped Mettapedia.OSLF.MeTTaIL.PatternEnumeration

/-- Try elaboration first. A failed elaboration cannot exclude a field.
Replay also examines increasing finite prefixes of proof codes. -/
def replayField (fuel : Nat) (q : Check) :
    OpenTypingSearch.Test (Answers (program e) q.answer) where
  run rank := (Check.propose e fuel q).any (Check.verify e q) ||
    (List.range (rank + 1)).any fun i => ((Listing.evidence q).atRank i).any (Check.verify e q)
  sound _ accepted := by
    apply (Check.verify_iff e q).mp
    rcases Bool.or_eq_true_iff.mp accepted with fast | listed
    · obtain ⟨h,_,ok⟩ := (Option.any_eq_true ..).mp fast
      exact ⟨h,ok⟩
    · obtain ⟨_,_,hit⟩ := List.any_eq_true.mp listed
      obtain ⟨h,_,ok⟩ := (Option.any_eq_true ..).mp hit
      exact ⟨h,ok⟩
  complete yes := by
    obtain ⟨h,ok⟩ := (Check.verify_iff e q).mpr yes
    obtain ⟨i,atRank⟩ := (Listing.evidence q).reaches h
    exact ⟨i,fun rank le => Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
      ⟨i,List.mem_range.mpr (by omega),(Option.any_eq_true ..).mpr ⟨h,atRank,ok⟩⟩))⟩

/-- Only a proved conflict rules out a branch before proof search.
Failing to find a conflict still requires positive field evidence. -/
def test (fuel : Nat) (q : Check) : OpenTypingSearch.Test (Answers (program e) q.answer) :=
  match h : conflict e fuel q with
  | some _ => .impossible (conflict_sound e h).1.refutes
  | none => replayField e fuel q

variable (suggest : Term n → List Pattern) (allowed : Pattern → Bool) (fuel : Nat)

/-- Ask for terms at the specialized domain before constructing a tail.
The independent syntax enumeration preserves completeness for arbitrary
suggestions. Apply the caller's scope condition before elaborating
a candidate or asking for any of the later fields. -/
def generate (rank : Nat) : Nat → {j : Nat} → Assignment j n → List (List Pattern × Assignment k n)
  | 0, _, known => (vector k (forward known)).toList.map fun σ => ([],σ)
  | count+1, _, known =>
    let candidates := (expected Δ known).toList.flatMap suggest ++ initial Pattern rank
    candidates.flatMap fun p =>
      if !allowed p then [] else
      match advance e Γ Δ known p with
      | none => []
      | some (more,q) =>
        if (test e fuel q).run rank then
          (generate rank count more).map fun (tail,σ) => (p::tail,σ)
        else []

theorem generate_exact (count : Nat) :
    Enumerates (fun rank => generate e Γ Δ suggest allowed fuel rank count prior)
      (fun z => z.1.length = count ∧ z.1.all allowed ∧ Remaining e Γ Δ prior z.1 z.2) := by
  induction count generalizing j with
  | zero =>
    constructor
    · rintro rank ⟨xs,σ⟩ mem
      obtain ⟨v,h,eq⟩ := List.mem_map.mp mem
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨rfl,rfl,(finish ..).mpr ((vector_iff ..).mp (Option.mem_toList.mp h)).symm⟩
    · rintro ⟨xs,σ⟩ ⟨length,_,h⟩
      obtain rfl : xs = [] := List.length_eq_zero_iff.mp length
      exact ⟨0,fun _ _ => List.mem_map.mpr ⟨σ,Option.mem_toList.mpr
        ((vector_iff ..).mpr ((finish ..).mp h).symm),rfl⟩⟩
  | succ count ih =>
    constructor
    · rintro rank ⟨xs,σ⟩ seen
      rw [generate] at seen
      obtain ⟨x,_,used⟩ := List.mem_flatMap.mp seen
      split at used
      · contradiction
      rename_i blocked
      have permit : allowed x = true := by simpa using blocked
      split at used
      · contradiction
      rename_i more q read
      split at used
      swap
      · contradiction
      rename_i checked
      obtain ⟨⟨tail,v⟩,mem,eq⟩ := List.mem_map.mp used
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨length,permitted,h⟩ := (ih more).sound rank _ mem
      exact ⟨congrArg Nat.succ length,by simp [permit,permitted],(step ..).mpr ⟨more,q,read,(test e fuel q).sound rank checked,h⟩⟩
    · rintro ⟨xs,σ⟩ ⟨length,permitted,h⟩
      cases xs with
      | nil => contradiction
      | cons x xs =>
        simp only [List.all_cons, Bool.and_eq_true] at permitted
        obtain ⟨more,q,read,valid,tail⟩ := (step ..).mp h
        obtain ⟨i,first⟩ := (test e fuel q).complete valid
        obtain ⟨j,rest⟩ := (ih more).complete (xs,σ) ⟨Nat.succ.inj length,permitted.2,tail⟩
        refine ⟨max (Encodable.encode x) (max i j),fun rank le => ?_⟩
        rw [generate]
        refine List.mem_flatMap.mpr ⟨x,List.mem_append_right _ (covered x (by omega)),?_⟩
        simp only [permitted.1, Bool.not_true, Bool.false_eq_true, ite_false, read,
          first rank (by omega), ite_true]
        exact List.mem_map.mpr ⟨(xs,σ),rest rank (by omega),rfl⟩

def arguments (rank : Nat) : List (List Pattern × Assignment k n) :=
  if (test e fuel (.scope Γ)).run rank then generate e Γ Δ suggest allowed fuel rank k Fin.elim0 else []

private theorem count {scope : Names n} {xs ys}
    (seen : readTelescope e scope Δ prior xs = some ys) : xs.length = ys.length := by
  induction xs generalizing j ys with
  | nil => cases seen; rfl
  | cons x xs ih =>
    simp only [readTelescope,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at seen
    obtain ⟨_,_,_,rest,rfl⟩ := seen
    exact congrArg Nat.succ (ih _ rest)

/-- Generation covers precisely the substitutions admitted at the
constructor, without choosing its result type in advance. -/
theorem arguments_exact :
    Enumerates (arguments e Γ Δ suggest allowed fuel) (fun z =>
      z.1.all allowed ∧ readTelescope e (fun _ => none) Δ Fin.elim0 z.1 = some (forward z.2) ∧ Valid e (slots Δ Γ z.2)) := by
  have scope : Answers (program e) (Check.scope Γ).answer ↔
      FormationSensitive.ContextFormation (rules e) Γ := DependentFormation.answers_iff ..
  have gen := generate_exact e Γ Δ Fin.elim0 suggest allowed fuel k
  constructor
  · intro rank z h
    unfold arguments at h
    split at h
    · obtain ⟨_,permitted,checked⟩ := gen.sound rank z h
      exact ⟨permitted,(start ..).mpr ⟨scope.mp ((test e fuel _).sound rank (by assumption)),checked⟩⟩
    · contradiction
  · rintro z ⟨permitted,h⟩
    obtain ⟨formed,body⟩ := (start ..).mp h
    have length : z.1.length = k := by simpa [forward] using count _ _ _ h.1
    obtain ⟨i,check⟩ := (test e fuel _).complete (scope.mpr formed)
    obtain ⟨j,listed⟩ := gen.complete z ⟨length,permitted,body⟩
    exact ⟨max i j,fun rank le => by
      rw [arguments,ite_eq_left (check rank (by omega))]
      exact listed rank (by omega)⟩

#print axioms arguments_exact

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Arguments
