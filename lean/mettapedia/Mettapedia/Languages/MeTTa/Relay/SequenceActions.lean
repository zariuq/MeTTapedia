module

public import Mathlib.Data.Fintype.Prod
public import Mettapedia.Languages.MeTTa.Relay.GroundedCases
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenPrefix

/-!
# Changing a sequence callback while an answer is pending

An input is visited in list order. Its callback may yield several
states, issue a dependent request, fail or return a new state. A
server counts successful, rejected and unanswered results. A retained
computation also keeps the code following an unanswered request.

A singleton test determines equality for the first observer. A test of
the same shape on retained work can miss a change to the continuation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.SequenceActions

open Handler AllResults RetainedAnswers

variable {Q A S B : Type} {R : Q → Type}

abbrev Action (A S : Type) (R : Q → Type) := A → S → Program Q R S

def traverse (f : Action A S R) : List A → S → Program Q R S
  | [], s => .ret s
  | x :: xs, s => continueWith (traverse f xs) (f x s)

theorem identity (p : Program Q R S) : continueWith Program.ret p = p := by
  induction p with
  | ret | fail => rfl
  | choose p q ip iq => simp only [continueWith, ip, iq]
  | ask q k ih => exact congrArg (Program.ask q) (funext ih)

theorem associate (f : S → Program Q R S) (g : S → Program Q R B)
    (p : Program Q R S) :
    continueWith g (continueWith f p) = continueWith (fun s => continueWith g (f s)) p := by
  induction p with
  | ret | fail => rfl
  | choose p q ip iq => simp only [continueWith, ip, iq]
  | ask q k ih => exact congrArg (Program.ask q) (funext ih)

variable (f g : Action A S R)

theorem single (x : A) (s : S) : traverse f [x] s = f x s := by
  rw [traverse]
  change continueWith Program.ret (f x s) = _
  exact identity _

theorem append (xs ys : List A) (s : S) :
    traverse f (xs ++ ys) s = continueWith (traverse f ys) (traverse f xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, traverse, associate, funext ih]

/-- Every input and every initial accumulator are quantified. A test
only at the initial accumulator of one application would be weaker. -/
theorem observed_iff (serve : Server R) :
    (∀ xs s, observe serve (traverse f xs s) = observe serve (traverse g xs s)) ↔
      ∀ x s, observe serve (f x s) = observe serve (g x s) := by
  constructor
  · intro all x s
    simpa only [single] using all [x] s
  · intro step xs
    induction xs with
    | nil => intro s; rfl
    | cons x xs ih =>
      intro s
      rw [traverse, traverse, observe_bind, observe_bind, step]
      exact congrArg (fun k => (observe serve (g x s)).bind (dispatch k)) (funext ih)

theorem in_set (serve : Server R)
    (point : ∀ x s b, Verdict.ok b ∈ observe serve (f x s) ↔
                       Verdict.ok b ∈ observe serve (g x s)) (xs : List A) (s b : S) :
    Verdict.ok b ∈ observe serve (traverse f xs s) ↔
    Verdict.ok b ∈ observe serve (traverse g xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [traverse, traverse, observe_bind, observe_bind, Multiset.mem_bind, Multiset.mem_bind]
    constructor
    · rintro ⟨v,hv,ok⟩
      cases v with
      | ok a => exact ⟨.ok a, (point x s a).mp hv, (ih a).mp ok⟩
      | bad | waiting => simp [dispatch] at ok
    · rintro ⟨v,hv,ok⟩
      cases v with
      | ok a => exact ⟨.ok a, (point x s a).mpr hv, (ih a).mpr ok⟩
      | bad | waiting => simp [dispatch] at ok

open GroundedCases (Leaves)

/-- Each structural leaf can be exposed by some finite responder. A
later visit to a request may require a different reply. -/
theorem exposes (p : Program Q R S) (b : S) :
    Leaves p b ↔ ∃ serve : Server R, Verdict.ok b ∈ observe serve p := by
  induction p with
  | ret a =>
    constructor
    · rintro rfl
      exact ⟨fun _ => 0, by simp [observe]⟩
    · rintro ⟨s,h⟩
      simpa [observe,Leaves] using h
  | fail => simp [Leaves, observe]
  | choose p q ip iq =>
    simp only [Leaves, ip, iq, observe, Multiset.mem_add, exists_or]
  | ask q k ih =>
    rw [Leaves]
    constructor
    · rintro ⟨r,h⟩
      obtain ⟨s,mem⟩ := (ih r).mp h
      exact can_answer q k r s b mem
    · rintro ⟨serve,mem⟩
      rw [observe, Multiset.mem_bind] at mem
      obtain ⟨v, _, out⟩ := mem
      cases v with
      | ok a => exact ⟨a,(ih a).mpr ⟨serve,out⟩⟩
      | waiting | bad => simp [dispatch] at out

theorem compose_leaves (p : Program Q R S) (k : S → Program Q R B) (b : B) :
    Leaves (continueWith k p) b ↔ ∃ s, Leaves p s ∧ Leaves (k s) b := by
  induction p with
  | ret | fail => simp [Leaves,continueWith]
  | choose p q ip iq =>
    simp only [Leaves, continueWith, ip, iq, or_and_right, exists_or]
  | ask q k ih =>
    simp only [Leaves, continueWith, ih]
    constructor
    · rintro ⟨r,s,h,ok⟩
      exact ⟨s,⟨r,h⟩,ok⟩
    · rintro ⟨s,⟨r,h⟩,ok⟩
      exact ⟨r,s,h,ok⟩

theorem supports (p : Program Q R S) (P : S → Type) :
    Nonempty (Reasons P p) ↔ ∀ s, Leaves p s → Nonempty (P s) := by
  rw [exact_reasons]
  constructor
  · intro test s leaf
    obtain ⟨supply,mem⟩ := (exposes p s).mp leaf
    exact test supply s mem
  · intro every supply s mem
    exact every s ((exposes p s).mpr ⟨supply,mem⟩)

/-- An invariant with proof-relevant fibres extends through every
sequence exactly when each reachable one-step result admits a proof.
The statement includes all nondeterministic and future answers. -/
theorem invariant (P : S → Type) :
    (∀ xs s, P s → Nonempty (Reasons P (traverse f xs s))) ↔
      ∀ x s, P s → ∀ b, Leaves (f x s) b → Nonempty (P b) := by
  constructor
  · intro all x s proof
    apply (supports _ P).mp
    rw [← single f x s]
    exact all [x] s proof
  · intro step xs
    induction xs with
    | nil =>
      intro s proof
      exact ⟨proof⟩
    | cons x xs ih =>
      intro s proof
      apply (supports _ P).mpr
      intro b leaf
      obtain ⟨a,hit,rest⟩ := (compose_leaves _ _ _).mp leaf
      obtain ⟨next⟩ := step x s proof a hit
      exact (supports _ _).mp (ih a next) b rest

/-- Two arbitrary callbacks satisfy exactly the same postconditions
on all lists iff they have the same possible results at one element.
The postconditions may be types with many different witnesses. -/
theorem specifications :
    (∀ xs s (P : S → Type), Nonempty (Reasons P (traverse f xs s)) ↔
          Nonempty (Reasons P (traverse g xs s))) ↔
      ∀ x s b, Leaves (f x s) b ↔ Leaves (g x s) b := by
  constructor
  · intro laws x s b
    have test (u v : Program Q R S)
        (imp : ∀ P : S → Type, Nonempty (Reasons P u) → Nonempty (Reasons P v)) :
        Leaves v b → Leaves u b := by
      intro leaf
      let P (a : S) := PLift (Leaves u a)
      have good := imp P ((supports u P).mpr (fun _ h => ⟨⟨h⟩⟩))
      obtain ⟨w⟩ := (supports v P).mp good b leaf
      exact w.down
    have eq := laws [x] s
    simp only [single] at eq
    exact ⟨test _ _ (fun P => (eq P).mpr), test _ _ (fun P => (eq P).mp)⟩
  · intro same xs s P
    have reach (ys : List A) (a b : S) : Leaves (traverse f ys a) b ↔
        Leaves (traverse g ys a) b := by
      induction ys generalizing a with
      | nil => rfl
      | cons x ys ih => simp only [traverse, compose_leaves, same, ih]
    simp only [supports, reach]

/-- Revise just the callback used for a suffix. A retained question
can still reach states that no completed answer has mentioned. Test
these states too. Only replies already consumed have to be preserved. -/
theorem handoff (xs ys : List A) (s : S) (known more : Known R)
    (matchAt : ∀ a, Leaves (GroundedCases.retain known (traverse f xs s)) a →
      traverse f ys a = traverse g ys a)
    (safe : Preserves known more (continueWith (traverse g ys) (traverse f xs s))) :
    (run known (traverse f (xs ++ ys) s)).bind (wake more) =
      run more (continueWith (traverse g ys) (traverse f xs s)) := by
  rw [append]
  exact GroundedCases.handoff known more _ _ _ matchAt safe

/-- A per-element premise that suffices without testing whole suffixes.
Only the states supplied by the already retained prefix are used at
the start. Later ones depend on the previously visited elements. -/
def Compatible (s : S) : List A → Prop
  | [] => True
  | x :: xs => f x s = g x s ∧ ∀ a, Leaves (f x s) a → Compatible a xs

theorem compatible (xs : List A) (s : S) (h : Compatible f g s xs) :
    traverse f xs s = traverse g xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [Compatible] at h
    rw [traverse, traverse, ← h.1, GroundedCases.same_code]
    exact fun a leaf => ih a (h.2 a leaf)

section Controls

abbrev Reply (_ : Unit) := Bool

def original : Action Bool Bool Reply
  | false, _ => .ask () Program.ret
  | true, s => .ret s

def revised : Action Bool Bool Reply
  | false, _ => .ask () Program.ret
  | true, s => .choose (.ret s) .fail

theorem same_observations (serve : Server Reply) :
    ∀ xs s, observe serve (traverse original xs s) = observe serve (traverse revised xs s) := by
  apply (observed_iff _ _ _).mpr
  intro x s
  cases x <;> simp [original, revised, observe]

/-- Every singleton agrees, even if the answer includes a wait. With
two inputs the continuations differ. No fixed server distinguishes
the finished multisets. -/
theorem latent_change (s : Bool) :
    (∀ x (known : Known Reply), run known (traverse original [x] s) =
      run known (traverse revised [x] s)) ∧
    run (fun _ => none) (traverse original [false,true] s) ≠
      run (fun _ => none) (traverse revised [false,true] s) := by
  constructor
  · intro x known
    rw [single, single]
    cases x <;> simp [original, revised, run]
  · have tell : (fun r : Bool => (Program.ret r : Program Unit Reply Bool)) ≠
        (fun r => Program.choose (Program.ret r) Program.fail) := by
      intro eq
      cases congrFun eq true
    simp [traverse, original, revised, continueWith, run, tell]

end Controls

section Reading

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality.Normalization.WrittenPrefix

variable {H : Type} {n m k : Nat}

/-- A source fold writes the accumulator binder before the element.
The curried target takes the element first. The enclosing variables
and the written domains of all deeper binders retain their scopes. -/
def swapTop : Ren (n+2) (n+2) :=
  Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))

def close (body : ATm H (n+2)) : ATm H n :=
  .lamBare (.lamBare (ATm.rename swapTop body))

/-- The direct source operation is a simultaneous substitution. -/
def provide (σ : ATm.ASub H n m) (x s : ATm H m) : ATm.ASub H (n+2) m :=
  Fin.cases x (Fin.cases s σ)

theorem advance (σ : ATm.ASub H n m) (body : ATm H (n+2)) (x s : ATm H m) :
    specialize (ATm.subst σ (close body)) [x,s] =
      ATm.subst (provide σ x s) body := by
  change ATm.inst0 s (ATm.subst (ATm.liftSub (ATm.subst0 x))
    (ATm.subst (ATm.liftSub (ATm.liftSub σ)) (ATm.rename swapTop body))) = _
  rw [ATm.inst0, ATm.subst_comp, ATm.subst_comp, ATm.subst_rename]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change ATm.inst0 s (ATm.rename wk x) = x
    exact ATm.inst0_rename_wk s x
  · refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    · rw [← ATm.subst_comp (ATm.subst0 s) (ATm.liftSub (ATm.subst0 x))]
      change ATm.inst0 s (ATm.subst (ATm.liftSub (ATm.subst0 x))
        (ATm.rename wk (ATm.rename wk (σ l)))) = σ l
      rw [ATm.subst_liftSub_wk, ATm.inst0_rename_wk]
      exact ATm.inst0_rename_wk x _

theorem call (root : RootComputation H) (headEq : H → H → Prop)
    (σ : ATm.ASub H n m) (body : ATm H (n+2)) (x s : ATm H m) :
    ATm.Steps root headEq (.app (.app (ATm.subst σ (close body)) x) s)
      (ATm.subst (provide σ x s) body) := by
  rw [← advance]
  exact contract root headEq (ATm.subst σ (close body)) [x,s]

/-- Substitute into a previously specialized call, or move all inputs
first and specialize in the new context. This includes annotations. -/
theorem refine_call (σ : ATm.ASub H n m) (τ : ATm.ASub H m k)
    (body : ATm H (n+2)) (x s : ATm H m) :
    ATm.subst τ (specialize (ATm.subst σ (close body)) [x,s]) =
      specialize (ATm.subst (fun i => ATm.subst τ (σ i)) (close body))
        [ATm.subst τ x, ATm.subst τ s] := by
  rw [advance, advance, ATm.subst_comp]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i

/-- The two readings agree as programs before any observation, for
every interpretation of a specialized body, including one that asks
a question or returns several states. -/
theorem program (σ : ATm.ASub H n m) (body : ATm H (n+2))
    (meaning : ATm H m → Program Q R (ATm H m)) (xs : List (ATm H m)) (s : ATm H m) :
    traverse (fun x a => meaning (specialize (ATm.subst σ (close body)) [x,a])) xs s =
      traverse (fun x a => meaning (ATm.subst (provide σ x a) body)) xs s := by
  simp only [advance]

/-- Keeping the source order under the two target lambdas reverses
the projections, even when both inputs have the same type. -/
theorem reversed_projection (x s : ATm H m) (different : x ≠ s) :
    let body : ATm H (m+2) := .var 0
    specialize (ATm.subst ATm.ids (close body)) [x,s] ≠
      specialize (.lamBare (.lamBare body)) [x,s] := by
  intro body
  rw [advance]
  exact different

end Reading

section Duplicates

def once : Action Bool Bool Reply := fun _ s => .ret s
def twice : Action Bool Bool Reply := fun _ s => .choose (.ret s) (.ret s)

/-- Every specification has evidence in the same circumstances.
The number of possible decorations of a successful run differs,
as does the multiplicity seen by a server. -/
theorem copies (serve : Server Reply) (s : Bool) :
    (∀ xs a (P : Bool → Type),
      Nonempty (Reasons P (traverse once xs a)) ↔ Nonempty (Reasons P (traverse twice xs a))) ∧
    observe serve (traverse once [true] s) ≠ observe serve (traverse twice [true] s) ∧
    IsEmpty (Reasons (fun _ => Bool) (traverse once [true] s) ≃
             Reasons (fun _ => Bool) (traverse twice [true] s)) := by
  refine ⟨(specifications once twice).mpr ?_, ?_, ?_⟩
  · intro x a b
    simp [once, twice, Leaves]
  · rw [single, single]
    intro same
    have := congrArg Multiset.card same
    simp [once, twice, observe] at this
  · rw [single, single]
    refine ⟨fun (e : Bool ≃ Bool × Bool) => ?_⟩
    have := Fintype.card_congr e
    simp at this

end Duplicates

section PartialModels

variable [DecidableEq Q] {law next : Set (∀ q, R q)} {known mid later : Known R}
  {s a b : S}

/-- Share the same partial model across the two computations. The
first can learn several replies before the second asks anything. -/
theorem byNeed_continue (p : Program Q R A) (k : A → Program Q R B)
    (out : B) :
    ByNeed law (continueWith k p) known out later ↔
      ∃ x seen, ByNeed law p known x seen ∧ ByNeed law (k x) seen out later := by
  induction p generalizing known with
  | ret a =>
    rw [continueWith]
    refine ⟨fun h => ⟨a,known,⟨rfl,rfl⟩,h⟩,?_⟩
    rintro ⟨_,_,⟨rfl,rfl⟩,h⟩
    exact h
  | fail => simp [continueWith,ByNeed]
  | choose p q ip iq =>
    simp only [continueWith, ByNeed, ip, iq, or_and_right, exists_or]
  | ask q h ih =>
    simp only [continueWith, ByNeed, ih]
    constructor
    · rintro ⟨r,old,can,x,seen,first,second⟩
      exact ⟨x,seen,⟨r,old,can,first⟩,second⟩
    · rintro ⟨x,seen,⟨r,old,can,first⟩,second⟩
      exact ⟨r,old,can,x,seen,first,second⟩

/-- Each row starts at the state and partial assignment left by its
predecessor. These are witnesses, so no search order is prescribed. -/
def Visits (law : Set (∀ q, R q)) :
    List A → S → Known R → S → Known R → Prop
  | [], s, before, a, after => a = s ∧ after = before
  | x :: xs, s, before, a, after =>
      ∃ b seen, ByNeed law (f x s) before b seen ∧ Visits law xs b seen a after

theorem visits_iff (xs : List A) :
    Visits f law xs s known b later ↔ ByNeed law (traverse f xs s) known b later := by
  induction xs generalizing s known with
  | nil => rfl
  | cons x xs ih => simp only [Visits, traverse, byNeed_continue, ih]

/-- At the boundary, retain a particular prefix result and *its*
learned replies. An edited suffix need not use the same action or
the same background theory. A final occurrence is available exactly
when some new world extends those replies and can finish the saved
suffix work there. Requiring a possible final assignment also covers
an empty suffix under an inconsistent new theory. -/
theorem carry_iff {xs ys : List A} (first : Visits f law xs s known a mid) :
    (∃ after, Visits f next xs s known a mid ∧ Visits g next ys a mid b after ∧
               Possible next after) ↔
      ∃ w ∈ next, Extends mid w ∧ b ∈ complete w (run mid (traverse g ys a)) := by
  simp only [visits_iff] at first ⊢
  constructor
  · rintro ⟨after,_,rest,w,ok,done⟩
    obtain ⟨extendsMid,hit⟩ := rest.holds done
    exact ⟨w,ok,extendsMid,(mem_complete w extendsMid _ _).mpr hit⟩
  · rintro ⟨w,ok,extendsMid,hit⟩
    obtain ⟨after,rest,done⟩ := byNeed_of_world ok extendsMid
      ((mem_complete w extendsMid _ _).mp hit)
    exact ⟨after,first.carry ⟨w,ok,extendsMid⟩,rest,w,ok,done⟩

/-- Equality of results need not certify a particular revision. Here both editions compute the same result under
every total world, but only one permits forgetting the prior reply. -/
def consult : Action Bool Bool Reply :=
  fun _ a => .ask () (fun _ => .ret a)

theorem lost_read (s : Bool) :
    let start : Known Reply := fun _ => none
    let recorded := learn start () true
    let allowed : Set (∀ q, Reply q) := {w | w () = false}
    (∀ w xs, observe (fixed w) (traverse consult xs s) =
      observe (fixed w) (traverse once xs s)) ∧
    Visits consult Set.univ [true] s start s recorded ∧
    ¬Possible allowed recorded ∧
    ∃ after, Visits consult allowed [true] s start s after ∧ Possible allowed after := by
  intro start recorded allowed
  have yes : Possible Set.univ recorded :=
    ⟨fun _ => true, Set.mem_univ _, by
      intro q r h
      cases q
      simpa [recorded, learn] using h⟩
  have no : Possible allowed (learn start () false) :=
    ⟨fun _ => false, rfl, by
      intro q r h
      cases q
      simpa [learn] using h⟩
  refine ⟨?_,⟨s,recorded,⟨true,(fun _ h => nomatch h),yes,rfl,rfl⟩,rfl,rfl⟩,
      ?_,⟨_,⟨s,_,⟨false,(fun _ h => nomatch h),no,rfl,rfl⟩,rfl,rfl⟩,no⟩⟩
  · intro w xs
    apply (observed_iff _ _ _).mpr _ xs s
    intro x a
    simp [consult, once, observe, fixed, dispatch]
  · rintro ⟨w,ok,h⟩
    have old : w () = true := h () _ (by simp [recorded,learn])
    change w () = false at ok
    rw [old] at ok
    contradiction

end PartialModels

end Mettapedia.Languages.MeTTa.Relay.SequenceActions
