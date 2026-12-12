module

public import Mettapedia.GSLT.Control.PairedComparison
public import Mettapedia.Logic.TierZero.ConversionChains
public import Mettapedia.Languages.Megalodon.ConversionEvidence

/-!
# The comparison derived from Megalodon's computation decides its conversion

Megalodon's terms compute by applying an abstraction to a term or to a type. Two terms are convertible when they are
connected by that computation, by eta for both applications, and by unfolding defined names
(`PlainConversion.BetaEtaDeltaConv`). `GSLT.Control.PairedComparison` derives a comparison of two terms from the moves
of an evaluation, the equations that read a term under a constructor, and the contractions that wait. Here the
evaluation is weak head reduction (`move`), the equations are the two etas (`view`), and the waiting contractions are the
unfoldings (`waiting`), the name declared later first.

* **The derived comparison does what the kernel module's lazy conversion does** (`answers_of_convLazy`): every answer of
  `conv.lazy`, yes or no, is the derived comparison's answer.
* **What it accepts, it proves** (`accepted_chain`, `accepted_proof`): a yes after `n` questions is a chain of at most
  `2 * n` firings of Megalodon's computation (`ConversionEvidence.megalodonComp`), and the tier-0 checker accepts a proof
  of it with at most `6 * n + 1` nodes. No typing is used, and the order of the unfoldings plays no part.
* **It decides conversion** (`decides_iff`, `decides_prop_iff`): on terms of one type, and on propositions, over closed
  acyclic definitions, it answers yes exactly on the convertible pairs, and it always answers (`decided`,
  `decided_prop`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.DerivedComparison

open Mettapedia.Languages.Megalodon.RuleModuleBindings (UNat MBool Name Tp Tm TpEq TmEq NatCmp tpEq_iff tmEq_iff
  natCmp_iff cmpOfOrdering_compare)
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleLazyConvComplete
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Languages.Megalodon.PlainConversion
open Mettapedia.Languages.Megalodon.ConversionEvidence
open Mettapedia.Logic.TierZero (Node Kid check)
open Mettapedia.Logic.TierZero.ComputedConversion (conversion DeclaredComputation)
open Mettapedia.GSLT.Control.Comparison

/-- The constructors of values and frames, with the types they carry: types do not compute, so they are compared as they
stand. -/
inductive Key where
  /-- An abstraction over terms of a type. -/
  | lam (a : Tp)
  /-- An abstraction over types. -/
  | typeLam
  /-- An implication. -/
  | imp
  /-- A quantification over terms of a type. -/
  | all (a : Tp)
  /-- A quantification over types. -/
  | typeAll
  /-- An application to a term. -/
  | app
  /-- An application to a type. -/
  | typeApp (a : Tp)
  deriving DecidableEq

/-- **Weak head reduction**: an application waits for its function, and an abstraction under a matching frame fires. -/
def move : Tm → List (Frame Tm Key) → (Tm × List (Frame Tm Key)) ⊕ End Tm Key
  | .app f x, fs => .inl (f, (.app, [x]) :: fs)
  | .typeApp f a, fs => .inl (f, (.typeApp a, []) :: fs)
  | .lam _ b, (.app, [x]) :: fs => .inl (tmInst 0 x b, fs)
  | .typeLam b, (.typeApp a, []) :: fs => .inl (tmTInst 0 a b, fs)
  | .lam a b, [] => .inr (.value (.lam a) [b])
  | .typeLam b, [] => .inr (.value .typeLam [b])
  | .imp p q, [] => .inr (.value .imp [p, q])
  | .all a b, [] => .inr (.value (.all a) [b])
  | .typeAll b, [] => .inr (.value .typeAll [b])
  | t, fs => .inr (.stuck t fs)

/-- The term with its frames filled in: an application to a type, or to the terms of the frame. -/
def plug : Tm → List (Frame Tm Key) → Tm
  | t, [] => t
  | t, (.typeApp a, []) :: fs => plug (.typeApp t a) fs
  | t, (_, xs) :: fs => plug (xs.foldl .app t) fs

/-- **The two etas**: a term read as an abstraction applies itself to the new variable. -/
def view : Key → Tm → Option (List Tm)
  | .lam _, t => some [.app (tmShift 0 1 t) (.db .z)]
  | .typeLam, t => some [.typeApp (tmTShift 0 1 t) (.var .z)]
  | _, _ => none

/-- What an entry of the theory lets wait: the body of a definition, with the place of its declaration. -/
def unfolding : TermRanked → Option (ℕ × Tm)
  | .defn rank _ body => some (rank.toNat, body)
  | _ => none

/-- **The unfolding of a defined name.** -/
def waiting (tt : TermTrie) : Tm → Option (ℕ × Tm)
  | .named n => unfolding (ttGetRankedFn tt n)
  | _ => none

/-- Megalodon's terms over the definitions of a theory, as a language to compare in. -/
abbrev language (tt : TermTrie) : Language Tm Key where
  move := move
  plug := plug
  view := view
  waiting := waiting tt
  yields m n := decide (m < n)

/-- The answer of a module judgment, as a truth value. -/
def yes : MBool → Bool
  | .t => true
  | .f => false

/-! ## The module's spines and weak head classes, as frames and ends -/

/-- A spine as frames, the innermost first. -/
def framesOf : Spine → List (Frame Tm Key)
  | .nil => []
  | .cons (.tm x) rest => (.app, [x]) :: framesOf rest
  | .cons (.tp a) rest => (.typeApp a, []) :: framesOf rest

/-- A weak head class as an end. -/
def endOf : WhClass → End Tm Key
  | .lam a b => .value (.lam a) [b]
  | .tlam b => .value .typeLam [b]
  | .imp p q => .value .imp [p, q]
  | .all a b => .value (.all a) [b]
  | .tall b => .value .typeAll [b]
  | .neu h sp => .stuck h (framesOf sp)

theorem plug_framesOf (h : Tm) (sp : Spine) : plug h (framesOf sp) = spRebuildFn h sp := by
  induction sp generalizing h with
  | nil => rfl
  | cons arg rest ih => cases arg <;> exact ih _

theorem eq_of_tpEq {a b : Tp} (h : TpEq a b .t) : a = b := by
  by_contra ne
  simpa [ne] using tpEq_iff.mp h

theorem ne_of_tpEq {a b : Tp} (h : TpEq a b .f) : a ≠ b := by
  rintro rfl
  simpa using tpEq_iff.mp h

theorem eq_of_tmEq {a b : Tm} (h : TmEq a b .t) : a = b := by
  by_contra ne
  simpa [ne] using tmEq_iff.mp h

theorem ne_of_tmEq {a b : Tm} (h : TmEq a b .f) : a ≠ b := by
  rintro rfl
  simpa using tmEq_iff.mp h

theorem eq_of_spEq {a b : Spine} (h : SpEq a b .t) : a = b := by
  by_contra ne
  simpa [ne] using spEq_iff.mp h

theorem lt_of_cmp {a b : UNat} (h : NatCmp a b .lt) : a.toNat < b.toNat := by
  by_contra ge
  have := natCmp_iff.mp h
  rw [cmpOfOrdering_compare, ite_eq_right ge] at this
  split at this <;> cases this

theorem not_lt_of_cmp {a b : UNat} {c : RuleModuleBindings.Cmp} (h : NatCmp a b c) (ne : c ≠ .lt) :
    ¬ a.toNat < b.toNat := by
  intro lt
  have := natCmp_iff.mp h
  rw [cmpOfOrdering_compare, ite_eq_left lt] at this
  exact ne this

variable {tt : TermTrie}

/-- The module's weak head machine ends where the evaluation does. -/
theorem ends_of_peel {m : Tm} {sp : Spine} {w : Whnf} {c : WhClass} (peel : WhnfPeel m sp w) (cls : WhClassOf w c) :
    (language tt).Ends m (framesOf sp) (endOf c) := by
  induction peel with
  | app _ ih => exact .there rfl (ih cls)
  | typeApp _ ih => exact .there rfl (ih cls)
  | lamBeta inst _ ih =>
      obtain rfl := tmInst_iff.mp inst
      exact .there rfl (ih cls)
  | tlamBeta inst _ ih =>
      obtain rfl := tmTInst_iff.mp inst
      exact .there rfl (ih cls)
  | lamNil => cases cls; exact .here rfl
  | lamTp => cases cls; exact .here rfl
  | tlamNil => cases cls; exact .here rfl
  | tlamTm => cases cls; exact .here rfl
  | db => cases cls; exact .here rfl
  | named => cases cls; exact .here rfl
  | prim => cases cls; exact .here rfl
  | @imp _ _ sp =>
      cases cls with
      | imp => exact .here rfl
      | @impSp _ _ arg _ => cases arg <;> exact .here rfl
  | @all _ _ sp =>
      cases cls with
      | all => exact .here rfl
      | @allSp _ _ arg _ => cases arg <;> exact .here rfl
  | @typeAll _ sp =>
      cases cls with
      | tall => exact .here rfl
      | @tallSp _ arg _ => cases arg <;> exact .here rfl

/-- What the module finds at a head is what waits there. -/
theorem waiting_of_info {h : Tm} {info : TermRanked} (found : TmDefInfo tt h info) :
    waiting tt h = unfolding info := by
  cases found with
  | named get => obtain rfl := ttGetRanked_iff.mp get; rfl
  | _ => rfl

/-! ## The comparison of two ends, one case at a time -/

theorem answers_parts_same (as : List Tm) : (language tt).Answers (.parts as as) true := by
  induction as with
  | nil => exact (Language.answers_answer rfl).mpr rfl
  | cons a as ih =>
      exact (Language.answers_call (k := .parts as as) rfl ((Language.answers_same a).mpr rfl)).mpr (by
        obtain ⟨n, h⟩ := ih; exact ⟨n, h⟩)

theorem answers_frames_same (fs : List (Frame Tm Key)) : (language tt).Answers (.frames fs fs) true := by
  induction fs with
  | nil => exact (Language.answers_answer rfl).mpr rfl
  | cons f fs ih =>
      exact (Language.answers_call (k := .frames fs fs) (by simp [Language.next]) (answers_parts_same f.2)).mpr (by
        obtain ⟨n, h⟩ := ih; exact ⟨n, h⟩)

theorem answers_cons {a b : Tm} {as bs : List Tm} {r : Bool} (first : (language tt).Answers (.terms a b) true)
    (rest : (language tt).Answers (.parts as bs) r) : (language tt).Answers (.parts (a :: as) (b :: bs)) r :=
  (Language.answers_call (k := .parts as bs) rfl first).mpr rest

theorem answers_cons_no {a b : Tm} {as bs : List Tm} (first : (language tt).Answers (.terms a b) false) :
    (language tt).Answers (.parts (a :: as) (b :: bs)) false :=
  (Language.answers_call (k := .parts as bs) rfl first).mpr ⟨0, .answer false⟩

theorem answers_one {a b : Tm} {r : Bool} (first : (language tt).Answers (.terms a b) r) :
    (language tt).Answers (.parts [a] [b]) r := by
  cases r with
  | true => exact answers_cons first (answers_parts_same [])
  | false => exact answers_cons_no first

theorem answers_values {k : Key} {ps qs : List Tm} {r : Bool} (rest : (language tt).Answers (.parts ps qs) r) :
    (language tt).Answers (.ends (.value k ps) (.value k qs)) r :=
  (Language.answers_goto (by simp [Language.next])).mpr rest

theorem answers_clash {k l : Key} {ps qs : List Tm} (ne : k ≠ l) :
    (language tt).Answers (.ends (.value k ps) (.value l qs)) false :=
  (Language.answers_answer (by simp [Language.next, ne])).mpr rfl

theorem answers_view_right {k : Key} {ps qs : List Tm} {h : Tm} {sp : Spine} {r : Bool}
    (viewed : view k (spRebuildFn h sp) = some qs) (rest : (language tt).Answers (.parts ps qs) r) :
    (language tt).Answers (.ends (.value k ps) (.stuck h (framesOf sp))) r :=
  (Language.answers_goto (by simp [Language.next, plug_framesOf, viewed])).mpr rest

theorem answers_view_left {k : Key} {ps qs : List Tm} {h : Tm} {sp : Spine} {r : Bool}
    (viewed : view k (spRebuildFn h sp) = some qs) (rest : (language tt).Answers (.parts qs ps) r) :
    (language tt).Answers (.ends (.stuck h (framesOf sp)) (.value k ps)) r :=
  (Language.answers_goto (by simp [Language.next, plug_framesOf, viewed])).mpr rest

/-- A weak head class that is a value no equation reads a term as: a proposition. -/
inductive Plain : WhClass → Key → List Tm → Prop
  /-- An implication. -/
  | imp (p q : Tm) : Plain (.imp p q) .imp [p, q]
  /-- A quantification over terms. -/
  | all (a : Tp) (b : Tm) : Plain (.all a b) (.all a) [b]
  /-- A quantification over types. -/
  | tall (b : Tm) : Plain (.tall b) .typeAll [b]

theorem Plain.endOf_eq {c : WhClass} {k : Key} {ps : List Tm} (plain : Plain c k ps) : endOf c = .value k ps := by
  cases plain <;> rfl

theorem Plain.view_eq {c : WhClass} {k : Key} {ps : List Tm} (plain : Plain c k ps) (t : Tm) : view k t = none := by
  cases plain <;> rfl

section Ends

variable {k : Key} {ps : List Tm} {h g : Tm} {fs gs : List (Frame Tm Key)} {c : ℕ × Tm} {v w : End Tm Key} {r : Bool}

theorem answers_folded_right (plain : ∀ t, view k t = none) (folded : waiting tt h = none) :
    (language tt).Answers (.ends (.value k ps) (.stuck h fs)) false :=
  (Language.answers_answer (by simp [Language.next, plain, folded])).mpr rfl

theorem answers_folded_left (plain : ∀ t, view k t = none) (folded : waiting tt h = none) :
    (language tt).Answers (.ends (.stuck h fs) (.value k ps)) false :=
  (Language.answers_answer (by simp [Language.next, plain, folded])).mpr rfl

theorem answers_unfold_right (plain : ∀ t, view k t = none) (waits : waiting tt h = some c)
    (ended : (language tt).Ends c.2 fs w) (rest : (language tt).Answers (.ends (.value k ps) w) r) :
    (language tt).Answers (.ends (.value k ps) (.stuck h fs)) r :=
  (Language.answers_goto (q' := .right (.value k ps) c.2 fs) (by simp [Language.next, plain, waits])).mpr
    (ended.right.mpr rest)

theorem answers_unfold_left (plain : ∀ t, view k t = none) (waits : waiting tt h = some c)
    (ended : (language tt).Ends c.2 fs v) (rest : (language tt).Answers (.ends v (.value k ps)) r) :
    (language tt).Answers (.ends (.stuck h fs) (.value k ps)) r :=
  (Language.answers_goto (q' := .back c.2 fs (.value k ps)) (by simp [Language.next, plain, waits])).mpr
    (ended.back.mpr rest)

theorem answers_heads (agree : (language tt).Answers (.frames fs gs) true) :
    (language tt).Answers (.ends (.stuck h fs) (.stuck h gs)) true :=
  (Language.answers_call (q' := .frames fs gs) (k := .heads h fs gs) (by simp [Language.next]) agree).mpr
    ⟨0, .answer true⟩

theorem answers_heads_folded (differ : (language tt).Answers (.frames fs gs) false) (folded : waiting tt h = none) :
    (language tt).Answers (.ends (.stuck h fs) (.stuck h gs)) false := by
  refine (Language.answers_call (q' := .frames fs gs) (k := .heads h fs gs) (by simp [Language.next]) differ).mpr ⟨0, ?_⟩
  rw [show (language tt).resume (.heads h fs gs) false = .answer false by simp [Language.resume, folded]]
  exact .answer false

theorem answers_heads_again (differ : (language tt).Answers (.frames fs gs) false) (waits : waiting tt h = some c)
    (endedL : (language tt).Ends c.2 fs v) (endedR : (language tt).Ends c.2 gs w)
    (rest : (language tt).Answers (.ends v w) r) : (language tt).Answers (.ends (.stuck h fs) (.stuck h gs)) r := by
  refine (Language.answers_call (q' := .frames fs gs) (k := .heads h fs gs) (by simp [Language.next]) differ).mpr ?_
  rw [show (language tt).resume (.heads h fs gs) false = .goto (.left c.2 fs c.2 gs) by simp [Language.resume, waits]]
  exact endedL.left.mpr (endedR.right.mpr rest)

theorem answers_apart_folded (ne : h ≠ g) (foldedH : waiting tt h = none) (foldedG : waiting tt g = none) :
    (language tt).Answers (.ends (.stuck h fs) (.stuck g gs)) false :=
  (Language.answers_answer (by simp [Language.next, ne, Language.apart, foldedH, foldedG])).mpr rfl

theorem answers_apart_left {u : Tm} (ne : h ≠ g)
    (fires : (language tt).apart h fs g gs = .goto (.back u fs (.stuck g gs))) (ended : (language tt).Ends u fs v)
    (rest : (language tt).Answers (.ends v (.stuck g gs)) r) :
    (language tt).Answers (.ends (.stuck h fs) (.stuck g gs)) r :=
  (Language.answers_goto (by rw [← fires]; simp [Language.next, ne])).mpr (ended.back.mpr rest)

theorem answers_apart_right {u : Tm} (ne : h ≠ g)
    (fires : (language tt).apart h fs g gs = .goto (.right (.stuck h fs) u gs)) (ended : (language tt).Ends u gs w)
    (rest : (language tt).Answers (.ends (.stuck h fs) w) r) :
    (language tt).Answers (.ends (.stuck h fs) (.stuck g gs)) r :=
  (Language.answers_goto (by rw [← fires]; simp [Language.next, ne])).mpr (ended.right.mpr rest)

theorem answers_frames_cons {as bs : List Tm} (first : (language tt).Answers (.parts as bs) true)
    (rest : (language tt).Answers (.frames fs gs) r) :
    (language tt).Answers (.frames ((k, as) :: fs) ((k, bs) :: gs)) r :=
  (Language.answers_call (q' := .parts as bs) (k := .frames fs gs) (by simp [Language.next]) first).mpr rest

theorem answers_frames_no {as bs : List Tm} (first : (language tt).Answers (.parts as bs) false) :
    (language tt).Answers (.frames ((k, as) :: fs) ((k, bs) :: gs)) false :=
  (Language.answers_call (q' := .parts as bs) (k := .frames fs gs) (by simp [Language.next]) first).mpr
    ⟨0, .answer false⟩

theorem answers_frames_clash {l : Key} {as bs : List Tm} (ne : k ≠ l) :
    (language tt).Answers (.frames ((k, as) :: fs) ((l, bs) :: gs)) false :=
  (Language.answers_answer (by simp [Language.next, ne])).mpr rfl

end Ends

/-! ## Every answer of the module is an answer of the derived comparison

One theorem for each judgment of the module, by recursion on its derivation. -/

mutual

/-- **The derived comparison gives every answer of the kernel module's lazy conversion.** -/
theorem answers_of_convLazy : ∀ {a b : Tm} {r : MBool}, ConvLazy tt a b r → (language tt).Answers (.terms a b) (yes r)
  | _, _, _, .mk same rest => answers_of_convLazyNe rest same

theorem answers_of_convLazyNe : ∀ {e : MBool} {a b : Tm} {r : MBool}, ConvLazyNe tt e a b r → TmEq a b e →
    (language tt).Answers (.terms a b) (yes r)
  | _, a, _, _, .eq, same => by
      obtain rfl := eq_of_tmEq same
      exact (Language.answers_same a).mpr rfl
  | _, _, _, _, .ne (.mk peelA) (.mk peelB) clsA clsB cls, same =>
      (Language.answers_terms (ne_of_tmEq same) (ends_of_peel peelA clsA) (ends_of_peel peelB clsB)).mpr
        (answers_of_convCls cls)

theorem answers_of_convGuard : ∀ {e : MBool} {a b : Tm} {r : MBool}, ConvGuard tt e a b r →
    (e = .f → r = .f) ∧ (e = .t → (language tt).Answers (.terms a b) (yes r))
  | _, _, _, _, .f => ⟨fun _ => rfl, fun h => (by cases h)⟩
  | _, _, _, _, .t rest => ⟨fun h => (by cases h), fun _ => answers_of_convLazy rest⟩

theorem answers_of_convCls : ∀ {c d : WhClass} {r : MBool}, ConvCls tt c d r →
    (language tt).Answers (.ends (endOf c) (endOf d)) (yes r)
  | _, _, _, .lamLam (e := e) same guard => by
      have both := answers_of_convGuard guard
      cases e with
      | t =>
          obtain rfl := eq_of_tpEq same
          exact answers_values (answers_one (both.2 rfl))
      | f =>
          obtain rfl := both.1 rfl
          exact answers_clash fun eq => ne_of_tpEq same (Key.lam.inj eq)
  | _, _, _, .lamTlam => answers_clash (by simp)
  | _, _, _, .lamImp => answers_clash (by simp)
  | _, _, _, .lamAll => answers_clash (by simp)
  | _, _, _, .lamTall => answers_clash (by simp)
  | _, _, _, .lamNeu whole shifted rest => by
      have first := answers_of_convLazy rest
      obtain rfl := spRebuild_iff.mp whole
      obtain rfl := tmShift_iff.mp shifted
      exact answers_view_right rfl (answers_one first)
  | _, _, _, .tlamLam => answers_clash (by simp)
  | _, _, _, .tlamTlam rest => answers_values (answers_one (answers_of_convLazy rest))
  | _, _, _, .tlamImp => answers_clash (by simp)
  | _, _, _, .tlamAll => answers_clash (by simp)
  | _, _, _, .tlamTall => answers_clash (by simp)
  | _, _, _, .tlamNeu whole shifted rest => by
      have first := answers_of_convLazy rest
      obtain rfl := spRebuild_iff.mp whole
      obtain rfl := tmTShift_iff.mp shifted
      exact answers_view_right rfl (answers_one first)
  | _, _, _, .impLam => answers_clash (by simp)
  | _, _, _, .impTlam => answers_clash (by simp)
  | _, _, _, .impImp (e := e) first guard => by
      have one := answers_of_convLazy first
      have both := answers_of_convGuard guard
      cases e with
      | t => exact answers_values (answers_cons one (answers_one (both.2 rfl)))
      | f =>
          obtain rfl := both.1 rfl
          exact answers_values (answers_cons_no one)
  | _, _, _, .impAll => answers_clash (by simp)
  | _, _, _, .impTall => answers_clash (by simp)
  | _, _, _, .impNeu rest => answers_of_unfoldR rest (.imp _ _)
  | _, _, _, .allLam => answers_clash (by simp)
  | _, _, _, .allTlam => answers_clash (by simp)
  | _, _, _, .allImp => answers_clash (by simp)
  | _, _, _, .allAll (e := e) same guard => by
      have both := answers_of_convGuard guard
      cases e with
      | t =>
          obtain rfl := eq_of_tpEq same
          exact answers_values (answers_one (both.2 rfl))
      | f =>
          obtain rfl := both.1 rfl
          exact answers_clash fun eq => ne_of_tpEq same (Key.all.inj eq)
  | _, _, _, .allTall => answers_clash (by simp)
  | _, _, _, .allNeu rest => answers_of_unfoldR rest (.all _ _)
  | _, _, _, .tallLam => answers_clash (by simp)
  | _, _, _, .tallTlam => answers_clash (by simp)
  | _, _, _, .tallImp => answers_clash (by simp)
  | _, _, _, .tallAll => answers_clash (by simp)
  | _, _, _, .tallTall rest => answers_values (answers_one (answers_of_convLazy rest))
  | _, _, _, .tallNeu rest => answers_of_unfoldR rest (.tall _)
  | _, _, _, .neuLam whole shifted rest => by
      have first := answers_of_convLazy rest
      obtain rfl := spRebuild_iff.mp whole
      obtain rfl := tmShift_iff.mp shifted
      exact answers_view_left rfl (answers_one first)
  | _, _, _, .neuTlam whole shifted rest => by
      have first := answers_of_convLazy rest
      obtain rfl := spRebuild_iff.mp whole
      obtain rfl := tmTShift_iff.mp shifted
      exact answers_view_left rfl (answers_one first)
  | _, _, _, .neuImp rest => answers_of_unfoldL rest (.imp _ _)
  | _, _, _, .neuAll rest => answers_of_unfoldL rest (.all _ _)
  | _, _, _, .neuTall rest => answers_of_unfoldL rest (.tall _)
  | _, _, _, .neuNeu rest => answers_of_convNeu rest

theorem answers_of_unfoldR : ∀ {c : WhClass} {h : Tm} {sp : Spine} {r : MBool}, ConvUnfoldR tt c h sp r →
    ∀ {k : Key} {ps : List Tm}, Plain c k ps → (language tt).Answers (.ends (endOf c) (.stuck h (framesOf sp))) (yes r)
  | _, _, _, _, .mk info rest, _, _, plain => answers_of_unfoldRInfo rest plain (waiting_of_info info)

theorem answers_of_unfoldRInfo : ∀ {c : WhClass} {sp : Spine} {info : TermRanked} {r : MBool},
    ConvUnfoldRInfo tt c sp info r → ∀ {k : Key} {ps : List Tm} {h : Tm}, Plain c k ps → waiting tt h = unfolding info →
      (language tt).Answers (.ends (endOf c) (.stuck h (framesOf sp))) (yes r)
  | _, _, _, _, .absent, _, _, _, plain, found => by
      rw [plain.endOf_eq]
      exact answers_folded_right plain.view_eq found
  | _, _, _, _, .param, _, _, _, plain, found => by
      rw [plain.endOf_eq]
      exact answers_folded_right plain.view_eq found
  | _, _, _, _, .defn peel cls rest, _, _, _, plain, found => by
      have rest := answers_of_convCls rest
      rw [plain.endOf_eq] at rest ⊢
      exact answers_unfold_right plain.view_eq found (ends_of_peel peel cls) rest

theorem answers_of_unfoldL : ∀ {h : Tm} {sp : Spine} {d : WhClass} {r : MBool}, ConvUnfoldL tt h sp d r →
    ∀ {k : Key} {ps : List Tm}, Plain d k ps → (language tt).Answers (.ends (.stuck h (framesOf sp)) (endOf d)) (yes r)
  | _, _, _, _, .mk info rest, _, _, plain => answers_of_unfoldLInfo rest plain (waiting_of_info info)

theorem answers_of_unfoldLInfo : ∀ {sp : Spine} {info : TermRanked} {d : WhClass} {r : MBool},
    ConvUnfoldLInfo tt sp info d r → ∀ {k : Key} {ps : List Tm} {h : Tm}, Plain d k ps → waiting tt h = unfolding info →
      (language tt).Answers (.ends (.stuck h (framesOf sp)) (endOf d)) (yes r)
  | _, _, _, _, .absent, _, _, _, plain, found => by
      rw [plain.endOf_eq]
      exact answers_folded_left plain.view_eq found
  | _, _, _, _, .param, _, _, _, plain, found => by
      rw [plain.endOf_eq]
      exact answers_folded_left plain.view_eq found
  | _, _, _, _, .defn peel cls rest, _, _, _, plain, found => by
      have rest := answers_of_convCls rest
      rw [plain.endOf_eq] at rest ⊢
      exact answers_unfold_left plain.view_eq found (ends_of_peel peel cls) rest

theorem answers_of_convNeu : ∀ {h : Tm} {sa : Spine} {g : Tm} {sb : Spine} {r : MBool}, ConvNeu tt h sa g sb r →
    (language tt).Answers (.ends (.stuck h (framesOf sa)) (.stuck g (framesOf sb))) (yes r)
  | _, _, _, _, _, .mk same rest => answers_of_convNeuEq rest same

theorem answers_of_convNeuEq : ∀ {e : MBool} {h : Tm} {sa : Spine} {g : Tm} {sb : Spine} {r : MBool},
    ConvNeuEq tt e h sa g sb r → TmEq h g e →
      (language tt).Answers (.ends (.stuck h (framesOf sa)) (.stuck g (framesOf sb))) (yes r)
  | _, _, _, _, _, _, .t spines rest, same => by
      have frames := answers_of_convSp spines
      have whole := answers_of_convNeuSame rest
      obtain rfl := eq_of_tmEq same
      exact whole frames
  | _, _, _, _, _, _, .f infoH infoG rest, same =>
      answers_of_convNeuDiff rest (ne_of_tmEq same) (waiting_of_info infoH) (waiting_of_info infoG)

theorem answers_of_convNeuSame : ∀ {ok : MBool} {h : Tm} {sa sb : Spine} {r : MBool}, ConvNeuSame tt ok h sa sb r →
    (language tt).Answers (.frames (framesOf sa) (framesOf sb)) (yes ok) →
      (language tt).Answers (.ends (.stuck h (framesOf sa)) (.stuck h (framesOf sb))) (yes r)
  | _, _, _, _, _, .t, frames => answers_heads frames
  | _, _, _, _, _, .f info rest, frames => answers_of_convNeuSameInfo rest (waiting_of_info info) frames

theorem answers_of_convNeuSameInfo : ∀ {sa sb : Spine} {info : TermRanked} {r : MBool},
    ConvNeuSameInfo tt sa sb info r → ∀ {h : Tm}, waiting tt h = unfolding info →
      (language tt).Answers (.frames (framesOf sa) (framesOf sb)) false →
        (language tt).Answers (.ends (.stuck h (framesOf sa)) (.stuck h (framesOf sb))) (yes r)
  | _, _, _, _, .absent, _, found, frames => answers_heads_folded frames found
  | _, _, _, _, .param, _, found, frames => answers_heads_folded frames found
  | _, _, _, _, .defn peelA peelB clsA clsB rest, _, found, frames =>
      answers_heads_again frames found (ends_of_peel peelA clsA) (ends_of_peel peelB clsB) (answers_of_convCls rest)

theorem answers_of_convNeuDiff : ∀ {h : Tm} {sa : Spine} {ia : TermRanked} {g : Tm} {sb : Spine} {ib : TermRanked}
    {r : MBool}, ConvNeuDiff tt h sa ia g sb ib r → h ≠ g → waiting tt h = unfolding ia → waiting tt g = unfolding ib →
      (language tt).Answers (.ends (.stuck h (framesOf sa)) (.stuck g (framesOf sb))) (yes r)
  | _, _, _, _, _, _, _, .aa, ne, foundH, foundG => answers_apart_folded ne foundH foundG
  | _, _, _, _, _, _, _, .ap, ne, foundH, foundG => answers_apart_folded ne foundH foundG
  | _, _, _, _, _, _, _, .pa, ne, foundH, foundG => answers_apart_folded ne foundH foundG
  | _, _, _, _, _, _, _, .pp, ne, foundH, foundG => answers_apart_folded ne foundH foundG
  | _, _, _, _, _, _, _, .da peel cls rest, ne, foundH, foundG =>
      answers_apart_left ne (by simp only [Language.apart, foundH, foundG, unfolding]) (ends_of_peel peel cls)
        (answers_of_convCls rest)
  | _, _, _, _, _, _, _, .dp peel cls rest, ne, foundH, foundG =>
      answers_apart_left ne (by simp only [Language.apart, foundH, foundG, unfolding]) (ends_of_peel peel cls)
        (answers_of_convCls rest)
  | _, _, _, _, _, _, _, .ad peel cls rest, ne, foundH, foundG =>
      answers_apart_right ne (by simp only [Language.apart, foundH, foundG, unfolding]) (ends_of_peel peel cls)
        (answers_of_convCls rest)
  | _, _, _, _, _, _, _, .pd peel cls rest, ne, foundH, foundG =>
      answers_apart_right ne (by simp only [Language.apart, foundH, foundG, unfolding]) (ends_of_peel peel cls)
        (answers_of_convCls rest)
  | _, _, _, _, _, _, _, .dd order rest, ne, foundH, foundG => answers_of_convNeuPick rest ne order foundH foundG

theorem answers_of_convNeuPick : ∀ {o : RuleModuleBindings.Cmp} {h : Tm} {sa : Spine} {u g : Tm} {sb : Spine} {w : Tm}
    {r : MBool}, ConvNeuPick tt o h sa u g sb w r → h ≠ g → ∀ {m n : UNat}, NatCmp m n o →
      waiting tt h = some (m.toNat, u) → waiting tt g = some (n.toNat, w) →
        (language tt).Answers (.ends (.stuck h (framesOf sa)) (.stuck g (framesOf sb))) (yes r)
  | _, _, _, _, _, _, _, _, .lt peel cls rest, ne, _, _, order, foundH, foundG =>
      answers_apart_right ne (by simp only [Language.apart, foundH, foundG, decide_eq_true (lt_of_cmp order), ite_true])
        (ends_of_peel peel cls) (answers_of_convCls rest)
  | _, _, _, _, _, _, _, _, .eq peel cls rest, ne, _, _, order, foundH, foundG =>
      answers_apart_left ne
        (by simp only [Language.apart, foundH, foundG, decide_eq_false (not_lt_of_cmp order (by simp)), Bool.false_eq_true, ite_false])
        (ends_of_peel peel cls) (answers_of_convCls rest)
  | _, _, _, _, _, _, _, _, .gt peel cls rest, ne, _, _, order, foundH, foundG =>
      answers_apart_left ne
        (by simp only [Language.apart, foundH, foundG, decide_eq_false (not_lt_of_cmp order (by simp)), Bool.false_eq_true, ite_false])
        (ends_of_peel peel cls) (answers_of_convCls rest)

theorem answers_of_convSp : ∀ {sa sb : Spine} {r : MBool}, ConvSp tt sa sb r →
    (language tt).Answers (.frames (framesOf sa) (framesOf sb)) (yes r)
  | _, _, _, .mk same rest => answers_of_convSpNe rest same

theorem answers_of_convSpNe : ∀ {e : MBool} {sa sb : Spine} {r : MBool}, ConvSpNe tt e sa sb r → SpEq sa sb e →
    (language tt).Answers (.frames (framesOf sa) (framesOf sb)) (yes r)
  | _, _, _, _, .eq, same => by
      obtain rfl := eq_of_spEq same
      exact answers_frames_same _
  | _, _, _, _, .nn, _ => answers_frames_same []
  | _, _, _, _, .nc (b := b), _ => by cases b <;> exact (Language.answers_answer rfl).mpr rfl
  | _, _, _, _, .cn (a := a), _ => by cases a <;> exact (Language.answers_answer rfl).mpr rfl
  | _, _, _, _, .tmtm (ok := ok) first guard, _ => by
      have one := answers_of_convLazy first
      have both := answers_of_convSpGuard guard
      cases ok with
      | t => exact answers_frames_cons (answers_one one) (both.2 rfl)
      | f =>
          obtain rfl := both.1 rfl
          exact answers_frames_no (answers_one one)
  | _, _, _, _, .tmtp, _ => answers_frames_clash (by simp)
  | _, _, _, _, .tptm, _ => answers_frames_clash (by simp)
  | _, _, _, _, .tptp (ok := ok) same guard, _ => by
      have both := answers_of_convSpGuard guard
      cases ok with
      | t =>
          obtain rfl := eq_of_tpEq same
          exact answers_frames_cons (answers_parts_same []) (both.2 rfl)
      | f =>
          obtain rfl := both.1 rfl
          exact answers_frames_clash fun eq => ne_of_tpEq same (Key.typeApp.inj eq)

theorem answers_of_convSpGuard : ∀ {ok : MBool} {sa sb : Spine} {r : MBool}, ConvSpGuard tt ok sa sb r →
    (ok = .f → r = .f) ∧ (ok = .t → (language tt).Answers (.frames (framesOf sa) (framesOf sb)) (yes r))
  | _, _, _, _, .f => ⟨fun _ => rfl, fun h => (by cases h)⟩
  | _, _, _, _, .t rest => ⟨fun h => (by cases h), fun _ => answers_of_convSp rest⟩

end

/-! ## What the derived comparison accepts, it proves

No typing is used here, and no order on the definitions: only that their bodies are closed, and that no type region of
the two terms captures a term variable. -/

/-- **Two terms are connected by at most `n` firings** of Megalodon's computation, each used in either direction. -/
abbrev Joined (tt : TermTrie) (n : ℕ) (a b : Tm) : Prop :=
  (megalodonComp (defsOfTermTrie tt)).Chain n (erase a) (erase b)

namespace Joined

variable {m n : ℕ} {a : Tp} {f g x y t u : Tm}

theorem app (first : Joined tt m f g) (second : Joined tt n x y) : Joined tt (m + n) (.app f x) (.app g y) :=
  (first.inside (fun t => .app t (erase x)) fun ⟨rule, pos, fired⟩ => ⟨rule, .appL :: pos, by
    simp only [megalodonComp] at fired ⊢; simp [fireAt, fired]⟩).trans
  (second.inside (fun t => .app (erase g) t) fun ⟨rule, pos, fired⟩ => ⟨rule, .appR :: pos, by
    simp only [megalodonComp] at fired ⊢; simp [fireAt, fired]⟩)

theorem imp (first : Joined tt m f g) (second : Joined tt n x y) : Joined tt (m + n) (.imp f x) (.imp g y) :=
  (first.inside (fun t => .imp t (erase x)) fun ⟨rule, pos, fired⟩ => ⟨rule, .impL :: pos, by
    simp only [megalodonComp] at fired ⊢; simp [fireAt, fired]⟩).trans
  (second.inside (fun t => .imp (erase g) t) fun ⟨rule, pos, fired⟩ => ⟨rule, .impR :: pos, by
    simp only [megalodonComp] at fired ⊢; simp [fireAt, fired]⟩)

theorem lam {b : Tp} (body : Joined tt n t u) : Joined tt n (.lam a t) (.lam b u) :=
  body.inside .lam fun ⟨rule, pos, fired⟩ => ⟨rule, .lam :: pos, by
    simp only [megalodonComp] at fired ⊢; simp [fireAt, fired]⟩

theorem all (body : Joined tt n t u) : Joined tt n (.all a t) (.all a u) :=
  body.inside (.all a) fun ⟨rule, pos, fired⟩ => ⟨rule, .all :: pos, by
    simp only [megalodonComp] at fired ⊢; simp [fireAt, fired]⟩

theorem typeApp (body : Joined tt n t u) : Joined tt n (.typeApp t a) (.typeApp u a) :=
  body.inside (.typeApp · a) fun ⟨rule, pos, fired⟩ => ⟨rule, .typeApp :: pos, by
    simp only [megalodonComp] at fired ⊢; simp [fireAt, fired]⟩

theorem typeLam (body : Joined tt n t u) : Joined tt n (.typeLam t) (.typeLam u) :=
  body.inside .typeLam fun ⟨rule, pos, fired⟩ => ⟨rule, .typeLam :: pos, by
    simp only [megalodonComp] at fired ⊢; simp [fireAt, fired]⟩

theorem typeAll (body : Joined tt n t u) : Joined tt n (.typeAll t) (.typeAll u) :=
  body.inside .typeAll fun ⟨rule, pos, fired⟩ => ⟨rule, .typeAll :: pos, by
    simp only [megalodonComp] at fired ⊢; simp [fireAt, fired]⟩

/-- One step of the computation. -/
theorem single (step : SingleStep (defsOfTermTrie tt) (erase t) (erase u)) : Joined tt 1 t u :=
  .of_step ((megalodonComp_step_iff _ _ _).mpr step)

end Joined

/-- The term of a value: its constructor with its parts. -/
def form : Key → List Tm → Tm
  | .lam a, [b] => .lam a b
  | .typeLam, [b] => .typeLam b
  | .imp, [p, q] => .imp p q
  | .all a, [b] => .all a b
  | .typeAll, [b] => .typeAll b
  | _, ps => ps.foldl .app (.db .z)

theorem joined_foldl {n : ℕ} {xs ys : List Tm} (related : Language.Related (Joined tt) n xs ys) :
    ∀ {m : ℕ} {t u : Tm}, Joined tt m t u → Joined tt (m + n) (xs.foldl .app t) (ys.foldl .app u) := by
  induction related with
  | nil n => exact fun head => head.mono (Nat.le_add_right _ n)
  | @cons k n _ _ _ _ first _ ih =>
      intro m t u head
      have := ih (head.app first)
      rwa [show m + k + n = m + (k + n) by omega] at this

theorem joined_form {n : ℕ} {ps qs : List Tm} (k : Key) (related : Language.Related (Joined tt) n ps qs) :
    Joined tt n (form k ps) (form k qs) := by
  have folded : Joined tt n (ps.foldl .app (.db .z)) (qs.foldl .app (.db .z)) :=
    Nat.zero_add n ▸ joined_foldl related (.refl 0 _)
  cases related with
  | nil => exact .refl _ _
  | cons first rest =>
      cases rest with
      | nil k' =>
          cases k with
          | lam => exact first.lam.mono (Nat.le_add_right _ _)
          | typeLam => exact first.typeLam.mono (Nat.le_add_right _ _)
          | all => exact first.all.mono (Nat.le_add_right _ _)
          | typeAll => exact first.typeAll.mono (Nat.le_add_right _ _)
          | _ => exact folded
      | cons second rest =>
          cases rest with
          | nil k' =>
              cases k with
              | imp => exact (first.imp second).mono (by omega)
              | _ => exact folded
          | cons => cases k <;> exact folded

theorem joined_plug {n : ℕ} {fs gs : List (Frame Tm Key)} (related : Language.FramesRelated (Joined tt) n fs gs) :
    ∀ {m : ℕ} {t u : Tm}, Joined tt m t u → Joined tt (m + n) (plug t fs) (plug u gs) := by
  induction related with
  | nil n => exact fun head => head.mono (Nat.le_add_right _ n)
  | @cons l n k as bs _ _ parts _ ih =>
      intro m t u head
      have folded := ih (joined_foldl parts head)
      rw [show m + l + n = m + (l + n) by omega] at folded
      cases parts with
      | nil l =>
          cases k with
          | typeApp a => exact (ih head.typeApp).mono (by omega)
          | _ => exact folded
      | cons => cases k <;> exact folded

theorem framesRelated_same (fs : List (Frame Tm Key)) : Language.FramesRelated (Joined tt) 0 fs fs := by
  have parts : ∀ as : List Tm, Language.Related (Joined tt) 0 as as := fun as => by
    induction as with
    | nil => exact .nil 0
    | cons a as ih => exact .cons (m := 0) (n := 0) (.refl 0 _) ih
  induction fs with
  | nil => exact .nil 0
  | cons f fs ih => exact .cons (m := 0) (n := 0) (parts f.2) ih

theorem joined_under {n : ℕ} {t u : Tm} (head : Joined tt n t u) (fs : List (Frame Tm Key)) :
    Joined tt n (plug t fs) (plug u fs) :=
  joined_plug (framesRelated_same fs) head

theorem closed_foldl {xs : List Tm} {t : Tm} :
    tmBindClosed (xs.foldl .app t) = true ↔ tmBindClosed t = true ∧ ∀ x ∈ xs, tmBindClosed x = true := by
  induction xs generalizing t with
  | nil => simp
  | cons x xs ih => simp [ih, tmBindClosed, and_assoc]

theorem closed_plug {fs : List (Frame Tm Key)} {t : Tm} : tmBindClosed (plug t fs) = true ↔
    tmBindClosed t = true ∧ Language.GoodFrames (fun x => tmBindClosed x = true) fs := by
  induction fs generalizing t with
  | nil => simp [plug, Language.GoodFrames]
  | cons f fs ih =>
      obtain ⟨k, as⟩ := f
      have step : tmBindClosed (plug t ((k, as) :: fs)) = true ↔
          tmBindClosed (as.foldl .app t) = true ∧ Language.GoodFrames (fun x => tmBindClosed x = true) fs := by
        cases as with
        | nil => cases k <;> exact ih
        | cons a as => cases k <;> exact ih
      rw [step, closed_foldl]
      simp only [Language.GoodFrames, List.mem_cons, forall_eq_or_imp, and_assoc]

/-- Where an evaluation ends is the term it was reached from. -/
theorem endTerm_of_move {t : Tm} {fs : List (Frame Tm Key)} {v : End Tm Key} (moved : move t fs = .inr v) :
    (language tt).endTerm form v = plug t fs := by
  cases t with
  | app f x => cases moved
  | typeApp f a => cases moved
  | lam a b =>
      cases fs with
      | nil => cases moved; rfl
      | cons f fs =>
          obtain ⟨k, as⟩ := f
          cases as with
          | nil => cases k <;> cases moved <;> rfl
          | cons x as => cases as <;> cases k <;> cases moved <;> rfl
  | typeLam b =>
      cases fs with
      | nil => cases moved; rfl
      | cons f fs =>
          obtain ⟨k, as⟩ := f
          cases as <;> cases k <;> cases moved <;> rfl
  | imp p q => cases fs <;> cases moved <;> rfl
  | all a b => cases fs <;> cases moved <;> rfl
  | typeAll b => cases fs <;> cases moved <;> rfl
  | _ => cases moved; rfl

/-- A firing at the head is a firing of the term under its frames. -/
theorem step_under {t u : Tm} (step : (megalodonComp (defsOfTermTrie tt)).Step (erase t) (erase u)) :
    ∀ fs : List (Frame Tm Key), (megalodonComp (defsOfTermTrie tt)).Step (erase (plug t fs)) (erase (plug u fs)) := by
  intro fs
  have applied : ∀ (xs : List Tm) {t u : Tm}, (megalodonComp (defsOfTermTrie tt)).Step (erase t) (erase u) →
      (megalodonComp (defsOfTermTrie tt)).Step (erase (xs.foldl .app t)) (erase (xs.foldl .app u)) := fun xs => by
    induction xs with
    | nil => exact id
    | cons x xs ih =>
        rintro t u ⟨rule, pos, fired⟩
        exact ih ⟨rule, .appL :: pos, by simp only [megalodonComp] at fired ⊢; simp [erase, fireAt, fired]⟩
  induction fs generalizing t u with
  | nil => exact step
  | cons f fs ih =>
      obtain ⟨k, as⟩ := f
      cases as with
      | cons a as => cases k <;> exact ih (applied _ step)
      | nil =>
          cases k with
          | typeApp a =>
              obtain ⟨rule, pos, fired⟩ := step
              exact ih (t := .typeApp t a) (u := .typeApp u a)
                ⟨rule, .typeApp :: pos, by simp only [megalodonComp] at fired ⊢; simp [erase, fireAt, fired]⟩
          | _ => exact ih step

/-- **A move of the strategy is one firing of the computation, or none**, and the new term captures no more than the old
one. -/
theorem move_sound {t u : Tm} {fs gs : List (Frame Tm Key)} (good : tmBindClosed (plug t fs) = true)
    (moved : move t fs = .inl (u, gs)) :
    tmBindClosed (plug u gs) = true ∧ (plug t fs = plug u gs ∨
      (megalodonComp (defsOfTermTrie tt)).Step (erase (plug t fs)) (erase (plug u gs))) := by
  cases t with
  | app f x => cases moved; exact ⟨good, .inl rfl⟩
  | typeApp f a => cases moved; exact ⟨good, .inl rfl⟩
  | lam a b =>
      cases fs with
      | nil => cases moved
      | cons f fs =>
          obtain ⟨k, as⟩ := f
          cases as with
          | nil => cases k <;> cases moved
          | cons x as =>
              cases as with
              | cons y as => cases k <;> cases moved
              | nil =>
                  cases k <;> cases moved
                  have whole := closed_plug.mp (show tmBindClosed (plug (.app (.lam a b) x) gs) = true from good)
                  simp only [tmBindClosed, Bool.and_eq_true] at whole
                  refine ⟨closed_plug.mpr ⟨tmBindClosed_inst whole.1.2 whole.1.1, whole.2⟩, .inr ?_⟩
                  refine step_under (t := .app (.lam a b) x) ?_ gs
                  rw [erase_inst_of_bindClosed whole.1.1]
                  exact (megalodonComp_step_iff _ _ _).mpr (.inl .beta)
  | typeLam b =>
      cases fs with
      | nil => cases moved
      | cons f fs =>
          obtain ⟨k, as⟩ := f
          cases as with
          | cons x as => cases k <;> cases moved
          | nil =>
              cases k with
              | typeApp a =>
                  cases moved
                  have whole := closed_plug.mp (show tmBindClosed (plug (.typeApp (.typeLam b) a) gs) = true from good)
                  simp only [tmBindClosed, Bool.and_eq_true] at whole
                  refine ⟨closed_plug.mpr ⟨by rw [tmBindClosed_tinst]; exact whole.1.2, whole.2⟩, .inr ?_⟩
                  refine step_under (t := .typeApp (.typeLam b) a) ?_ gs
                  rw [erase_tinst]
                  exact (megalodonComp_step_iff _ _ _).mpr (.inl .tbeta)
              | _ => cases moved
  | imp p q => cases fs <;> cases moved
  | all a b => cases fs <;> cases moved
  | typeAll b => cases fs <;> cases moved
  | _ => cases moved

/-- **Eta reads a term as an abstraction that steps to it.** -/
theorem view_sound {k : Key} {t : Tm} {qs : List Tm} (good : tmBindClosed t = true) (viewed : view k t = some qs) :
    (∀ q ∈ qs, tmBindClosed q = true) ∧ (megalodonComp (defsOfTermTrie tt)).Step (erase (form k qs)) (erase t) := by
  cases k with
  | lam a =>
      cases viewed
      refine ⟨by simpa [tmBindClosed] using tmBindClosed_shift good, (megalodonComp_step_iff _ _ _).mpr (.inr (.inl ?_))⟩
      simpa [form, erase] using
        Mettapedia.Logic.PolymorphicBetaEtaConfluence.Eta1.eta (T := mgTypeOps) (f := erase t)
  | typeLam =>
      cases viewed
      refine ⟨by simpa [tmBindClosed] using good, (megalodonComp_step_iff _ _ _).mpr (.inr (.inl ?_))⟩
      simp only [form, erase, erase_tshift]
      exact Mettapedia.Logic.PolymorphicBetaEtaConfluence.Eta1.teta (T := mgTypeOps)
  | _ => cases viewed

/-- **Unfolding a defined name under frames is a firing.** -/
theorem waiting_sound (closed : ClosedProtDefs tt) {h u : Tm} {i : ℕ} {fs : List (Frame Tm Key)}
    (good : tmBindClosed (plug h fs) = true) (waits : waiting tt h = some (i, u)) :
    tmBindClosed (plug u fs) = true ∧
      (megalodonComp (defsOfTermTrie tt)).Step (erase (plug h fs)) (erase (plug u fs)) := by
  cases h with
  | named n =>
      change unfolding (ttGetRankedFn tt n) = some (i, u) at waits
      cases found : ttGetRankedFn tt n with
      | defn rank a body =>
          rw [found] at waits
          cases waits
          have get := ttGetRankedFn_def_imp_ttGetFn found
          refine ⟨closed_plug.mpr ⟨tmBindClosed_of_prot (closed n a _ get).2.2, (closed_plug.mp good).2⟩, ?_⟩
          exact step_under (t := .named n)
            ((megalodonComp_step_iff _ _ _).mpr (.inr (.inr (.unfold (by simp [defsOfTermTrie, get]))))) fs
      | _ => rw [found] at waits; cases waits
  | _ => cases waits

/-- No type region of a term of the comparison captures a term variable. -/
theorem keeps (closed : ClosedProtDefs tt) : (language tt).Keeps (fun t => tmBindClosed t = true) form where
  plug_nil _ := rfl
  kept_move good moved := (move_sound (tt := tt) good moved).1
  kept_ended good moved := by rw [endTerm_of_move moved]; exact good
  kept_parts {k ps} good := by
    have folded : ∀ {xs : List Tm}, tmBindClosed (xs.foldl .app (.db .z)) = true → ∀ x ∈ xs, tmBindClosed x = true :=
      fun h => (closed_foldl.mp h).2
    match k, ps, good with
    | .lam _, [_], h => simpa [form, tmBindClosed] using h
    | .typeLam, [_], h => simp [form, tmBindClosed] at h; simpa using h.2
    | .imp, [_, _], h => simpa [form, tmBindClosed] using h
    | .all _, [_], h => simpa [form, tmBindClosed] using h
    | .typeAll, [_], h => simp [form, tmBindClosed] at h; simpa using h.2
    | .lam _, [], _ | .typeLam, [], _ | .imp, [], _ | .all _, [], _ | .typeAll, [], _ => simp
    | .imp, [_], h => exact folded h
    | .lam _, _ :: _ :: _, h | .typeLam, _ :: _ :: _, h | .all _, _ :: _ :: _, h | .typeAll, _ :: _ :: _, h
    | .imp, _ :: _ :: _ :: _, h => exact folded h
    | .app, _, h | .typeApp _, _, h => exact folded h
  kept_frames good := (closed_plug.mp good).2
  kept_view good viewed := (view_sound (tt := tt) good viewed).1
  kept_waiting good waits := (waiting_sound closed good waits).1

/-- **Chains of firings contain what the language does.** -/
theorem respected (closed : ClosedProtDefs tt) :
    (language tt).Respected (fun t => tmBindClosed t = true) (Joined tt) form where
  toKeeps := keeps closed
  refl _ := .refl 0 _
  symm := .symm
  trans := .trans
  mono le chain := chain.mono le
  move good moved := by
    rcases (move_sound good moved).2 with same | step
    · exact (congrArg (Joined tt 1 _) same).mp (.refl 1 _)
    · exact .of_step step
  ended _ moved := by rw [endTerm_of_move moved]; exact .refl 1 _
  parts := joined_form _
  frames {n _ _ _} related := Nat.zero_add n ▸ joined_plug related (.refl 0 _)
  view good viewed := (DeclaredComputation.Chain.of_step (view_sound good viewed).2).symm
  waiting good waits := .of_step (waiting_sound closed good waits).2

section Accepted

variable (closed : ClosedProtDefs tt) {a b : Tm} (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
include closed closedA closedB

/-- **A yes after `n` questions is a chain of at most `2 * n` firings.** -/
theorem accepted_chain {n : ℕ} (accepted : (language tt).comparison.Gives n (.goto (.terms a b)) true) :
    Joined tt (2 * n) a b :=
  (respected closed).accepts (q := .terms a b) ⟨closedA, closedB⟩ accepted

/-- **A yes after `n` questions has a proof of at most `6 * n + 1` nodes**, which the tier-0 checker accepts. -/
theorem accepted_proof {n : ℕ} (accepted : (language tt).comparison.Gives n (.goto (.terms a b)) true) :
    ∃ (proof : List (Node (conversion (megalodonComp (defsOfTermTrie tt))))) (root : Kid),
      check [] proof root (erase a, erase b) = true ∧ proof.length ≤ 6 * n + 1 := by
  obtain ⟨proof, root, checked, length⟩ := (accepted_chain closed closedA closedB accepted).proof
  exact ⟨proof, root, checked, by omega⟩

/-- **What the derived comparison accepts is a conversion.** -/
theorem accepted_convertible (accepted : (language tt).Decides a b true) :
    BetaEtaDeltaConv (defsOfTermTrie tt) (erase a) (erase b) := by
  obtain ⟨_, accepted⟩ := accepted
  exact (megalodonComp_eqvGen_iff _ _ _).mp (accepted_chain closed closedA closedB accepted).eqvGen

end Accepted

/-! ## The derived comparison decides conversion -/

section Typed

variable {env : TermEnv} (typed : WellTypedEnv env) (acyclic : DefAcyclic env.tt) {ts : TpList} {a b : Tm}
  (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
include typed acyclic closedA closedB

/-- On terms of one type over closed acyclic definitions, the derived comparison answers. -/
theorem decided {ty : Tp} (hasA : TmPlainInfer env ts a ty) (hasB : TmPlainInfer env ts b ty) :
    ∃ r, (language env.tt).Decides a b r :=
  let ⟨r, answer⟩ := ConvLazyDefAcyclic.convLazy_total_plain_defAcyclic typed acyclic closedA closedB hasA hasB
  ⟨yes r, answers_of_convLazy answer⟩

/-- **The derived comparison of two terms of one type answers yes exactly when they are convertible.** -/
theorem decides_iff {ty : Tp} (hasA : TmPlainInfer env ts a ty) (hasB : TmPlainInfer env ts b ty) :
    (language env.tt).Decides a b true ↔ BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) := by
  rw [← ConvLazyDefAcyclic.convLazy_iff_betaEtaDeltaConv_plain_defAcyclic typed acyclic closedA closedB hasA hasB]
  refine ⟨fun accepted => ?_, answers_of_convLazy⟩
  obtain ⟨r, answer⟩ :=
    ConvLazyDefAcyclic.convLazy_total_plain_defAcyclic typed acyclic closedA closedB hasA hasB
  cases r with
  | t => exact answer
  | f => cases accepted.unique (answers_of_convLazy answer)

/-- On propositions over closed acyclic definitions, the derived comparison answers. -/
theorem decided_prop (propA : TmGenProp env ts a) (propB : TmGenProp env ts b) :
    ∃ r, (language env.tt).Decides a b r :=
  let ⟨r, answer⟩ := ConvLazyDefAcyclic.convLazy_total_genProp_defAcyclic typed acyclic closedA closedB propA propB
  ⟨yes r, answers_of_convLazy answer⟩

/-- **The derived comparison of two propositions answers yes exactly when they are convertible.** -/
theorem decides_prop_iff (propA : TmGenProp env ts a) (propB : TmGenProp env ts b) :
    (language env.tt).Decides a b true ↔ BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) := by
  rw [← ConvLazyDefAcyclic.convLazy_iff_betaEtaDeltaConv_genProp_defAcyclic typed acyclic closedA closedB propA propB]
  refine ⟨fun accepted => ?_, answers_of_convLazy⟩
  obtain ⟨r, answer⟩ :=
    ConvLazyDefAcyclic.convLazy_total_genProp_defAcyclic typed acyclic closedA closedB propA propB
  cases r with
  | t => exact answer
  | f => cases accepted.unique (answers_of_convLazy answer)

end Typed

#print axioms answers_of_convLazy
#print axioms accepted_chain
#print axioms accepted_proof
#print axioms accepted_convertible
#print axioms decided
#print axioms decides_iff
#print axioms decided_prop
#print axioms decides_prop_iff

end Mettapedia.Languages.Megalodon.DerivedComparison
