module

public import Mettapedia.GSLT.Scope.AdditiveViewTransport
public import Mettapedia.UniversalAI.MultiAgent.HelpingPreferences

/-!
# Recovering a shared benefit coefficient across distinct contexts

Offer thresholds combine a context-specific giving reward, an arbitrary
private value for the repayment category, and a shared nonnegative
coefficient on the recipient benefit. Only offered comparisons at
nonnegative prices are observed. The design may have missing cells,
disconnected regions and multiple offers at the same pair of endpoints.

A nonzero alternating loop in benefit, not the number of people or
offers, determines whether the coefficient can be identified. No claim
is made about unobserved motives outside this model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAI.MultiAgent.ContextualHelping

open Mettapedia.GSLT.Scope AdditiveViewTransport

variable {C P X R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

structure Study (C P X R : Type) [Zero R] [LE R] where
  context : X → C
  privateReturn : X → P
  benefit : X → R
  nonnegative : ∀ x, 0 ≤ benefit x

structure Preference (C P R : Type) [Zero R] [LE R] where
  giving : C → R
  personal : P → R
  recipient : R
  giving_nonneg : ∀ i, 0 ≤ giving i
  personal_nonneg : ∀ j, 0 ≤ personal j
  recipient_nonneg : 0 ≤ recipient

variable (s : Study C P X R) (menu : Set X)

def threshold (p : Preference C P R) (x : X) :=
  p.giving (s.context x) + p.personal (s.privateReturn x) + p.recipient * s.benefit x

def same (p q : Preference C P R) :=
  ∀ x ∈ menu, ∀ cost : R, 0 ≤ cost → (cost ≤ threshold s p x ↔ cost ≤ threshold s q x)

def identified := ∀ p q, same s menu p q → p.recipient = q.recipient

def separated := ∀ p q, same s menu p q → (0 < p.recipient ↔ 0 < q.recipient)

def absorbed :=
  ∃ (f : C → R) (g : P → R), ∀ x ∈ menu,
    s.benefit x = f (s.context x) + g (s.privateReturn x)

theorem nonnegative (p : Preference C P R) (x : X) : 0 ≤ threshold s p x :=
  add_nonneg (add_nonneg (p.giving_nonneg _) (p.personal_nonneg _))
    (mul_nonneg p.recipient_nonneg (s.nonnegative _))

theorem same_iff (p q : Preference C P R) :
    same s menu p q ↔ ∀ x ∈ menu, threshold s p x = threshold s q x := by
  constructor
  · intro h x mem
    exact le_antisymm ((h x mem _ (nonnegative s p x)).mp le_rfl)
      ((h x mem _ (nonnegative s q x)).mpr le_rfl)
  intro h x mem cost _
  rw [h x mem]

theorem sufficient (free : ¬ absorbed s menu) : identified s menu := by
  intro p q obs
  by_contra diff
  have ne := sub_ne_zero.mpr diff
  apply free
  refine ⟨fun i => (q.giving i - p.giving i) / (p.recipient - q.recipient),
          fun j => (q.personal j - p.personal j) / (p.recipient - q.recipient),?_⟩
  intro x mem
  have eq := (same_iff s menu p q).mp obs x mem
  unfold threshold at eq
  rw [← add_div,eq_div_iff ne]
  linarith only [eq]

/-- Even nonnegative nuisance rewards can imitate a strictly positive
    coefficient. A decomposition need not itself have positive terms. -/
theorem imitation (mix : absorbed s menu) :
    ∃ p q, same s menu p q ∧ p.recipient = 1 ∧ q.recipient = 0 := by
  obtain ⟨f,g,formula⟩ := mix
  let padding (z : R) := max 0 (-z)
  have room (z : R) : 0 ≤ padding z := le_max_left _ _
  have covered (z : R) : 0 ≤ padding z + z := by
    have e : -z ≤ padding z := le_max_right _ _
    linarith
  let p : Preference C P R :=
    ⟨fun i => padding (f i),fun j => padding (g j),1,
     fun _ => room _,fun _ => room _,zero_le_one⟩
  let q : Preference C P R :=
    ⟨fun i => padding (f i) + f i,fun j => padding (g j) + g j,0,
     fun _ => covered _,fun _ => covered _,le_rfl⟩
  refine ⟨p,q,(same_iff ..).mpr ?_,rfl,rfl⟩
  intro x mem
  simp only [p,q,threshold,formula x mem]
  ring

theorem identified_iff : identified s menu ↔ ¬ absorbed s menu := by
  refine ⟨fun unique mix => ?_,sufficient s menu⟩
  obtain ⟨p,q,h,a,b⟩ := imitation s menu mix
  exact one_ne_zero (a.symm.trans ((unique p q h).trans b))

theorem separated_iff : separated s menu ↔ identified s menu := by
  refine ⟨fun known => (identified_iff ..).mpr fun bad => ?_,?_⟩
  · obtain ⟨p,q,h,a,b⟩ := imitation s menu bad
    have result := known p q h
    simp [a,b] at result
  intro h p q obs
  rw [h p q obs]

/-- A comparison can move between a context and a private-return
    category only at an actually available offer. -/
inductive Edge : C ⊕ P → C ⊕ P → Type where
  | offer (x : X) (available : x ∈ menu) : Edge (.inl (s.context x)) (.inr (s.privateReturn x))

def weight : {i j : C ⊕ P} → Edge s menu i j → R
  | _, _, .offer x _ => s.benefit x

abbrev changes := system (E := Edge s menu) (weight s menu)

omit [IsStrictOrderedRing R] in
theorem loop_law : (changes s menu).TrivialHolonomy ↔ absorbed s menu := by
  rw [changes,exact_iff]
  constructor
  · rintro ⟨f,eq⟩
    refine ⟨fun i => - f (.inl i),fun j => f (.inr j),?_⟩
    intro x h
    exact (eq (.offer x h)).trans (by rw [sub_eq_add_neg,add_comm])
  · rintro ⟨f,g,formula⟩
    refine ⟨Sum.elim (fun i => - f i) g,?_⟩
    intro _ _ e
    cases e with
    | offer x h =>
      change s.benefit x = g (s.privateReturn x) - -f (s.context x)
      rw [formula x h,sub_neg_eq_add,add_comm]

theorem identifies_by_loop :
    separated s menu ↔
      ∃ (i : C ⊕ P) (loop : (changes s menu).Walk i i) (a : R),
        (changes s menu).transport loop a ≠ a := by
  rw [separated_iff,identified_iff,← loop_law]
  unfold ViewSystem.TrivialHolonomy
  push Not
  rfl

abbrev Path (i j : C ⊕ P) := (changes s menu).Walk i j

/-- Add a measured quantity on forward traversals, subtract it on
    reverse traversals. Paths retain which actual offers were used. -/
def signed (amount : X → R) : {i j : C ⊕ P} → Path s menu i j → R
  | _, _, .nil _ => 0
  | _, _, .forward (.offer x _) tail => amount x + signed amount tail
  | _, _, .backward (.offer x _) tail => - amount x + signed amount tail

variable {i j : C ⊕ P}

omit [IsStrictOrderedRing R] in
theorem displacement (path : Path s menu i j) (a : R) :
    (changes s menu).transport path a = a + signed s menu s.benefit path := by
  induction path generalizing a with
  | nil => exact (add_zero _).symm
  | forward e tail ih =>
    cases e with
    | offer x h =>
      change (changes s menu).transport tail (a + s.benefit x) =
        a + (s.benefit x + signed s menu s.benefit tail)
      rw [ih,add_assoc]
  | backward e tail ih =>
    cases e with
    | offer x h =>
      change (changes s menu).transport tail (a + -s.benefit x) =
        a + (-s.benefit x + signed s menu s.benefit tail)
      rw [ih,add_assoc]

def offset (p : Preference C P R) : C ⊕ P → R
  | .inl c => - p.giving c
  | .inr r => p.personal r

omit [IsStrictOrderedRing R] in
theorem cost_sum (p : Preference C P R) (path : Path s menu i j) :
    signed s menu (threshold s p) path =
      offset p j - offset p i + p.recipient * signed s menu s.benefit path := by
  induction path with
  | nil => simp [signed]
  | forward e tail ih | backward e tail ih =>
    cases e with
    | offer x _ =>
      rw [signed,signed,ih]
      simp only [offset,threshold]
      ring

omit [IsStrictOrderedRing R] in
theorem recover (p : Preference C P R) (loop : Path s menu i i)
    (diff : signed s menu s.benefit loop ≠ 0) :
    signed s menu (threshold s p) loop / signed s menu s.benefit loop = p.recipient := by
  rw [cost_sum,sub_self,zero_add,mul_div_cancel_right₀ _ diff]

theorem loop_iff : separated s menu ↔
    ∃ (i : C ⊕ P) (loop : Path s menu i i), signed s menu s.benefit loop ≠ 0 := by
  rw [identifies_by_loop]
  constructor
  · rintro ⟨i,l,a,ne⟩
    exact ⟨i,l,fun z => ne (by rw [displacement,z,add_zero])⟩
  rintro ⟨i,l,ne⟩
  exact ⟨i,l,0,by rw [displacement,zero_add]; exact ne⟩

/-- The earlier single-context linear-return model is one restriction.
    The contextual model need not identify anything on this same menu. -/
def linearStudy (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    Study Unit {a : R // 0 ≤ a} (HelpingPreferences.Offer R) R :=
  ⟨fun _ => (),fun a => ⟨a.repayment,a.repayment_nonneg⟩,
    fun a => a.benefit,fun a => a.benefit_nonneg⟩

def embed (p : HelpingPreferences.Preference R) : Preference Unit {a : R // 0 ≤ a} R :=
  ⟨fun _ => p.giving,fun r => p.personal * r.val,p.recipient,
    fun _ => p.giving_nonneg,fun r => mul_nonneg p.personal_nonneg r.property,p.recipient_nonneg⟩

theorem earlier (p : HelpingPreferences.Preference R) (x : HelpingPreferences.Offer R) :
    threshold (linearStudy R) (embed p) x = HelpingPreferences.value p x := by
  simp only [threshold,linearStudy,embed,HelpingPreferences.value]
  ring

namespace Crossed

abbrev Cell := Bool × Bool

def design (benefit : Cell → R) (nonneg : ∀ x, 0 ≤ benefit x) : Study Bool Bool Cell R :=
  ⟨Prod.fst,Prod.snd,benefit,nonneg⟩

def gap (z : Cell → R) := z (false,false) - z (true,false) + z (true,true) - z (false,true)

variable (payoff : Cell → R) (ok : ∀ x, 0 ≤ payoff x) (shown : Set Cell)

omit [IsStrictOrderedRing R] in
theorem missing {r t : Bool} (unseen : (r,t) ∉ shown) :
    absorbed (design payoff ok) shown := by
  refine ⟨fun c => payoff (c,!t),fun p => payoff (!r,p) - payoff (!r,!t),?_⟩
  rintro ⟨i,j⟩ edge
  change payoff (i,j) = payoff (i,!t) + (payoff (!r,j) - payoff (!r,!t))
  have side : i = !r ∨ j = !t := by
    by_cases h : i = r ∧ j = t
    · exact (unseen (h.1 ▸ h.2 ▸ edge)).elim
    cases i <;> cases j <;> cases r <;> cases t <;> simp_all
  rcases side with rfl|rfl <;> ring

def walk (all : shown = Set.univ) :
    Path (design payoff ok) shown (.inl false) (.inl false) :=
  .forward (.offer (false,false) (by simp [all]))
    (.backward (.offer (true,false) (by simp [all]))
      (.forward (.offer (true,true) (by simp [all]))
        (.backward (.offer (false,true) (by simp [all])) (.nil _))))

omit [IsStrictOrderedRing R] in
theorem signed_walk (all : shown = Set.univ) (z : Cell → R) :
    signed (design payoff ok) shown z (walk payoff ok shown all) = gap z := by
  change z (false,false) + (- z (true,false) + (z (true,true) + (- z (false,true) + 0))) = _
  unfold gap
  ring

theorem criterion :
    separated (design payoff ok) shown ↔ shown = Set.univ ∧ gap payoff ≠ 0 := by
  rw [separated_iff,identified_iff]
  constructor
  · intro detect
    constructor
    · apply Set.eq_univ_of_forall
      rintro ⟨i,j⟩
      exact Classical.byContradiction fun no => detect (missing payoff ok shown no)
    · intro zero
      apply detect
      unfold gap at zero
      refine ⟨fun i => payoff (i,false),fun j => payoff (false,j) - payoff (false,false),?_⟩
      rintro ⟨i,j⟩ _
      change payoff (i,j) = payoff (i,false) + (payoff (false,j) - payoff (false,false))
      cases i <;> cases j <;> linarith
  rintro ⟨all,ne⟩
  rw [← identified_iff,← separated_iff,loop_iff]
  exact ⟨_,walk payoff ok shown all,by rw [signed_walk]; exact ne⟩

omit [IsStrictOrderedRing R] in
theorem ratio (all : shown = Set.univ) (free : gap payoff ≠ 0) (p : Preference Bool Bool R) :
    gap (threshold (design payoff ok) p) / gap payoff = p.recipient := by
  have result := recover (design payoff ok) shown p (walk payoff ok shown all)
    (by rw [signed_walk]; exact free)
  rwa [signed_walk,signed_walk] at result

end Crossed

namespace Controls

open Crossed

/-- Only one interaction cell has a higher stated recipient benefit. -/
def amount (x : Cell) : ℚ := if x.1 && x.2 then 2 else 1

theorem positive (x : Cell) : 0 ≤ amount x := by unfold amount; split <;> norm_num

def sample := design amount positive

theorem contrast : gap amount = 1 := by norm_num [gap,amount]

theorem complete_iff (panel : Set Cell) :
    separated sample panel ↔ panel = Set.univ := by
  rw [sample,criterion,contrast]
  simp

theorem jointly : separated sample Set.univ :=
  (complete_iff _).mpr rfl

theorem alone (localView : Bool) :
    ¬ separated sample {x | x.1 = localView} := by
  rw [complete_iff]
  intro all
  have wrong : (!localView,false) ∈ ({x : Cell | x.1 = localView} : Set Cell) :=
    all.symm ▸ Set.mem_univ _
  change (!localView) = localView at wrong
  cases localView <;> cases wrong

theorem no_interaction :
    ¬ separated (design (fun _ => (1 : ℚ)) (fun _ => zero_le_one)) Set.univ := by
  rw [criterion]
  norm_num [gap]

end Controls

end Mettapedia.UniversalAI.MultiAgent.ContextualHelping
