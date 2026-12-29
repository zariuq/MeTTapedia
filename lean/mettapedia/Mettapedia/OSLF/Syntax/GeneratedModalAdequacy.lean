module

public import Mettapedia.OSLF.Syntax.GSLTBridge

/-!
# Hennessy–Milner adequacy for the generated modalities

The root modality tests the whole left side. The selected-position modality
tests only the specified component. A rely type quantifies universally
over the admitted assignments to the other parameters. At each assignment
the rule still chooses an instance existentially.

A label is either a request at the root or a request with one exact rely
environment. The selected-position modality is the union of the latter
requests. Consequently a finite cover is required separately for each
request, even when there are infinitely many environments. These are
observations of raw terms. Closing the rules under arbitrary contexts
and equations produces the distinct transition system of GSLTBridge.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.GeneratedModal

open Mettapedia.GSLT

universe u

variable {S : Signature} {P : Presentation S} {A : Type u} {a : S.Srt}

abbrev State (S : Signature) := (s : S.Srt) × Term S [] s

inductive Label (P : Presentation S) where
  | root (i : Fin P.rules.length)
  | supplied (i : Fin P.rules.length) (env : RelyEnv (P.rules.get i))

namespace Label

def input : Label P → S.Srt
  | .root i => (P.rules.get i).sort
  | .supplied i _ => (P.rules.get i).position.carrier

def output : Label P → S.Srt
  | .root i | .supplied i _ => (P.rules.get i).sort

def step : (l : Label P) → Term S [] l.input → Term S [] l.output → Prop
  | .root i, t, v => RootStep (P.rules.get i) t v
  | .supplied i env, t, v =>
    ∃ I : RuleInstance P.metas (P.rules.get i),
      Realises (P.rules.get i) I.close env ∧
      bind I.close (instantiate I.body (P.rules.get i).position.redex) = t ∧
      bind I.close (instantiate I.body (P.rules.get i).rhs) = v

def possible (l : Label P) (B : Term S [] l.output → Prop) (t : Term S [] l.input) :=
  ∃ v, l.step t v ∧ B v

theorem possible_congr (l : Label P) (t : Term S [] l.input)
    {B C : Term S [] l.output → Prop} (h : ∀ v, B v ↔ C v) :
    l.possible B t ↔ l.possible C t :=
  exists_congr fun v => and_congr_right fun _ => h v

end Label

variable (i : Fin P.rules.length)

def pin (env : RelyEnv (P.rules.get i)) : RelyTyping (P.rules.get i) :=
  fun s x v => ∀ h, v = env s x h

theorem selected_iff (B : Term S [] (P.rules.get i).sort → Prop)
    (t : Term S [] (P.rules.get i).position.carrier) :
    StepsFromPosition (P.rules.get i) B t ↔
      ∃ env, (Label.supplied (P := P) i env).possible B t := by
  constructor
  · rintro ⟨I, input, holds⟩
    exact ⟨relyEnvOf I.close, _, ⟨I, fun _ _ _ => rfl, input, rfl⟩, holds⟩
  · rintro ⟨_, _, ⟨I, _, input, rfl⟩, holds⟩
    exact ⟨I, input, holds⟩

theorem rely_iff (R : RelyTyping (P.rules.get i))
    (B : Term S [] (P.rules.get i).sort → Prop)
    (t : Term S [] (P.rules.get i).position.carrier) :
    RelyPossibly (P.rules.get i) R B t ↔
      ∀ env : RelyEnv (P.rules.get i),
        (∀ s x h, R s x (env s x h)) → (Label.supplied (P := P) i env).possible B t := by
  constructor
  · intro step env valid
    obtain ⟨I, realises, eq, holds⟩ := step env valid
    exact ⟨_, ⟨I, realises, eq, rfl⟩, holds⟩
  · intro step env valid
    obtain ⟨_, ⟨I, realises, eq, rfl⟩, holds⟩ := step env valid
    exact ⟨I, realises, eq, holds⟩

theorem pin_iff (env : RelyEnv (P.rules.get i))
    (B : Term S [] (P.rules.get i).sort → Prop)
    (t : Term S [] (P.rules.get i).position.carrier) :
    RelyPossibly (P.rules.get i) (pin i env) B t ↔
      (Label.supplied (P := P) i env).possible B t := by
  rw [rely_iff]
  constructor
  · intro all
    exact all env (fun _ _ _ _ => rfl)
  · intro step other valid
    have same : other = env := by
      funext s x h
      exact valid s x h h
    exact same.symm ▸ step

def act (l : Label P) (x y : State S) : Prop :=
  ∃ (s : Term S [] l.input) (t : Term S [] l.output),
    x = ⟨_,s⟩ ∧ y = ⟨_,t⟩ ∧ l.step s t

theorem act_from (l : Label P) (t : Term S [] l.input) (y : State S) :
    act l ⟨_,t⟩ y ↔ ∃ v, y = ⟨_,v⟩ ∧ l.step t v := by
  constructor
  · rintro ⟨u,v,eq,rfl,h⟩
    have same : t = u := eq_of_heq (Sigma.mk.inj eq).2
    exact ⟨_,rfl,same.symm ▸ h⟩
  · rintro ⟨v,rfl,h⟩
    exact ⟨_,_,rfl,rfl,h⟩

def theory (P : Presentation S) : GSLT where
  Term := State S
  equations := ⟨Eq, Eq.refl, Eq.symm, Eq.trans⟩
  rewrites x y := ∃ l : Label P, act l x y
  rewrites_resp_left := by
    rintro _ _ v rfl h
    exact ⟨v,h,rfl⟩
  rewrites_resp_right := by rintro _ _ _ h rfl; exact h

def system (P : Presentation S) (obs : A → State S → Prop) :
    HennessyMilner.System (theory P) where
  Atom := A
  observes := obs
  observes_resp := by rintro _ _ _ rfl; exact Iff.rfl
  Label := Label P
  act := act
  act_resp_left := by
    rintro _ _ _ v rfl h
    exact ⟨v,h,rfl⟩
  act_resp_right := by rintro _ _ _ _ h rfl; exact h

/-- All modalities are sorted, including the case where the selected
argument has a different sort from the result of the rule. -/
inductive Formula (P : Presentation S) (A : Type u) : S.Srt → Type u where
  | top {s : S.Srt} : Formula P A s
  | atom {s : S.Srt} (name : A) : Formula P A s
  | conj {s : S.Srt} (p q : Formula P A s) : Formula P A s
  | neg {s : S.Srt} (p : Formula P A s) : Formula P A s
  | root (i : Fin P.rules.length) (p : Formula P A (P.rules.get i).sort) :
      Formula P A (P.rules.get i).sort
  | selected (i : Fin P.rules.length) (p : Formula P A (P.rules.get i).sort) :
      Formula P A (P.rules.get i).position.carrier
  | rely (i : Fin P.rules.length) (R : RelyTyping (P.rules.get i))
      (p : Formula P A (P.rules.get i).sort) : Formula P A (P.rules.get i).position.carrier

variable (obs : A → State S → Prop)

def holds : {s : S.Srt} → Formula P A s → Term S [] s → Prop
  | _, .top, _ => True
  | _, .atom a, t => obs a ⟨_,t⟩
  | _, .conj p q, t => holds p t ∧ holds q t
  | _, .neg p, t => ¬holds p t
  | _, .root i p, t => Poss (P.rules.get i) (holds p) t
  | _, .selected i p, t => StepsFromPosition (P.rules.get i) (holds p) t
  | _, .rely i R p, t => RelyPossibly (P.rules.get i) R (holds p) t

def diamond : (l : Label P) → Formula P A l.output → Formula P A l.input
  | .root i, p => .root i p
  | .supplied i env, p => .rely i (pin i env) p

theorem holds_diamond (l : Label P) (p : Formula P A l.output) (t : Term S [] l.input) :
    holds obs (diamond l p) t ↔ l.possible (holds obs p) t := by
  cases l with
  | root => exact Iff.rfl
  | supplied i env => exact pin_iff i env _ _

/-- Bisimulation transports an existential choice at one specified
environment. Only the result sort has to agree in the inner formula. -/
theorem possible_resp (l : Label P) {R : State S → State S → Prop}
    (bis : (system P obs).IsBisimulation R)
    {x y : Term S [] l.input} (related : R ⟨_,x⟩ ⟨_,y⟩)
    (B : Term S [] l.output → Prop)
    (respect : ∀ u v, R ⟨_,u⟩ ⟨_,v⟩ → (B u ↔ B v)) :
    l.possible B x ↔ l.possible B y := by
  constructor
  · rintro ⟨u, step, post⟩
    obtain ⟨z, next, rel⟩ := bis.1 related l ((act_from l x ⟨_,u⟩).mpr ⟨u,rfl,step⟩)
    obtain ⟨v,rfl,hv⟩ := (act_from l y z).mp next
    exact ⟨v,hv,(respect _ _ rel).mp post⟩
  · rintro ⟨v, step, post⟩
    obtain ⟨z, next, rel⟩ := bis.2.1 related l ((act_from l y ⟨_,v⟩).mpr ⟨v,rfl,step⟩)
    obtain ⟨u,rfl,hu⟩ := (act_from l x z).mp next
    exact ⟨u,hu,(respect _ _ rel).mpr post⟩

theorem holds_resp {R : State S → State S → Prop} (bis : (system P obs).IsBisimulation R)
    (p : Formula P A a) (x y : Term S [] a) (related : R ⟨_,x⟩ ⟨_,y⟩) :
    holds obs p x ↔ holds obs p y := by
  induction p with
  | top => exact Iff.rfl
  | atom a => exact bis.2.2 related a
  | conj _ _ left right => exact and_congr (left x y related) (right x y related)
  | neg _ ih => exact not_congr (ih x y related)
  | root i p ih =>
    exact possible_resp obs (.root i) bis related (holds obs p) ih
  | selected i p ih =>
    rw [holds, holds, selected_iff, selected_iff]
    exact exists_congr fun env => possible_resp obs (.supplied i env) bis related (holds obs p) ih
  | rely i _ p ih =>
    rw [holds, holds, rely_iff, rely_iff]
    exact forall_congr' fun env => imp_congr_right fun _ =>
      possible_resp obs (.supplied i env) bis related (holds obs p) ih

/-- Every ordinary HML test specializes to a sorted generated formula.
A request at an incompatible sort has no successors. -/
theorem specialize (p : HennessyMilner.Formula A (Label P)) (s : S.Srt) :
    ∃ q : Formula P A s, ∀ t : Term S [] s,
      (system P obs).sat p (⟨s,t⟩ : State S) ↔ holds obs q t := by
  induction p generalizing s with
  | top => exact ⟨.top, fun _ => Iff.rfl⟩
  | atom a => exact ⟨.atom a, fun _ => Iff.rfl⟩
  | neg _ ih =>
    obtain ⟨q,h⟩ := ih s
    exact ⟨.neg q, fun t => not_congr (h t)⟩
  | conj _ _ ih jh =>
    obtain ⟨q,h⟩ := ih s
    obtain ⟨r,k⟩ := jh s
    exact ⟨.conj q r, fun t => and_congr (h t) (k t)⟩
  | dia l p ih =>
    by_cases same : s = l.input
    · subst s
      obtain ⟨q,h⟩ := ih l.output
      refine ⟨diamond l q, fun t => ?_⟩
      rw [holds_diamond]
      constructor
      · rintro ⟨z,step,post⟩
        obtain ⟨v,rfl,hv⟩ := (act_from l t z).mp step
        exact ⟨v,hv,(h v).mp post⟩
      · rintro ⟨v, step, post⟩
        exact ⟨_,(act_from l t ⟨_,v⟩).mpr ⟨v,rfl,step⟩,(h v).mpr post⟩
    · refine ⟨.neg .top, fun t => ?_⟩
      constructor
      · rintro ⟨_,⟨_,_,eq,_,_⟩,_⟩
        exact False.elim (same (congrArg Sigma.fst eq))
      · exact fun h => False.elim (h trivial)

def Equivalent (P : Presentation S) (x y : Term S [] a) : Prop :=
  ∀ p : Formula P A a, holds obs p x ↔ holds obs p y

theorem equivalent_of_bisimilar (x y : Term S [] a)
    (related : (system P obs).Bisimilar (⟨_,x⟩ : State S) (⟨_,y⟩ : State S)) :
    Equivalent obs P x y := by
  obtain ⟨R,bis,h⟩ := related
  exact fun p => holds_resp obs bis p x y h

/-- Finite behavioral cover per root test and per exact rely request.
No finiteness of the set of possible environments is assumed. -/
theorem adequate (finite : (system P obs).ImageFiniteBisimilar)
    (x y : Term S [] a) :
    Equivalent obs P x y ↔
      (system P obs).Bisimilar (⟨_,x⟩ : State S) (⟨_,y⟩ : State S) := by
  refine ⟨?_, equivalent_of_bisimilar obs x y⟩
  intro agree
  apply (system P obs).bisimilar_of_logicallyEquivalent_of_imageFiniteBisimilar finite
  intro p
  obtain ⟨q,h⟩ := specialize obs (P := P) p a
  exact (h x).trans ((agree q).trans (h y).symm)

theorem finite_of_functional
    (det : ∀ (l : Label P) (x : Term S [] l.input) (y z : Term S [] l.output),
      l.step x y → l.step x z → y = z) : (system P obs).ImageFiniteModulo := by
  intro l t
  refine ⟨{v | act l t v}, Set.Subsingleton.finite ?_, fun _ h => ⟨_,h,rfl⟩⟩
  rintro _ ⟨x,y,rfl,rfl,hy⟩ z hz
  obtain ⟨u,rfl,hu⟩ := (act_from l x z).mp hz
  exact congrArg (Sigma.mk _) (det l x y u hy hu)

end Mettapedia.OSLF.Binding.GeneratedModal
