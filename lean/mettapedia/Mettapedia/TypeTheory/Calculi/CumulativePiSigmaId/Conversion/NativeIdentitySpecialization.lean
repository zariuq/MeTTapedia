module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.FamilySpecialization
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeRelatorConversionParallelSpine

/-!
# When native identity elimination forgets a motive

At a fixed carrier, base, endpoint and path, exact J determines the
method up to conversion. It also determines the motive unless the
endpoint and path convert to the reflexivity case. The latter is a
conversion criterion, not a syntactic root-step test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeIdentitySpecialization

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation
open NativeRelatorConversionParallel NativeRelatorConversionCompletion
open NativeIndexedFamilies.Intrinsic (identityEliminateApp)
open NativeEliminatorSpines

variable {n m : ℕ} {a x p q d e y w : Tower.Tm n}

def AtRefl (x y w : Tower.Tm n) : Prop :=
  AuthoredConv y x ∧ AuthoredConv w (.refl x)

theorem reduce (h : AtRefl x y w) :
    AuthoredConv (identityEliminateApp a x p d y w) d :=
  .trans _ _ _ (idElim_congr (.refl _) (.refl _) (.refl _) (.refl _) h.1 h.2)
    (Root.sound (.identity (.refl _) (.refl _)))

theorem refl_congr {u t : Tower.Tm n} (h : AuthoredConv u t) :
    AuthoredConv (.refl u) (.refl t) :=
  Conv.mapCompatible Tm.refl (fun step => .congRefl step) h

theorem AtRefl.move {x' y' w' : Tower.Tm n} (h : AtRefl x y w)
    (base : AuthoredConv x x') (endpoint : AuthoredConv y y') (path : AuthoredConv w w') :
    AtRefl x' y' w' :=
  ⟨coherent_transport h.1 endpoint base,coherent_transport h.2 path (refl_congr base)⟩

theorem AtRefl.substitute (h : AtRefl x y w) (σ : Sub Tower.Head n m) :
    AtRefl (subst σ x) (subst σ y) (subst σ w) :=
  ⟨Conv.substitute σ h.1,Conv.substitute σ h.2⟩

theorem retain_step {t : Tower.Tm n} (pinned : ¬ AtRefl x y w)
    (step : Par (identityEliminateApp a x p d y w) t) :
    ∃ a' x' p' d' y' w', t = identityEliminateApp a' x' p' d' y' w' ∧
      AuthoredConv a a' ∧ AuthoredConv x x' ∧ AuthoredConv p p' ∧ AuthoredConv d d' ∧
      AuthoredConv y y' ∧ AuthoredConv w w' := by
  unfold identityEliminateApp at step
  cases step with
  | app hf hw =>
    obtain ⟨_,_,_,_,_,rfl,ha,hx,hp,hd,hy⟩ := identityPrefix_inversion hf
    exact ⟨_,_,_,_,_,_,rfl,ha.sound,hx.sound,hp.sound,hd.sound,hy.sound,hw.sound⟩
  | identity cy cw => exact (pinned ⟨cy,refl_congr cw⟩).elim

theorem retain_path {t : Tower.Tm n} (pinned : ¬ AtRefl x y w)
    (steps : ParStar (identityEliminateApp a x p d y w) t) :
    ∃ a' x' p' d' y' w', t = identityEliminateApp a' x' p' d' y' w' ∧
      AuthoredConv a a' ∧ AuthoredConv x x' ∧ AuthoredConv p p' ∧ AuthoredConv d d' ∧
      AuthoredConv y y' ∧ AuthoredConv w w' := by
  induction steps with
  | refl => exact ⟨_,_,_,_,_,_,rfl,.refl _,.refl _,.refl _,.refl _,.refl _,.refl _⟩
  | tail _ step ih =>
    obtain ⟨_,x',_,_,y',w',rfl,ha,hx,hp,hd,hy,hw⟩ := ih
    have stuck : ¬ AtRefl x' y' w' := fun h =>
      pinned (h.move (.symm _ _ hx) (.symm _ _ hy) (.symm _ _ hw))
    obtain ⟨_,_,_,_,_,_,eq,aa,xx,pp,dd,yy,ww⟩ := retain_step stuck step
    exact ⟨_,_,_,_,_,_,eq,.trans _ _ _ ha aa,.trans _ _ _ hx xx,.trans _ _ _ hp pp,
      .trans _ _ _ hd dd,.trans _ _ _ hy yy,.trans _ _ _ hw ww⟩

theorem neutral {a' x' y' w' : Tower.Tm n}
    (l : ¬ AtRefl x y w) (r : ¬ AtRefl x' y' w')
    (eq : AuthoredConv (identityEliminateApp a x p d y w)
      (identityEliminateApp a' x' q e y' w')) :
    AuthoredConv a a' ∧ AuthoredConv x x' ∧ AuthoredConv p q ∧
    AuthoredConv d e ∧ AuthoredConv y y' ∧ AuthoredConv w w' := by
  obtain ⟨_,left,right⟩ := conversion_join eq
  obtain ⟨_,_,_,_,_,_,rfl,ha,hx,hp,hd,hy,hw⟩ := retain_path l left
  obtain ⟨_,_,_,_,_,_,same,aa,xx,pp,dd,yy,ww⟩ := retain_path r right
  simp only [identityEliminateApp,Tm.app.injEq] at same
  obtain ⟨⟨⟨⟨⟨⟨_,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := same
  exact ⟨.trans _ _ _ ha (.symm _ _ aa),.trans _ _ _ hx (.symm _ _ xx),
    .trans _ _ _ hp (.symm _ _ pp),.trans _ _ _ hd (.symm _ _ dd),
    .trans _ _ _ hy (.symm _ _ yy),.trans _ _ _ hw (.symm _ _ ww)⟩

theorem exact_iff :
    AuthoredConv (identityEliminateApp a x p d y w) (identityEliminateApp a x q e y w) ↔
      AuthoredConv d e ∧ (AuthoredConv p q ∨ AtRefl x y w) := by
  constructor
  · intro eq
    by_cases h : AtRefl x y w
    · exact ⟨.trans _ _ _ (.symm _ _ (reduce h)) (.trans _ _ _ eq (reduce h)),.inr h⟩
    obtain ⟨_,_,motives,methods,_⟩ := neutral h h eq
    exact ⟨methods,.inl motives⟩
  · rintro ⟨methods,motives|h⟩
    · exact idElim_congr (.refl _) (.refl _) motives methods (.refl _) (.refl _)
    · exact .trans _ _ _ (reduce h) (.trans _ _ _ methods (.symm _ _ (reduce h)))

theorem motive_iff :
    AuthoredConv (identityEliminateApp a x p d y w) (identityEliminateApp a x q d y w) ↔
      AuthoredConv p q ∨ AtRefl x y w :=
  exact_iff.trans (and_iff_right (.refl _))

theorem specialized_iff :
    AuthoredConv (identityEliminateApp a x p d y w)
      (identityEliminateApp a x (etaExpand p) d y w) ↔
      Recoverable p ∨ AtRefl x y w :=
  motive_iff.trans (or_congr_left (recoverable_iff p).symm)

theorem no_variable_path {i : Fin n} : ¬ AtRefl x y (.var i) := by
  rintro ⟨_,path⟩
  obtain ⟨_,l,r⟩ := conversion_join path
  have fixed : ∀ {t : Tower.Tm n}, ParStar (.var i) t → t = .var i := by
    intro t h
    induction h with
    | refl => rfl
    | tail _ step ih => subst ih; cases step; rfl
  have stays : ∀ {t : Tower.Tm n}, ParStar (.refl x) t → ∃ z, t = .refl z := by
    intro t h
    induction h with
    | refl => exact ⟨_,rfl⟩
    | tail _ step ih =>
      obtain ⟨_,rfl⟩ := ih
      cases step
      exact ⟨_,rfl⟩
  obtain ⟨_,eq⟩ := stays r
  rw [fixed l] at eq
  cases eq

theorem equal_endpoints_can_retain {i : Fin n} :
    AuthoredConv (identityEliminateApp a x p d x (.var i))
        (identityEliminateApp a x q e x (.var i)) ↔
      AuthoredConv d e ∧ AuthoredConv p q := by
  rw [exact_iff]
  exact and_congr_right (fun _ => or_iff_left no_variable_path)

def delayedRefl (x : Tower.Tm n) : Tower.Tm n := .app (.lam (.var 0)) (.refl x)

theorem delayed (x : Tower.Tm n) :
    AtRefl x x (delayedRefl x) ∧ delayedRefl x ≠ .refl x :=
  ⟨⟨.refl _,.rel _ _ (.betaPi _ _)⟩,by intro h; cases h⟩

theorem delayed_forgets (a x p q d : Tower.Tm n) :
    AuthoredConv (identityEliminateApp a x p d x (delayedRefl x))
      (identityEliminateApp a x q d x (delayedRefl x)) :=
  motive_iff.mpr (.inr (delayed x).1)

end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeIdentitySpecialization
