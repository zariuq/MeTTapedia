module

public import Mettapedia.OSLF.Syntax.LocatedPaths
public import Mettapedia.OSLF.Syntax.BindingEquationQuotientSubstitution

/-!
# Independent locations in a common term

A free variable used once marks a site of a surrounding program.
Other arguments may be repeated or absent. The marked variable can
occur below any number of binders. For fixed values at every other
site we recover an actual linear context, independently of the value
at this site. In particular any local firing can be carried to the
whole program without changing its rule or its assignment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.IndependentOccurrences

/-- An occurrence in a sorted context, with its sort recoverable.
Equal sorts at different positions give distinct slots. -/
structure Slot {A : Type} (Γ : List A) where
  sort : A
  var : Var Γ sort

namespace Slot

variable {A : Type} {Γ : List A}

def shift (b : A) (x : Slot Γ) : Slot (b :: Γ) := ⟨_, .succ x.var⟩

def depth : {Γ : List A} → {a : A} → Var Γ a → Nat
  | _, _, .zero => 0
  | _, _, .succ v => depth v + 1

theorem eq_of_depth : ∀ {Γ : List A} {a b : A} (x : Var Γ a) (y : Var Γ b),
    depth x = depth y → (⟨a, x⟩ : Slot Γ) = ⟨b, y⟩
  | _, _, _, .zero, .zero, _ => rfl
  | _, _, _, .zero, .succ _, h => by simp [depth] at h
  | _, _, _, .succ _, .zero, h => by simp [depth] at h
  | _, _, _, .succ x, .succ y, h =>
      congrArg (shift _) (eq_of_depth x y (Nat.succ.inj h))

/-- The slot position determines the sort, so comparison needs no
decidable equality of the signature's sorts or operators. -/
instance : DecidableEq (Slot Γ) := fun x y =>
  if h : depth x.var = depth y.var then isTrue (eq_of_depth _ _ h)
  else isFalse fun e => h (congrArg (fun z => depth z.var) e)

theorem shift_injective (b : A) : Function.Injective (shift (Γ := Γ) b) := by
  intro x y h
  have eq := congrArg (fun z : Slot (b :: Γ) => depth z.var) h
  exact eq_of_depth _ _ (Nat.succ.inj eq)

def all : (Γ : List A) → List (Slot Γ)
  | [] => []
  | b :: Γ => ⟨b,.zero⟩ :: (all Γ).map (shift b)

theorem mem_all (x : Slot Γ) : x ∈ all Γ := by
  obtain ⟨s,v⟩ := x
  induction v with
  | zero => exact List.mem_cons_self
  | succ v ih => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := shift _) ih)

theorem all_nodup (Γ : List A) : (all Γ).Nodup := by
  induction Γ with
  | nil => exact List.nodup_nil
  | cons b Γ ih =>
    refine List.nodup_cons.mpr ⟨?_, ih.map (shift_injective b)⟩
    intro member
    obtain ⟨y, _, h⟩ := List.mem_map.mp member
    have := congrArg (fun z => depth z.var) h
    simp [shift, depth] at this

/-- Exposing one hole shifts every other variable past that hole. -/
theorem expose_other : ∀ {Γ : List A} {a b : A} (x : Var Γ a) (y : Var Γ b),
    (⟨b,y⟩ : Slot Γ) ≠ ⟨a,x⟩ → Occurrences.expose x b y = .succ y
  | _, _, _, .zero, .zero, ne => False.elim (ne rfl)
  | _, _, _, .zero, .succ _, _ => rfl
  | _, _, _, .succ _, .zero, _ => rfl
  | _, _, _, .succ x, .succ y, ne => by
      rw [Occurrences.expose, expose_other x y (fun h => ne (congrArg (shift _) h))]
      rfl

end Slot

open BindingEquationQuotientSubstitution

variable {S : Signature} {Γ : Ctx S} {P : Presentation S} {s : S.Srt}

/-- Each slot has a value of its own sort, up to the equations. -/
abbrev Values (P : Presentation S) (Γ : Ctx S) := (x : Slot Γ) → P.State x.sort

noncomputable def representatives (v : Values P Γ) : Sub S Γ [] :=
  representativeEnv P.eqs (fun a y => v ⟨a,y⟩)

/-- The resulting state is independent of every chosen representative. -/
noncomputable def fill (t : Term S Γ s) (v : Values P Γ) : P.State s :=
  substitute P.eqs (fun a y => v ⟨a,y⟩) (Quotient.mk _ t)

theorem fill_eq (t : Term S Γ s) (v : Values P Γ) (σ : Sub S Γ [])
    (hv : ∀ a y, P.state (σ a y) = v ⟨a,y⟩) :
    fill t v = P.state (bind σ t) :=
  substitute_eq_bindQ P.eqs _ σ hv _

/-- Expose this particular occurrence first. Only the other variables
are filled. The resulting hole is still linear under the substitution. -/
noncomputable def frame (t : Term S Γ s) (v : Values P Γ) (x : Slot Γ)
    (one : countVar x.var t = 1) : LinearClass P.eqs [] x.sort s :=
  let K := bind (liftSub (representatives v) [x.sort]) (rename (Occurrences.expose x.var) t)
  ⟨Quotient.mk _ K, by
    have linear : holeCount K = 1 :=
      (Occurrences.holeCount_lift _ _).trans ((Occurrences.count_as_hole x.var t).trans one)
    obtain ⟨L, eq⟩ := LinCtx.exists_linCtx_of_holeCount K linear
    exact ⟨L, congrArg (Quotient.mk _) eq⟩⟩

private theorem plug_expose (t : Term S Γ s) (v w : Values P Γ) (x : Slot Γ)
    (same : ∀ y, y ≠ x → v y = w y) :
    inst (bind (liftSub (representatives v) [x.sort]) (rename (Occurrences.expose x.var) t))
      (representatives w _ x.var) = bind (representatives w) t := by
  rw [inst, bind_comp, bind_rename]
  congr 1
  funext b y
  by_cases eq : (⟨b,y⟩ : Slot Γ) = x
  · subst x
    rw [Occurrences.expose_self]
    rfl
  · rw [Slot.expose_other _ _ eq]
    change inst (weaken _) _ = _
    rw [inst_weaken]
    exact congrArg Quotient.out (same _ eq)

/-- Changing that slot alone uses exactly this context for every value. -/
theorem frame_plug (t : Term S Γ s) (v w : Values P Γ) (x : Slot Γ)
    (one : countVar x.var t = 1) (same : ∀ y, y ≠ x → v y = w y) :
    LinearClass.plug P.eqs (frame t v x one) (w x) = fill t w := by
  have rep : P.state (representatives w _ x.var) = w x := Quotient.out_eq _
  rw [← rep]
  exact congrArg (Quotient.mk _) (plug_expose t v w x same)

/-- An actual step at a marked site, with its proof unchanged and its
context extended to the whole term. -/
noncomputable def carry (t : Term S Γ s) (v w : Values P Γ) (x : Slot Γ)
    (one : countVar x.var t = 1) (same : ∀ y, y ≠ x → v y = w y)
    {i : Fin P.rules.length} (e : P.LocatedStep i (v x) (w x)) :
    P.LocatedStep i (fill t v) (fill t w) :=
  let d := e.place (frame t v x one)
  ⟨d.root, d.location,
    d.before.trans (frame_plug t v v x one (fun _ _ => rfl)),
    d.after.trans (frame_plug t v w x one same)⟩

end Mettapedia.OSLF.Binding.IndependentOccurrences
