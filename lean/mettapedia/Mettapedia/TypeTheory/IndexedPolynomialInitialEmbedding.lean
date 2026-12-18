module

public import Mettapedia.TypeTheory.IndexedPolynomialCoalgebra
public import Mathlib.SetTheory.Ordinal.FixedPointApproximants
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Faithful readings of initial algebras

If an endofunctor on indexed families preserves injections, the unique fold
into an algebra with injective constructors is injective. This also applies
to quotient functors. At a successor stage, use the injection on one layer.
At a limit, any two elements occur together in some earlier stage. Initiality
ensures the stages exhaust the carrier. No finite branching hypothesis enters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.IndexedPolynomial.InitialEmbedding

open _root_.CategoryTheory _root_.CategoryTheory.Limits OrdinalApprox

universe u

variable {Base : Type u} {I : Base → Type u}
  {F : Family Base I ⥤ Family Base I} {X Y : Family Base I}

abbrev Embeds (f : X ⟶ Y) := ∀ b i, Function.Injective (f b i)

def Preserves (F : Family Base I ⥤ Family Base I) : Prop :=
  ∀ {A B} (f : A ⟶ B), Embeds f → Embeds (F.map f)

abbrev Parts (X : Family Base I) := ∀ b i, Set (X b i)
abbrev restrict (s : Parts X) : Family Base I := fun b i => ↥(s b i)
def inclusion (s : Parts X) : restrict s ⟶ X := fun _ _ => ↾Subtype.val

variable (W : Endofunctor.Algebra F)

/-- The constructor image of a subfamily. -/
def next : Parts W.a →o Parts W.a where
  toFun s b i := Set.range fun z => W.str b i (F.map (inclusion s) b i z)
  monotone' := by
    intro s t h b i x hx
    obtain ⟨z,rfl⟩ := hx
    let j : restrict s ⟶ restrict t := fun b i => ↾(fun a => ⟨a.val,h b i a.property⟩)
    refine ⟨F.map j b i z, ?_⟩
    have eq : F.map j ≫ F.map (inclusion t) = F.map (inclusion s) :=
      (F.map_comp j (inclusion t)).symm
    exact congrArg (fun m => W.str b i (m b i z)) eq

/-- The least fixed point is a subalgebra, hence contains every element. -/
theorem generated (initial : IsInitial W) : (next W).lfp = ⊤ := by
  let s := (next W).lfp
  have closed : next W s ≤ s := (next W).map_le_lfp le_rfl
  let A : Endofunctor.Algebra F :=
    ⟨restrict s,fun b i => ↾(fun z =>
      ⟨W.str b i (F.map (inclusion s) b i z),closed b i ⟨z,rfl⟩⟩)⟩
  let j : A ⟶ W := ⟨inclusion s,rfl⟩
  have eq := initial.hom_ext (initial.to A ≫ j) (𝟙 W)
  apply top_unique
  intro b i x _
  have hx : ((initial.to A).f b i x).val = x :=
    congrArg (fun h : W ⟶ W => h.f b i x) eq
  rw [← hx]
  exact ((initial.to A).f b i x).property

theorem injOn_lfp (step : Parts X →o Parts X) (f : X ⟶ Y)
    (advance : ∀ s : Parts X, (∀ b i, Set.InjOn (f b i) (s b i)) →
      ∀ b i, Set.InjOn (f b i) (step s b i)) :
    ∀ b i, Set.InjOn (f b i) (step.lfp b i) := by
  obtain ⟨a,ha⟩ := lfp_mem_range_lfpApprox step
  rw [← ha]
  clear ha
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [lfpApprox,sup_of_le_right bot_le]
    intro b i x hx y hy same
    simp only [iSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion] at hx hy
    obtain ⟨j,hj,hx⟩ := hx
    obtain ⟨k,hk,hy⟩ := hy
    rcases le_total j k with jk | kj
    · exact advance _ (ih k hk) b i (step.monotone (lfpApprox_mono_right step jk) b i hx) hy same
    · exact advance _ (ih j hj) b i hx (step.monotone (lfpApprox_mono_right step kj) b i hy) same

variable {W} {B : Endofunctor.Algebra F}

theorem injective (initial : IsInitial W) (preserves : Preserves F)
    (f : W ⟶ B) (constructors : Embeds B.str) : Embeds f.f := by
  have stages : ∀ b i, Set.InjOn (f.f b i) ((next W).lfp b i) := by
    apply injOn_lfp
    intro s h b i x hx y hy same
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    have emb : Embeds (inclusion s ≫ f.f) :=
      fun b i _ _ eq => Subtype.ext (h b i (Subtype.property _) (Subtype.property _) eq)
    have eq : F.map (inclusion s ≫ f.f) ≫ B.str =
        F.map (inclusion s) ≫ W.str ≫ f.f := by
      rw [F.map_comp,Category.assoc,f.h]
    have uv := preserves _ emb b i (constructors b i
      ((congrArg (fun m => m b i u) eq).trans
        (same.trans (congrArg (fun m => m b i v) eq).symm)))
    rw [uv]
  rw [generated W initial] at stages
  exact fun b i _ _ eq => stages b i (Set.mem_univ _) (Set.mem_univ _) eq

theorem polynomial (P : IndexedPolynomial.{u,u,u,u} Base I) : Preserves P.endofunctor := by
  intro A B f hf b i x y same
  obtain ⟨s,u⟩ := x
  obtain ⟨t,v⟩ := y
  have shape : s = t := congrArg Sigma.fst same
  subst t
  apply congrArg (Sigma.mk s)
  funext p
  exact hf b _ (congrFun (eq_of_heq (Sigma.mk.inj same).2) p)

end Mettapedia.TypeTheory.IndexedPolynomial.InitialEmbedding
