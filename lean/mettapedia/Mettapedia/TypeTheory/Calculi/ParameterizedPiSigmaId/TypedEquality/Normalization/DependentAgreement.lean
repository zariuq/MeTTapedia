module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenTransport

/-!
# Comparing clients indexed by different paths

First transport one result to the other's fibre. In a common family,
a comparison over the freely varying endpoint and path is determined
for inhabitation by the reflexive case. Only the comparison is
constructed: neither a judgmental equation nor uniqueness of proofs
is inferred from that witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.DependentAgreement

open Mettapedia.TypeTheory.UniverseLevel
open PathAction (openAt paths)
open WrittenTransport

variable {H L : Type} [LevelOrder L] {S : Setting H L} {n m : Nat}
  {Γ : Ctx H n} {J : DeclName} {u v : H}
  {A x y p d : ATm H n} {B : ATm H (n+1)}

def move (J : DeclName) (A x : ATm H n) (B : ATm H (n+1)) (d y p : ATm H n) : ATm H n :=
  writtenJ J A x (.lamBare (.lamBare (ATm.rename wk B))) d y p

theorem move_subst (J : DeclName) (A x : ATm H n) (B : ATm H (n+1))
    (d y p : ATm H n) (σ : ATm.ASub H n m) :
    ATm.subst σ (move J A x B d y p) =
      move J (ATm.subst σ A) (ATm.subst σ x) (ATm.subst (ATm.liftSub σ) B)
        (ATm.subst σ d) (ATm.subst σ y) (ATm.subst σ p) := by
  simp only [move, writtenJ, ATm.subst, ATm.subst_liftSub_wk]

theorem opens (B : ATm H (n+1)) (z q : Tm H n) :
    openAt (ATm.rename wk B).erase z q = inst0 z B.erase := by
  rw [ATm.erase_rename, openAt, subst_consSub_rename_wk]
  rfl

theorem move_typed (decl : DeclaresEliminator S J u v)
    (facts : FormFacts S.R S.roles) (good : CtxFormed S.R Γ)
    (carrier : ATyped S.R Γ A (.head u)) (base : ATyped S.R Γ x A.erase)
    (family : ATyped S.R (.snoc Γ A.erase) B (.head v))
    (start : ATyped S.R Γ d (ATm.inst0 x B).erase)
    (endpoint : ATyped S.R Γ y A.erase) (path : ATyped S.R Γ p (.id A.erase x.erase y.erase)) :
    ATyped S.R Γ (move J A x B d y p) (ATm.inst0 y B).erase := by
  rw [ATm.erase_inst0] at start ⊢
  have initial : ATyped S.R Γ d (openAt (ATm.rename wk B).erase x.erase (.refl x.erase)) :=
    (opens B _ _).symm ▸ start
  have result := WrittenTransport.based_typed decl facts good carrier base
    family.weaken initial endpoint path
  rwa [opens] at result

abbrev extended (Γ : Ctx H n) (A x : ATm H n) :=
  Ctx.snoc (.snoc Γ A.erase) (paths A.erase x.erase)

def skipTwo : Ren n (n+2) := fun i => i.succ.succ

def extend (J : DeclName) (A x : ATm H n) (C : ATm H (n+2)) (d : ATm H n) :
    ATm H (n+2) :=
  writtenJ J (ATm.rename skipTwo A) (ATm.rename skipTwo x)
    (.lamBare (.lamBare (ATm.rename (liftRen (liftRen skipTwo)) C)))
    (ATm.rename skipTwo d) (.var 1) (.var 0)

theorem rename_openAt (C : Tm H (n+2)) (y p : Tm H n) (ρ : Ren n m) :
    rename ρ (openAt C y p) = openAt (rename (liftRen (liftRen ρ)) C) (rename ρ y) (rename ρ p) := by
  rw [openAt, openAt, rename_subst, subst_rename]
  exact subst_ext (fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i) C

theorem reopen (C : Tm H (n+2)) :
    openAt (rename (liftRen (liftRen skipTwo)) C) (.var 1) (.var 0) = C := by
  rw [openAt, subst_rename]
  refine Eq.trans ?_ (subst_ids C)
  exact subst_ext (fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i) C

variable {C : ATm H (n+2)}

def point (y p : ATm H n) : ATm.ASub H (n+2) n :=
  Fin.cases p (Fin.cases y ATm.ids)

theorem specialize (arg : ATyped S.R Γ y A.erase)
    (path : ATyped S.R Γ p (.id A.erase x.erase y.erase))
    {h : ATm H (n+2)} (sectionTerm : ATyped S.R (extended Γ A x) h C.erase) :
    ATyped S.R Γ (ATm.subst (point y p) h) (openAt C.erase y.erase p.erase) := by
  let σ := point y p
  have erase : ATm.eraseSub σ = consSub p.erase (consSub y.erase ids) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  have well : ASubstMor S.R (extended Γ A x) Γ σ := by
    intro i
    rw [erase]
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp only [extended, Ctx.lookup_snoc_zero, subst_consSub_rename_wk, paths, subst, subst_ids]
      exact path
    · rw [Ctx.lookup_snoc_succ, Ctx.lookup_snoc_zero, subst_consSub_rename_wk,
        subst_consSub_rename_wk, subst_ids]
      exact arg
    · rw [Ctx.lookup_snoc_succ, Ctx.lookup_snoc_succ, subst_consSub_rename_wk,
        subst_consSub_rename_wk, subst_ids]
      exact .var k
  have result := sectionTerm.substitute well
  rwa [erase] at result

/-- One term lives in the open endpoint-and-path context. No choice
of a separate proof at each point is required. -/
theorem extend_typed (decl : DeclaresEliminator S J u v)
    (facts : FormFacts S.R S.roles) (good : CtxFormed S.R Γ)
    (carrier : ATyped S.R Γ A (.head u)) (base : ATyped S.R Γ x A.erase)
    (family : ATyped S.R (extended Γ A x) C (.head v))
    (start : ATyped S.R Γ d (openAt C.erase x.erase (.refl x.erase))) :
    ATyped S.R (extended Γ A x) (extend J A x C d) C.erase := by
  let Δ := extended Γ A x
  have valid : CtxFormed S.R Δ :=
    .snoc (.snoc good ⟨_, decl.hu, carrier.erase⟩)
      ⟨_, decl.hu, .idForm carrier.erase.weaken decl.hu base.erase.weaken (.var 0)⟩
  have shift : CtxRen Γ Δ skipTwo :=
    CtxRen.comp (ρ := wk) (ρ' := wk) (CtxRen.wk Γ A.erase)
      (CtxRen.wk (.snoc Γ A.erase) (paths A.erase x.erase))
  let D := ATm.rename skipTwo A
  let z := ATm.rename skipTwo x
  let P := ATm.rename (liftRen (liftRen skipTwo)) C
  have dz : ATyped S.R Δ z D.erase := by
    rw [show D.erase = rename skipTwo A.erase from ATm.erase_rename _ _]
    exact base.rename shift
  have motive : ATyped S.R (extended Δ D z) P (.head v) := by
    have moved := family.rename ((shift.snoc A.erase).snoc (paths A.erase x.erase))
    simp only [D, z, extended, paths, ATm.erase_rename, rename, rename_liftRen_wk] at moved ⊢
    exact moved
  have method : ATyped S.R Δ (ATm.rename skipTwo d) (openAt P.erase z.erase (.refl z.erase)) := by
    have moved := start.rename shift
    rw [rename_openAt] at moved
    simp only [P, z, ATm.erase_rename]
    exact moved
  have current : ATyped S.R Δ (.var 1) D.erase := by
    have h : ATyped S.R Δ (.var 1) (rename wk (rename wk A.erase)) := .var 1
    rw [rename_comp] at h
    simp only [D, ATm.erase_rename]
    exact h
  have evidence : ATyped S.R Δ (.var 0) (.id D.erase z.erase (.var 1)) := by
    have h : ATyped S.R Δ (.var 0) (rename wk (paths A.erase x.erase)) := .var 0
    simp only [rename, rename_comp, D, z, ATm.erase_rename] at h ⊢
    exact h
  have result := WrittenTransport.based_typed decl facts valid (carrier.rename shift)
    dz motive method current evidence
  simp only [P, ATm.erase_rename, ATm.erase, reopen] at result
  exact result

theorem extend_at (J : DeclName) (A x : ATm H n) (C : ATm H (n+2)) (d y p : ATm H n) :
    ATm.subst (point y p) (extend J A x C d) =
      writtenJ J A x (.lamBare (.lamBare C)) d y p := by
  have keep : (fun i => ATm.liftSub (ATm.liftSub (point y p))
      (liftRen (liftRen skipTwo) i)) = ATm.ids := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  have outer : (fun i => point y p (skipTwo i)) = ATm.ids := rfl
  simp only [extend, writtenJ, ATm.subst, ATm.subst_rename, keep, outer, ATm.subst_ids]
  rfl

theorem extend_at_refl (decl : DeclaresEliminator S J u v)
    (facts : FormFacts S.R S.roles) (good : CtxFormed S.R Γ)
    (carrier : ATyped S.R Γ A (.head u)) (base : ATyped S.R Γ x A.erase)
    (family : ATyped S.R (extended Γ A x) C (.head v))
    (start : ATyped S.R Γ d (openAt C.erase x.erase (.refl x.erase))) :
    AEqual S.R Γ (ATm.subst (point x (.refl x)) (extend J A x C d)) d
      (openAt C.erase x.erase (.refl x.erase)) := by
  rw [extend_at]
  exact decl.written_beta (RulesSub.refl _) facts good
    (WrittenTransport.based_typed decl facts good carrier base family start base (.reflIntro base))

/-- The family and both terms may depend on the input proof itself.
No agreement is asserted for two independently supplied inputs. -/
theorem agreement_iff (decl : DeclaresEliminator S J u v)
    (facts : FormFacts S.R S.roles) (good : CtxFormed S.R Γ)
    (carrier : ATyped S.R Γ A (.head u)) (base : ATyped S.R Γ x A.erase)
    (family : ATyped S.R (extended Γ A x) C (.head v))
    {l r : ATm H (n+2)}
    (left : ATyped S.R (extended Γ A x) l C.erase)
    (right : ATyped S.R (extended Γ A x) r C.erase) :
    (∃ h, ATyped S.R (extended Γ A x) h (.id C.erase l.erase r.erase)) ↔
      ∃ b, ATyped S.R Γ b (openAt (ATm.id C l r).erase x.erase (.refl x.erase)) := by
  constructor
  · rintro ⟨h, typed⟩
    exact ⟨_, specialize (C := .id C l r) base (.reflIntro base) typed⟩
  · rintro ⟨b, init⟩
    exact ⟨_, extend_typed decl facts good carrier base (.idForm family decl.hv left right) init⟩

/-- Compare two clients indexed by different images of the same proof.
The left value moves along the supplied bridge, in its actual direction.
The resulting comparison is in the right fibre. -/
theorem retarget_iff (decl : DeclaresEliminator S J u v)
    {K : DeclName} {w : H} (bridgeElim : DeclaresEliminator S K w v)
    (facts : FormFacts S.R S.roles) (good : CtxFormed S.R Γ)
    (carrier : ATyped S.R Γ A (.head u)) (base : ATyped S.R Γ x A.erase)
    {D a b e l r : ATm H (n+2)} {F : ATm H (n+3)}
    (indexType : ATyped S.R (extended Γ A x) D (.head w))
    (first : ATyped S.R (extended Γ A x) a D.erase)
    (second : ATyped S.R (extended Γ A x) b D.erase)
    (bridge : ATyped S.R (extended Γ A x) e (.id D.erase a.erase b.erase))
    (family : ATyped S.R (.snoc (extended Γ A x) D.erase) F (.head v))
    (left : ATyped S.R (extended Γ A x) l (ATm.inst0 a F).erase)
    (right : ATyped S.R (extended Γ A x) r (ATm.inst0 b F).erase) :
    let T := ATm.inst0 b F
    let moved := move K D a F l b e
    (∃ h, ATyped S.R (extended Γ A x) h (.id T.erase moved.erase r.erase)) ↔
      ∃ d, ATyped S.R Γ d (openAt (ATm.id T moved r).erase x.erase (.refl x.erase)) := by
  have valid : CtxFormed S.R (extended Γ A x) :=
    .snoc (.snoc good ⟨_, decl.hu, carrier.erase⟩)
      ⟨_, decl.hu, .idForm carrier.erase.weaken decl.hu base.erase.weaken (.var 0)⟩
  have moved := move_typed bridgeElim facts valid indexType first family left second bridge
  exact agreement_iff decl facts good carrier base
    (ATyped.instantiate family second) moved right

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.DependentAgreement
