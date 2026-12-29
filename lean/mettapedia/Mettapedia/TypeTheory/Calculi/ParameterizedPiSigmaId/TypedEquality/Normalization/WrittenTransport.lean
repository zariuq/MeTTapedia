module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.WrittenSubstitution
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.ExplicitTransport
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenEliminator

/-!
# An explicit change of argument and dependent result

An open adapter maps both endpoints of an identity. Its action on the
path fills one slot of a client. The client can depend on that slot
in the written term, in its type, and under additional binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.WrittenTransport

open Mettapedia.TypeTheory.UniverseLevel

variable {H L : Type} [LevelOrder L] {S : Setting H L} {n m : Nat}
  {Γ : Ctx H n} {J : DeclName} {u v : H}
  {A B x y p : ATm H n} {f : ATm H (n+1)}

def family (B x : ATm H n) (f : ATm H (n+1)) : ATm H (n+2) :=
  .id (ATm.rename wk (ATm.rename wk B))
    (ATm.rename wk (ATm.rename wk (ATm.inst0 x f))) (ATm.rename wk f)

def image (J : DeclName) (A B : ATm H n) (f : ATm H (n+1)) (x y p : ATm H n) : ATm H n :=
  writtenJ J A x (.lamBare (.lamBare (family B x f))) (.refl (ATm.inst0 x f)) y p

theorem erase_family (B x : ATm H n) (f : ATm H (n+1)) :
    (family B x f).erase = ExplicitTransport.imageFamily B.erase x.erase f.erase := by
  simp only [family, ATm.erase, ATm.erase_rename, ATm.erase_inst0, ExplicitTransport.imageFamily]

theorem erase_image (J : DeclName) (A B : ATm H n) (f : ATm H (n+1)) (x y p : ATm H n) :
    (image J A B f x y p).erase =
      ExplicitTransport.image J A.erase B.erase f.erase x.erase y.erase p.erase := by
  simp only [image, writtenJ, ATm.erase, erase_family, ATm.erase_inst0]
  rfl

theorem image_subst (J : DeclName) (A B : ATm H n) (f : ATm H (n+1))
    (x y p : ATm H n) (σ : ATm.ASub H n m) :
    ATm.subst σ (image J A B f x y p) =
      image J (ATm.subst σ A) (ATm.subst σ B) (ATm.subst (ATm.liftSub σ) f)
        (ATm.subst σ x) (ATm.subst σ y) (ATm.subst σ p) := by
  simp only [image, writtenJ, family, ATm.subst, ATm.subst_inst0, ATm.subst_liftSub_wk]

open PathAction (paths openAt)

/-- A checked family in two more slots supplies a bare motive and
both conversions needed at the method and result. -/
theorem based_typed (decl : DeclaresEliminator S J u v)
    (facts : FormFacts S.R S.roles) (good : CtxFormed S.R Γ)
    (carrier : ATyped S.R Γ A (.head u)) (base : ATyped S.R Γ x A.erase)
    {C : ATm H (n+2)} {d : ATm H n}
    (motive : ATyped S.R (.snoc (.snoc Γ A.erase) (paths A.erase x.erase)) C (.head v))
    (start : ATyped S.R Γ d (openAt C.erase x.erase (.refl x.erase)))
    (endpoint : ATyped S.R Γ y A.erase) (path : ATyped S.R Γ p (.id A.erase x.erase y.erase)) :
    ATyped S.R Γ (writtenJ J A x (.lamBare (.lamBare C)) d y p)
      (openAt C.erase y.erase p.erase) := by
  obtain ⟨fn, applyMotive⟩ :=
    PathAction.motive_at decl carrier.erase base.erase motive.erase
  have pi := Typed.isType (S := S) fn good
  obtain ⟨k, hk, inner⟩ := (IsType.pi_parts pi).2
  obtain ⟨l, hl, outer⟩ := pi
  refine (decl.written_iff (RulesSub.refl _) facts good).mpr
    ⟨carrier, base, .lamBare outer hl (.lamBare inner hk motive), ?_, endpoint, path, ?_⟩
  · exact .conv start (.symm (applyMotive _ _ base.erase (.reflIntro base.erase))) decl.hv
  · exact .conv (applyMotive _ _ endpoint.erase path.erase) decl.hv (.refl _)

theorem under_map (map : ATyped S.R (.snoc Γ A.erase) f (rename wk B.erase))
    (base : ATyped S.R Γ x A.erase) : ATyped S.R Γ (ATm.inst0 x f) B.erase := by
  have mapped := ATyped.instantiate map base
  rwa [inst0_rename_wk] at mapped

def mappedId (B : ATm H n) (f : ATm H (n+1)) (x y : ATm H n) : ATm H n :=
  .id B (ATm.inst0 x f) (ATm.inst0 y f)

/-- A single adapter acts on the entire judgment. Its source domain,
both endpoint terms, and the proof can all be open. -/
theorem image_typed (decl : DeclaresEliminator S J u v)
    (facts : FormFacts S.R S.roles) (good : CtxFormed S.R Γ)
    (source : ATyped S.R Γ A (.head u)) (dest : ATyped S.R Γ B (.head v))
    (map : ATyped S.R (.snoc Γ A.erase) f (rename wk B.erase))
    (a : ATyped S.R Γ x A.erase) (b : ATyped S.R Γ y A.erase)
    (path : ATyped S.R Γ p (.id A.erase x.erase y.erase)) :
    ATyped S.R Γ (mappedId B f x y) (.head v) ∧
    ATyped S.R Γ (image J A B f x y p) (mappedId B f x y).erase := by
  have left := under_map (A := A) (B := B) map a
  refine ⟨.idForm dest decl.hv left (under_map (A := A) (B := B) map b), ?_⟩
  have motive : ATyped S.R (.snoc (.snoc Γ A.erase) (paths A.erase x.erase))
      (family B x f) (.head v) := by
    unfold family
    apply ATyped.idForm dest.weaken.weaken decl.hv
    · simp only [ATm.erase_rename]
      exact left.weaken.weaken
    · simp only [ATm.erase_rename]
      exact map.weaken
  have start : ATyped S.R Γ (.refl (ATm.inst0 x f))
      (openAt (family B x f).erase x.erase (.refl x.erase)) := by
    rw [erase_family, ExplicitTransport.image_open, ← ATm.erase_inst0]
    exact .reflIntro left
  have result := based_typed decl facts good source a motive start b path
  rw [erase_family, ExplicitTransport.image_open] at result
  simpa only [mappedId, ATm.erase, ATm.erase_inst0, image] using result

/-- A supplied proof is allowed to occur in either component of
the client. This includes occurrences in domains under binders. -/
structure Client (H : Type) (n : Nat) where
  value : ATm H (n+1)
  type : ATm H (n+1)

def Client.fill (c : Client H n) (q : ATm H n) : ATm H n × ATm H n :=
  (ATm.inst0 q c.value, ATm.inst0 q c.type)

def Client.reindex (c : Client H n) (σ : ATm.ASub H n m) : Client H m :=
  ⟨ATm.subst (ATm.liftSub σ) c.value, ATm.subst (ATm.liftSub σ) c.type⟩

theorem fill_image_subst (c : Client H n) (J : DeclName)
    (A B : ATm H n) (f : ATm H (n+1)) (x y p : ATm H n) (σ : ATm.ASub H n m) :
    Prod.map (ATm.subst σ) (ATm.subst σ) (c.fill (image J A B f x y p)) =
      (c.reindex σ).fill (image J (ATm.subst σ A) (ATm.subst σ B)
        (ATm.subst (ATm.liftSub σ) f) (ATm.subst σ x) (ATm.subst σ y) (ATm.subst σ p)) := by
  simp only [Client.fill, Client.reindex, Prod.map, ATm.subst_inst0, image_subst]

variable {D : Tm H n} {q : ATm H n} {w : H}

theorem Client.fill_typed {c : Client H n} (arg : ATyped S.R Γ q D)
    (form : ATyped S.R (.snoc Γ D) c.type (.head w))
    (use : ATyped S.R (.snoc Γ D) c.value c.type.erase) :
    ATyped S.R Γ (c.fill q).2 (.head w) ∧
    ATyped S.R Γ (c.fill q).1 (c.fill q).2.erase := by
  refine ⟨ATyped.instantiate form arg, ?_⟩
  simp only [Client.fill, ATm.erase_inst0]
  exact ATyped.instantiate use arg

theorem fill_image_typed (decl : DeclaresEliminator S J u v)
    (facts : FormFacts S.R S.roles) (good : CtxFormed S.R Γ)
    (source : ATyped S.R Γ A (.head u)) (dest : ATyped S.R Γ B (.head v))
    (map : ATyped S.R (.snoc Γ A.erase) f (rename wk B.erase))
    (a : ATyped S.R Γ x A.erase) (b : ATyped S.R Γ y A.erase)
    (path : ATyped S.R Γ p (.id A.erase x.erase y.erase))
    {c : Client H n}
    (form : ATyped S.R (.snoc Γ (mappedId B f x y).erase) c.type (.head w))
    (use : ATyped S.R (.snoc Γ (mappedId B f x y).erase) c.value c.type.erase) :
    let out := c.fill (image J A B f x y p)
    ATyped S.R Γ out.2 (.head w) ∧ ATyped S.R Γ out.1 out.2.erase :=
  Client.fill_typed (S := S) (c := c) (image_typed decl facts good source dest map a b path).2 form use

/-- Every checked client accepts a raw argument iff the argument
itself has the required type. The test in the reverse direction
observes the actual witness, not merely its endpoints. -/
theorem fill_all_iff (domain : ATyped S.R Γ B (.head v)) :
    (∀ (c : Client H n) {k}, ATyped S.R (.snoc Γ B.erase) c.type (.head k) →
      ATyped S.R (.snoc Γ B.erase) c.value c.type.erase →
      ATyped S.R Γ (c.fill q).2 (.head k) ∧
        ATyped S.R Γ (c.fill q).1 (c.fill q).2.erase) ↔
      ATyped S.R Γ q B.erase := by
  constructor
  · intro h
    let probe : Client H n := ⟨.var 0, ATm.rename wk B⟩
    have read : ATyped S.R (.snoc Γ B.erase) probe.value probe.type.erase := by
      change ATyped S.R _ (.var 0) (ATm.rename wk B).erase
      rw [ATm.erase_rename]
      exact .var 0
    have out := (h probe domain.weaken read).2
    simp only [probe, Client.fill, ATm.inst0_rename_wk] at out
    exact out
  · intro h c k form use
    exact Client.fill_typed (S := S) (c := c) h form use

/-- A proof variable can pass through every destination client unchanged
only in the invariant case. An inclusion alone cannot supply this test. -/
theorem reuse_all_iff (facts : FormFacts S.R S.roles) (good : CtxFormed S.R Γ)
    {i : Fin n} {C a b : Tm H n} {z t : ATm H n}
    (entry : Γ.lookup i = .id C a b)
    (target : ATyped S.R Γ (.id B z t) (.head v)) :
    (∀ (c : Client H n) {k}, ATyped S.R (.snoc Γ (.id B.erase z.erase t.erase)) c.type (.head k) →
      ATyped S.R (.snoc Γ (.id B.erase z.erase t.erase)) c.value c.type.erase →
      ATyped S.R Γ (c.fill (.var i)).2 (.head k) ∧
        ATyped S.R Γ (c.fill (.var i)).1 (c.fill (.var i)).2.erase) ↔
      TypeEq S.R Γ C B.erase ∧ Equal S.R Γ a z.erase C ∧ Equal S.R Γ b t.erase C := by
  refine (fill_all_iff (S := S) (q := .var i) target).trans ?_
  exact Iff.trans ⟨fun h => h.erase, fun h => ATyped.ofTyped h⟩
    (PathAction.reuse_iff facts good entry)

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.WrittenTransport
