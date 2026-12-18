module

public import Mettapedia.GSLT.LanguageDef.TheoryGraphProofTransport
public import Mettapedia.GSLT.Dynamics.LiveRoutes

/-!
# Revisable carriers of proofs between logics

Translation of a theorem is not a permission to issue a translated proof.
Each carrier may depend on different declarations and grants. A route
continues to have its mathematical meaning when it can no longer be used.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.TheoryGraphProofTransport

open _root_.CategoryTheory
open Mettapedia.Logic.Consequence
open Mettapedia.GSLT.LanguageDef.TheoryGraph
open Mettapedia.GSLT.Dynamics.SupportProfiles
open Mettapedia.Logic.TheoryModel.LiveSupports

universe u v w

variable {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
  {X : PiInstitution.{u,v,w} A} {Y : PiInstitution.{u,v,w} B} {Z : PiInstitution.{u,v,w} C}
  {F : PiInstitution.ProofCalculus X} {G : PiInstitution.ProofCalculus Y}
  {H : PiInstitution.ProofCalculus Z}
  {ρ : PiInstitution.Comorphism X Y} {σ : PiInstitution.Comorphism Y Z}
  {P : Type} [DecidableEq P]

/-- Link permissions may depend on the source theory and the actual
certificate. The same sentence can carry distinct resource needs. -/
structure Permit (ρ : PiInstitution.Comorphism X Y)
    (F : PiInstitution.ProofCalculus X) (G : PiInstitution.ProofCalculus Y) (P : Type) where
  route : CertificateRoute ρ F G
  needs : ∀ t, F.proof.obj t → Finset P

namespace Permit

def thenDo (f : Permit ρ F G P) (g : Permit σ G H P) :
    Permit (PiInstitution.Comorphism.comp ρ σ) F H P where
  route := f.route.comp g.route
  needs t c := f.needs t c ∪ g.needs (directImage ρ t) (f.route.carry.app t c)

/-- Execution is partial in the current world, but its result is a
certificate at the actual direct image, not just a translated sentence. -/
def issue (f : Permit ρ F G P) (w : Finset P) (t : PiInstitution.TheoryObject X)
    (c : F.proof.obj t) : Option (G.proof.obj (directImage ρ t)) :=
  if f.needs t c ⊆ w then some (f.route.carry.app t c) else none

theorem issued_iff (f : Permit ρ F G P) (w : Finset P) (t : PiInstitution.TheoryObject X)
    (c : F.proof.obj t) (d : G.proof.obj (directImage ρ t)) :
    f.issue w t c = some d ↔ f.needs t c ⊆ w ∧ f.route.carry.app t c = d := by
  unfold issue
  split
  · rename_i h
    exact ⟨fun e => ⟨h, Option.some.inj e⟩, fun h => congrArg some h.2⟩
  · simp_all

theorem sequential (f : Permit ρ F G P) (g : Permit σ G H P)
    (w : Finset P) (t : PiInstitution.TheoryObject X) (c : F.proof.obj t) :
    (f.thenDo g).issue w t c =
      ((f.issue w t c).bind (g.issue w (directImage ρ t))).map
        (fun out => eqToHom (congrArg H.proof.obj (directImage_comp ρ σ t).symm) out) := by
  by_cases a : f.needs t c ⊆ w
  · by_cases b : g.needs (directImage ρ t) (f.route.carry.app t c) ⊆ w
    · simp [issue, thenDo, Finset.union_subset_iff, a, b, Option.bind]
      simp only [CertificateRoute.comp, NatTrans.comp_app, Functor.whiskerLeft_app, eqToHom_app]
      rfl
    · simp [issue, thenDo, Finset.union_subset_iff, a, b, Option.bind]
  · simp [issue, thenDo, Finset.union_subset_iff, a, Option.bind]

theorem projects {f : Permit ρ F G P} {w : Finset P} {t : PiInstitution.TheoryObject X}
    {c : F.proof.obj t} {d : G.proof.obj (directImage ρ t)}
    (yes : f.issue w t c = some d) :
    G.projection.app (directImage ρ t) d =
      ρ.mapSentence t.signature (F.projection.app t c) := by
  rw [← ((issued_iff ..).mp yes).2]
  exact f.route.carry_projects t c

/-- The issued proof alone suffices for revalidation after arbitrary
changes of stock iff the required support survives proof transport.
Faithfulness is sufficient, but not necessary. -/
theorem reuse_iff (f : Permit ρ F G P) (t : PiInstitution.TheoryObject X) :
    (∀ w c d, f.route.carry.app t c = f.route.carry.app t d →
      f.issue w t c = f.issue w t d) ↔
    ∀ c d, f.route.carry.app t c = f.route.carry.app t d → f.needs t c = f.needs t d := by
  constructor
  · intro reuse
    have le (c d : F.proof.obj t) (e : f.route.carry.app t c = f.route.carry.app t d) :
        f.needs t c ⊆ f.needs t d := by
      have issued : f.issue (f.needs t d) t c = some (f.route.carry.app t d) := by
        rw [reuse _ _ _ e]
        exact (issued_iff ..).mpr ⟨Finset.Subset.rfl,rfl⟩
      exact ((issued_iff ..).mp issued).1
    exact fun c d e => Finset.Subset.antisymm (le c d e) (le d c e.symm)
  · intro respects w c d e
    unfold issue
    rw [respects c d e, e]

theorem faithful_reuse (f : Permit ρ F G P) (faithful : f.route.Faithful)
    (t : PiInstitution.TheoryObject X) (w : Finset P) (c d : F.proof.obj t)
    (same : f.route.carry.app t c = f.route.carry.app t d) :
    f.issue w t c = f.issue w t d := by
  rw [faithful t same]

variable (X) in
def tagPermission : Permit (PiInstitution.Comorphism.identity X)
    (PiInstitution.ProofCalculus.tagged X) (PiInstitution.ProofCalculus.thin X) Bool where
  route := eraseTags X
  needs _ c := {c.2}

theorem distinct_authority (t : PiInstitution.TheoryObject X)
    (p : X.sentence.obj t.signature) (m : p ∈ t.theory.1) :
    let a : (PiInstitution.ProofCalculus.tagged X).proof.obj t := (⟨p,m⟩,false)
    let b : (PiInstitution.ProofCalculus.tagged X).proof.obj t := (⟨p,m⟩,true)
    let f := tagPermission X
    f.route.carry.app t a = f.route.carry.app t b ∧
    f.issue {false} t a ≠ f.issue {false} t b := by
  refine ⟨rfl, ?_⟩
  intro e
  have wrong := (issued_iff (tagPermission X) {false} t (⟨p,m⟩,true)
    ((eraseTags X).carry.app t (⟨p,m⟩,false))).mp
      (e.symm.trans ((issued_iff ..).mpr ⟨Finset.Subset.rfl,rfl⟩))
  exact Bool.false_ne_true (Finset.mem_singleton.mp (wrong.1 (Finset.mem_singleton_self true))).symm

omit [DecidableEq P] in
/-- Permanence for a *specified target certificate*. Filter by that
certificate before selecting an issuer: existence of some theorem is
not the dependent client's question. -/
theorem permanent {K : Set (Set P)} (joint : JointWithdrawal K)
    (menu : List (Permit ρ F G P)) (t : PiInstitution.TheoryObject X)
    (c : F.proof.obj t) (target : G.proof.obj (directImage ρ t)) :
    (∀ w ∈ K, ∃ f ∈ menu, f.route.carry.app t c = target ∧ (f.needs t c : Set P) ⊆ w) ↔
      ∃ f ∈ menu, ∀ w ∈ K, f.route.carry.app t c = target ∧ (f.needs t c : Set P) ⊆ w := by
  constructor
  · intro test
    let ok := {f : Permit ρ F G P | f ∈ menu ∧ f.route.carry.app t c = target}
    have fin : ok.Finite := menu.finite_toSet.subset fun _ h => h.1
    obtain ⟨f,⟨hf,eq⟩,valid⟩ := finite_selection K joint
      (fun f : Permit ρ F G P => (f.needs t c : Set P)) ok fin (by
        intro w hw
        obtain ⟨f,h,e,r⟩ := test w hw
        exact ⟨f,⟨h,e⟩,r⟩)
    have accepted : ∀ w ∈ K, (f.needs t c : Set P) ⊆ w :=
      (Mettapedia.Logic.TheoryModel.mem_theoryOf.mp valid)
    exact ⟨f,hf,fun w hw => ⟨eq,accepted w hw⟩⟩
  · rintro ⟨f,h,valid⟩ w hw
    exact ⟨f,h,valid w hw⟩

end Permit
end Mettapedia.GSLT.LanguageDef.TheoryGraphProofTransport
