module

public import Mettapedia.OSLF.Syntax.TemplateComposition
public import Mettapedia.OSLF.Syntax.ContextualFamilyComposition

/-!
# Changing a signature and assigning contextual unknowns together

Changing the language transports the parameters of an unknown. Its image
can then be any expression over the target family at precisely those
parameters. Composites interpret the first images before substituting
the second. The image of each generator recovers its assignment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.DerivedSigMor

open ContextualFamily (signature Assignment instantiate_identity
  instantiate_generator generator selfArgs)

variable {S T U : Signature} {V W X : Type}
  {d : V → MetaArity S} {e : W → MetaArity T} {l : X → MetaArity U}

def transfer {d d' : V → MetaArity S} {e : W → MetaArity S}
    (eq : d = d') (σ : Assignment d e) : Assignment d' e := eq ▸ σ

theorem transfer_heq {d d' : V → MetaArity S} {e : W → MetaArity S}
    (eq : d = d') (σ : Assignment d e) : HEq σ (transfer eq σ) := by
  subst d'
  rfl

theorem instantiate_heq {d d' : V → MetaArity S} {e : W → MetaArity S}
    {Γ Δ : Ctx S} {s : S.Srt}
    (eq : d = d') (ctx : Γ = Δ) (σ : Assignment d e)
    {x : Term (signature S d) Γ s} {y : Term (signature S d') Δ s} (same : HEq x y) :
    HEq (ContextualFamily.instantiate σ x) (ContextualFamily.instantiate (transfer eq σ) y) := by
  subst d' Δ
  rw [eq_of_heq same]
  rfl

def identityAssignment (d : V → MetaArity S) : Assignment ((ident S).mapDeclaration d) d :=
  transfer (declaration_id d).symm (generator d)

variable (F : DerivedSigMor S T) (G : DerivedSigMor T U)

def image (σ : Assignment (F.mapDeclaration d) e)
    {Γ : Ctx S} {s : S.Srt} (x : Term (signature S d) Γ s) :
    Term (signature T e) (Γ.map F.sortMap) (F.sortMap s) :=
  ContextualFamily.instantiate σ (F.mapTerm d (mapVar F.sortMap) x)

def composeAssignment (σ : Assignment (F.mapDeclaration d) e)
    (τ : Assignment (G.mapDeclaration e) l) : Assignment ((F.comp G).mapDeclaration d) l :=
  transfer (F.declaration_comp G d) (Assignment.compose τ (G.mapAssignment σ))

theorem image_congr (σ : Assignment (F.mapDeclaration d) e)
    {Γ Δ : Ctx S} (ctx : Γ = Δ) {s : S.Srt}
    {x : Term (signature S d) Γ s} {y : Term (signature S d) Δ s} (same : HEq x y) :
    HEq (F.image σ x) (F.image σ y) := by
  subst Δ
  rw [eq_of_heq same]

theorem image_identity {Γ : Ctx S} {s : S.Srt} (x : Term (signature S d) Γ s) :
    HEq ((ident S).image (identityAssignment d) x) x := by
  unfold image identityAssignment
  have act : HEq x ((ident S).mapTerm d (mapVar (ident S).sortMap) x) := by
    have same := mapTerm_ident d (fun _ i => i) x
    rw [rename_id] at same
    rw [funext fun s => funext fun v => mapVar_ident (Γ := Γ) s v]
    exact same.symm.trans ((ident S).mapTerm_cast d (fun _ i => i) (mapSorts_id Γ) x).symm
  have eq := instantiate_heq (declaration_id d).symm (mapSorts_id Γ).symm (generator d) act
  rw [instantiate_identity] at eq
  exact eq.symm

theorem image_comp (σ : Assignment (F.mapDeclaration d) e)
    (τ : Assignment (G.mapDeclaration e) l) {Γ : Ctx S} {s : S.Srt}
    (x : Term (signature S d) Γ s) :
    HEq (G.image τ (F.image σ x)) ((F.comp G).image (F.composeAssignment G σ τ) x) := by
  unfold image composeAssignment
  rw [← G.instantiate_mapTerm, ContextualFamily.instantiate_comp]
  refine instantiate_heq (F.declaration_comp G d) (mapSorts_comp F.sortMap G.sortMap Γ)
    (Assignment.compose τ (G.mapAssignment σ)) ?_
  refine (F.mapTerm_comp G d (mapVar F.sortMap) (mapVar G.sortMap) x).trans ?_
  rw [funext fun s => funext fun v => mapVar_twice F.sortMap G.sortMap (Γ := Γ) s v]
  exact (F.comp G).mapTerm_cast d (mapVar (F.comp G).sortMap)
    (mapSorts_comp F.sortMap G.sortMap Γ) x

theorem map_selfArgs :
    ∀ bs : Ctx S,
    castArgsArity (T := signature T (F.mapDeclaration d)) (mapFlatArity F.sortMap bs)
      (F.mapArgs d (mapVar F.sortMap) (selfArgs (T := signature S d) bs)) =
      selfArgs (T := signature T (F.mapDeclaration d)) (bs.map F.sortMap)
  | [] => rfl
  | b::bs => by
    rw [selfArgs,F.mapArgs_flat_cons]
    refine congrArg (Args.cons (S := signature T (F.mapDeclaration d)) (bs := [])
      (Γ := F.sortMap b :: bs.map F.sortMap) (.var .zero)) ?_
    have ih := congrArg (renameArgs (S := signature T (F.mapDeclaration d))
      (fun _ x => Var.succ (t := F.sortMap b) x)) (map_selfArgs bs)
    rw [F.mapArgs_rename]
    rw [renameArgs_castArgsArity,F.renameArgs_mapArgs] at ih
    exact ih

theorem image_generator (σ : Assignment (F.mapDeclaration d) e) (i : V) :
    F.image σ (generator d i) = σ i := by
  have same : F.mapTerm d (mapVar F.sortMap) (generator d i) =
      generator (F.mapDeclaration d) i := by
    simp only [generator,mapTerm]
    rw [map_selfArgs]
  exact (congrArg (ContextualFamily.instantiate σ) same).trans (instantiate_generator σ i)

#print axioms image_identity
#print axioms image_comp
#print axioms image_generator

end Mettapedia.OSLF.Binding.DerivedSigMor
