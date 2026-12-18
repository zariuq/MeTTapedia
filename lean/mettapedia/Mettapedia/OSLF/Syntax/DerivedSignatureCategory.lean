module

public import Mettapedia.OSLF.Syntax.DerivedSignatureAction
public import Mathlib.CategoryTheory.Category.Basic

/-!
# Binding signatures and derived interpretations form a category

These are laws of the templates themselves, proved by testing their
actions on the fully applied generators of the source. They hold for
non-injective maps of sorts and for operations interpreted by terms
of arbitrary depth.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.DerivedSigMor

open ContextualFamily (signature)

variable {S T U Z : Signature} {V : Type} (d : V → MetaArity S)

private theorem operator_congr {Γ : Ctx S} {d e : V → MetaArity S}
    (same : d = e) {s : S.Srt} (op : S.Op s)
    {as : List (MetaArity S)} (types : as = S.arity op)
    {xs : Args (signature S d) as Γ} {ys : Args (signature S e) (S.arity op) Γ}
    (args : HEq xs ys) :
    HEq (Term.op (S := signature S d) (.inl op) (castArgsArity (T := signature S d) types xs))
      (Term.op (S := signature S e) (.inl op) ys) := by
  subst e as
  rw [eq_of_heq args]
  rfl

private theorem rename_cast {Γ Δ Θ : Ctx S} (ρ : Ren S Γ Δ)
    (h : Θ = Δ) {s : S.Srt} (x : Term (signature S d) Γ s) :
    HEq (rename (S := signature S d) (fun s i => castVarCtx h.symm (ρ s i)) x)
      (rename (S := signature S d) ρ x) := by
  subst Θ
  rfl

mutual
/-- With identity templates only the chosen variable renaming remains. -/
theorem mapTerm_ident :
    ∀ {Γ Δ : Ctx S} (ρ : Ren S Γ Δ) {s : S.Srt} (x : Term (signature S d) Γ s),
      HEq ((ident S).mapTerm d ρ x) (rename (S := signature S d) ρ x)
  | _,_,ρ,_,.var i => var_congr (declaration_id d) (ρ _ i)
  | _,_,ρ,_,.op (.inl op) xs => by
    rw [(SigMor.ident S).mapTerm_toDerived]
    exact operator_congr (declaration_id d) op (mapArities_id (S.arity op)) (mapArgs_ident ρ xs)
  | _,_,ρ,_,.op (.inr (.mk i)) xs =>
    unknown_congr (declaration_id d) i (mapFlatArity (fun s => s) (d i).1) rfl (mapArgs_ident ρ xs)

theorem mapArgs_ident :
    ∀ {Γ Δ : Ctx S} (ρ : Ren S Γ Δ) {as : List (MetaArity S)} (xs : Args (signature S d) as Γ),
      HEq ((ident S).mapArgs d ρ xs) (renameArgs (S := signature S d) ρ xs)
  | _,_,_,_,.nil => nil_congr (declaration_id d)
  | _,Δ,ρ,_,.cons (bs := bs) x xs => by
    refine cons_congr (declaration_id d) (mapSorts_id bs) (mapArities_id _) ?_ (mapArgs_ident ρ xs)
    refine (mapTerm_ident (liftVarMap (fun x => x) ρ bs) x).trans ?_
    rw [funext fun s => funext fun i => liftVarMap_ident ρ bs s i]
    exact rename_cast d (liftRen ρ bs) (congrArg (fun l => l ++ Δ) (mapSorts_id bs)) x
end

variable (F : DerivedSigMor S T) (G : DerivedSigMor T U) (H : DerivedSigMor U Z)

theorem mapTerm_heq {d e : V → MetaArity S} (h : d = e)
    {Γ : Ctx S} {Δ : Ctx T} (ρ : VarMap F.sortMap Γ Δ) {s : S.Srt}
    {x : Term (signature S d) Γ s} {y : Term (signature S e) Γ s} (eq : HEq x y) :
    HEq (F.mapTerm d ρ x) (F.mapTerm e ρ y) := by
  subst e
  rw [eq_of_heq eq]

abbrev closed {S T : Signature} (F : DerivedSigMor S T) :
    VarMap F.sortMap [] [] := mapVar F.sortMap

theorem closed_unique {f : S.Srt → T.Srt} (ρ σ : VarMap f [] []) : ρ = σ :=
  funext fun _ => funext fun i => nomatch i

theorem closed_comp {s : S.Srt} (x : Term (signature S d) [] s) :
    HEq (G.mapTerm (F.mapDeclaration d) G.closed (F.mapTerm d F.closed x))
      ((F.comp G).mapTerm d (F.comp G).closed x) := by
  refine (F.mapTerm_comp G d F.closed G.closed x).trans ?_
  rw [closed_unique (f := (F.comp G).sortMap)
    (fun s i => G.closed (F.sortMap s) (F.closed s i)) (F.comp G).closed]

theorem closed_id {s : S.Srt} (x : Term (signature S d) [] s) :
    HEq ((ident S).mapTerm d (ident S).closed x) x := by
  have eq := mapTerm_ident d (fun _ i => i) x
  rw [rename_id] at eq
  rw [closed_unique (f := (ident S).sortMap) (ident S).closed (fun _ i => i)]
  exact eq

theorem ident_comp : (ident S).comp F = F := by
  refine ext_action (F := (ident S).comp F) (G := F) rfl ?_
  intro s op
  exact (closed_comp _ (ident S) F (form op)).symm.trans
    (F.mapTerm_heq (declaration_id _) F.closed (closed_id _ (form op)))

theorem comp_ident : F.comp (ident T) = F := by
  refine ext_action (F := F.comp (ident T)) (G := F) rfl ?_
  intro s op
  exact (closed_comp _ F (ident T) (form op)).symm.trans
    (closed_id _ (F.mapTerm _ F.closed (form op)))

theorem comp_assoc : (F.comp G).comp H = F.comp (G.comp H) := by
  refine ext_action (F := (F.comp G).comp H) (G := F.comp (G.comp H)) rfl ?_
  intro s op
  have first := closed_comp _ F G (form op)
  have both := H.mapTerm_heq (F.declaration_comp G _) H.closed first
  exact (closed_comp _ (F.comp G) H (form op)).symm.trans <| both.symm.trans <|
    (closed_comp _ G H (F.mapTerm _ F.closed (form op))).trans
      (closed_comp _ F (G.comp H) (form op))

/-- Scoped so that a user of strict signature maps can choose a
different category structure on the same collection of objects. -/
scoped instance : _root_.CategoryTheory.Category.{0} Signature where
  Hom := DerivedSigMor
  id := ident
  comp := comp
  id_comp := ident_comp
  comp_id := comp_ident
  assoc := comp_assoc

#print axioms ident_comp
#print axioms comp_ident
#print axioms comp_assoc

end Mettapedia.OSLF.Binding.DerivedSigMor
