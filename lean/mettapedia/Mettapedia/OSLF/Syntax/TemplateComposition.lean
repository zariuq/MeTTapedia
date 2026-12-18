module

public import Mettapedia.OSLF.Syntax.DerivedSignatureCategory

/-!
# Composition of argument templates

A judgment interpretation may omit, repeat, reorder or bind an input
argument. Applying the next interpretation substitutes these choices
at every formal argument of the next head.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.DerivedSigMor

open ContextualFamily (signature OpenAssignment)
open ContextualFamily.OpenAssignment (actArgs)

variable {S T U : Signature} {V : Type} {d : V → MetaArity S}

/-- Bind the outputs of the first tuple to the second tuple's formal slots. -/
def plug {M N P : List (MetaArity S)} (first : Args (withMetas S M) N [])
    (second : Args (withMetas S N) P []) : Args (withMetas S M) P [] :=
  (Positions.original M).abstractArgs
    (fillArgs (slots (probeArgs first)) (relabelArgs M.get second))

theorem fill_plug {M N P : List (MetaArity S)} {Γ : Ctx S}
    (xs : Args (signature S d) M Γ) (first : Args (withMetas S M) N [])
    (second : Args (withMetas S N) P []) :
    fillArgs (slots xs) (relabelArgs d (plug first second)) =
      fillArgs (slots (fillArgs (slots xs) (relabelArgs d first))) (relabelArgs d second) := by
  let a := (Positions.original M).values (slots xs)
  unfold plug
  refine ((Positions.original M).readArgs (slots xs) (fun _ i => .var i) emptySub
    (fillArgs (slots (probeArgs first)) (relabelArgs M.get second))).trans ?_
  rw [OpenAssignment.act_fillArgs,Positions.read_probeArgs (slots xs) first]
  exact congrArg (fun vals => fillArgs vals (relabelArgs d second))
    (funext fun i => OpenAssignment.slot a (fun _ i => .var i) emptySub (probeArgs first) i)

variable (F : DerivedSigMor S T) (G : DerivedSigMor T U)

/-- The composite tuple has exactly the input positions of the
source, with their parameters sent through both sort maps. -/
def composeArgs {M : List (MetaArity S)} {N : List (MetaArity T)} {P : List (MetaArity U)}
    (first : Args (withMetas T (mapArities F.sortMap M)) N [])
    (second : Args (withMetas U (mapArities G.sortMap N)) P []) :
    Args (withMetas U (mapArities (F.comp G).sortMap M)) P [] :=
  castSlotArgs (mapArities_comp F.sortMap G.sortMap M)
    (plug (G.mapTemplates first) second)

def identityArgs (S : Signature) (M : List (MetaArity S)) :
    Args (withMetas S (mapArities (ident S).sortMap M)) M [] :=
  castArgsArity (T := withMetas S (mapArities (ident S).sortMap M))
    (mapArities_id M) (genericArgs _)

private theorem fillArgs_congr {d e : V → MetaArity S} {Γ : Ctx S} (same : d = e)
    {M N : List (MetaArity S)} (h : M = N)
    {xs : Args (signature S d) M Γ} {ys : Args (signature S e) N Γ}
    (args : HEq xs ys) {P : List (MetaArity S)} (t : Args (withMetas S M) P []) :
    HEq (fillArgs (slots xs) (relabelArgs d t))
      (fillArgs (slots ys) (relabelArgs e (castSlotArgs h t))) := by
  subst e N
  rw [eq_of_heq args]
  rfl

theorem applyArgs_comp {Γ : Ctx S} {Δ : Ctx T} {Θ : Ctx U}
    (ν : VarMap F.sortMap Γ Δ) (μ : VarMap G.sortMap Δ Θ)
    {M : List (MetaArity S)} {N : List (MetaArity T)} {P : List (MetaArity U)}
    (xs : Args (signature S d) M Γ)
    (first : Args (withMetas T (mapArities F.sortMap M)) N [])
    (second : Args (withMetas U (mapArities G.sortMap N)) P []) :
    HEq (G.applyArgs (F.mapDeclaration d) μ (F.applyArgs d ν xs first) second)
      ((F.comp G).applyArgs d (fun s i => μ (F.sortMap s) (ν s i)) xs
        (F.composeArgs G first second)) := by
  unfold applyArgs
  rw [G.mapArgs_fillArgs,← fill_plug (G.mapArgs (F.mapDeclaration d) μ (F.mapArgs d ν xs))
    (G.mapTemplates first) second]
  exact fillArgs_congr (F.declaration_comp G d) (mapArities_comp F.sortMap G.sortMap M)
    (F.mapArgs_comp G d ν μ xs) (plug (G.mapTemplates first) second)

private theorem cast_heq {Γ : Ctx S} {as bs : List (MetaArity S)}
    (h : as = bs) (xs : Args S as Γ) :
    HEq (castArgsArity (T := S) h xs) xs := by
  subst bs
  rfl

theorem applyArgs_ident {Γ : Ctx S} {M : List (MetaArity S)} (xs : Args (signature S d) M Γ) :
    HEq ((ident S).applyArgs d (fun _ i => i) xs (identityArgs S M)) xs := by
  have eq := mapArgs_ident d (fun _ i => i) xs
  rw [renameArgs_id] at eq
  unfold identityArgs
  rw [applyArgs_genericArgs]
  exact (cast_heq (S := signature S ((ident S).mapDeclaration d))
    (mapArities_id M) _).trans eq

theorem mapVar_twice {A B C : Type} (f : A → B) (g : B → C) :
    ∀ {Γ : List A} (s : A) (v : Var Γ s),
      mapVar g _ (mapVar f s v) =
        castVarCtx (mapSorts_comp f g Γ).symm (mapVar (fun a => g (f a)) s v)
  | _::bs,_,.zero => (castVarCtx_zero (mapSorts_comp f g bs).symm).symm
  | _::bs,s,.succ x =>
    (congrArg Var.succ (mapVar_twice f g s x)).trans
      (castVarCtx_succ (mapSorts_comp f g bs).symm _).symm

theorem mapVar_ident {A : Type} :
    ∀ {Γ : List A} (s : A) (v : Var Γ s),
      mapVar (fun a => a) s v = castVarCtx (mapSorts_id Γ).symm v
  | _::bs,_,.zero => (castVarCtx_zero (mapSorts_id bs).symm).symm
  | _::bs,s,.succ x =>
    (congrArg Var.succ (mapVar_ident s x)).trans (castVarCtx_succ (mapSorts_id bs).symm _).symm

theorem applyArgs_cast {Γ : Ctx S} {Δ Θ : Ctx T}
    (ν : VarMap F.sortMap Γ Δ) (h : Θ = Δ)
    {M : List (MetaArity S)} {N : List (MetaArity T)} (xs : Args (signature S d) M Γ)
    (ports : Args (withMetas T (mapArities F.sortMap M)) N []) :
    HEq (F.applyArgs d (fun s i => castVarCtx h.symm (ν s i)) xs ports)
      (F.applyArgs d ν xs ports) := by
  subst Θ
  rfl

#print axioms applyArgs_comp
#print axioms applyArgs_ident

end Mettapedia.OSLF.Binding.DerivedSigMor
