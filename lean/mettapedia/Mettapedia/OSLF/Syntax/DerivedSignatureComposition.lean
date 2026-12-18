module

public import Mettapedia.OSLF.Syntax.TemplateInterpretation

/-!
# Composition of derived binding signatures

Interpret the first operator's template through the second signature
map. Its formal slots stay in place, including the binding parameters of
each. The composite acts on every caller term by the two successive
actions. The equalities transport along the associativity of list maps.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.DerivedSigMor

open ContextualFamily (signature)

variable {S T U : Signature} {V : Type}

/-- Transport only the declaration of a template's formal parameters. -/
def castSlots {M N : List (MetaArity S)} (h : M = N) {s : S.Srt}
    (x : Term (withMetas S M) [] s) : Term (withMetas S N) [] s := h ▸ x

def castSlotArgs {M N : List (MetaArity S)} (h : M = N) {as : List (MetaArity S)}
    (xs : Args (withMetas S M) as []) : Args (withMetas S N) as [] := h ▸ xs

abbrev ident (S : Signature) := (SigMor.ident S).toDerived

variable (F : DerivedSigMor S T) (G : DerivedSigMor T U)

def comp : DerivedSigMor S U where
  sortMap s := G.sortMap (F.sortMap s)
  template op := castSlots (mapArities_comp F.sortMap G.sortMap (S.arity op))
    (G.mapTemplate (F.template op))

theorem declaration_comp (d : V → MetaArity S) :
    G.mapDeclaration (F.mapDeclaration d) = (F.comp G).mapDeclaration d :=
  funext fun i => mapArity_comp F.sortMap G.sortMap (d i)

theorem declaration_id (d : V → MetaArity S) : (ident S).mapDeclaration d = d := by
  funext i
  exact Prod.ext (mapSorts_id (d i).1) rfl

section Congruence

variable {d e : V → MetaArity S} {Γ : Ctx S}

theorem var_congr (same : d = e) {s : S.Srt} (i : Var Γ s) :
    HEq (Term.var (S := signature S d) i) (Term.var (S := signature S e) i) := by
  subst e
  rfl

theorem nil_congr (same : d = e) :
    HEq (Args.nil (S := signature S d) (Γ := Γ)) (Args.nil (S := signature S e) (Γ := Γ)) := by
  subst e
  rfl

theorem cons_congr (same : d = e) {bs cs : Ctx S} (scope : bs = cs)
    {as ds : List (MetaArity S)} (types : as = ds) {s : S.Srt}
    {x : Term (signature S d) (bs ++ Γ) s} {y : Term (signature S e) (cs ++ Γ) s}
    {xs : Args (signature S d) as Γ} {ys : Args (signature S e) ds Γ}
    (term : HEq x y) (rest : HEq xs ys) :
    HEq (Args.cons (S := signature S d) (bs := bs) x xs)
      (Args.cons (S := signature S e) (bs := cs) y ys) := by
  subst e cs ds
  rw [eq_of_heq term,eq_of_heq rest]

theorem unknown_congr (same : d = e) (i : V)
    {as bs : List (MetaArity S)} (h : as = (d i).1.map fun b => ([],b))
    (k : bs = (e i).1.map fun b => ([],b))
    {xs : Args (signature S d) as Γ} {ys : Args (signature S e) bs Γ}
    (args : HEq xs ys) :
    HEq (Term.op (S := signature S d) (.inr (.mk i))
      (castArgsArity (T := signature S d) h xs))
      (Term.op (S := signature S e) (.inr (.mk i))
        (castArgsArity (T := signature S e) k ys)) := by
  subst e as bs
  rw [eq_of_heq args]

theorem fill_congr (same : d = e) {M N : List (MetaArity S)} (h : M = N)
    {xs : Args (signature S d) M Γ} {ys : Args (signature S e) N Γ}
    (args : HEq xs ys) {s : S.Srt} (t : Term (withMetas S M) [] s) :
    HEq (fill (slots xs) (relabel d t)) (fill (slots ys) (relabel e (castSlots h t))) := by
  subst e N
  rw [eq_of_heq args]
  rfl

theorem mapArgs_cast (G : DerivedSigMor S T) (d : V → MetaArity S) {Δ : Ctx T}
    (μ : VarMap G.sortMap Γ Δ) {as bs : List (MetaArity S)}
    (h : as = bs) (xs : Args (signature S d) as Γ) :
    G.mapArgs d μ (castArgsArity (T := signature S d) h xs) =
      castArgsArity (T := signature T (G.mapDeclaration d))
        (congrArg (mapArities G.sortMap) h) (G.mapArgs d μ xs) := by
  subst bs
  rfl

theorem mapTerm_cast (G : DerivedSigMor S T) (d : V → MetaArity S) {Δ Θ : Ctx T}
    (μ : VarMap G.sortMap Γ Δ) (h : Θ = Δ) {s : S.Srt} (t : Term (signature S d) Γ s) :
    HEq (G.mapTerm d (fun s i => castVarCtx h.symm (μ s i)) t) (G.mapTerm d μ t) := by
  subst Θ
  rfl

end Congruence

variable (d : V → MetaArity S)

mutual
/-- Composing the templates implements sequential interpretation of an
arbitrary open term. The order and number of caller unknowns are unchanged. -/
theorem mapTerm_comp :
    ∀ {Γ : Ctx S} {Δ : Ctx T} {Θ : Ctx U} (ν : VarMap F.sortMap Γ Δ)
      (μ : VarMap G.sortMap Δ Θ) {s : S.Srt} (t : Term (signature S d) Γ s),
      HEq (G.mapTerm (F.mapDeclaration d) μ (F.mapTerm d ν t))
        ((F.comp G).mapTerm d (fun s i => μ (F.sortMap s) (ν s i)) t)
  | _,_,_,ν,μ,_,.var i => var_congr (F.declaration_comp G d) (μ _ (ν _ i))
  | _,_,_,ν,μ,_,.op (.inl op) xs => by
    simp only [mapTerm]
    rw [G.mapTerm_fill]
    exact fill_congr (F.declaration_comp G d)
      (mapArities_comp F.sortMap G.sortMap (S.arity op))
      (mapArgs_comp ν μ xs) (G.mapTemplate (F.template op))
  | _,_,_,ν,μ,_,.op (.inr (.mk i)) xs => by
    simp only [mapTerm]
    rw [mapArgs_cast,castArgsArity_trans]
    exact unknown_congr (F.declaration_comp G d) i _ _ (mapArgs_comp ν μ xs)

theorem mapArgs_comp :
    ∀ {Γ : Ctx S} {Δ : Ctx T} {Θ : Ctx U} (ν : VarMap F.sortMap Γ Δ)
      (μ : VarMap G.sortMap Δ Θ) {as : List (MetaArity S)} (xs : Args (signature S d) as Γ),
      HEq (G.mapArgs (F.mapDeclaration d) μ (F.mapArgs d ν xs))
        ((F.comp G).mapArgs d (fun s i => μ (F.sortMap s) (ν s i)) xs)
  | _,_,_,_,_,_,.nil => nil_congr (F.declaration_comp G d)
  | _,_,Θ,ν,μ,_,.cons (bs := bs) x xs => by
    refine cons_congr (F.declaration_comp G d)
      (mapSorts_comp F.sortMap G.sortMap bs) (mapArities_comp F.sortMap G.sortMap _) ?_
      (mapArgs_comp ν μ xs)
    refine (mapTerm_comp (liftVarMap F.sortMap ν bs)
      (liftVarMap G.sortMap μ (bs.map F.sortMap)) x).trans ?_
    rw [funext fun s => funext fun i => liftVarMap_comp F.sortMap G.sortMap ν μ bs s i]
    exact mapTerm_cast (F.comp G) d
      (liftVarMap (F.comp G).sortMap (fun s i => μ _ (ν s i)) bs)
      (congrArg (fun l => l ++ Θ) (mapSorts_comp F.sortMap G.sortMap bs)) x
end

#print axioms mapTerm_comp
#print axioms mapArgs_comp

end Mettapedia.OSLF.Binding.DerivedSigMor
