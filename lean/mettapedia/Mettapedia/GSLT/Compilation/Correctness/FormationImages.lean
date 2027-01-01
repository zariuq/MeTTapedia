module

public import Mettapedia.GSLT.Compilation.Correctness.TypedFirings
public import Mettapedia.GSLT.LanguageDef.SchematicPresentationTransport

/-!
# Images of typed inference formations

The formation at one position includes all local dependency telescopes
and the sorts inside every premise, in order. The position map may
identify labels and a single rule may have many formations. The test
compares the two particular choices and preserves the local hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationImages

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.GSLT.LanguageDef
open WellSorted (HasType FreeTypeContext)
open StructuralRenamingSemantics (mapBindings)
open SymbolMapSimulation (lookup_mapBindings)
open SchematicTransport (PresentationMap)
open TypedOccurrences (Formation Assigned CallForm Demand nested compatible Sites)

variable (s : LanguageDefSymbolMap)

abbrev types (Γ : List TypeExpr) := Γ.map (mapTypeExpr s)

def locals (xs : TypedOccurrences.Context) :=
  xs.map (fun x => (x.1,types s x.2.1,mapTypeExpr s x.2.2))

/-- Reindex all latent arguments, using the same operation on types,
terms and local scopes as on the visible endpoints. -/
def carryFillers {src dst : TypedOccurrences.Typing}
    (typed : ∀ Γ x a, src Γ x a → dst (types s Γ) (mapPattern s x) (mapTypeExpr s a))
    {Γ bs xs} (w : TypedOccurrences.Fillers src Γ bs xs) :
    TypedOccurrences.Fillers dst (types s Γ) (mapBindings s bs) (locals s xs) :=
  match w with
  | .nil => .nil
  | .supplied found tail =>
    .supplied (by intro absent; rw [lookup_mapBindings] at absent; exact found (Option.map_eq_none_iff.mp absent))
      (carryFillers typed tail)
  | .missing no value h tail =>
    .missing (by rw [lookup_mapBindings]; exact Option.map_eq_none_iff.mpr no) (mapPattern s value)
      (by have image := typed _ _ _ h; rw [types,List.map_append] at image; exact image)
      (carryFillers typed tail)
termination_by structural w

def demand : Demand → Demand
  | .fresh => .fresh
  | .relation ts => .relation (types s ts)
  | .call Γ a b => .call (types s Γ) (mapTypeExpr s a) (mapTypeExpr s b)
  | .each Γ a d => .each (types s Γ) (mapTypeExpr s a) (demand d)

def formation (a : Formation) : Formation :=
  ⟨mapTypeExpr s a.input,mapTypeExpr s a.output,locals s a.locals,a.premises.map (demand s)⟩

theorem call {Ω p Δ a b} (h : CallForm Ω p Δ a b) :
    CallForm (types s Ω) (mapPremise s p) (types s Δ) (mapTypeExpr s a) (mapTypeExpr s b) := by
  cases h with
  | ordinary _ _ _ _ _ kept => exact .ordinary _ _ _ _ _ (kept.map _)
  | localStep j => simp only [mapPremise,types,List.map_append];exact .localStep _

theorem scopes {Ω Δ n} (h : compatible Ω Δ n) : compatible (types s Ω) (types s Δ) n :=
  ⟨by simpa only [types,List.length_map] using h.1,Or.imp (fun a => a.map _) (fun a => a.map _) h.2⟩

theorem shared (Ω Δ) : types s (nested Ω Δ) = nested (types s Ω) (types s Δ) := by
  simp only [types,nested,List.length_map]
  split <;> rfl

variable {env next : Engine.RelationEnv} {l k : Syntax.LanguageDef.Source}
  (f : PresentationMap env next l k)
  {F : FreeTypeContext} {Γ Ω : List TypeExpr}

theorem values {xs ts} (h : List.Forall₂ (HasType l F (Ω ++ Γ)) xs ts) :
    List.Forall₂ (HasType k (F.map f.symbols) (types f.symbols Ω ++ types f.symbols Γ))
      (xs.map f.term) (types f.symbols ts) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    have head := f.terms.typed a
    rw [List.map_append] at head
    exact .cons head ih

theorem assigned {xs before} (h : Assigned l F Γ xs before) :
    Assigned k (F.map f.symbols) (types f.symbols Γ) (locals f.symbols xs)
      (mapBindings f.symbols before) := by
  intro x Δ a m t eq
  obtain ⟨⟨y,δ,c⟩,inside,e⟩ := List.mem_map.mp m
  cases e
  rw [lookup_mapBindings] at eq
  obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp eq
  have yes := f.terms.typed (h y δ c inside v read)
  rw [List.map_append] at yes
  exact yes

variable (S : Sites l) (T : Sites k)

def aligned (i : S.Site) (j : T.Site) :=
  (T.index j).val = f.rules.index (S.index i).val ∧
  T.formation j = formation f.symbols (S.formation i) ∧
  T.rule j = mapRewriteRule f.symbols (S.rule i)

def pairs (xs : List S.Site) (ys : List T.Site) :=
  decide (xs.length = ys.length) && (xs.zip ys).all fun p =>
    decide ((T.index p.2).val = f.rules.index (S.index p.1).val) &&
      (decide (T.formation p.2 = formation f.symbols (S.formation p.1)) &&
       decide (T.rule p.2 = mapRewriteRule f.symbols (S.rule p.1)))

theorem pairs_iff (xs ys) :
    pairs f S T xs ys ↔ List.Forall₂ (aligned f S T) xs ys := by
  rw [List.forall₂_iff_zip]
  simp only [pairs,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro test a b m
    exact test (a,b) m
  · intro all x m
    exact all m

theorem rule {i : S.Site} {j : T.Site} (ok : aligned f S T i j) :
    SchematicTransport.Image f.symbols (S.rule i) (T.rule j) := by
  rw [ok.2.2]
  exact SchematicTransport.declared _ _

/-- At direct sites the occurrence map already transports the body. -/
theorem aligned_of_direct (first : S.direct) (second : T.direct) {i : S.Site} {j : T.Site}
    (position : (T.index j).val = f.rules.index (S.index i).val)
    (formed : T.formation j = formation f.symbols (S.formation i)) : aligned f S T i j := by
  refine ⟨position,formed,?_⟩
  have target : k.rewrites[(T.index j).val]? = some (T.rule j) :=
    List.getElem?_eq_some_iff.mpr ⟨(T.index j).isLt,(second j).symm⟩
  have origin : l.rewrites[(S.index i).val]? = some (S.rule i) :=
    List.getElem?_eq_some_iff.mpr ⟨(S.index i).isLt,(first i).symm⟩
  rw [position] at target
  exact Option.some.inj (target.symm.trans (f.rules.lookup _ _ origin))

theorem divide {α β} {R : α → β → Prop} {a b : List α} {xs : List β}
    (h : List.Forall₂ R (a ++ b) xs) :
    ∃ ys zs, xs = ys ++ zs ∧ List.Forall₂ R a ys ∧ List.Forall₂ R b zs := by
  refine ⟨xs.take a.length,xs.drop a.length,(List.take_append_drop _ _).symm,?_,?_⟩
  · simpa only [List.take_left] using List.forall₂_take a.length h
  · simpa only [List.drop_left] using List.forall₂_drop a.length h

#print axioms pairs_iff
#print axioms assigned

end Mettapedia.GSLT.Compilation.Correctness.FormationImages
