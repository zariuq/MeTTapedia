module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedCollectionPublication

/-! # Exact finite runs on raw presentations of a guarded bag
Confluence is relative to the observation. Different surviving atom
orders or equivalent nested representations need not become literally
the same list. The backward implication starts from the actual presented
bag, without choosing a canonical writing for the next successor. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedCollectionRuns
open GuardedCollectionPublication (outputs onKeys outputs_exact)
open StableCountRuns (Law Full)
open Relation
variable {I A : Type} [DecidableEq I] [DecidableEq A]

def observe (key : I → A) (s : List I) : Multiset A := s.map key
def Raw (key : I → A) (rs : List (Law I)) (s t : List I) := t ∈ outputs key rs s

theorem project (key : I → A) (rs : List (Law I)) {s t : List I} (run : ReflTransGen (Raw key rs) s t) :
    ReflTransGen (Full (rs.map (onKeys key))) (observe key s) (observe key t) := by
  induction run with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail ((outputs_exact ..).mp ⟨_,step,rfl⟩)

theorem lift (key : I → A) (rs : List (Law I)) (s : List I) {t : Multiset A}
    (run : ReflTransGen (Full (rs.map (onKeys key))) (observe key s) t) :
    ∃ ys, ReflTransGen (Raw key rs) s ys ∧ observe key ys = t := by
  induction run with
  | refl => exact ⟨s,.refl,rfl⟩
  | tail _ step ih =>
    obtain ⟨xs,prior,rfl⟩ := ih
    obtain ⟨ys,one,obs⟩ := (outputs_exact ..).mpr step
    exact ⟨ys,prior.tail one,obs⟩

def AgreesFrom (key : I → A) (rs : List (Law I)) (s : List I) : Prop :=
  ∀ l r, ReflTransGen (Raw key rs) s l → ReflTransGen (Raw key rs) s r →
    ∃ x y, ReflTransGen (Raw key rs) l x ∧ ReflTransGen (Raw key rs) r y ∧ observe key x = observe key y

theorem exact_at (key : I → A) (rs : List (Law I)) (s : List I) :
    AgreesFrom key rs s ↔ DynamicCountRuns.JoinsFrom (rs.map (onKeys key)) (observe key s) := by
  constructor
  · intro agree l r lrun rrun
    obtain ⟨x,lx,rfl⟩ := lift key rs s lrun
    obtain ⟨y,ry,rfl⟩ := lift key rs s rrun
    obtain ⟨a,b,la,rb,eq⟩ := agree x y lx ry
    exact ⟨observe key b,eq ▸ project key rs la,project key rs rb⟩
  · intro agree l r lrun rrun
    obtain ⟨z,lz,rz⟩ := agree _ _ (project key rs lrun) (project key rs rrun)
    obtain ⟨x,xx,xe⟩ := lift key rs l lz
    obtain ⟨y,yy,ye⟩ := lift key rs r rz
    exact ⟨x,y,xx,yy,xe.trans ye.symm⟩

theorem diagnosed (key : I → A) (rs : List (Law I)) (s : List I) (w : A → Nat)
    (ranked : DynamicCountRuns.ranked w (rs.map (onKeys key)) = true) (target : Multiset A) :
    DynamicCountRuns.diagnose w (rs.map (onKeys key)) (observe key s) = .unique target ↔
      AgreesFrom key rs s ∧ target ∈ DynamicCountRuns.finals w (rs.map (onKeys key)) (observe key s) := by
  rw [exact_at,DynamicCountRuns.unique_result ranked]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedCollectionRuns
