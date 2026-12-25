module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.DisplayActions

/-!
# Collection premises under a change of language

A quantified premise may inspect a remainder captured under binders.
After substituting the caller's values its spine must actually yield a
collection. An interpretation may send an ordinary operation to a lambda,
so it need not commute with eager application at every term. It does
commute on spines exposing the collection constructors, since these are
fixed by the registered syntax action.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstantExpansion (Bodies expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open ConstructorNames (collTy collLit collNil collCons)
open Motion (applySlots Endpoint Branch Tasks)
open OperatorSubstitution (registry collection_heads)

namespace FamilyReading.Receiving

variable {m n : Nat} {A B : Program} {a : ActionOf A B} {h : Hop}

namespace Spine

def constant : Term n → Option DeclName
  | .const c => some c
  | .app f _ => constant f
  | _ => none

def Fixed (b : Bodies Tower.Head) (t : Term n) : Prop :=
  ∀ c, constant t = some c → b c = .const c

variable {b : Bodies Tower.Head}

theorem applied (f x : Term n) (stuck : ∀ u, applySlots f ≠ .lam u) :
    applySlots (.app f x) = .app (applySlots f) x := by
  rw [applySlots]
  split
  · rename_i u h
    exact absurd h (stuck u)
  · rfl

theorem stuck {t : Term n} (fixed : Fixed b t) (original : ∀ u, t ≠ .lam u) :
    ∀ u, expand b t ≠ .lam u := by
  intro u
  cases t with
  | const c => simp [expand,fixed c rfl,liftClosed,rename]
  | lam v => exact absurd rfl (original v)
  | _ => simp [expand]

theorem commutes (t : Term n) (fixed : Fixed b (applySlots t)) :
    applySlots (expand b t) = expand b (applySlots t) := by
  induction t with
  | app f x left _ =>
    by_cases abstracted : ∃ v, applySlots f = .lam v
    · obtain ⟨v,head⟩ := abstracted
      have preserved := left (by simp [head,Fixed,constant])
      rw [expand,applySlots,preserved,head,expand,applySlots,head]
      exact (ConstantExpansion.expand_inst0 ..).symm
    · have unchanged := not_exists.mp abstracted
      rw [applied f x unchanged] at fixed ⊢
      have stable : Fixed b (applySlots f) := fixed
      rw [expand,applied _ _ (by rw [left stable]; exact stuck stable unchanged),left stable]
      rfl
  | const c =>
    have same := fixed c (by simp [applySlots,constant])
    simp [applySlots,expand,same,liftClosed,rename]
  | _ => simp [applySlots,expand]

theorem collection {src dst : Entry} (table : registry src dst h = some b)
    (k : CollType) (t A : Term n) (xs : List (Term n)) (read : applySlots t = collLit k A xs) :
    applySlots (expand b t) = collLit k (expand b A) (xs.map (expand b)) := by
  obtain ⟨_,base,cons⟩ := collection_heads table k
  have fixed : Fixed b (collLit k A xs) := by
    intro c hc
    cases xs with
    | nil =>
      simp [collLit,collNil,constant] at hc
      subst c
      exact base
    | cons =>
      simp [collLit,collCons,constant] at hc
      subst c
      exact cons
  rw [commutes _ (read.symm ▸ fixed),read]
  exact Motion.Display.FixedHeads.collection (fun j => (collection_heads table j).2) k A xs

end Spine

theorem fields_expanded (a : ActionOf A B) {Γ : Context n} {t : Term n}
    {xs : List (Term n)}
    (ok : Valid A.root.entry (xs.map fun x => Check.field Γ x t)) :
    Valid B.root.entry ((xs.map (expand a.val.symbols)).map fun x =>
      Check.field (expandCtx a.val.symbols Γ) x (expand a.val.symbols t)) := by
  intro d mem
  obtain ⟨y,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨x,seen,rfl⟩ := List.mem_map.mp hit
  have typed := ok _ (List.mem_map_of_mem (f := fun z => Check.field Γ z t) seen)
  simp only [Check.answer,DependentFormation.answers_iff] at typed ⊢
  exact a.property.constants.judgment typed

/-- The entry of a vector at a place goes to the entry of its image there. -/
theorem Lifts.entry {D : Motion.Query A.root → Prop} {E : Motion.Query B.root → Prop}
    (table : registry A.root.entry B.root.entry h = some a.val.symbols)
    (t ys : Term m) (j : Nat) {p : Branch A.root.judgments (m+1)}
    {q : Branch B.root.judgments (m+1)} (body : Lifts a D E p q) :
    Lifts a D E (Motion.entry t ys j p)
      (Motion.entry (expand a.val.symbols t) (expand a.val.symbols ys) j q) := by
  intro n σ Γ hs given
  obtain ⟨c,vs,v,read,place,typed,rest⟩ := (Motion.entry_iff ..).mp given
  have fields := fields_expanded a (xs := [v]) (t := subst σ t) typed
  have seen := congrArg (expand a.val.symbols) read
  rw [ConstantExpansion.expand_subst] at fields seen
  refine (Motion.entry_iff ..).mpr ⟨expand a.val.symbols c,vs.map (expand a.val.symbols),
    expand a.val.symbols v,?_,by rw [List.getElem?_map,place]; rfl,fields,?_⟩
  · exact seen.trans
      (Motion.Display.FixedHeads.collection (fun k => (collection_heads table k).2) .vec c vs)
  · have go := body (Fin.cases v σ) Γ hs rest
    have extend : a.val.arguments (Fin.cases v σ) =
        Fin.cases (expand a.val.symbols v) (a.val.arguments σ) := by
      funext j
      cases j using Fin.cases <;> rfl
    rwa [extend] at go

theorem Lifts.eachApplied {D : Motion.Query A.root → Prop} {E : Motion.Query B.root → Prop}
    (table : registry A.root.entry B.root.entry h = some a.val.symbols)
    (k : CollType) (t xs : Term m) {p : Nat → Branch A.root.judgments (m+1)}
    {q : Nat → Branch B.root.judgments (m+1)} (body : ∀ j, Lifts a D E (p j) (q j)) :
    Lifts a D E (Motion.eachApplied k t xs p)
      (Motion.eachApplied k (expand a.val.symbols t) (expand a.val.symbols xs) q) := by
  intro n σ Γ hs given
  obtain ⟨env,c,values,read,valid,children⟩ := (Motion.eachApplied_iff ..).mp given
  apply (Motion.eachApplied_iff ..).mpr
  let act : Term n → Term n := expand a.val.symbols
  have ct : expand a.val.symbols (collTy k (subst σ t)) = collTy k (act (subst σ t)) := by
    simp [act,collTy,expand,(collection_heads table k).1,liftClosed,rename]
  have point : Motion.AtPoint A.root ⟨_,Γ,[],⟨collTy k (subst σ t),subst σ xs⟩⟩ := env
  have formed := OpenAction.Typed.point a.property point
  have seen := Spine.collection table k (subst σ xs) c values read
  have arguments := fields_expanded a valid
  simp only [Motion.AtPoint,OpenAction.point,OpenAction.endpoint,ct,act,
    ConstantExpansion.expand_subst,List.map_nil,List.flatMap_nil,List.nil_append] at formed
  rw [ConstantExpansion.expand_subst] at seen arguments
  refine ⟨formed,expand a.val.symbols c,values.map act,seen,arguments,?_⟩
  intro j z hz
  rw [List.getElem?_map] at hz
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hz
  have go := body j (Fin.cases x σ) Γ hs (children hx)
  have extend : a.val.arguments (Fin.cases x σ) = Fin.cases (act x) (a.val.arguments σ) := by
    funext j
    cases j using Fin.cases <;> rfl
  rwa [extend] at go

end FamilyReading.Receiving
end Mettapedia.GSLT.Compilation.Correctness
