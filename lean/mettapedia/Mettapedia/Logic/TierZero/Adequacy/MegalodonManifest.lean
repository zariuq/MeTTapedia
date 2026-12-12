module

public import Mettapedia.Logic.TierZero.ScopedPresentations

@[expose] public section

/-! A selected Megalodon starting theory supplies the base signature, a grant
policy and an ordered import history. The caller supplies the selection.
An incoming batch must match that history and pass ordinary admission. A
subsequent proof is interpreted in the resulting environment. -/
namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonManifest
open Mettapedia.Languages.Megalodon
open MathdataKernel NativeAdmission
open PresentationTransport

structure Manifest where
  authority : Authority
  initial : Environment
  imports : List Item

def resolve (selected : Manifest) (profile : Profile) (items : List Item) (fuel : Nat) :
    Option Environment :=
  if selected.authority.profile = profile ∧ selected.imports = items then
    checkAll selected.authority fuel selected.initial items
  else none

theorem resolve_iff (m : Manifest) (p : Profile) (xs : List Item) (fuel : Nat) (env : Environment) :
    resolve m p xs fuel = some env ↔ m.authority.profile = p ∧ m.imports = xs ∧
      AdmitsAll m.authority fuel m.initial xs env := by
  by_cases ok : m.authority.profile = p ∧ m.imports = xs <;>
    simp_all [resolve,checkAll_iff,and_assoc]

abbrev theory (env : Environment) := Scoped.embed (ofWitness (BudgetIndependent.interface env))

def Proven (env : Environment) (j : BorrowedProofCursor.Judgment) : Prop :=
  ∃ fuel proof, inferProof env fuel j.context.typeDepth j.context.terms j.context.hypotheses proof = some j.proposition

theorem scoped_iff (env : Environment) (j : BorrowedProofCursor.Judgment) :
    Scoped.Derives (theory env) [] ([],j) ↔ Proven env j :=
  (Scoped.embed_iff _ _ _).trans ((check_iff_derivable _ _).symm.trans (NativeRulePresentations.megalodon env j))

inductive Backend | dag | flat | frames

def Accepts (b : Backend) (env : Environment) (j : BorrowedProofCursor.Judgment) : Prop :=
  let t := theory env
  match b with
  | .dag => ∃ g r, Scoped.checkGraph (T := t) [] g r ([],j) = true
  | .flat => ∃ keys tape r, check (P := Scoped.Flat.machine (Scoped.Flat.install t keys)) []
      (Scoped.Flat.code _ tape) r ([],j) = true
  | .frames => ∃ cs, Scoped.Frames.exec (T := t) [] [[([],j)]] cs = some []

theorem accepts_iff (b : Backend) (env : Environment) (j : BorrowedProofCursor.Judgment) :
    Accepts b env j ↔ Proven env j := by
  cases b with
  | dag => exact (Scoped.graph_iff (T := theory env) [] ([],j)).trans (scoped_iff env j)
  | flat => exact (Scoped.Flat.flat_iff (T := theory env) [] ([],j)).trans (scoped_iff env j)
  | frames => exact (Scoped.Frames.frames_iff (T := theory env) [] ([],j)).trans (scoped_iff env j)

theorem manifest_triangle (m : Manifest) (p : Profile) (xs : List Item) (fuel : Nat) (b : Backend)
    (j : BorrowedProofCursor.Judgment) :
    (∃ env, resolve m p xs fuel = some env ∧ Accepts b env j) ↔
      m.authority.profile = p ∧ m.imports = xs ∧ ∃ env, AdmitsAll m.authority fuel m.initial xs env ∧ Proven env j := by
  constructor
  · rintro ⟨env,found,checked⟩
    obtain ⟨hp,hx,valid⟩ := (resolve_iff ..).mp found
    exact ⟨hp,hx,env,valid,(accepts_iff ..).mp checked⟩
  · rintro ⟨hp,hx,env,valid,ok⟩
    exact ⟨env,(resolve_iff ..).mpr ⟨hp,hx,valid⟩,(accepts_iff ..).mpr ok⟩

end Mettapedia.Logic.TierZero.Adequacy.MegalodonManifest

end
