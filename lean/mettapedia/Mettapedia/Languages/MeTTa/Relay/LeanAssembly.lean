module

public import Mettapedia.Languages.MeTTa.Relay.ProofPublication
public import Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion.Telescope

/-!
# A shared instantiation for dependent Lean proof plans

Each port can have its own sort, including a term or a universe level.
Only complete, coherent assignments determine the term. The expected
statement is an input to the plan, independent of the contributors.
Changing the environment requires checking the current observations too.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.LeanAssembly

open Mettapedia.GSLT.ProofPlans
open Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Machines SpaceService NativeStoreScopes NativeStoreTransactions
open ProofPublication

universe u v
variable {I : Type u} {V : I → Type v}

structure Assignment (team : List (Draft V)) (values : ∀ i, V i) : Prop where
  supplied : ∀ i, ∃ d ∈ team, d i = some (values i)
  fits : ∀ d ∈ team, d.Fits values

namespace Assignment
variable {team other : List (Draft V)} {xs ys : ∀ i, V i}

/-- Only arrival order is changed. Each proof still receives its
arguments in its own telescope order, including repeated uses. -/
theorem move (ok : Assignment team xs) (perm : team.Perm other) : Assignment other xs where
  supplied i := by
    obtain ⟨d,h,e⟩ := ok.supplied i
    exact ⟨d,perm.mem_iff.mp h,e⟩
  fits d h := ok.fits d (perm.mem_iff.mpr h)

theorem unique (ok : Assignment team xs) (also : Assignment team ys) : xs = ys := by
  funext i
  obtain ⟨d,h,e⟩ := ok.supplied i
  exact (also.fits d h i _ e).symm

theorem compatible (ok : Assignment team xs) {d e : Draft V} (hd : d ∈ team) (he : e ∈ team) :
    d.Agree e := fun i x y h k => (ok.fits d hd i x h).symm.trans (ok.fits e he i y k)

/-- Both directions are about this concrete assignment. Adding a
constraint may exclude a previously possible witness. -/
theorem merge {left right : Draft V} (agree : left.Agree right) :
    Assignment (left :: right :: team) xs ↔ Assignment (left.overlay right :: team) xs := by
  constructor
  · intro ok
    constructor
    · intro i
      obtain ⟨d,hd,h⟩ := ok.supplied i
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨_,List.mem_cons_self,by simp [Draft.overlay,h]⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨_,List.mem_cons_self,by rw [(Draft.overlay_comm_iff _ _).mpr agree]; simp [Draft.overlay,h]⟩
      · exact ⟨d,List.mem_cons_of_mem _ hd,h⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact (Draft.fits_overlay _ _ agree xs).mpr ⟨ok.fits _ (by simp),ok.fits _ (by simp)⟩
      · exact ok.fits d (by simp [hd])
  · intro ok
    constructor
    · intro i
      obtain ⟨d,hd,h⟩ := ok.supplied i
      rcases List.mem_cons.mp hd with rfl | hd
      · unfold Draft.overlay at h
        cases e : left i with
        | none => exact ⟨right,by simp,by simpa [e] using h⟩
        | some x =>
          obtain rfl : x = xs i := by simpa [e] using h
          exact ⟨left,by simp,e⟩
      · exact ⟨d,by simp [hd],h⟩
    · obtain ⟨h,k⟩ := (Draft.fits_overlay _ _ agree xs).mp (ok.fits _ List.mem_cons_self)
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact h
      rcases List.mem_cons.mp hd with rfl | hd
      · exact k
      · exact ok.fits d (List.mem_cons_of_mem _ hd)

end Assignment

structure Plan (V : I → Type v) where
  head : (∀ i, V i) → Expr
  arguments : (∀ i, V i) → List Expr
  expected : Expr

namespace Plan
variable (p : Plan V)

def term (xs : ∀ i, V i) := (p.head xs).appN (p.arguments xs)

def Ready (c : Context) (team : List (Draft V)) (xs : ∀ i, V i) : Prop :=
  Assignment team xs ∧ ∃ A, c.Evidence (p.head xs) (p.head xs) A ∧
    ApplicationSpine c.Evidence A (p.arguments xs) (p.arguments xs) p.expected

theorem independent {team other : List (Draft V)} {xs ys : ∀ i, V i}
    (arrival : team.Perm other) (a : Assignment team xs) (b : Assignment other ys) :
    p.term xs = p.term ys :=
  congrArg p.term ((a.move arrival).unique b)

variable {c : Context} {team : List (Draft V)} {xs : ∀ i, V i} {eqs : Equation → Prop}

theorem checked (closed : EnvClosed c.env eqs) (enabled : ∀ df ∈ c.rules, eqs df)
    (ok : p.Ready c team xs) :
    c.judgment eqs (p.term xs) (p.term xs) p.expected := by
  obtain ⟨_,_,head,args⟩ := ok
  exact Context.assemble closed enabled head args

theorem scope_preserved (closed : EnvClosed c.env eqs) (enabled : ∀ df ∈ c.rules, eqs df)
    (well : CtxClosed c.locals) (ok : p.Ready c team xs) :
    (p.term xs).ClosedN c.locals.length ∧ p.expected.ClosedN c.locals.length :=
  (TypedDefEq.closedN closed (p.checked closed enabled ok) well).2

/-- The selected theory, policy and permission to publish are read with
the proposals. A withdrawn invitation can return none. A write racing
any of these reads cannot retain a stale result at the commit point. -/
theorem published (workers : List (Worker (Draft V))) (question : Worker (Option Context))
    {base live next : Store} {writes : List Scope} {changes : List Mutation}
    (invited : (review question.2 base).answer = some c)
    (closed : EnvClosed c.env eqs) (enabled : ∀ df ∈ c.rules, eqs df)
    (ok : p.Ready c (readTeam workers base) xs)
    (commit : commitViews live base (scopes workers base ++ footprint question.2 base)
      writes changes = .ok next) :
    (ReadOnlyQuery.run (memory live) question.1).answer = some c ∧
    p.Ready c (fresh workers live) xs ∧
    c.judgment eqs (p.term xs) (p.term xs) p.expected := by
  have invitation := committed_review question.2
    (fun _ h => List.mem_append_right _ h) commit
  have same : fresh workers live = readTeam workers base := by
    apply List.map_congr_left
    intro job mem
    exact congrArg ReadOnlyQuery.Observation.answer (committed_review job.2
      (fun _ h => List.mem_append_left _ (List.mem_flatMap.mpr ⟨job,mem,h⟩)) commit)
  exact ⟨(congrArg ReadOnlyQuery.Observation.answer invitation).trans invited,
    same.symm ▸ ok,p.checked closed enabled ok⟩

end Plan
end Mettapedia.Languages.MeTTa.Relay.LeanAssembly
