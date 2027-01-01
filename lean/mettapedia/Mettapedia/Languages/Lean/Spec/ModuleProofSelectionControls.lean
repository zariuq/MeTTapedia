module

public import Mettapedia.Languages.Lean.Spec.ModuleProofSelection

/-!
# Two checked proofs of one statement

The implementations return different arguments of the same proposition.
The outer name, statement, universe count and access bit are identical.
An earlier caller can inspect the proof, and a later caller cannot.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication.Repeated.Controls

open Mettapedia.Machines.ProviderChoice

def goal := Expr.forallE (.sort .zero)
  (.forallE (.bvar 0) (.forallE (.bvar 1) (.bvar 2)))

def proof (left : Bool) := Expr.lam (.sort .zero)
  (.lam (.bvar 0) (.lam (.bvar 1) (.bvar (if left then 1 else 0))))

def row (left : Bool) : Entry Bool :=
  ⟨left,if left then `Left else `Right,proof left,true⟩

def impl (left : Bool) := actual `choose 0 goal (row left)
def provider (left : Bool) := Env.empty.extend (impl left)

theorem both (policy : AxiomPolicy) (left : Bool) :
    TypedEnvExt false .strictNeverZero policy (Env.empty,fun _ => False)
      (provider left,fun _ => False) := by
  refine .step (.refl _) (.addThm `choose 0 goal (proof left)
    (.imax (.succ .zero) (.imax .zero (.imax .zero .zero))) rfl ?_ (by decide) ?_ ?_ ?_ ?_)
  · simp [isQuotFamily,quotName,quotMkName,quotLiftName,quotIndName]
  · cases left <;> decide
  · exact .forallEDF (.sortDF trivial trivial rfl) (.forallEDF (.bvar .zeroC)
      (.forallEDF (.bvar (.succ .zeroC)) (.bvar (.succ (.succ .zeroC)))))
  · decide +kernel
  · refine .lamDF (.sortDF trivial trivial rfl) (.lamDF (.bvar .zeroC)
      (.lamDF (.bvar (.succ .zeroC)) ?_))
    cases left
    · exact .bvar .zeroC
    · exact .bvar (.succ .zeroC)

theorem granted_here (left : Bool) : Granted (provider left) (impl left) :=
  ⟨impl left,Env.lookup_extend_self _ _,.full _⟩

theorem same_key (r : Revision) : code r (impl true) = code r (impl false) := rfl

theorem distinct : (row true).proof ≠ (row false).proof := by
  intro eq
  cases eq

theorem wrong_index :
    ¬ Presents (impl true) (interface `choose 0 goal (pick (row true) [row false])) ∧
    Presents (impl false) (interface `choose 0 goal (pick (row true) [row false])) :=
  wrong_first rfl distinct

theorem selected_owner :
    recover Entry.token Entry.owner [row true,row false] (pick (row true) [row false]) = some `Right ∧
    recover Entry.token Entry.owner [row false,row true] (pick (row false) [row true]) = some `Left :=
  ⟨rfl,rfl⟩

theorem first_loses :
    recover (fun a => code .v436 (actual `choose 0 goal a)) Entry.owner
      [row true,row false] (pick (row true) [row false]) = some `Left := by
  apply fast
  rfl

theorem legacy (left : Bool) :
    Revision.unfoldAt .v436 (provider left) 0 .safe `choose [] = some (proof left,goal) := by
  have found : (provider left).lookup `choose = some (impl left) := Env.lookup_extend_self _ _
  unfold Revision.unfoldAt Revision.visible Check.deltaJ
  rw [found]
  cases left <;> rfl

theorem observed_iff (r : Revision) :
    r.unfoldAt (provider true) 0 .safe `choose [] = r.unfoldAt (provider false) 0 .safe `choose [] ↔
      r = .v438 := by
  cases r
  · rw [legacy,legacy]
    exact iff_of_false (fun h => distinct (Prod.mk.inj (Option.some.inj h)).1) nofun
  · have hidden (left : Bool) :
        Revision.unfoldAt .v438 (provider left) 0 .safe `choose [] = none :=
      Revision.theorem_hidden (proof := proof left) (ty := goal) (u := 0)
        (m := `choose) (Env.lookup_extend_self _ _)
    rw [hidden,hidden]
    simp

theorem must_distinguish {K : Type} (key : Entry Bool → K)
    (read : K → Option (Expr × Expr))
    (right : ∀ b, read (key (row b)) =
      Revision.unfoldAt .v436 (provider b) 0 .safe `choose []) :
    key (row true) ≠ key (row false) := by
  intro eq
  have impossible := (observed_iff .v436).mp
    ((right true).symm.trans ((congrArg read eq).trans (right false)))
  cases impossible

end Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication.Repeated.Controls
