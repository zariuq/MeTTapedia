module

public import Mettapedia.GSLT.Compilation.Correctness.ImplicitArguments
public import Mettapedia.OSLF.Syntax.PartialRenaming

/-!
# Receiving a value at its first binding occurrence

A rewrite first matches a parameter at its input occurrence. Additional
uses may have fewer local binders. Strengthening checks whether the value
supplied there comes from the common telescope. A failed strengthening
means there is no value on that telescope with the observed expansion.
An equation uses the common telescope on both sides.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ImplicitArguments.Telescope

open Mettapedia.OSLF.Binding

variable {α β : Type}

def map (f : α → β) (w : Telescope α) : Telescope β where
  home := w.home.map f
  parameters := w.parameters.map f
  includes := by
    obtain ⟨pre,ok⟩ := w.includes
    exact ⟨pre.map f,by rw [← List.map_append,ok]⟩

def skipped (w : Telescope α) := w.home.take (w.home.length - w.parameters.length)

theorem split (w : Telescope α) : w.skipped ++ w.parameters = w.home := by
  obtain ⟨pre,ok⟩ := w.includes
  simp [skipped,← ok]

variable {S : Signature} (w : Telescope S.Srt) {Ω : Ctx S} {s : S.Srt}

theorem layout (Ω : Ctx S) : w.skipped ++ (w.parameters ++ Ω) = w.home ++ Ω := by
  rw [← List.append_assoc,split]

def expand (u : Term S (w.parameters ++ Ω) s) : Term S (w.home ++ Ω) s :=
  castTermCtx (w.layout Ω) (rename (fun _ x => weakenVar w.skipped x) u)

def receive (v : Term S (w.home ++ Ω) s) : Option (Term S (w.parameters ++ Ω) s) :=
  strengthenT (unweakenPrefix S w.skipped) (castTermCtx (w.layout Ω).symm v)

private theorem round {Γ Δ : Ctx S} (e : Γ = Δ) (t : Term S Γ s) :
    castTermCtx e.symm (castTermCtx e t) = t := by cases e; rfl

theorem receive_iff (v : Term S (w.home ++ Ω) s) (u : Term S (w.parameters ++ Ω) s) :
    w.receive v = some u ↔ w.expand u = v := by
  rw [receive,strengthenT_eq_some_iff,expand]
  constructor
  · intro h
    apply castTermCtx_injective (w.layout Ω).symm
    rw [round,h]
  · intro h
    rw [← h,round]

theorem receive_expand (u : Term S (w.parameters ++ Ω) s) :
    w.receive (w.expand u) = some u :=
  (w.receive_iff _ _).mpr rfl

theorem no_witness (v : Term S (w.home ++ Ω) s) :
    w.receive v = none ↔ ¬ ∃ u, w.expand u = v := by
  simp only [← receive_iff]
  cases w.receive v <;> simp

/-- A discarded binder cannot be the answer. -/
theorem escaped (a : S.Srt) (Γ Ω : Ctx S) :
    let w : Telescope S.Srt := ⟨a :: Γ,Γ,⟨[a],rfl⟩⟩
    w.receive (S := S) (Ω := Ω) (.var .zero) = none := by
  intro w
  have one : w.skipped = [a] := by simp [skipped,w]
  have fail : ∀ bs : Ctx S, bs = [a] →
      ∀ p : bs ++ (Γ ++ Ω) = (a :: Γ) ++ Ω,
      strengthenT (unweakenPrefix S (Γ := Γ ++ Ω) bs)
          (castTermCtx p.symm (Term.var (S := S) (Var.zero : Var ((a :: Γ) ++ Ω) a))) = none := by
    rintro _ rfl _
    rfl
  exact fail w.skipped one (w.layout Ω)

end Mettapedia.GSLT.Compilation.Correctness.ImplicitArguments.Telescope
