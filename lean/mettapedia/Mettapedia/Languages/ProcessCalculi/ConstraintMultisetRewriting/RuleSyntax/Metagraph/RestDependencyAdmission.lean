module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRestTransfer

/-! # When an unresolved residual may be transported in advance
The declaration supplies an embedding of the variables a future member
may mention. Factoring it through the capture spine computes an executable
permission for every completion. The necessity theorem quantifies over
member sorts: in a many-sorted signature an excluded variable need not be
expressible in each particular result sort. A failed gate does not rule
out a particular closed completion; it rules out the blanket licence. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestDependencyAdmission
open Mettapedia.OSLF.Binding
open PartTransfer (Spine)
variable {S : Signature} {K Δ Γ Θ : Ctx S}

def every : (ctx : Ctx S) → ((s : S.Srt) → Var ctx s → Bool) → Bool
  | [],_ => true
  | a::xs,test => test a .zero && every xs (fun s v => test s (.succ v))

theorem every_exact (ctx : Ctx S) (test : (s : S.Srt) → Var ctx s → Bool) :
    every ctx test = true ↔ ∀ s v, test s v = true := by
  induction ctx with
  | nil =>
    constructor
    · intro _ _ v; cases v
    · intro _; rfl
  | cons a xs ih =>
    rw [every,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨z,t⟩ s v; cases v with | zero => exact z | succ i => exact t _ i
    · intro h; exact ⟨h _ _,fun _ _ => h _ _⟩

def factors {rho : Ren S Δ Γ} (back : Strengthener rho) (decl : Ren S K Γ) :=
  every K (fun s v => (back.un s (decl s v)).isSome)

def factor {rho : Ren S Δ Γ} (back : Strengthener rho) (decl : Ren S K Γ)
    (ok : factors back decl = true) : Ren S K Δ :=
  fun s v => (back.un s (decl s v)).get ((every_exact ..).mp ok s v)

theorem triangle {rho : Ren S Δ Γ} (back : Strengthener rho) (decl : Ren S K Γ) (ok : factors back decl = true)
    (s : S.Srt) (v : Var K s) : rho s (factor back decl ok s v) = decl s v :=
  back.rho_un _ _ _ (Option.some_get _).symm

theorem factors_exact {rho : Ren S Δ Γ} (back : Strengthener rho) (decl : Ren S K Γ) :
    factors back decl = true ↔ ∃ mid : Ren S K Δ, ∀ s v, rho s (mid s v) = decl s v := by
  constructor
  · intro ok; exact ⟨factor back decl ok,triangle back decl ok⟩
  · rintro ⟨mid,commute⟩; apply (every_exact ..).mpr
    intro s v; rw [← commute s v,back.un_rho]; rfl

theorem renamed {rho : Ren S Δ Γ} (back : Strengthener rho) (decl : Ren S K Γ) (ok : factors back decl = true)
    {s : S.Srt} (t : Term S K s) :
    rename rho (rename (factor back decl ok) t) = rename decl t := by
  rw [rename_comp]
  congr 1; funext i v; exact triangle back decl ok i v

theorem arbitrary_fill [DecidableEq S.Srt] (cs : Spine S Δ Γ) (us : Spine S Δ Θ)
    (sel : VariableArguments cs) (chosen : recognizeVariableArguments cs = some sel)
    (decl : Ren S K Γ) (ok : factors sel.inverse decl = true) {s : S.Srt} (vs : List (Term S K s)) :
    ScopedRestTransfer.move? cs us (vs.map (rename decl)) =
      some (ScopedRestTransfer.use us (vs.map (rename (factor sel.inverse decl ok)))) := by
  apply (ScopedRestTransfer.move_exact ..).mpr
  refine ⟨sel,_,chosen,?_,rfl⟩
  simp only [List.map_map]; apply List.map_congr_left
  intro t _; exact renamed sel.inverse decl ok t

def admits [DecidableEq S.Srt] (cs : Spine S Δ Γ) (decl : Ren S K Γ) :=
  (recognizeVariableArguments cs).any (fun sel => factors sel.inverse decl)

theorem all_completions [DecidableEq S.Srt] (cs : Spine S Δ Γ) (us : Spine S Δ Θ) (decl : Ren S K Γ) :
    admits cs decl = true ↔ ∀ (s : S.Srt) (vs : List (Term S K s)),
      (ScopedRestTransfer.move? cs us (vs.map (rename decl))).isSome := by
  cases h : recognizeVariableArguments cs with
  | none =>
    simp only [admits,h,Option.any_none,Bool.false_eq_true,false_iff]
    intro all
    cases K with
    | cons s rest => simpa [ScopedRestTransfer.move?,ScopedRestTransfer.capture?,h] using all s []
    | nil =>
      -- With no sorts there are no terms to test. A nonrecognizable
      -- capture nevertheless has a formal argument, hence a sort.
      cases Δ with
      | nil => cases cs; simp [recognizeVariableArguments] at h
      | cons s rest => simpa [ScopedRestTransfer.move?,ScopedRestTransfer.capture?,h] using all s []
  | some sel =>
    simp only [admits,h,Option.any_some]
    constructor
    · intro ok s vs; rw [arbitrary_fill cs us sel h decl ok vs]; rfl
    · intro all
      apply (every_exact ..).mpr
      intro s v
      have singleton := all s [Term.var v]
      change (ScopedRestTransfer.move? cs us [Term.var (decl s v)]).isSome at singleton
      cases missing : sel.inverse.un s (decl s v) with
      | none => simp [ScopedRestTransfer.move?,ScopedRestTransfer.capture?,h,strengthenT,missing] at singleton
      | some => rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestDependencyAdmission
