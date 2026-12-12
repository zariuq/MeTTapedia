module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportedNames

/-! # The existing addressed rule can return a fresh unknown beneath binders
The formal used to match the source is private. Other local unknowns in
the rule's argument templates may escape into the result. Comparing two
allocations renames those exports consistently inside the selected part;
the two executions rebuild the same unchanged enclosing context. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ContextualFreshening (declarations)
open Activation (Names decl key)
open ScopedEncoding (Scope BindingContext fillContext)
open PartTransfer (Spine atAs? move?)
variable {S : Signature} {L C : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
local notation "D" => decl locals captures
local notation "T" => declarations locals captures

theorem formal_absent {Δ Θ : Ctx S} (k : L) (us : Spine (Ext S T) Δ Θ) (n : Nat)
    (distinct : Sum.inl k ∉ supportArgs us) : key n k ∉ supportArgs (opened n us) := by
  intro hit
  rw [opened,ContextualFreshening.supportArgs_assignment] at hit
  obtain ⟨name,mem,eq⟩ := List.mem_map.mp hit
  cases name with
  | inl l =>
    have same : l=k := congrArg Mettapedia.Logic.LP.ScopedVar.name (Sum.inl.inj eq)
    exact distinct (same ▸ mem)
  | inr c => cases eq

theorem fixes_old {Γ : Ctx S} {s : S.Srt} (v : Term (Ext S D) Γ s) (a b : Nat)
    (captureScopes : C → Finset Nat)
    (left : a ∉ ContextualScopeSupport.term (ContextualScopeSupport.activeScopes captureScopes) v)
    (right : b ∉ ContextualScopeSupport.term (ContextualScopeSupport.activeScopes captureScopes) v) :
    ∀ k ∈ support v, mapKey (Equiv.swap a b) k=k := by
  rintro (⟨n,k⟩ | c) member
  · have covered : n ∈ ContextualScopeSupport.term (ContextualScopeSupport.activeScopes captureScopes) v :=
      (ContextualScopeSupport.mem_names _ _ _).mpr ⟨key n k,member,Finset.mem_singleton_self _⟩
    have neA : n ≠ a := fun e => left (e ▸ covered)
    have neB : n ≠ b := fun e => right (e ▸ covered)
    simp [mapKey,Equiv.swap_apply_of_ne_of_ne neA neB]
  · rfl

variable [DecidableEq S.Srt] [DecidableEq L] [DecidableEq C]
local instance : DecidableEq (Ext S (decl locals captures)).Srt := inferInstanceAs (DecidableEq S.Srt)

theorem original_at {A B Γ Θ : Ctx S} {i j : S.Srt} (k : L) (scope : Nat)
    (src : Term (Ext S D) A i) (dst : Term (Ext S D) B j) (p q : List Nat)
    (cs : Spine (Ext S D) (locals k).1 Γ) (us : Spine (Ext S T) (locals k).1 Θ)
    {f v g old} (rd : atAs? src p (Γ,(locals k).2) = some (f,v))
    (wt : atAs? dst q (Θ,(locals k).2) = some (g,old))
    (fresh : key scope k ∉ support v) (distinct : Sum.inl k ∉ supportArgs us) :
    (ScopedRuleUse.run? (key scope k) src p dst q cs (opened scope us)).map Prod.snd =
      (move? cs (opened scope us) v).map (fillContext g) := by
  have clean : ∀ f' v', atAs? src p (Γ,(locals k).2) = some (f',v') → key scope k ∉ support v' := by
    rintro f' v' eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (rd.symm.trans eq))
    exact fresh
  rw [named_edit (key scope k) src dst p q cs (opened scope us) clean (formal_absent k us scope distinct)]
  change PartTransfer.editBetween? src p dst q (locals k).2 cs (opened scope us) = _
  simp only [PartTransfer.editBetween?,rd,wt,Option.bind_eq_bind,Option.bind_some,PartTransfer.place?]

/-- For independently chosen activation scopes both failures remain
failures. On a hit, the *actual* output at the second scope rebuilds
the original destination with the transport of the first replacement. -/
theorem exported_at {A B Γ Θ : Ctx S} {i j : S.Srt} (k : L) (n : Nat) (π : Equiv.Perm Nat)
    (src : Term (Ext S D) A i) (dst : Term (Ext S D) B j) (p q : List Nat)
    (cs : Spine (Ext S D) (locals k).1 Γ) (us : Spine (Ext S T) (locals k).1 Θ)
    {f v g old} (rd : atAs? src p (Γ,(locals k).2) = some (f,v))
    (wt : atAs? dst q (Θ,(locals k).2) = some (g,old))
    (a : key n k ∉ support v) (b : key (π n) k ∉ support v)
    (fixed : ∀ x ∈ support v, mapKey π x=x) (distinct : Sum.inl k ∉ supportArgs us) :
    let first := move? cs (opened n us) v
    (ScopedRuleUse.run? (key n k) src p dst q cs (opened n us)).map Prod.snd = first.map (fillContext g) ∧
    (ScopedRuleUse.run? (key (π n) k) src p dst q cs (opened (π n) us)).map Prod.snd =
      first.map (fun t => fillContext g (instantiate (action π) t)) := by
  refine ⟨original_at k n src dst p q cs us rd wt a distinct,?_⟩
  rw [original_at k (π n) src dst p q cs us rd wt b distinct,← moved π n cs us v fixed]
  exact Option.map_map ..

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export
