module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedAddressSupport

/-! # Freshness from the entry inventory and the scopes already issued
A selected transfer cannot manufacture an old activation identity from
nowhere. Its body came from the current source, and its use templates can
add only the new activation and explicit shared variables. Thus no second
scan of a growing store is needed between certified transfers. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export.Ledger
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ContextualFreshening (declarations)
open Activation (Names decl key)
open ScopedEncoding (Scope)
open Publication (Address)
open ScopedTransfers.Live (observed)
open Mettapedia.Machines.ReadOnlyQuery (run)
variable {S : Signature} {L C O : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "D" => decl locals captures
local notation "E" => Ext S (decl locals captures)
local notation "R" => ScopedOccurrences.Roots (S:=Ext S (decl locals captures)) outer

def held (F : Finset Nat) : Names L C → Prop
  | .inl n => n.scope ∈ F
  | .inr _ => True

def Covers (F : Finset Nat) (r : R) := ∀ o t, r o = some t → Bounded (held F) t

theorem enlarge {F G : Finset Nat} (inc : F ⊆ G) (v : Names L C) (ok : held F v) : held G v := by
  cases v with
  | inl n => exact inc ok
  | inr _ => trivial

theorem initial_fixed {F : Finset Nat} (r : R) (covered : Covers F r) (π : Equiv.Perm Nat)
    (fix_ : ∀ n ∈ F, π n = n) : roots π r = r := by
  funext o
  unfold roots
  cases h : r o with
  | none => rfl
  | some t =>
    apply congrArg some
    apply fixed_term; rintro (⟨n,k⟩|c) member
    · simp [mapKey,fix_ n (covered o t h _ member)]
    · rfl

variable [DecidableEq S.Srt]
local instance ledgerSortEq : DecidableEq (Ext S (decl locals captures)).Srt := inferInstanceAs (DecidableEq S.Srt)

theorem at_source {F : Finset Nat} {r : R} (world : Covers F r) (a : Address O) (h : Scope E) {v : ScopedAddress.At h}
    (found : ScopedOccurrences.read r a h=some v) : Bounded (held F) v := by
  obtain ⟨host,member,hit⟩ := Option.bind_eq_some_iff.mp found
  exact Bounds.read_part _ host _ h v (world _ host member) hit

theorem formal_free {F : Finset Nat} {r : R} {n : Nat} {k : L} (p : Recipe locals captures O k) (world : Covers F r)
    (fresh : n ∉ F) (separate : Sum.inl k ∉ supportArgs p.us) : key n k ∉ mentions r (specialize p n) := by
  unfold mentions parts
  simp only [specialize,List.mem_append,not_or]
  refine ⟨?_,formal_absent k p.us n separate⟩
  cases rd : ScopedOccurrences.read r p.from_ (p.atSource,(locals k).2) with
  | none => simp
  | some v => exact fun member => fresh (at_source world _ _ rd (key n k) member)

omit [DecidableEq S.Srt] in
theorem use_bounded {Δ Θ : Ctx S} (F : Finset Nat) (n : Nat) (us : PartTransfer.Spine (Ext S (declarations locals captures)) Δ Θ) :
    BoundedArgs (held (insert n F)) (opened n us) := by
  intro v member
  rw [opened,ContextualFreshening.supportArgs_assignment] at member
  obtain ⟨name,_,rfl⟩ := List.mem_map.mp member
  cases name with
  | inl _ => exact Finset.mem_insert_self ..
  | inr _ => trivial

variable [DecidableEq O]
set_option backward.isDefEq.respectTransparency false in
theorem after {r next : R} {k : L} {e : Receipt D O (locals k)} (F : Finset Nat) (n : Nat)
    (p : Recipe locals captures O k) (world : Covers F r)
    (applied : direct r (specialize p n) = some (e,next)) : Covers (insert n F) next := by
  unfold direct at applied
  dsimp only at applied
  split at applied
  · cases applied
  · obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp applied
    obtain ⟨b,hb,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · cases rest
    · obtain ⟨out,put_,result⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj result)
      have source := at_source world p.from_ (p.atSource,(locals k).2) hv
      have body : Bounded (held (insert n F)) b := by
        intro x used
        rw [recovered_support p.cs hb] at used
        exact enlarge (Finset.subset_insert ..) x (source x used)
      let us := opened n p.us
      have newValue := bounded_bind (held (insert n F)) (argsToSub us) b body (fun sort i x member =>
        use_bounded F n p.us x (support_argsToSub _ us sort i x member))
      obtain ⟨host,newRoot,old,written,rfl⟩ := ScopedOccurrences.write_iff.mp put_
      intro o t mem
      by_cases atDest : o=p.to_.1
      · subst o
        have eq : newRoot=t := Option.some.inj (by simpa only [specialize,Function.update_self] using mem)
        subst t
        exact Bounds.replaced _ host newRoot _ _ _ (fun x hx => enlarge (Finset.subset_insert ..) x (world _ _ old x hx)) newValue written
      · have same : r o=some t := by simpa only [specialize,Function.update_of_ne atDest] using mem
        exact fun x hx => enlarge (Finset.subset_insert ..) x (world o t same x hx)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export.Ledger
