module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagKey
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FinitePortWaiting
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagOccurrencePermutation

/-! # Transporting a branch and its observers across an open-bag key
Only private source coordinates are renamed. The codomain of an answer
is the caller's own term language. Reindex the selected occurrence as
well as the request's variables. Unapplied equations cannot be discarded. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagReadback
open Mettapedia.Logic.LP UnificationRenaming NameAlignment OpenBagVariants
open JointPartRequests PrincipalPart
variable {σ : LPSignature}

def across (e : Equiv.Perm σ.vars) (δ : Subst σ) : Subst σ := fun w => δ (e.symm w)

theorem read (e : Equiv.Perm σ.vars) (δ : Subst σ) (t : Term σ) :
    (across e δ).applyTerm (rename e t) = δ.applyTerm t := by
  induction t with
  | var v => simp [across,Subst.applyTerm,rename]
  | const => rfl
  | app f ts ih => simp only [rename_app,Subst.applyTerm_app,ih]

theorem bag_read {F : Finset σ.vars} {xs ys : List (Term σ)} {e : Equiv.Perm σ.vars}
    (h : Transports F xs ys e) (δ : Subst σ) :
    (xs.map δ.applyTerm).Perm (ys.map (across e δ).applyTerm) ∧ ∀ v ∈ F, across e δ v = δ v := by
  refine ⟨?_,fun v mem => congrArg δ (by apply e.injective; simpa using (h.1 v mem).symm)⟩
  simpa only [List.map_map,Function.comp_def,read] using h.2.map (across e δ).applyTerm

theorem models (e : Equiv.Perm σ.vars) (δ : Subst σ) (k : Knowledge σ) :
    Unifies (across e δ) (equations e k) ↔ Unifies δ k := by
  constructor
  · intro h p hp
    have eq := h _ (List.mem_map_of_mem (f := fun t : Term σ × Term σ => (rename e t.1,rename e t.2)) hp)
    simpa only [read] using eq
  · intro h p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    simpa only [read] using h q hq

def query (e : Equiv.Perm σ.vars) (o : Equiv.Perm Nat) (q : Request σ Nat) : Request σ Nat :=
  ⟨o q.occurrence,q.path,rename e q.wanted⟩

theorem holds {xs ys : List (Term σ)} (e : Equiv.Perm σ.vars) (o : Equiv.Perm Nat)
    (locations : ∀ i, ys[o i]? = xs[i]?.map (rename e)) (δ : Subst σ) (q : Request σ Nat) :
    Holds (fun i => ys[i]?) (across e δ) (query e o q) ↔ Holds (fun i => xs[i]?) δ q := by
  cases h : xs[q.occurrence]? <;> simp [Holds,query,locations,h,read]

theorem valuation_equiv (e : Equiv.Perm σ.vars) :
    Function.Bijective (across (σ := σ) e) := by
  constructor
  · intro l r eq; funext v
    simpa [across] using congrFun eq (e v)
  · intro η; exact ⟨across e.symm η,by funext v; simp [across]⟩

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- Every existential, universal and inconsistent answer agrees after the
same witness relocates both the query and outstanding knowledge. This does
not say that the original physical occurrence number is stable. -/
theorem waiting {F : Finset σ.vars} {xs ys : List (Term σ)} {e : Equiv.Perm σ.vars}
    (h : Transports F xs ys e) :
    ∃ o : Equiv.Perm Nat, (∀ i, ys[o i]? = xs[i]?.map (rename e)) ∧
      (∀ i, xs.length ≤ i → o i = i) ∧
      ∀ (s : FinitePortWaiting.Supply σ) (k : Knowledge σ) (qs : List (Request σ Nat)),
        FinitePortWaiting.askAll s (fun i => xs[i]?) k qs =
        FinitePortWaiting.askAll s (fun i => ys[i]?) (equations e k) (qs.map (query e o)) := by
  obtain ⟨o,reads,unused⟩ := BagOccurrences.relocation h.2
  have loc : ∀ i, ys[o i]? = xs[i]?.map (rename e) := by simpa using reads
  refine ⟨o,loc,by simpa using unused,?_⟩
  intro s k qs
  let src : World σ Nat := fun i => xs[i]?
  let dst : World σ Nat := fun i => ys[i]?
  have sat (δ : Subst σ) : JointPartWaiting.Satisfies dst (qs.map (query e o)) (across e δ) ↔
      JointPartWaiting.Satisfies src qs δ := by simp [JointPartWaiting.Satisfies,dst,src,holds e o loc]
  have liftEx (P Q : Subst σ → Prop) (b : ∀ δ, Q (across e δ) ↔ P δ) :
      (∃ δ, P δ) ↔ ∃ η, Q η := by
    refine ⟨fun ⟨δ,p⟩ => ⟨_,(b δ).mpr p⟩,?_⟩
    rintro ⟨η,q⟩; obtain ⟨δ,rfl⟩ := (valuation_equiv e).2 η; exact ⟨_,(b δ).mp q⟩
  have cons_ : ConjunctiveUnification.Unifiable k ↔ ConjunctiveUnification.Unifiable (equations e k) :=
    liftEx _ _ (fun δ => models e δ k)
  have may : JointPortPossibility.possible src k qs ↔ JointPortPossibility.possible dst (equations e k) (qs.map (query e o)) :=
    liftEx _ _ (fun δ => and_congr (models e δ k) (sat δ))
  have no : (∃ δ,Unifies δ k ∧ ¬JointPartWaiting.Satisfies src qs δ) ↔
      ∃ η,Unifies η (equations e k) ∧ ¬JointPartWaiting.Satisfies dst (qs.map (query e o)) η :=
    liftEx _ _ (fun δ => and_congr (models e δ k) (not_congr (sat δ)))
  have must_ : (∀ δ,Unifies δ k → JointPartWaiting.Satisfies src qs δ) ↔
      ∀ η,Unifies η (equations e k) → JointPartWaiting.Satisfies dst (qs.map (query e o)) η := by
    classical
    simpa using not_congr no
  obtain ⟨a,b,c,d⟩ := FinitePortWaiting.answers s src k qs
  obtain ⟨a',b',c',d'⟩ := FinitePortWaiting.answers s dst (equations e k) (qs.map (query e o))
  change FinitePortWaiting.askAll s src k qs = _
  cases ans : FinitePortWaiting.askAll s src k qs with
  | inconsistent => exact (a'.mpr ((not_congr cons_).mp (a.mp ans))).symm
  | entailed => exact (b'.mpr ((and_congr cons_ must_).mp (b.mp ans))).symm
  | undecided => exact (c'.mpr ((and_congr may no).mp (c.mp ans))).symm
  | apart => exact (d'.mpr ((and_congr cons_ (not_congr may)).mp (d.mp ans))).symm

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagReadback
