module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedScopedReplay
import all Mettapedia.GSLT.Compilation.Correctness.OrderedOpenProofs
import Mettapedia.GSLT.Compilation.Correctness.SchematicConversion

/-!
# Open native rule lines from actual conditional reads

A family of assignments can vary every term in every binding. A
successful local read determines the ordered list of caller positions.
Queries give one reflexive conversion per argument of an actual
compatible reply. Freshness uses the installed guard directly.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open ContextSubstitution (Assignment substitute lift)

open EngineCoded.Schematic.Uniform
open Conversion (Claim Label rules dataOf)

variable {D : Type} {v : View} {E : RelationEnv} {L : LanguageDef.Source}
    {Γ : List (D → Claim)} {s : Frame} {bs z : D → Bindings}
    {p : Premise} {marks : D → List Mark}

/-- The slots in a local observation, in their original order.
The proof of the claim may use the corresponding assumptions at
their indices, including independent occurrences of equal calls. -/
def Built (E : RelationEnv) (L : LanguageDef.Source) (marks : D → List Mark) (q : D → Claim) :=
  ∃ slots : List (D → Call), (∀ δ, calls (marks δ) = slots.map (· δ)) ∧
    ∀ Γ : List (D → Claim), (∀ i : Fin slots.length,
      Open E L Γ (fun δ => (slots.get i δ).claim)) → Open E L Γ q

def requests (slots : List (D → Call)) := slots.map fun c δ => (c δ).claim

theorem Built.opened {q : D → Claim} (h : Built E L marks q) :
    ∃ slots, (∀ δ, calls (marks δ) = slots.map (· δ)) ∧ Open E L (requests slots) q := by
  obtain ⟨slots,hit,build⟩ := h
  refine ⟨slots,hit,build _ ?_⟩
  intro i
  let j : Fin (requests slots).length := ⟨i,by simp [requests]⟩
  have eq : (fun δ => (slots.get i δ).claim) = (requests slots).get j := by
    funext δ
    simp [requests,j]
  rw [eq]
  exact .caller j

theorem take_left {xs ys : List (D → Call)}
    (ok : ∀ i : Fin (xs ++ ys).length, Open E L Γ (fun δ => ((xs ++ ys).get i δ).claim)) :
    ∀ i : Fin xs.length, Open E L Γ (fun δ => (xs.get i δ).claim) := by
  intro i
  have hit := ok ⟨i,by rw [List.length_append];omega⟩
  simpa only [List.get_eq_getElem,List.getElem_append_left i.isLt] using hit

theorem take_right {xs ys : List (D → Call)}
    (ok : ∀ i : Fin (xs ++ ys).length, Open E L Γ (fun δ => ((xs ++ ys).get i δ).claim)) :
    ∀ i : Fin ys.length, Open E L Γ (fun δ => (ys.get i δ).claim) := by
  intro i
  have hit := ok ⟨xs.length + i,by rw [List.length_append];omega⟩
  have eq : (xs ++ ys).get ⟨xs.length + i,by rw [List.length_append];omega⟩ = ys.get i := by
    rw [List.get_eq_getElem,List.getElem_append_right (Nat.le_add_right ..),List.get_eq_getElem]
    exact getElem_congr rfl (Nat.add_sub_cancel_left _ _) _
  rw [eq] at hit
  exact hit

theorem reflexive_fields (xs : List Pattern) (n : Nat) (len : xs.length = n) :
    (xs.zip xs).map (fun p => Claim.conv p.1 p.2) =
      List.ofFn fun i : Fin n =>
        let t := xs.get ⟨i,by rw [len];exact i.isLt⟩
        Claim.conv t t := by
  subst n
  have eq : List.ofFn (fun i : Fin xs.length => Claim.conv (xs.get i) (xs.get i)) =
      xs.map (fun x => Claim.conv x x) := by
    conv_rhs => rw [← List.ofFn_get xs,List.map_ofFn]
    rfl
  change _ = List.ofFn (fun i : Fin xs.length => Claim.conv (xs.get i) (xs.get i))
  rw [eq]
  clear eq
  induction xs <;> simp [*]

theorem query_line {args : List Pattern} {relation : String}
    (good : ∀ δ, z δ ∈ Guard.observe (some s) E L (bs δ) (.relationQuery relation args)) :
    Open E L Γ (fun δ => .premise s (bs δ) (.relationQuery relation args) (.base (z δ)) (z δ)) := by
  choose r rows using fun δ => List.exists_mem_of_ne_nil _ (replies_iff.mpr (good δ))
  have accepted (δ : D) := (mem_replies (r δ)).mp (rows δ)
  have length (δ : D) : (r δ).tuple.length = args.length :=
    SchematicConversion.readFields_length s (bs δ) 0 args _ (accepted δ).2.1
  let t (i : Fin args.length) (δ : D) :=
    (r δ).tuple.get ⟨i,by rw [length];exact i.isLt⟩
  let children := List.ofFn fun i δ => Claim.conv (t i δ) (t i δ)
  refine .infer (fun δ => .query (r δ).tuple (r δ).tuple (r δ).extension) children ?_ ?_
  · intro δ
    obtain ⟨provided,matched,merged⟩ := accepted δ
    simp only [rules,Conversion.queryRule,Conversion.premiseQuery,Conversion.witnessBase,
      decide_true,Conversion.offered_eq E L,Conversion.listed_iff.mpr provided,
      Conversion.listed_iff.mpr matched,merged,Bool.and_self,ite_true]
    rw [reflexive_fields _ _ (length δ)]
    simp only [children,List.map_ofFn]
    rfl
  · intro i
    obtain ⟨j,eq⟩ := List.mem_ofFn.mp (List.get_mem children i)
    rw [← eq]
    exact Open.refl (t j)

theorem base_line {result : D → Bindings}
    (seen : ∀ δ, Native.one v E L s (bs δ) p (.base (result δ)) = some (marks δ,z δ)) :
    Built E L marks (fun δ => .premise s (bs δ) p (.base (result δ)) (z δ)) := by
  have facts (δ : D) : result δ = z δ ∧ calls (marks δ) = [] ∧ isBase p ∧
      z δ ∈ Guard.observe (some s) E L (bs δ) p := by
    have read := seen δ
    rw [Native.one] at read
    obtain ⟨m,first,eq⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨same,out⟩ := Prod.mk.inj eq
    refine ⟨out,?_,?_⟩
    · rw [← same]
      simp [calls,base_empty v E L first]
    · rw [← out]
      exact (base_iff v E L).mp ⟨_,first⟩
  refine ⟨[],fun δ => (facts δ).2.1,fun Γ _ => ?_⟩
  have eq : result = z := funext fun δ => (facts δ).1
  subst result
  have good := fun δ => (facts δ).2.2.2
  cases p with
  | relationQuery => exact query_line good
  | freshness test =>
    refine .infer (fun _ => .fresh) [] (fun δ => ?_) (fun i => Fin.elim0 i)
    have h := good δ
    rw [Guard.read_fresh] at h
    simp [rules,Conversion.freshRule,Conversion.premiseFresh,Conversion.witnessBase,
      Conversion.listed_iff.mpr h]
  | _ =>
    refine .infer (fun _ => .fresh) [] (fun δ => ?_) (fun i => Fin.elim0 i)
    exact nomatch (facts δ).2.2.1

theorem step_line {w : D → Witness} {y : D → Pattern} {ms result : D → Bindings}
    (seen : ∀ δ, Native.one v E L s (bs δ) p
      (.premiseStep (w δ) (y δ) (ms δ) (result δ)) = some (marks δ,z δ)) :
    Built E L marks (fun δ => .premise s (bs δ) p
      (.premiseStep (w δ) (y δ) (ms δ) (result δ)) (z δ)) := by
  have split (δ : D) : ∃ c, extract s (bs δ) p (.premiseStep (w δ) (y δ) (ms δ) (result δ)) =
      some (c,z δ) ∧ calls (marks δ) = [c] := by
    have read := seen δ
    rw [Native.one] at read
    obtain ⟨⟨c,b⟩,hit,eq⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨same,out⟩ := Prod.mk.inj eq
    exact ⟨c,by rw [← out];exact hit,by rw [← same];rfl⟩
  choose c hit list using split
  refine ⟨[c],list,fun Γ ok => ?_⟩
  exact Open.premise _ (fun δ => (c δ).start) (fun δ => (c δ).start)
    (fun δ => (c δ).finish) (fun δ => (c δ).finish) (fun δ => (c δ).finish)
    (fun δ => (c δ).proof) (fun δ => Ordered.local_line (hit δ))
    (Open.refl _) (ok ⟨0,Nat.zero_lt_succ _⟩) (Open.refl _) (Open.refl _)

#print axioms query_line
#print axioms base_line
#print axioms step_line

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped
