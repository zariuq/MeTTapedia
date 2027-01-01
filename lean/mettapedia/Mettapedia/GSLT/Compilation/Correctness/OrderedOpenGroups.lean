module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedOpenRows

/-!
# Open quantified derivations

The group rule reads the entire input vector at each assignment.
Its members are introduced at the declared local sites. A caller
inside the first member sees precisely its own extended assignment.
The subsequent members restart from the original assignment. Their
recursive hypotheses are concatenated position by position.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open ContextSubstitution (Assignment substitute lift)

open EngineCoded.Schematic.Uniform
open Conversion (Claim Label rules dataOf)

open Change (assign)

def Proof.applyTo (σ : Assignment) (w : Proof) := ((assign σ).proof w).erase

theorem assignedList (σ : Assignment) (ws : List Proof) (j : Nat) :
    eraseList ((assign σ).proofs (fun _ => true) j ws) = ws.map (Proof.applyTo σ) := by
  induction ws generalizing j with
  | nil => rfl
  | cons w ws ih => simp [Change.proofs,eraseList,ih,Proof.applyTo]

theorem applied_group (σ : Assignment) (ws : List Proof) :
    (Proof.group ws).applyTo σ = .forAll (ws.map (Proof.applyTo σ)) := by
  rw [Proof.applyTo,Change.proof,Proof.erase,assignedList]

variable {D : Type} {v : View} {E : RelationEnv} {L : LanguageDef.Source} {s : Frame}
    {bs z : D → Bindings} {marks : D → List Mark} {ws : D → List Witness}
    {x col : String} {p : Premise} {ts : D → List Pattern} {i : Nat}

theorem group_build
    (hit : ∀ δ, Native.one v E L s (bs δ) (.forAll col x p) (.forAll (ws δ)) =
      some (marks δ,z δ))
    (body : ∀ (us : D → List Pattern) (ms : D → List Mark),
      (∀ δ, members v E L (schematic.localSites s col x p) (bs δ) x p 0 (us δ) (ws δ) = some (ms δ)) →
      Built E L ms (fun δ => .members (schematic.localSites s col x p)
        (bs δ) x p (us δ) (ws δ))) :
    Built E L marks (fun δ => .premise s (bs δ) (.forAll col x p) (.forAll (ws δ)) (z δ)) := by
  choose k us ms found read observed same using fun δ => (group_iff ..).mp (hit δ)
  obtain ⟨slots,listed,proof⟩ := body us ms read
  refine ⟨slots,fun δ => ?_,fun Γ provided => ?_⟩
  · rw [observed]
    exact listed δ
  · refine .infer (fun _ => .forAll) [fun δ => .members (schematic.localSites s col x p)
      (bs δ) x p (us δ) (ws δ)] ?_ ?_
    · intro δ
      simp only [rules,Conversion.forAllRule,Conversion.premiseForAll,Conversion.witnessForAll,
        found,Option.bind_some,same]
      simp [collectionView]
    · intro i
      match i with
      | ⟨0,_⟩ => exact proof Γ provided

theorem member_build {u : D → Pattern} {w : D → Witness} {mid : D → Bindings}
    {here rest : D → List Mark}
    (seen : ∀ δ, marks δ = .member i (u δ) :: (here δ ++ rest δ))
    (head : Built E L here (fun δ => .premise s
      (bindParameter (bs δ) x (u δ)) p (w δ) (mid δ)))
    (tail : Built E L rest (fun δ => .members s (bs δ) x p (ts δ) (ws δ))) :
    Built E L marks (fun δ => .members s (bs δ) x p (u δ :: ts δ) (w δ :: ws δ)) := by
  obtain ⟨xs,first,left⟩ := head
  obtain ⟨ys,last,right⟩ := tail
  refine ⟨xs ++ ys,fun δ => ?_,fun Γ provided => ?_⟩
  · rw [seen]
    change calls (here δ ++ rest δ) = _
    rw [calls_append,first,last,List.map_append]
  · refine .infer (fun δ => .cons (mid δ))
      [fun δ => .premise s (bindParameter (bs δ) x (u δ)) p (w δ) (mid δ),
       fun δ => .members s (bs δ) x p (ts δ) (ws δ)] (fun _ => rfl) ?_
    intro i
    match i with
    | ⟨0,_⟩ => exact left Γ (take_left provided)
    | ⟨1,_⟩ => exact right Γ (take_right provided)

theorem member_cons {t : List Pattern} {b : Bindings} {w : Witness}
    {ws : List Witness} {ms : List Mark}
    (seen : members v E L s b x p i t (w :: ws) = some ms) :
    ∃ u ts head z tail, t = u :: ts ∧
      Native.one v E L s (bindParameter b x u) p w = some (head,z) ∧
      members v E L s b x p (i+1) ts ws = some tail ∧ ms = .member i u :: (head ++ tail) := by
  cases t with
  | nil => contradiction
  | cons u ts =>
    simp only [members,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at seen
    obtain ⟨⟨head,z⟩,first,tail,rest,rfl⟩ := seen
    exact ⟨_,_,_,_,_,rfl,first,rest,rfl⟩

variable (σ : D → Assignment)

mutual
theorem buildOne : ∀ (w : Proof) {s : Frame} {bs z : D → Bindings} {p : Premise}
    {marks : D → List Mark} {d : Nat} {raw : Witness},
    recordOne L d s p raw = some w →
    (∀ δ, Native.one v E L s (bs δ) p (w.applyTo (σ δ)) = some (marks δ,z δ)) →
    Built E L marks (fun δ => .premise s (bs δ) p (w.applyTo (σ δ)) (z δ))
  | .base ..,_,_,_,_,_,_,_,_,hit => base_line hit
  | .step ..,_,_,_,_,_,_,_,_,hit => step_line hit
  | .rule ..,_,_,_,_,_,_,raw,h,_ => by
    cases raw <;> simp only [recordOne,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at h
    case rule => contradiction
    case base => split at h <;> simp at h
    case premiseStep => obtain ⟨_,_,_,_,eq⟩ := h;contradiction
    case forAll => split at h <;> simp [Option.bind_eq_some_iff] at h
  | .group ws,s,bs,z,p,marks,d,raw,h,hit => by
    cases raw <;> simp only [recordOne,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at h
    case rule => contradiction
    case base => split at h <;> simp at h
    case premiseStep => obtain ⟨_,_,_,_,eq⟩ := h;contradiction
    case forAll bodies =>
      cases p <;> try cases h
      simp only [Option.bind_eq_some_iff,Option.some.injEq,Proof.group.injEq] at h
      obtain ⟨_,ok,rfl⟩ := h
      simp only [applied_group] at hit ⊢
      refine group_build hit ?_
      exact fun _ _ read => buildMembers _ 0 ok read

theorem buildMembers : ∀ (ws : List Proof) (i : Nat) {s : Frame} {bs : D → Bindings}
    {p : Premise} {x : String} {ts : D → List Pattern} {marks : D → List Mark}
    {d : Nat} {raw : List Witness}, recordMembers L d s p raw = some ws →
    (∀ δ, members v E L s (bs δ) x p i (ts δ) (ws.map (Proof.applyTo (σ δ))) = some (marks δ)) →
    Built E L marks (fun δ => .members s (bs δ) x p (ts δ) (ws.map (Proof.applyTo (σ δ))))
  | [],_,s,bs,p,x,ts,marks,_,_,_,hit => by
    have empty (δ : D) : ts δ = [] ∧ marks δ = [] := by
      have seen := hit δ
      cases h : ts δ <;> rw [h] at seen
      · exact ⟨rfl,(Option.some.inj seen).symm⟩
      · contradiction
    refine ⟨[],fun δ => by rw [(empty δ).2];rfl,fun _ _ => ?_⟩
    refine .infer (fun _ => .nil) [] (fun δ => ?_) (fun i => Fin.elim0 i)
    rw [(empty δ).1]
    rfl
  | w :: ws,i,s,bs,p,x,ts,marks,d,raw,h,hit => by
    cases raw <;> try cases h
    simp only [recordMembers,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,List.cons.injEq] at h
    obtain ⟨_,ok,_,more,rfl,rfl⟩ := h
    simp only [List.map_cons] at hit ⊢
    choose u rest head z tail split first later seen using fun δ => member_cons (hit δ)
    simp only [split]
    exact member_build seen (buildOne _ ok first) (buildMembers _ (i+1) more later)
end

#print axioms buildOne
#print axioms buildMembers

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped
