module

public import TCalcSpec.Theory

/-!
# The check writes out an unknown left standing for an unknown

The specification's check writes terms out with `hoWrite`: instantiate, then perform the
applications that exposes. On the terms the check reads it agrees with writing out by structure
(`hoSW`) when the solution is η-long there (`TCalcSpec.Theory.hoWrite_sw`). The solver's own
solution is not η-long everywhere: where it leaves an applied unknown unbound, its value is an
unknown (or none), and the application `(@apply $w a …)` stays as it is, under both readings.

This file proves the writer law for every applied unknown that is η-long or stands for an unknown
(`WritableHead`): `hoWrite_sw_of_writable`. TCalcSpec's `hoWrite_sw` is its η-long case.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification

open TCalcSpec
open TCalcSpec.HigherOrder
open TCalcSpec.Theory

/-- **An applied unknown the writer writes out by structure**: η-long, or standing for an unknown,
where the application stays as it is. -/
def WritableHead (τ : HOSolution) (p : VarKey × List Term) : Prop :=
  HOEtaLongP τ p ∨ ∃ w, hoValue τ p.1 = hoTermOfKey w

mutual
/-- **Writing out is writing out by structure** on a term with nothing left to perform and no
text, with enough steps, wherever each applied unknown is η-long or stands for an unknown. -/
theorem hoWr_sw_of_writable {τ : HOSolution} (hw : τ.Written) : ∀ (k d : Nat) (t : Term),
    hoSize t ≤ k → hoIsNormal t = true → hoHasText t = false → (∀ p ∈ hoHeads t, WritableHead τ p) →
    hoNormFuel false k (hoInstance τ d t) = hoSW τ d t ∧ hoIsNormal (hoSW τ d t) = true
  | k, d, .var i, _, _, _, _ => by
      simp only [hoInstance, hoSW, hoSWKey]
      cases hv : τ (.vFrame i) with
      | none => exact ⟨hoNormFuel_var k _ rfl, rfl⟩
      | some v =>
          have hn := hw _ v hv
          exact ⟨hoNormFuel_lift hn k d, by rw [hoIsNormal_lift]; exact hn⟩
  | k, d, .loc i, _, _, _, _ => by
      simp only [hoInstance, hoSW, hoSWKey]
      cases hv : τ (.vLocal i) with
      | none => exact ⟨hoNormFuel_var k _ rfl, rfl⟩
      | some v =>
          have hn := hw _ v hv
          exact ⟨hoNormFuel_lift hn k d, by rw [hoIsNormal_lift]; exact hn⟩
  | k, d, .lam b, hs, hn, ht, hl => by
      have hk : hoSize b + 1 ≤ k := hs
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨e, n⟩ := hoWr_sw_of_writable hw k' (d + 1) b (by omega) (by simpa [hoIsNormal] using hn)
        (by simpa [hoHasText] using ht) (fun p hp => hl p (by simpa [hoHeads] using hp))
      have eq1 : hoNormFuel false (k' + 1) (hoInstance τ d (.lam b)) = hoSW τ d (.lam b) := by
        simp only [hoInstance, hoNormFuel, hoSW, e]
      refine ⟨eq1, ?_⟩
      simp only [hoSW, hoIsNormal]
      exact n
  | k, d, .app f args, hs, hn, ht, hl => by
      have hk : hoSizeList args + 1 ≤ k := hs
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hsa : hoSizeList args ≤ k' := by omega
      have htf : f ≠ "@text" := by
        intro e; subst e; simp [hoHasText] at ht
      have htl : hoHasTextList args = false := by
        simp only [hoHasText, Bool.or_eq_false_iff] at ht; exact ht.2
      have hnl : hoIsNormalList args = true := by
        simp only [hoIsNormal, Bool.and_eq_true] at hn; exact hn.1
      have hll : ∀ p ∈ hoHeadsList args, WritableHead τ p := fun p hp => hl p (hoHeads_app_sub f args p hp)
      rw [hoInstance_app_notext τ d args htf]
      by_cases hf : f = "@apply"
      · subst hf
        rcases args with _ | ⟨h, _ | ⟨a, rest⟩⟩
        · have eq1 : hoNormFuel false (k' + 1) (.app "@apply" (hoInstanceList τ d [])) =
              hoSW τ d (.app "@apply" []) := by
            simp only [hoNormFuel, hoInstanceList, hoNormListFuel_nil, beq_self_eq_true, ↓reduceIte,
              hoSW, hoSWList, hoSWAppFrom]
          refine ⟨eq1, ?_⟩
          simp only [hoSW, hoSWList, hoSWAppFrom, ↓reduceIte]
          rfl
        · have hn' := hn
          simp only [hoIsNormal, Bool.and_eq_true, beq_self_eq_true, ↓reduceIte] at hn'
          simp [hoApplyArgsNormal] at hn'
        · have hsz : max (hoSize h) (hoSizeList (a :: rest)) + 1 ≤ k' := hsa
          obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
          have hsh : hoSize h ≤ k'' := by omega
          have hsr : hoSizeList (a :: rest) ≤ k'' := by omega
          have hnl' : hoIsNormal h = true ∧ hoIsNormalList (a :: rest) = true := by
            simpa [hoIsNormalList] using hnl
          have htl' : hoHasText h = false ∧ hoHasTextList (a :: rest) = false := by
            simpa [hoHasTextList] using htl
          cases hk : hoKeyOf h with
          | some key =>
              have hh : h = hoTermOfKey key := by
                cases h <;> simp [hoKeyOf] at hk <;> subst hk <;> rfl
              subst hh
              have hhead : (key, a :: rest) ∈ hoHeads (.app "@apply" (hoTermOfKey key :: a :: rest)) := by
                simp [hoHeads, hoHeadOf, hk]
              obtain ⟨erest, nrest⟩ := hoWrList_sw_of_writable hw k'' d (a :: rest) hsr hnl'.2 htl'.2
                (fun p hp => hll p (hoHeadsList_cons_sub_right _ _ p hp))
              have hW : hoSWList τ d (a :: rest) ≠ [] := by simp [hoSWList]
              have hlen : (hoSWList τ d (a :: rest)).length = (a :: rest).length := hoSWList_length τ d _
              obtain ⟨w1, wrest, hw1⟩ := List.exists_cons_of_ne_nil hW
              have hsw0 : hoSW τ d (.app "@apply" (hoTermOfKey key :: a :: rest)) =
                  hoSWApply τ d key (hoSWList τ d (a :: rest)) := by
                simp only [hoSW]
                rw [show hoSWList τ d (hoTermOfKey key :: a :: rest) =
                    hoSW τ d (hoTermOfKey key) :: hoSWList τ d (a :: rest) from rfl,
                  hoSWAppFrom_apply τ d _ a rest _ _ key hk]
              rcases hl _ hhead with ⟨v, b, hv, hb, hcase⟩ | ⟨w, stuck⟩
              · simp only at hv hb hcase
                have hvn := hw _ v hv
                have hinst : hoInstance τ d (hoTermOfKey key) = hoLift d v := by
                  cases key <;> simp [hoTermOfKey, hoInstance, hv]
                have hvl : v = hoLams (hoSWList τ d (a :: rest)).length b := by
                  rw [hlen]; exact hoPeel_lams _ _ _ hb
                have hlift : hoLift d v = .lam (hoRen (hoUp (fun i => i + d)) (hoLams (wrest.length) b)) := by
                  rw [hvl, hw1, hoLift_eq_ren]; rfl
                have hargs' : hoNormListFuel false (k'' + 1) (hoInstanceList τ d (hoTermOfKey key :: a :: rest)) =
                    .lam (hoRen (hoUp (fun i => i + d)) (hoLams wrest.length b)) :: w1 :: wrest := by
                  simp only [hoInstanceList, hoNormListFuel]
                  rw [hinst, hoNormFuel_lift hvn, ← hoInstanceList, erest, hlift, hw1]
                rw [hoNormFuel_apply_lam hargs', ← hlift, ← hw1, hvl, hoBetaApply_lift]
                have hsw : hoSW τ d (.app "@apply" (hoTermOfKey key :: a :: rest)) =
                    hoSubst (hoBetaMap d (hoSWList τ d (a :: rest))) b := by
                  rw [hsw0]
                  unfold hoSWApply
                  rw [hv]
                  simp only [hlen, hb]
                have hbn : hoIsNormal b = true := hoIsNormal_peel _ _ _ hb hvn
                have hres : hoIsNormal (hoSubst (hoBetaMap d (hoSWList τ d (a :: rest))) b) = true := by
                  rcases hcase with hsp | hcl
                  · have hat : ∀ a' ∈ a :: rest, hoIsAtom a' = true := List.all_eq_true.mp hsp
                    rw [hoSWList_atoms τ d _ hat, hoIsNormal_subst_atoms _ (hoBetaMap_atoms d hat)]
                    exact hbn
                  · apply hoIsNormal_subst _ b _ hbn hcl
                    intro j
                    unfold hoBetaMap
                    split
                    · rw [List.getD_eq_getElem?_getD]
                      cases hget : (hoSWList τ d (a :: rest))[(hoSWList τ d (a :: rest)).length - 1 - j]? with
                      | none => rfl
                      | some x =>
                          simp only [Option.getD_some]
                          exact hoIsNormalList_mem nrest (List.mem_of_getElem? hget)
                    · rfl
                rw [hoNormFuel_normal _ _ hres, hsw]
                exact ⟨rfl, hres⟩
              · -- the unknown stands for an unknown: the application stays as it is
                have hinst : hoInstance τ d (hoTermOfKey key) = hoTermOfKey w := by
                  unfold hoValue at stuck
                  cases hv : τ key with
                  | none =>
                      rw [hv] at stuck
                      simp only [Option.getD_none] at stuck
                      rw [← stuck]
                      cases key <;> simp [hoTermOfKey, hoInstance, hv]
                  | some v =>
                      rw [hv] at stuck
                      simp only [Option.getD_some] at stuck
                      subst stuck
                      have lifted : hoInstance τ d (hoTermOfKey key) = hoLift d (hoTermOfKey w) := by
                        cases key with
                        | vFrame i =>
                            rw [show hoTermOfKey (.vFrame i) = .var i from rfl]
                            simp only [hoInstance, hv]
                        | vLocal i =>
                            rw [show hoTermOfKey (.vLocal i) = .loc i from rfl]
                            simp only [hoInstance, hv]
                      rw [lifted, hoLift_termOfKey]
                have hargs' : hoNormListFuel false (k'' + 1) (hoInstanceList τ d (hoTermOfKey key :: a :: rest)) =
                    hoTermOfKey w :: w1 :: wrest := by
                  simp only [hoInstanceList, hoNormListFuel]
                  rw [hinst, hoNormFuel_var _ _ (by cases w <;> rfl), ← hoInstanceList, erest, hw1]
                have notLam : ∀ b, hoTermOfKey w ≠ .lam b := by intro b; cases w <;> simp [hoTermOfKey]
                have notApp : ∀ g y ys, hoTermOfKey w ≠ .app "@apply" (g :: y :: ys) := by
                  intro g y ys; cases w <;> simp [hoTermOfKey]
                rw [hoNormFuel_apply_stuck hargs' notLam notApp]
                have hsw : hoSW τ d (.app "@apply" (hoTermOfKey key :: a :: rest)) =
                    .app "@apply" (hoTermOfKey w :: w1 :: wrest) := by
                  rw [hsw0, hoSWApply_eq τ d key hW, stuck]
                  unfold hoSWApplyV
                  have hnone : hoPeel (hoSWList τ d (a :: rest)).length (hoTermOfKey w) = none := by
                    rw [hw1, List.length_cons]; cases w <;> rfl
                  rw [hnone, hoLift_termOfKey, hw1]
                rw [hsw]
                refine ⟨rfl, ?_⟩
                have nrest' : hoIsNormalList (w1 :: wrest) = true := hw1 ▸ nrest
                simp only [hoIsNormal, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true]
                refine ⟨?_, ?_⟩
                · simp only [hoIsNormalList, Bool.and_eq_true] at nrest' ⊢
                  exact ⟨by cases w <;> rfl, nrest'⟩
                · unfold hoApplyArgsNormal
                  split
                  · next heq => simp at heq
                  · next b _ _ heq => simp only [List.cons.injEq] at heq; exact absurd heq.1 (notLam b)
                  · next g y ys _ _ heq => simp only [List.cons.injEq] at heq; exact absurd heq.1 (notApp g y ys)
                  · rfl
          | none =>
              obtain ⟨e, n⟩ := hoWrList_sw_of_writable hw (k'' + 1) d (h :: a :: rest) (by omega) hnl htl hll
              obtain ⟨hnotlam, hnotapp⟩ := hoSW_rigid_head τ d hn hk
              have hsw : hoSW τ d (.app "@apply" (h :: a :: rest)) =
                  .app "@apply" (hoSWList τ d (h :: a :: rest)) := by
                simp only [hoSW]
                exact hoSWAppFrom_generic τ d _ _ _ (by
                  intro h2 a2 r2 _ e
                  simp only [List.cons.injEq] at e
                  rw [← e.1]; exact hk)
              rw [hsw]
              rw [show hoSWList τ d (h :: a :: rest) = hoSW τ d h :: hoSW τ d a :: hoSWList τ d rest from rfl] at e n ⊢
              rw [hoNormFuel_apply_stuck e hnotlam hnotapp]
              refine ⟨rfl, ?_⟩
              simp only [hoIsNormal, n, Bool.true_and, beq_self_eq_true, ↓reduceIte]
              unfold hoApplyArgsNormal
              split
              · next heq => simp at heq
              · next b _ _ heq => simp only [List.cons.injEq] at heq; exact absurd heq.1 (hnotlam b)
              · next g y ys _ _ heq => simp only [List.cons.injEq] at heq; exact absurd heq.1 (hnotapp g y ys)
              · rfl
      · obtain ⟨e, n⟩ := hoWrList_sw_of_writable hw k' d args hsa hnl htl hll
        rw [hoNormFuel_app_other hf htf, e]
        have hsw : hoSW τ d (.app f args) = .app f (hoSWList τ d args) := by
          simp only [hoSW]
          exact hoSWAppFrom_generic τ d f args _ (fun _ _ _ e _ => absurd e hf)
        rw [hsw]
        refine ⟨rfl, ?_⟩
        have hf' : (f == "@apply") = false := by simpa using hf
        have ht' : (f == "@text") = false := by simpa using htf
        simp [hoIsNormal, n, hf', ht']
  | k, _, .bvar _, _, _, _, _ | k, _, .code _, _, _, _, _ | k, _, .str _, _, _, _, _
  | k, _, .name _, _, _, _, _ | k, _, .fresh _, _, _, _, _ => by
      simp only [hoInstance, hoSW]
      exact ⟨hoNormFuel_var k _ rfl, rfl⟩

theorem hoWrList_sw_of_writable {τ : HOSolution} (hw : τ.Written) : ∀ (k d : Nat) (ts : List Term),
    hoSizeList ts ≤ k → hoIsNormalList ts = true → hoHasTextList ts = false →
    (∀ p ∈ hoHeadsList ts, WritableHead τ p) →
    hoNormListFuel false k (hoInstanceList τ d ts) = hoSWList τ d ts ∧ hoIsNormalList (hoSWList τ d ts) = true
  | k, _, [], _, _, _, _ => by simp [hoInstanceList, hoNormListFuel_nil, hoSWList, hoIsNormalList]
  | k, d, t :: ts, hs, hn, ht, hl => by
      have hk : max (hoSize t) (hoSizeList ts) + 1 ≤ k := hs
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hs : max (hoSize t) (hoSizeList ts) ≤ k' := by omega
      simp only [hoIsNormalList, Bool.and_eq_true] at hn
      simp only [hoHasTextList, Bool.or_eq_false_iff] at ht
      obtain ⟨e1, n1⟩ := hoWr_sw_of_writable hw k' d t (by omega) hn.1 ht.1
        (fun p hp => hl p (hoHeadsList_cons_sub_left _ _ p hp))
      obtain ⟨e2, n2⟩ := hoWrList_sw_of_writable hw k' d ts (by omega) hn.2 ht.2
        (fun p hp => hl p (hoHeadsList_cons_sub_right _ _ p hp))
      have eq1 : hoNormListFuel false (k' + 1) (hoInstanceList τ d (t :: ts)) = hoSWList τ d (t :: ts) := by
        simp only [hoInstanceList, hoNormListFuel, e1, e2, hoSWList]
      refine ⟨eq1, ?_⟩
      simp only [hoSWList, hoIsNormalList, n1, n2, Bool.and_self]
end

/-- The writer law, for a solution that writes out each applied unknown of the term: η-long, or
standing for an unknown. -/
theorem hoWrite_sw_of_writable {τ : HOSolution} (hw : τ.Written) {n : Nat} {t : Term}
    (hs : hoSize t ≤ n) (hn : hoIsNormal t = true) (ht : hoHasText t = false)
    (hl : ∀ p ∈ hoHeads t, WritableHead τ p) :
    hoWrite false n τ t = hoSW τ 0 t := by
  unfold hoWrite
  split
  · exact (hoWr_sw_of_writable hw n 0 t hs hn ht hl).1
  · next h => exact hoInstance_sw_noNorm τ 0 t (by simpa using h)

#print axioms hoWrite_sw_of_writable

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification
