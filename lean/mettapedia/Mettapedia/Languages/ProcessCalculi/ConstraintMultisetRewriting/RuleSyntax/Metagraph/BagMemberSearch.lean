module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMembers

/-! # Occurrence-preserving search without choosing a canonical list order
The reference uses list cuts and never requires a total order on member
values. Only the observation quotients by permutations. Outgoing edges are
a multiset, including when several allocations have the same residual. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMembers
variable {A : Type*}

def search : Nat → List A → List (List A × List A)
  | 0,xs => [([],xs)]
  | n+1,xs => (split xs).flatMap fun (l,v,r) =>
      (search n (l++r)).map fun (vs,rs) => (v::vs,rs)

def observe (x : List A × List A) : List A × Multiset A := (x.1,(x.2 : Multiset A))

theorem search_exact [DecidableEq A] (n : Nat) (xs : List A) :
    ((search n xs).map observe : Multiset _) = selections n (xs : Multiset A) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [selections,← bag_read_exact]
    unfold bagRead
    rw [search,List.map_flatMap,← Multiset.coe_bind,← Multiset.map_coe,Multiset.bind_map]
    apply Multiset.bind_congr
    intro c _
    rcases c with ⟨l,v,r⟩
    dsimp only
    rw [← ih (l++r),Multiset.map_coe,List.map_map,List.map_map]
    rfl

theorem search_perm [DecidableEq A] {xs ys : List A} (p : xs.Perm ys) (n : Nat) :
    ((search n xs).map observe).Perm ((search n ys).map observe) := by
  apply Multiset.coe_eq_coe.mp
  rw [search_exact,search_exact,Multiset.coe_eq_coe.mpr p]

/-- Fixed-pattern source reading: no residual resource is selected twice. -/
theorem answers_iff [DecidableEq A] (xs take : List A) (rest : Multiset A) :
    (take,rest) ∈ (search take.length xs).map observe ↔ (xs : Multiset A) = (take : Multiset A) + rest := by
  change (take,rest) ∈ Multiset.ofList ((search take.length xs).map observe) ↔ _
  rw [search_exact,selections_mem]; simp

/-- An empty demand has one selection, not zero. Each next demand contributes
one factor equal to the number of copies remaining at that point. -/
def ways [DecidableEq A] : List A → Multiset A → Nat
  | [],_ => 1
  | a::xs,b => b.count a * ways xs (b.erase a)

private theorem sum_hits [DecidableEq A] (s : Multiset A) (a : A) (k : Nat) :
    (s.map (fun v => if v = a then k else 0)).sum = s.count a * k := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    by_cases h : x = a
    · subst x; simp [ih,Nat.add_mul,Nat.add_comm]
    · simp [h,Multiset.count_cons_of_ne (Ne.symm h),ih]

theorem count_selected [DecidableEq A] (take : List A) (b : Multiset A) :
    ((selections take.length b).map Prod.fst).count take = ways take b := by
  induction take generalizing b with
  | nil => simp [ways,selections]
  | cons a xs ih =>
    rw [List.length_cons,selections,Multiset.map_bind,Multiset.count_bind]
    unfold choose
    rw [Multiset.map_map]
    have term (v : A) :
        (Multiset.count (a::xs) (((selections xs.length (b.erase v)).map
          (fun (vs,r) => (v::vs,r))).map Prod.fst)) =
        if v = a then ways xs (b.erase a) else 0 := by
      rw [Multiset.map_map]
      have eq : (Prod.fst ∘ fun (vs,r) => (v::vs,r)) = List.cons v ∘ (Prod.fst : List A × Multiset A → List A) := rfl
      rw [eq,← Multiset.map_map]
      by_cases same : v = a
      · subst v; rw [Multiset.count_map_eq_count' _ _ (fun x y h => (List.cons.inj h).2),ih,ite_eq_left rfl]
      · rw [ite_eq_right same,Multiset.count_eq_zero,Multiset.mem_map]
        rintro ⟨_,_,eq⟩; exact same (List.cons.inj eq).1
    change (b.map (fun v => Multiset.count (a::xs) (((selections xs.length (b.erase v)).map
      (fun (vs,r) => (v::vs,r))).map Prod.fst))).sum = _
    rw [funext term,sum_hits]; rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMembers
