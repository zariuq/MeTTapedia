module

public import Mettapedia.GSLT.Causality.SemiringFactDeltas

/-! # Transport of positive inference increments
A semiring homomorphism transports the new summands themselves, not just
the endpoint totals. Reordering premise factors needs commutativity;
changing scalar observers does not. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Causality.ResourceInteraction.Deltas

variable {R K L : Type*}

theorem map_sweep [Semiring K] [Semiring L] (φ : K →+* L)
    (old fresh : R → K) (rs : List R) :
    (φ (sweep old fresh rs).1,φ (sweep old fresh rs).2)=sweep (φ ∘ old) (φ ∘ fresh) rs := by
  induction rs with
  | nil => simp [sweep]
  | cons r rs ih =>
    have left := congrArg Prod.fst ih
    have right := congrArg Prod.snd ih
    simpa [sweep,map_mul,map_add,Function.comp_def] using
      (show (φ (old r)+φ (fresh r)) * φ (sweep old fresh rs).1=
           (φ (old r)+φ (fresh r)) * (sweep (φ ∘ old) (φ ∘ fresh) rs).1 ∧
        φ (fresh r)*φ (sweep old fresh rs).1+φ (old r)*φ (sweep old fresh rs).2 =
           φ (fresh r)*(sweep (φ ∘ old) (φ ∘ fresh) rs).1+φ (old r)*(sweep (φ ∘ old) (φ ∘ fresh) rs).2 from
        ⟨congrArg (_ * ·) left,congrArg₂ (·+·) (congrArg (_ * ·) left) (congrArg (_ * ·) right)⟩)

theorem sweep_perm [CommSemiring K] (old fresh : R → K) {xs ys : List R} (p : xs.Perm ys) :
    sweep old fresh xs=sweep old fresh ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [sweep,ih]
  | swap x y rest =>
    simp only [sweep,Prod.mk.injEq]; constructor <;> ring
  | trans _ _ a b => exact a.trans b

variable [DecidableEq R] [CommSemiring K] (S : System R) (l : Layout S)

theorem layout_increment (other : Layout S) (es : List S.Entry) (w : S.Entry → K) (old fresh : R → K) :
    increment S l es w old fresh=increment S other es w old fresh := by
  funext r
  apply congrArg List.sum; apply List.map_congr_left; intro e _
  have scope := Multiset.coe_eq_coe.mp ((l.exact e).trans (other.exact e).symm)
  simp only [contribution,sweep_perm old fresh scope]

theorem map_increment [CommSemiring L] (φ : K →+* L) (es : List S.Entry) (w : S.Entry → K) (old fresh : R → K) :
    φ ∘ increment S l es w old fresh=increment S l es (φ ∘ w) (φ ∘ old) (φ ∘ fresh) := by
  funext r
  simp only [Function.comp_apply,increment,contribution,map_list_sum,List.map_map]
  apply congrArg List.sum; apply List.map_congr_left; intro e _
  dsimp only [Function.comp_apply]
  rw [map_mul,map_natCast,map_mul]
  exact congrArg (_ * ·) (congrArg (_ * ·) (congrArg Prod.snd (map_sweep φ old fresh (l.args e))))

def State.project [CommSemiring L] (φ : K →+* L) (s : State R K) : State R L :=
  ⟨φ ∘ s.before,φ ∘ s.fresh⟩
theorem map_after [CommSemiring L] (φ : K →+* L) (es : List S.Entry) (seed : R → K) (w : S.Entry → K) (n : Nat) :
    (after S l es seed w n).project φ=after S l es (φ ∘ seed) (φ ∘ w) n := by
  induction n with
  | zero =>
    apply State.ext
    · funext r; exact map_zero φ
    · change (fun r => φ (S.kStep es seed w 0 r))=S.kStep es (φ ∘ seed) (φ ∘ w) 0
      rw [S.map_kStep]; congr 1; funext r; exact map_zero φ
  | succ n ih =>
    rw [after,after,← ih]; apply State.ext
    · funext r; exact map_add φ _ _
    · exact map_increment S l φ ..

theorem filtered_after (es : List S.Entry) (keep : S.Entry → Bool) (seed : R → K) (w : S.Entry → K) (n : Nat) :
    after S l es seed (fun e => if keep e then w e else 0) n=after S l (es.filter keep) seed w n := by
  have first : start S es seed (fun e => if keep e then w e else 0)=start S (es.filter keep) seed w := by
    refine State.ext rfl ?_; funext r
    simp only [start,System.kStep]; congr 1
    induction es with
    | nil => rfl
    | cons e rest ih => cases h : keep e <;> simp [h,System.firingValue] at ih ⊢ <;> rw [ih]
  have next (s : State R K) : advance S l es (fun e => if keep e then w e else 0) s=advance S l (es.filter keep) w s := by
    refine State.ext rfl ?_; funext r
    simp only [advance,increment]
    clear first
    induction es with
    | nil => rfl
    | cons e rest ih => cases h : keep e <;> simp [h,contribution] at ih ⊢ <;> rw [ih]
  induction n with
  | zero => exact first
  | succ n ih => rw [after,after,ih,next]

end Mettapedia.GSLT.Causality.ResourceInteraction.Deltas
