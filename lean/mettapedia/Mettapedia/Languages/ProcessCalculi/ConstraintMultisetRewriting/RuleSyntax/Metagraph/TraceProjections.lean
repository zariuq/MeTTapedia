module

public import Mathlib.Data.List.Perm.Basic

/-! # A finite key for words modulo the licensed adjacent exchanges
For a symmetric, irreflexive independence test, record the word projected
onto each *dependent* pair of labels, including each diagonal. A class
preserves the order of dependent events and the multiplicity of repeated
events. The converse proof exposes a movable head one swap at a time; it
does not identify histories by their final stores. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceProjections
variable {I : Type*}

structure Independence (I : Type*) where
  swap : I → I → Bool
  symmetric : ∀ a b, swap a b = swap b a
  diagonal : ∀ a, swap a a = false

inductive Related (d : Independence I) : List I → List I → Prop where
  | refl (xs) : Related d xs xs
  | head (a) : Related d xs ys → Related d (a::xs) (a::ys)
  | exchange (a b) (xs) : d.swap a b = true → Related d (a::b::xs) (b::a::xs)
  | trans : Related d xs ys → Related d ys zs → Related d xs zs

variable {d : Independence I}

theorem Related.symm (p : Related d xs ys) : Related d ys xs := by
  induction p with
  | refl => exact .refl _
  | head _ _ ih => exact .head _ ih
  | exchange a b xs ok => exact .exchange _ _ xs ((d.symmetric b a).trans ok)
  | trans _ _ l r => exact .trans r l

theorem Related.append_right (p : Related d xs ys) (tail : List I) :
    Related d (xs++tail) (ys++tail) := by
  induction p with
  | refl => exact .refl _
  | head _ _ ih => exact .head _ ih
  | exchange a b _ ok => exact .exchange a b _ ok
  | trans _ _ l r => exact .trans l r

variable [DecidableEq I]

def keep (a b v : I) := decide (v = a ∨ v = b)
def project (a b : I) (xs : List I) := xs.filter (keep a b)
def Agrees (d : Independence I) (xs ys : List I) :=
  ∀ a b, d.swap a b = false → project a b xs = project a b ys

private theorem not_both (d : Independence I) {a b u v : I} (dep : d.swap a b = false)
    (ok : d.swap u v = true) (hu : keep a b u = true) (hv : keep a b v = true) : False := by
  have reverse_ := (d.symmetric b a).trans dep
  have selfA := d.diagonal a
  have selfB := d.diagonal b
  rcases of_decide_eq_true hu with h|h <;> rcases of_decide_eq_true hv with g|g <;>
    rw [h,g] at ok <;> first | rw [selfA] at ok; contradiction | rw [dep] at ok; contradiction | rw [reverse_] at ok; contradiction | rw [selfB] at ok; contradiction

theorem agrees_of_swaps (p : Related d xs ys) : Agrees d xs ys := by
  induction p with
  | refl => exact fun _ _ _ => rfl
  | head x _ ih =>
    intro a b dep
    have h := ih a b dep
    unfold project at *; simp only [List.filter_cons,h]
  | exchange x y rest ok =>
    intro a b dep
    cases hx : keep a b x <;> cases hy : keep a b y <;> simp [project,hx,hy]
    exact (not_both d dep ok hx hy).elim
  | trans _ _ l r => exact fun a b h => (l a b h).trans (r a b h)

private theorem extract (d : Independence I) (a : I) (ys : List I)
    (start : ∀ b, d.swap a b = false → ∃ t, project a b ys = a::t) :
    ∃ pre post, ys = pre++a::post ∧ ∀ x ∈ pre, d.swap a x = true := by
  induction ys with
  | nil => obtain ⟨_,bad⟩ := start _ (d.diagonal a); cases bad
  | cons y ys ih =>
    by_cases same : y = a
    · subst y; exact ⟨[],ys,rfl,by simp⟩
    have independent : d.swap a y = true := by
      cases h : d.swap a y with
      | true => rfl
      | false =>
        obtain ⟨_,bad⟩ := start y h
        have eq : y = a := (List.cons.inj (by simpa [project,keep] using bad)).1
        contradiction
    obtain ⟨pre,post,eq,free⟩ := ih (by
      intro b dep
      have ne : y ≠ b := by rintro rfl; rw [independent] at dep; contradiction
      simpa [project,keep,same,ne] using start b dep)
    exact ⟨y::pre,post,congrArg (y::·) eq,fun x h => by
      rcases List.mem_cons.mp h with rfl|hin; exact independent; exact free _ hin⟩

omit [DecidableEq I] in
private theorem slide (a : I) (pre post : List I) (free : ∀ b ∈ pre, d.swap a b = true) :
    Related d (pre++a::post) (a::(pre++post)) := by
  induction pre with
  | nil => exact .refl _
  | cons b bs ih =>
    exact .trans (.head b (ih (fun x h => free x (.tail _ h))))
      (.exchange b a _ ((d.symmetric b a).trans (free b (.head _))))

theorem swaps_of_agreement (xs ys : List I) (agree : Agrees d xs ys) : Related d xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .refl _
    | cons a ys => have h := agree a a (d.diagonal a); simp [project,keep] at h
  | cons a xs ih =>
    obtain ⟨pre,post,rfl,free⟩ := extract d a ys (fun b dep =>
      ⟨project a b xs, (agree a b dep).symm.trans (by simp [project,keep])⟩)
    have slides := slide a pre post free
    have rest : Agrees d xs (pre++post) := by
      intro b c dep
      have h := (agree b c dep).trans (agrees_of_swaps slides b c dep)
      cases w : keep b c a <;> simpa [project,w] using h
    exact .trans (.head a (ih _ rest)) slides.symm

def key (d : Independence I) (alphabet : List I) (word : List I) : List (List I) :=
  ((alphabet.product alphabet).filter (fun (a,b) => !d.swap a b)).map fun (a,b) => project a b word

private theorem ignore_missing (a b : I) (xs : List I) (missing : b ∉ xs) :
    project a b xs = project a a xs := by
  apply List.filter_congr; intro v hv
  have ne : v ≠ b := by rintro rfl; exact missing hv
  simp [keep,ne]

private theorem exchange_columns (a b : I) (xs : List I) : project a b xs = project b a xs := by
  apply List.filter_congr; intro v _; simp [keep,or_comm]

/-- The catalogue need only cover the words being compared. Labels and
occurrence identities outside a finite exploration region may be infinite. -/
theorem key_exact_on (alphabet xs ys : List I) (left : ∀ i ∈ xs, i ∈ alphabet)
    (right : ∀ i ∈ ys, i ∈ alphabet) :
    key d alphabet xs = key d alphabet ys ↔ Related d xs ys := by
  constructor
  · intro eq
    have entry (a b : I) (ha : a ∈ alphabet) (hb : b ∈ alphabet) (dep : d.swap a b = false) :
        project a b xs = project a b ys := by
      apply List.map_inj_left.mp eq (a,b); simp [ha,hb,dep]
    have alone (a : I) : project a a xs = project a a ys := by
      by_cases h : a ∈ alphabet
      · exact entry a a h h (d.diagonal a)
      · have elim (ws : List I) (none_ : a ∉ ws) : project a a ws = [] := by
          simp [project,List.filter_eq_nil_iff,keep]; intro x hin r; subst x; exact none_ hin
        rw [elim xs (mt (left _) h),elim ys (mt (right _) h)]
    apply swaps_of_agreement; intro a b dep
    by_cases ha : a ∈ alphabet <;> by_cases hb : b ∈ alphabet
    · exact entry a b ha hb dep
    · rw [ignore_missing a b xs (mt (left _) hb),ignore_missing a b ys (mt (right _) hb)]; exact alone a
    · rw [exchange_columns a b xs,exchange_columns a b ys,ignore_missing b a xs (mt (left _) ha),
        ignore_missing b a ys (mt (right _) ha)]; exact alone b
    · rw [ignore_missing a b xs (mt (left _) hb),ignore_missing a b ys (mt (right _) hb)]; exact alone a
  · intro p
    apply List.map_congr_left
    rintro ⟨a,b⟩ inside
    exact agrees_of_swaps p a b (by simpa using (List.mem_filter.mp inside).2)

theorem key_exact (alphabet : List I) (covers : ∀ i, i ∈ alphabet) (xs ys : List I) :
    key d alphabet xs = key d alphabet ys ↔ Related d xs ys :=
  key_exact_on _ _ _ (fun i _ => covers i) (fun i _ => covers i)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceProjections
