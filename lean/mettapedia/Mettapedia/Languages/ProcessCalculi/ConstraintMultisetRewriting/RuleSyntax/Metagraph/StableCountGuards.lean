module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PositiveBagOverlaps

/-! # Count guards with a checked balance invariant
An invariant is on counts, not identities: consuming and producing an
equal atom passes the balance check. Reads and thresholds still use their
ordinary enabling conditions. Branches may use different positive rules
when the initial observable counts differ. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StableCountGuards
open PositiveBagOverlaps (Law Runs lower)
variable {A : Type} [DecidableEq A]
abbrev Bag (A : Type) := Multiset A

inductive Guard (A : Type) where
  | yes
  | exactly (a : A) (n : Nat)
  | atLeast (a : A) (n : Nat)
  | not (g : Guard A)
  | both (g h : Guard A)
  | either (g h : Guard A)
  deriving DecidableEq, Repr

/-- Relabel the data tested by a guard, without changing its test. -/
def Guard.map {B : Type} (key : A → B) : Guard A → Guard B
  | .yes => .yes
  | .exactly a n => .exactly (key a) n
  | .atLeast a n => .atLeast (key a) n
  | .not g => .not (g.map key)
  | .both g h => .both (g.map key) (h.map key)
  | .either g h => .either (g.map key) (h.map key)

def Guard.keys : Guard A → List A
  | .yes => [] | .exactly a _ | .atLeast a _ => [a]
  | .not g => g.keys | .both g h | .either g h => g.keys ++ h.keys

def Guard.eval (count : A → Nat) : Guard A → Bool
  | .yes => true | .exactly a n => decide (count a = n) | .atLeast a n => decide (n ≤ count a)
  | .not g => !g.eval count | .both g h => g.eval count && h.eval count | .either g h => g.eval count || h.eval count

omit [DecidableEq A] in
theorem Guard.eval_map {B : Type} (g : Guard A) (key : A → B) (count : B → Nat) :
    (g.map key).eval count = g.eval (count ∘ key) := by
  induction g <;> simp [Guard.map, Guard.eval, *]

omit [DecidableEq A] in
theorem Guard.eval_congr (g : Guard A) {x y : A → Nat} (agree : ∀ a ∈ g.keys, x a = y a) : g.eval x = g.eval y := by
  induction g with
  | yes => rfl
  | exactly a n => simp [Guard.eval,agree a (by simp [Guard.keys])]
  | atLeast a n => simp [Guard.eval,agree a (by simp [Guard.keys])]
  | not g ih => exact congrArg Bool.not (ih agree)
  | both g h l r =>
    exact congrArg₂ Bool.and (l (fun a m => agree a (List.mem_append_left _ m)))
      (r (fun a m => agree a (List.mem_append_right _ m)))
  | either g h l r =>
    exact congrArg₂ Bool.or (l (fun a m => agree a (List.mem_append_left _ m)))
      (r (fun a m => agree a (List.mem_append_right _ m)))

structure Rule (A : Type) where
  body : Law A
  guard : Guard A
  deriving DecidableEq, Repr

def watched (rs : List (Rule A)) := (rs.flatMap (fun r => r.guard.keys)).dedup
def balanced (rs : List (Rule A)) :=
  rs.all fun r => (watched rs).all (fun a => r.body.take.count a == r.body.make.count a)

theorem covered (rs : List (Rule A)) (r : Rule A) (hr : r ∈ rs) (a : A) (ha : a ∈ r.guard.keys) : a ∈ watched rs := by
  unfold watched; rw [List.mem_dedup]; exact List.mem_flatMap.mpr ⟨r,hr,ha⟩

theorem balance_of (rs : List (Rule A)) (h : balanced rs = true) (r : Rule A) (hr : r ∈ rs) :
    ∀ a ∈ watched rs, (lower r.body).1.count a = (lower r.body).2.count a := by
  intro a ha
  have e := List.all_eq_true.mp (List.all_eq_true.mp h r hr) a ha
  simpa [lower] using (show r.body.take.count a = r.body.make.count a from eq_of_beq e)

def contract (r : GroundBagConfluence.Rule A) (s t : Bag A) :=
  ∃ rest : Bag A, s = (r.1 : Bag A)+rest ∧ t = (r.2 : Bag A)+rest

theorem counts_exact (r : GroundBagConfluence.Rule A) (s t : Bag A) :
    contract r s t ↔ ∀ a, r.1.count a ≤ s.count a ∧ t.count a + r.1.count a = s.count a + r.2.count a := by
  constructor
  · rintro ⟨z,rfl,rfl⟩ a; simp [Multiset.count_add]; omega
  · intro cnt
    have le : (r.1 : Bag A) ≤ s := Multiset.le_iff_count.mpr fun a => by simpa using (cnt a).1
    refine ⟨s - (r.1 : Bag A),(add_tsub_cancel_of_le le).symm,?_⟩
    ext a
    have both := cnt a
    simp only [Multiset.count_add,Multiset.count_sub,Multiset.coe_count]; omega

def strip (ws : List A) (r : GroundBagConfluence.Rule A) : GroundBagConfluence.Rule A :=
  (r.1.filter (fun a => decide (a ∉ ws)),r.2.filter (fun a => decide (a ∉ ws)))

private theorem strip_count (ws xs : List A) (a : A) :
    (xs.filter (fun b => decide (b ∉ ws))).count a = if a ∈ ws then 0 else xs.count a := by
  by_cases h : a ∈ ws
  · rw [ite_eq_left h]; apply List.count_eq_zero.mpr; simp [h]
  · rw [ite_eq_right h]; exact List.count_filter (by simpa using h)

def eligible (ws : List A) (env : A → Nat) (r : Rule A) := r.guard.eval env &&
  ws.all (fun a => decide ((lower r.body).1.count a ≤ env a))

def residual (rs : List (Rule A)) (env : A → Nat) :=
  (rs.filter (eligible (watched rs) env)).map (fun r => strip (watched rs) (lower r.body))

def Step (rs : List (Rule A)) (s t : Bag A) : Prop :=
  ∃ r ∈ rs, r.guard.eval s.count = true ∧ Runs r.body s t

def Agrees (ws : List A) (env : A → Nat) (s : Bag A) : Prop := ∀ a ∈ ws, env a = s.count a

theorem preserves {rs : List (Rule A)} (ok : balanced rs = true) {s t : Bag A} (step : Step rs s t) :
    Agrees (watched rs) s.count t := by
  obtain ⟨r,hr,_,run⟩ := step
  have c := (counts_exact ..).mp ((PositiveBagOverlaps.runs_exact ..).mp run)
  intro a ha; change s.count a = t.count a; have eq := (c a).2; have b := balance_of _ ok r hr a ha; omega

theorem stripped_keeps (rs : List (Rule A)) (env : A → Nat) {s t : Bag A}
    (step : GroundBagConfluence.Step (residual rs env) s t) : Agrees (watched rs) s.count t := by
  obtain ⟨_,mem,rest,rfl,rfl⟩ := step
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
  intro a ha; simp only [strip,Multiset.count_add,Multiset.coe_count,strip_count,ite_eq_left ha,zero_add]

/-- On the selected invariant class the step relations coincide, not
just their normal forms. The state still contains its observed atoms. -/
theorem fibre_step (rs : List (Rule A)) (ok : balanced rs = true) (env : A → Nat) (s t : Bag A)
    (mode : Agrees (watched rs) env s) :
    Step rs s t ↔ GroundBagConfluence.Step (residual rs env) s t := by
  constructor
  · rintro ⟨r,member,guard,step⟩
    have spec := (counts_exact ..).mp ((PositiveBagOverlaps.runs_exact ..).mp step)
    have truth := r.guard.eval_congr (fun a ha => mode a (covered rs r member a ha))
    have valid : eligible (watched rs) env r = true := by
      simp only [eligible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
      exact ⟨truth.trans guard,fun a ha => mode a ha ▸ (spec a).1⟩
    refine ⟨_,List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨member,valid⟩,rfl⟩,(counts_exact ..).mpr ?_⟩
    intro a; by_cases h : a ∈ watched rs
    · have eq := (spec a).2; have b := balance_of rs ok r member a h
      simp only [strip,strip_count,ite_eq_left h,Nat.zero_le,true_and,Nat.add_zero]; omega
    · simpa only [strip,strip_count,ite_eq_right h] using spec a
  · rintro ⟨_,mem,rest,h1,h2⟩
    obtain ⟨r,accepted,rfl⟩ := List.mem_map.mp mem
    obtain ⟨member,active⟩ := List.mem_filter.mp accepted
    have good := Bool.and_eq_true_iff.mp active
    have spec := (counts_exact (strip _ (lower r.body)) s t).mp ⟨rest,h1,h2⟩
    have truth := r.guard.eval_congr (fun a ha => mode a (covered rs r member a ha))
    refine ⟨r,member,truth ▸ good.1,(PositiveBagOverlaps.runs_exact ..).mpr ((counts_exact ..).mpr ?_)⟩
    intro a; by_cases h : a ∈ watched rs
    · have lim := of_decide_eq_true (List.all_eq_true.mp good.2 a h)
      have eq := (spec a).2; simp only [strip,strip_count,ite_eq_left h,Nat.add_zero] at eq
      have b := balance_of rs ok r member a h
      exact ⟨mode a h ▸ lim,by omega⟩
    · simpa only [strip,strip_count,ite_eq_right h] using spec a

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StableCountGuards
