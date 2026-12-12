module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEdits
public import Mathlib.Tactic.Linarith

/-! # Check only the new critical pairs of an accepted positive bag program
An old joining path still exists after an append. New/old pairs and
distinct positions among the new rules suffice: a self-peak joins
without a step and the opposite orientation gives the same question.
This licenses neither deleting rules nor transferring a *negative*
old verdict. The stated work bound counts peak questions, not the cost
of searching for a join. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEdits
open GroundBagConfluence BagJoinWitnesses Relation
open Mettapedia.Logic.Relation (Confluent)

section Pairs
variable {B : Type}
def agenda (seen : List B) : List B → List (B × B)
  | [] => []
  | a::rest => seen.map (a,·) ++ agenda (a::seen) rest

def visit (test : B → B → Bool) (seen : List B) : List B → Bool
  | [] => true
  | a::rest => seen.all (test a) && visit test (a::seen) rest

theorem fused (test : B → B → Bool) (seen fresh : List B) :
    visit test seen fresh=(agenda seen fresh).all (fun (a,b) => test a b) := by
  induction fresh generalizing seen with
  | nil => rfl
  | cons a rs ih => simp [agenda,visit,ih,List.all_map,Function.comp_def]

theorem questions (seen fresh : List B) :
    2*(agenda seen fresh).length + fresh.length =
      2*seen.length*fresh.length + fresh.length^2 := by
  induction fresh generalizing seen with
  | nil => simp [agenda]
  | cons a rs ih =>
    have h := ih (a::seen)
    simp only [agenda,List.length_cons,List.length_append,List.length_map] at h ⊢
    nlinarith

private def Good (test : B → B → Bool) (ls : List B) := ∀ a ∈ ls, ∀ b ∈ ls, test a b=true

private theorem cover (test : B → B → Bool) (refl : ∀ x,test x x=true)
    (sym : ∀ x y, test x y=true → test y x=true) (seen fresh : List B) (old : Good test seen) :
    visit test seen fresh=true ↔ Good test (seen++fresh) := by
  induction fresh generalizing seen with
  | nil => simp [visit,old]
  | cons a rest ih =>
    have move (v : B) : v∈(a::seen)++rest ↔ v∈seen++a::rest := by simp; tauto
    constructor
    · intro yes
      obtain ⟨paired,tail⟩ := Bool.and_eq_true_iff.mp yes
      have enlarged : Good test (a::seen) := by
        intro x hx y hy
        rcases List.mem_cons.mp hx with rfl|xs <;> rcases List.mem_cons.mp hy with rfl|ys
        · exact refl _
        · exact List.all_eq_true.mp paired _ ys
        · exact sym _ _ (List.all_eq_true.mp paired _ xs)
        · exact old _ xs _ ys
      have all_ := (ih _ enlarged).mp tail
      exact fun x hx y hy => all_ x ((move x).mpr hx) y ((move y).mpr hy)
    · intro good
      have rearranged : Good test ((a::seen)++rest) := fun x hx y hy =>
        good x ((move x).mp hx) y ((move y).mp hy)
      have enlarged : Good test (a::seen) := fun x hx y hy =>
        rearranged x (List.mem_append_left _ hx) y (List.mem_append_left _ hy)
      exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun x mem =>
        enlarged _ (List.mem_cons_self ..) _ (List.mem_cons_of_mem _ mem)),(ih _ enlarged).mpr rearranged⟩
/-- Starting with no known rules, one orientation of each distinct
pair suffices for a reflexive and symmetric test. -/
theorem visit_fresh_iff (test : B → B → Bool) (refl : ∀ x,test x x=true)
    (sym : ∀ x y, test x y=true → test y x=true) (xs : List B) :
    visit test [] xs=true ↔ ∀ u ∈ xs, ∀ v ∈ xs, test u v=true := by
  simpa only [List.nil_append,Good] using cover test refl sym [] xs (by simp [Good])

end Pairs

variable {A : Type} [DecidableEq A]
def joins (w : A → Nat) (rs : List (Rule A)) (u v : Rule A) :=
  joinableBy w rs (issue u (minimum u v)) (issue v (minimum u v))

def extend (w : A → Nat) (old fresh : List (Rule A)) :=
  decreasesBy w fresh && visit (joins w (old++fresh)) old fresh

theorem extend_eq_full (w : A → Nat) (old fresh : List (Rule A)) (accepted : checkBy w old=true) :
    extend w old fresh=checkBy w (old++fresh) := by
  obtain ⟨ranked,former⟩ := (Bool.and_eq_true_iff.mp accepted)
  have both : decreasesBy w (old++fresh)=decreasesBy w fresh := by
    change (old++fresh).all _ = _
    rw [List.all_append]
    change (decreasesBy w old && decreasesBy w fresh)=_
    rw [ranked]; rfl
  cases h : decreasesBy w fresh with
  | false => simp [extend,checkBy,both,h]
  | true =>
    have rank := both.trans h
    let j := joins w (old++fresh)
    have self (x : Rule A) : j x x=true :=
      (joinable_exact _ rank ..).mpr ⟨_,.refl,.refl⟩
    have swap (x y : Rule A) (yes : j x y=true) : j y x=true := by
      obtain ⟨t,l,r⟩ := (joinable_exact _ rank ..).mp yes
      apply (joinable_exact _ rank ..).mpr
      simpa only [minimum,sup_comm (a:=(y.1 : Bag A)) (b:=(x.1 : Bag A))] using (show Join _ _ _ from ⟨t,r,l⟩)
    have prior : Good j old := by
      intro u hu v hv
      have ok := List.all_eq_true.mp (List.all_eq_true.mp former u hu) v hv
      obtain ⟨p,avail⟩ := (available_complete ..).mp ((joinable_exact _ ranked ..).mp ok)
      apply (joinable_exact _ rank ..).mpr
      exact retained p (retained_after_append p old fresh avail)
    apply Bool.eq_iff_iff.mpr
    simp only [extend,checkBy,both,h,Bool.true_and,List.all_eq_true]
    exact cover j self swap old fresh prior

theorem extend_exact (w : A → Nat) (old fresh : List (Rule A)) (accepted : checkBy w old=true) :
    extend w old fresh=true ↔ decreasesBy w (old++fresh)=true ∧ Confluent (Step (old++fresh)) := by
  rw [extend_eq_full _ _ _ accepted,check_by_exact]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEdits
