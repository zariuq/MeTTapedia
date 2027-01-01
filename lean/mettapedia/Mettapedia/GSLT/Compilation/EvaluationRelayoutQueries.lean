module

public import Mettapedia.GSLT.Compilation.EvaluationStrategyRelayout
public import Mettapedia.GSLT.Control.AuthoredFocusTransport
public import Mettapedia.GSLT.Control.StructuralEvaluationTransport
public import Mettapedia.GSLT.Compilation.EvaluationStructuralGuestQueries

/-! # Checking the transported strategy against both executable programs

The finite tables certify the new value grammar and the sequence of
demanded fields at every constructor. Transport of primitive guest
contractions is a separate condition over `ReferenceStep.Fixed.StepValid`
(matching `EvaluationStructuralValues.Code.strategy`, which admits general
guest rules). Together these preserve and reflect every finite returning
event word at the guest query's supplied budget.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Relayout
open Control.AuthoredEvaluation (Order Spec)
open Control.AuthoredEvaluation.Named
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.StructuralValues
open Control.StructuralValues.Layout (Related Maps)

def permutation {ps qs : List TermParam} (f : FieldIso ps qs) : Equiv.Perm Nat :=
  let size : qs.length = ps.length := by simpa using Fintype.card_congr f.slots.symm
  Control.AuthoredEvaluation.Focus.extendFields (f.slots.trans (finCongr size))

theorem permutation_at {ps qs : List TermParam} (f : FieldIso ps qs) (i : Fin ps.length) :
    permutation f i.val = (f.slots i).val := by
  simp [permutation,Control.AuthoredEvaluation.Focus.extendFields,i.isLt]

/-- Constructors absent from a layout use the identity. Correspondence
of the terms and primitive guest steps is checked separately. -/
def slots (src dst : LanguageDef.Source) : Layout.Slots Control.TermView.ofPattern := fun head =>
  ((do
    let ps ← (parameters src head).toOption
    let qs ← (parameters dst head).toOption
    return permutation (← inferFields ps qs))).getD (Equiv.refl Nat)

def heads (a : Code) := a.dataRows.map Order.head ++ a.orders.map Order.head

def FieldsAgree (e : Nat ≃ Nat) : Option (List Nat) → Option (List Nat) → Prop
  | none,none => True
  | some xs,some ys => (xs.map e).Perm ys
  | _,_ => False

instance (e : Nat ≃ Nat) (xs ys : Option (List Nat)) : Decidable (FieldsAgree e xs ys) := by
  cases xs <;> cases ys <;> unfold FieldsAgree <;> infer_instance

def check (p : Layout.Slots Control.TermView.ofPattern) (a b : Code) : Bool :=
  ((heads a ++ heads b).eraseDups).all fun c =>
    decide (FieldsAgree (p c) (a.fields c) (b.fields c)) &&
      decide ((a.demand.order c).map (p c) = b.demand.order c)

private theorem absent (a : Code) (c : String) (outside : c ∉ heads a) :
    a.fields c = none ∧ a.demand.order c = [] := by
  simp only [heads,List.mem_append,List.mem_map,not_or] at outside
  have data := List.find?_eq_none.mpr (fun x hx (eq : (x.head == c) = true) => outside.1 ⟨x,hx,beq_iff_eq.mp eq⟩)
  have orders := List.find?_eq_none.mpr (fun x hx (eq : (x.head == c) = true) => outside.2 ⟨x,hx,beq_iff_eq.mp eq⟩)
  simp [Code.fields,Code.demand,Spec.order,data,orders]

theorem check_iff (p : Layout.Slots Control.TermView.ofPattern) (a b : Code) :
    check p a b = true ↔ ∀ c, FieldsAgree (p c) (a.fields c) (b.fields c) ∧
      (a.demand.order c).map (p c) = b.demand.order c := by
  simp only [check,List.all_eq_true,List.mem_eraseDups,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro rows c
    by_cases inside : c ∈ heads a ++ heads b
    · exact rows c inside
    · simp only [List.mem_append,not_or] at inside
      obtain ⟨v,o⟩ := absent a c inside.1
      obtain ⟨v',o'⟩ := absent b c inside.2
      simp [v,v',o,o',FieldsAgree]
  · exact fun h c _ => h c

theorem data_present {p : Layout.Slots Control.TermView.ofPattern} {a b : Code} (ok : check p a b = true) (c : String) :
    (a.fields c).isSome = (b.fields c).isSome := by
  have fs := ((check_iff ..).mp ok c).1
  cases a0 : a.fields c <;> cases b0 : b.fields c <;> simp_all [FieldsAgree]

theorem check_inverse {p : Layout.Slots Control.TermView.ofPattern} {a b : Code} (ok : check p a b = true) :
    check (fun c => (p c).symm) b a = true := by
  apply (check_iff ..).mpr
  intro c
  obtain ⟨fs,order⟩ := (check_iff ..).mp ok c
  refine ⟨?_,by simp [←order,List.map_map,Function.comp_def]⟩
  cases a0 : a.fields c <;> cases b0 : b.fields c <;> simp_all only [FieldsAgree]
  simpa [List.map_map,Function.comp_def] using fs.symm.map (p c).symm

theorem value_map {p : Layout.Slots Control.TermView.ofPattern} {a b : Code} (ok : check p a b = true) :
    Layout.ValueMap p a.fields b.fields := by
  intro c fs found
  have rel := ((check_iff ..).mp ok c).1
  rw [found] at rel
  cases h : b.fields c with
  | none => simp [h,FieldsAgree] at rel
  | some gs =>
    have perm : (fs.map (p c)).Perm gs := by simpa [h,FieldsAgree] using rel
    refine ⟨gs,rfl,fun j used => ?_⟩
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr used)
    simpa using mem

theorem values_iff {p : Layout.Slots Control.TermView.ofPattern} {a b : Code} (ok : check p a b = true)
    {t u} (pair : Related (V := Control.TermView.ofPattern) p t u) : Value (V := Control.TermView.ofPattern) a.fields t ↔ Value (V := Control.TermView.ofPattern) b.fields u :=
  ⟨fun val => Layout.value (value_map ok) val pair,
   fun val => Layout.value (value_map (check_inverse ok)) val pair.inverse⟩

def Guest (p : Layout.Slots Control.TermView.ofPattern) (f : Witness → Witness)
    (a b : LanguageDef.Source) (env : Engine.RelationEnv) : Prop :=
  ∀ {t u v e}, Related (V := Control.TermView.ofPattern) p t u → Fixed.StepValid env a t e v →
    ∃ z, Fixed.StepValid env b u (f e) z ∧ Related (V := Control.TermView.ofPattern) p v z

private theorem maps {p : Layout.Slots Control.TermView.ofPattern} {a b : Program} {env f}
    (ok : check p a.code b.code = true) (guest : Guest p f a.language b.language env) :
    Maps p f (a.code.strategy a.language env) (b.code.strategy b.language env) := by
  exact ⟨data_present ok,fun c => ((check_iff ..).mp ok c).2,guest⟩

/-- At each budget the all-answer observer preserves and reflects membership
of the entire labeled proof word paired with its answer. -/
theorem guest_answers_iff {p : Layout.Slots Control.TermView.ofPattern} {a b : Program} {env}
    (f : Witness ≃ Witness) (ok : check p a.code b.code = true)
    (forth : Guest p f a.language b.language env) (back : Guest (fun c => (p c).symm) f.symm b.language a.language env)
    {t u v z w} (start : Related (V := Control.TermView.ofPattern) p t u) (stop : Related (V := Control.TermView.ofPattern) p v z) (n : Nat) :
    (w,v) ∈ (a.askGuest env t n .all).answers ↔ (w.map f,z) ∈ (b.askGuest env u n .all).answers := by
  rw [a.guest_prefix_iff,b.guest_prefix_iff,List.length_map,← Control.StructuralValues.runs_iff,← Control.StructuralValues.runs_iff]
  exact and_congr_right (fun _ => Layout.runs_iff_reindexed f (maps ok forth) (maps (check_inverse ok) back) start stop)

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Relayout
