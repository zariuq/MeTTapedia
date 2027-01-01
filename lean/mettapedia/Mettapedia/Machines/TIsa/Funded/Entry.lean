module

public import Mettapedia.Machines.TIsa.Funded.Assembly

/-!
# An entry, either paid or paused, in the resource calculus

The two rules see the same allowance and receipt. A paid entry
replaces the control token and the receipt. An unpaid entry moves
the token alone to the pause program. Its guard sees the positive
price, so the two rules are exclusive even at a partial balance.
They require no loop index, bound, or continue cell.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Regions

open SourceSyntax WordExecution Cells CellEffects Control StatementEdges WordStatementEdges

namespace Entry

variable (d : Funding.Grade)

def debit : Recipe (Slot WordCell) where
  inputs := [.cell .budget,.cell .spent]
  outputs := [.cell .spent]
  guard ins outs := match ins,outs with
    | [b,u],[v] => Funding.available b u d && v == u + d.word
    | _,_ => false

def unpaid : Recipe (Slot WordCell) where
  inputs := [.cell .budget,.cell .spent]
  outputs := []
  guard ins _ := match ins with
    | [b,u] => !Funding.available b u d
    | _ => false

def gates (pc yes no : Word) : Graph :=
  fun e => e = edge pc yes (debit d) ∨ e = edge pc no (unpaid d)

theorem debit_functional : Functional (debit d) := by
  intro before a b x y
  simp only [debit,List.map_cons,List.map_nil,Bool.and_eq_true,beq_iff_eq] at x y ⊢
  rw [x.2,y.2]

theorem exclusive (pc yes no : Word) (c : Address → Word) :
    Agree c (edge pc yes (debit d)) (edge pc no (unpaid d)) := by
  apply agree_of_exclusive
  intro a b x y
  have first := (edge_fires x).2
  have second := (edge_fires y).2
  simp only [debit,unpaid,List.map_cons,List.map_nil,Bool.and_eq_true,Bool.not_eq_true'] at first second
  exact Bool.false_ne_true (second.symm.trans first.1)

theorem placed (n : ℕ) (yes no : Word) : Placed (gates d (pointAt n) yes no) n (n+1) := by
  apply single
  · rintro e (rfl | rfl) <;> exact ⟨rfl,rfl⟩
  · rintro c e f (rfl | rfl) (rfl | rfl)
    · exact agree_self (debit_functional d) c
    · exact exclusive d _ _ _ c
    · exact (exclusive d _ _ _ c).symm
    · exact agree_self (fun _ _ _ _ _ => rfl) c
  · intro l
    have read : ∀ x ∈ ([.cell .budget,.cell .spent] : List (Slot WordCell)),
        (Sum.inr x : Address) ∈ window l := by
      intro x member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · exact cells_mem _ _ (.inl rfl)
      · exact cells_mem _ _ (.inr rfl)
    rintro e (rfl | rfl)
    · apply edge_inside _ _ _ _ read
      intro x m
      have : x = Slot.cell WordCell.spent := by simpa [debit] using m
      subst x
      exact cells_mem _ _ (.inr rfl)
    · exact edge_inside _ _ _ _ read (by simp [unpaid])

theorem affordable (s : State) :
    Funding.available s.budget s.spent d = true ↔ d.units.toNat ≤ credit s := by
  rw [Funding.available_iff,credit]
  have := d.positive_toNat
  omega

variable {ctx : Context} {pc yes no : Word} {s : State}

theorem paid_step (mem : ctx.Has (gates d pc yes no)) (h : d.units.toNat ≤ credit s)
    (r : Bank) (tag v : Word) :
    Chain ctx.edges ctx.keys (config pc (cells s) r tag v)
      (config yes (cells (pay s d.units)) r tag v) := by
  apply moves ctx.inside (mem _ (.inl rfl))
  · change (Funding.available s.budget s.spent d &&
      (s.spent + d.word == s.spent + d.word)) = true
    simp [(affordable d s).mpr h]
  · intro i outside
    cases i with
    | cell key =>
      cases key with
      | spent => simp [debit,Recipe.writes] at outside
      | data k => cases k <;> rfl
      | _ => rfl
    | _ => rfl

theorem pause_step (mem : ctx.Has (gates d pc yes no)) (h : ¬ d.units.toNat ≤ credit s)
    (r : Bank) (tag v : Word) :
    Chain ctx.edges ctx.keys (config pc (cells s) r tag v) (config no (cells s) r tag v) := by
  apply moves ctx.inside (mem _ (.inr rfl)) _ (fun _ _ => rfl)
  change (!Funding.available s.budget s.spent d) = true
  have no := mt (affordable d s).mp h
  simp [no]

end Entry
end Mettapedia.Machines.TIsa.FundedLoop.Regions
