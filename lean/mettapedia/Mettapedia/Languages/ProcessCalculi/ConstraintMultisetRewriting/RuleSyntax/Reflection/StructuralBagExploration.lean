module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.CanonicalRowBags
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.StructuralBreadthFirst

/-! # Structural order for exploration of open row bags
A prefix-free distinction of constructors and injective pairing give each
tree an integer code. The least coded word over the finite family of
normalized enumerations orders states independently of term or slot IDs.
This finite reference key is for unordered bags of these expressions; a
machine with observable names, effects or residual knowledge needs more.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.StructuralBagExploration
open CanonicalRowBags Search.StructuralBreadthFirst

def number : Expr → Nat
  | .var n => 5*n
  | .sym n => 5*n+1
  | .cell a b => 5*Nat.pair (number a) (number b)+2
  | .slot d i => 5*Nat.pair d i+3
  | .drop a b => 5*Nat.pair (number a) (number b)+4

theorem number_injective : Function.Injective number := by
  intro t
  induction t with
  | var n => intro u; cases u <;> simp [number] <;> omega
  | sym n => intro u; cases u <;> simp [number] <;> omega
  | slot d i =>
    intro u; cases u <;> simp [number,Nat.pair_eq_pair] <;> omega
  | cell a b ha hb =>
    intro u; cases u <;> simp [number,Nat.pair_eq_pair] <;> first | omega | exact fun a b => ⟨ha a,hb b⟩
  | drop a b ha hb =>
    intro u; cases u <;> simp [number,Nat.pair_eq_pair] <;> first | omega | exact fun a b => ⟨ha a,hb b⟩

def words (xs : List Expr) := (key xs).image (List.map number)
theorem nonempty (xs : List Expr) : (words xs).Nonempty :=
  (key_nonempty xs).image _
def structural (xs : List Expr) : List Nat := (words xs).min' (nonempty xs)

theorem structural_exact (xs ys : List Expr) : structural xs = structural ys ↔ Same xs ys := by
  constructor
  · intro eq
    have left := (words xs).min'_mem (nonempty xs)
    have right := (words ys).min'_mem (nonempty ys)
    change structural xs ∈ words xs at left
    rw [eq] at left
    obtain ⟨a,ma,ea⟩ := Finset.mem_image.mp left
    obtain ⟨b,mb,eb⟩ := Finset.mem_image.mp right
    have same := List.map_injective_iff.mpr number_injective (ea.trans eb.symm)
    exact shared_word ma (same ▸ mb)
  · intro same
    have eq : words xs = words ys := congrArg (Finset.image (List.map number)) ((key_exact _ _).mpr same)
    simp only [structural,eq]

/-- Concrete keys for two row stores. They may disagree on row order, names
and repeat physical offers. Covering the same successor *classes* suffices. -/
theorem bag_frontier {S T : Type*} (left : List Nat → List S) (right : List Nat → List T)
    (readL : S → List Expr) (readR : T → List Expr)
    (forth : ∀ k x, x ∈ left k → ∃ y ∈ right k, Same (readL x) (readR y))
    (back : ∀ k y, y ∈ right k → ∃ x ∈ left k, Same (readL x) (readR y))
    (root : List Expr) (budget : Nat) :
    explore (fun k => (left k).map (fun x => structural (readL x))) budget (start (structural root)) =
    explore (fun k => (right k).map (fun x => structural (readR x))) budget (start (structural root)) := by
  apply same_frontier
  intro k j
  constructor
  · intro m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    obtain ⟨y,hy,eq⟩ := forth k x hx
    exact List.mem_map.mpr ⟨y,hy,((structural_exact _ _).mpr eq).symm⟩
  · intro m
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    obtain ⟨x,hx,eq⟩ := back k y hy
    exact List.mem_map.mpr ⟨x,hx,(structural_exact _ _).mpr eq⟩

#print axioms structural_exact

/-- Distinguish the role of each row. Names in the knowledge and in data
share one namespace; normalize only after placing the two parts together. -/
def dataRow (t : Expr) := Expr.cell (.sym 0) t
def equationRow (e : Expr × Expr) := Expr.cell (.sym 1) (.cell e.1 e.2)
private def takeData : Expr → Option Expr
  | .cell (.sym 0) t => some t
  | _ => none
private def takeEquation : Expr → Option (Expr × Expr)
  | .cell (.sym 1) (.cell l r) => some (l,r)
  | _ => none

def present (rows : List Expr) (known : List (Expr × Expr)) := rows.map dataRow ++ known.map equationRow
def moveKnowledge (p : Equiv.Perm Nat) (known : List (Expr × Expr)) :=
  known.map (Prod.map (Expr.subst (Renaming.renamer p)) (Expr.subst (Renaming.renamer p)))

private theorem placed_move (p : Equiv.Perm Nat) (rows : List Expr) (known : List (Expr × Expr)) :
    move p (present rows known) = present (move p rows) (moveKnowledge p known) := by
  simp [move,present,moveKnowledge,List.map_map,Function.comp_def,dataRow,equationRow,Expr.subst]

private theorem read_data (rows : List Expr) (known : List (Expr × Expr)) :
    (present rows known).filterMap takeData = rows := by
  simp [present,List.filterMap_map,Function.comp_def,takeData,dataRow,equationRow]

private theorem read_equations (rows : List Expr) (known : List (Expr × Expr)) :
    (present rows known).filterMap takeEquation = known := by
  simp [present,List.filterMap_map,Function.comp_def,takeEquation,dataRow,equationRow]

/-- Equality of finite presentations, not a decision procedure for logical
equivalence of arbitrary equation theories. A duplicate equation is retained.
The same permutation must act on both collections. -/
theorem presentation_exact (rows rows' : List Expr) (known known' : List (Expr × Expr)) :
    structural (present rows known) = structural (present rows' known') ↔
      ∃ p : Equiv.Perm Nat, (move p rows).Perm rows' ∧ (moveKnowledge p known).Perm known' := by
  rw [structural_exact]
  constructor
  · rintro ⟨p,h⟩
    rw [placed_move] at h
    exact ⟨p,by simpa only [read_data] using h.filterMap takeData,
      by simpa only [read_equations] using h.filterMap takeEquation⟩
  · rintro ⟨p,r,k⟩
    exact ⟨p,placed_move p rows known ▸ (r.map dataRow).append (k.map equationRow)⟩

theorem knowledge_sharing_matters :
    structural (present [.var 0] [(.var 0,.sym 7)]) ≠ structural (present [.var 1] [(.var 2,.sym 7)]) := by
  rw [ne_eq,presentation_exact]
  rintro ⟨p,rows,kn⟩
  have hr := List.Perm.mem_iff rows |>.mpr (List.mem_singleton_self (Expr.var 1))
  have hk := List.Perm.mem_iff kn |>.mpr (List.mem_singleton_self (Expr.var 2,Expr.sym 7))
  simp [move,Expr.subst,Renaming.renamer] at hr
  simp [moveKnowledge,Expr.subst,Renaming.renamer] at hk
  omega

#print axioms presentation_exact
#print axioms bag_frontier
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.StructuralBagExploration
