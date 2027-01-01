module

public import Mettapedia.Machines.RegisterCode.BranchSlotsLowering
public import Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics

/-!
# From names in a PeTTa pattern to local registers

`SpaceSemantics.matchBinding` and `SpaceSemantics.selectCase` are the
source operations. For the deterministic value fragment, a variable
already bound by the caller is a comparison. Only a new name can be
assigned a new register. Looking at the contents of an old frame cannot
tell the two apart.

This covers names and literal tests. It uses the ground-value selector.
List decomposition, quoted binding syntax and open two-way matching
are separate operations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Bridges.LocalBranches

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst matchAtom)
open Mettapedia.Machines
open Mettapedia.Machines.RegisterCode (Regs eval)
open Mettapedia.Machines.RegisterCode.BranchSlots
open SpaceSemantics (Cases Literal matchValue matchBinding selectCase)

abbrev Slots := String → Option Nat

variable {ρ : Slots} {σ : Subst} {r : Regs Atom} {O H : Type}

/-- Every source binding has a live register and each live register
has a value. Out-of-scope locations can still contain arbitrary data. -/
def Aligned (names : Slots) (bindings : Subst) (regs : Regs Atom) :=
  ∀ x, match names x with
  | none => bindings.lookup x = none
  | some i => ∃ v, bindings.lookup x = some v ∧ regs i = some v

theorem Aligned.absent (ok : Aligned ρ σ r) {x : String} (fresh : ρ x = none) :
    σ.lookup x = none := by simpa [fresh] using ok x

theorem Aligned.read (ok : Aligned ρ σ r) {x : String} {i : Nat} (bound : ρ x = some i) :
    ∃ v, σ.lookup x = some v ∧ r i = some v := by simpa [bound] using ok x

theorem Aligned.extend (ok : Aligned ρ σ r) (x : String) (i : Nat)
    (room : ∀ y, ρ y ≠ some i) (v : Atom) :
    Aligned (Function.update ρ x (some i)) ((x,v)::σ) (Function.update r i (some v)) := by
  intro y
  by_cases same : y = x
  · subst y
    simp [Subst.lookup]
  · have look : Subst.lookup ((x,v)::σ) y = σ.lookup y := by
      simp [Subst.lookup,Ne.symm same]
    rw [Function.update_of_ne same]
    cases slot : ρ y with
    | none => exact look.trans (ok.absent slot)
    | some j =>
      obtain ⟨a,u,w⟩ := ok.read slot
      have neq : j ≠ i := by rintro rfl; exact room y slot
      exact ⟨a,look.trans u,(Function.update_of_ne neq ..).trans w⟩

/-- Only the success path acquires the newly assigned name. -/
inductive Binds (names : Slots) : Atom → Pattern Atom → Slots → Prop
  | literal {p} : Literal p → Binds names p (.known (.lit p)) names
  | compare {x i} : names x = some i → Binds names (.var x) (.known (.reg i)) names
  | take {x i} : names x = none → (∀ y, names y ≠ some i) →
      Binds names (.var x) (.fresh i) (Function.update names x (some i))

variable (host : Host Atom O H)

def bindReg (key : Atom) (regs : Regs Atom) : Pattern Atom → Option (Regs Atom)
  | .fresh i => some (Function.update regs i (some key))
  | .known a => (RegisterCode.read (semantics host) regs a).bind fun v =>
      if key = v then some regs else none

private theorem name (key : Atom) (x : String) :
    matchValue σ (.var x) key =
      match σ.lookup x with
      | none => some ((x,key)::σ)
      | some v => if key = v then some σ else none := by
  cases key <;> simp [matchValue,matchAtom] <;> cases σ.lookup x <;> rfl

theorem Binds.value {p a ρ'} (rule : Binds ρ p a ρ')
    (ok : Aligned ρ σ r) (key : Atom) :
    Option.Rel (Aligned ρ') (matchValue σ p key) (bindReg host key r a) := by
  cases rule with
  | @literal p h =>
    rw [SpaceSemantics.matchValue_literal h,bindReg]
    change Option.Rel _ _ (if key = p then some r else none)
    by_cases same : p = key
    · simpa only [same,↓reduceIte] using Option.Rel.some ok
    · rw [ite_eq_right same,ite_eq_right (Ne.symm same)]
      exact .none
  | @compare x i bound =>
    obtain ⟨v,u,w⟩ := ok.read bound
    rw [name,u,bindReg,RegisterCode.read,w]
    by_cases same : key = v
    · simp only [Option.bind_some,ite_eq_left same]
      exact .some ok
    · simp only [Option.bind_some,ite_eq_right same]
      exact .none
  | @take x i fresh room =>
    rw [name,ok.absent fresh,bindReg]
    exact .some (ok.extend x i room key)

theorem Binds.letValue {p a ρ'} (rule : Binds ρ p a ρ')
    (plain : ∀ literal, p ≠ .expression [.symbol "quote", literal])
    (ok : Aligned ρ σ r) (key : Atom) :
    Option.Rel (Aligned ρ') (matchBinding σ p key) (bindReg host key r a) := by
  rw [SpaceSemantics.matchBinding_ordinary _ _ _ plain]
  exact rule.value host ok key

/-- The order of rows is preserved. Each body is elaborated with
its own bindings, even when two arms reuse the same storage. -/
inductive Listed (body : Slots → Atom → Expr Atom O H) (names : Slots) :
    Cases → Arms Atom O H → Prop
  | nil : Listed body names [] []
  | cons {p a ρ' src rest tail} : Binds names p a ρ' → Listed body names rest tail →
      Listed body names ((p,src)::rest) ((a,body ρ' src)::tail)

variable {body : Slots → Atom → Expr Atom O H} {src : Cases} {arms : Arms Atom O H}

def Selected (emit : Slots → Atom → Expr Atom O H) (s : Subst × Atom)
    (out : Regs Atom × Expr Atom O H) : Prop :=
  ∃ names, Aligned names s.1 out.1 ∧ out.2 = emit names s.2

theorem Listed.selection (rows : Listed body ρ src arms) (ok : Aligned ρ σ r) (key : Atom) :
    Option.Rel (Selected body) (selectCase σ key src) (choose host r key arms) := by
  induction rows with
  | nil => exact .none
  | @cons p a ρ' form rest tail one _ ih =>
    rw [selectCase]
    have choice :
        choose host r key ((a,body ρ' form)::tail) =
          match bindReg host key r a with
          | some r' => some (r',body ρ' form)
          | none => choose host r key tail := by
      cases one with
      | take => rfl
      | @literal p _ =>
        rw [choose,bindReg,RegisterCode.read]
        change (if key = p then _ else _) = _
        by_cases h : key = p <;> simp [semantics,h]
      | compare bound =>
        obtain ⟨v,_,hit⟩ := ok.read bound
        rw [choose,bindReg,RegisterCode.read,hit]
        by_cases h : key = v <;> simp [h]
    rw [choice]
    have aligned := one.value host ok key
    generalize matchValue σ p key = m at aligned ⊢
    generalize bindReg host key r a = n at aligned ⊢
    cases aligned with
    | none => exact ih
    | some hit => exact .some ⟨ρ',hit,rfl⟩

/-- A named case run from the source selector all the way through
register emission. The successful alternative retains the substitution
and the body compiled under that substitution's layout. The unselected
alternatives place no requirement on evaluation of their bodies. -/
theorem Listed.lower (rows : Listed body ρ src arms)
    (ans : H → List Atom → Option Atom)
    (fuse : Op O → Nat → Bool)
    {m : Nat} {Γ : Finset Nat} (checked : Checked host m Γ arms)
    (bd : ∀ i ∈ Γ, i < m)
    {keyExpr : Expr Atom O H}
    (sc : RegisterCode.Scoped (semantics host).toPatterns m Γ keyExpr)
    {frame original : Regs Atom} (same : ∀ i ∈ Γ, frame i = original i)
    {key : Atom} (hit : eval (semantics host) ans original keyExpr = some (key,r))
    (ok : Aligned ρ σ r) :
    let actual := RegisterCode.answer (RegisterCode.exec (semantics host) ans
      (withKey fuse m keyExpr arms) frame)
    (selectCase σ key src = none ∧ actual = none) ∨
      ∃ bound syntaxBody names regs,
        selectCase σ key src = some (bound,syntaxBody) ∧ Aligned names bound regs ∧
        actual = (eval (semantics host) ans regs (body names syntaxBody)).map Prod.fst := by
  dsimp only
  rw [checked.lower fuse bd sc ans same, hit,Option.bind_some,result]
  have two := rows.selection host ok key
  generalize selectCase σ key src = source at two ⊢
  generalize choose host r key arms = target at two ⊢
  cases two with
  | none => exact .inl ⟨rfl,rfl⟩
  | @some s v rel =>
    obtain ⟨names,valid,compiled⟩ := rel
    refine .inr ⟨s.1,s.2,names,v.1,rfl,valid,?_⟩
    rw [Option.bind_some,compiled]

/-- At the same spelling, the first occurrence of a local writes and
every later occurrence tests. This law is independent of the old bits. -/
theorem reuse {x : String} {i : Nat} (fresh : ρ x = none)
    (room : ∀ y, ρ y ≠ some i) (ok : Aligned ρ σ r) (v w : Atom) :
    let ext := Function.update r i (some v)
    matchBinding σ (.var x) v = some ((x,v)::σ) ∧
    bindReg host v r (.fresh i) = some ext ∧
    Aligned (Function.update ρ x (some i)) ((x,v)::σ) ext ∧
    matchValue ((x,v)::σ) (.var x) w =
      (if w = v then some ((x,v)::σ) else none) ∧
    bindReg host w ext (.known (.reg i)) =
      (if w = v then some ext else none) := by
  refine ⟨?_,rfl,ok.extend x i room v,?_,?_⟩
  · rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by simp),name,ok.absent fresh]
  · rw [name]
    simp [Subst.lookup]
  · simp [bindReg, RegisterCode.read]

/-- A fresh variable is not a guard against a previous loop iteration.
Conversely treating a caller variable as fresh loses the next arm. -/
theorem caller_collision {x : String} {a b : Atom} (diff : a ≠ b) (yes no : Atom) :
    selectCase [(x,a)] b [(.var x,yes),(.var "rest",no)] =
      (if x = "rest" then none else some ([("rest",b),(x,a)],no)) ∧
    selectCase [] b [(.var x,yes),(.var "rest",no)] = some ([(x,b)],yes) := by
  constructor
  · rw [selectCase,name]
    by_cases same : x = "rest" <;>
      simp [selectCase,name,Subst.lookup,Ne.symm diff,same]
  · simp [selectCase,name,Subst.lookup]

end Mettapedia.Languages.MeTTa.PeTTa.Bridges.LocalBranches
