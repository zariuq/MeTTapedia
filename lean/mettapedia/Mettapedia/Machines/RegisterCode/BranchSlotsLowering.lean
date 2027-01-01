module

public import Mettapedia.Machines.RegisterCode.BranchSlots

/-!
# A private slot for the case key

Availability of the key on entry is different from reserving it over
the arms. We place it immediately above every local of the original
source. This choice works even if a nested binding shadows a name
or an unselected arm would write the last original slot.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RegisterCode

variable {V L O P H : Type}

mutual
theorem reserve (π : Patterns P) (m : Nat) :
    ∀ (e : Node L O P H) (Γ : Finset Nat), Scoped π m Γ e →
      Scoped π (m+1) (Γ ∪ {m}) e
  | .lit _, _, _ => by rw [Scoped]; trivial
  | .slot i, Γ, sc => by rw [Scoped] at *; exact Finset.mem_union_left _ sc
  | .op _ es, Γ, sc | .call _ es, Γ, sc => by
    rw [Scoped] at sc ⊢
    exact reserveArgs π m es Γ sc
  | .ite g a b, Γ, sc => by
    rw [Scoped] at sc ⊢
    exact ⟨reserve π m g Γ sc.1, reserve π m a Γ sc.2.1, reserve π m b Γ sc.2.2⟩
  | .bind k p b, Γ, sc => by
    rw [Scoped] at sc ⊢
    obtain ⟨key,reads,writes,body⟩ := sc
    refine ⟨reserve π m k Γ key,fun i h => Finset.mem_union_left _ (reads i h),?_,?_⟩
    · intro i h
      have ⟨lt,out⟩ := writes i h
      exact ⟨Nat.lt_succ_of_lt lt,by simp [out,lt.ne]⟩
    · rw [Finset.union_right_comm]
      exact reserve π m b _ body

theorem reserveArgs (π : Patterns P) (m : Nat) :
    ∀ (es : List (Node L O P H)) (Γ : Finset Nat), ScopedArgs π m Γ es →
      ScopedArgs π (m+1) (Γ ∪ {m}) es
  | [], _, _ => by rw [ScopedArgs]; trivial
  | e::es, Γ, sc => by
    rw [ScopedArgs] at sc ⊢
    exact ⟨reserve π m e Γ sc.1, reserveArgs π m es Γ sc.2⟩
end

namespace BranchSlots

open TailRegion

variable [DecidableEq V] {host : Host V O H}
  {m : Nat} {Γ : Finset Nat} {arms : Arms V O H}

theorem writer (h : Host V O H) (i : Nat) : Writer (semantics h) i i where
  reads := rfl
  writes := rfl
  blank _ := ⟨_,rfl,Function.update_self ..⟩

theorem Checked.dispatch (ok : Checked host m Γ arms) :
    Scoped (semantics host).toPatterns (m+1) (Γ ∪ {m}) (BranchSlots.dispatch m arms) := by
  induction ok with
  | nil => simp [BranchSlots.dispatch,Scoped,ScopedArgs]
  | @take i body rest room fresh sc =>
    rw [BranchSlots.dispatch,Scoped]
    have extend := reserve _ _ _ _ sc
    rw [Finset.union_right_comm] at extend
    refine ⟨by simp [Scoped],by simp [semantics],?_,extend⟩
    simp [semantics,fresh,room.ne, Nat.lt_succ_of_lt room]
  | @test arg body rest available sc _ ih =>
    rw [BranchSlots.dispatch,Scoped]
    refine ⟨?_,reserve _ _ _ _ sc,ih⟩
    cases arg with
    | lit => simp [Scoped,ScopedArgs,leaf]
    | reg i =>
      have old : i ∈ Γ := available (by simp [Operand.regs])
      simp [Scoped,ScopedArgs,leaf,old]

variable (fuse : Op O → Nat → Bool)

def withKey (m : Nat) (src : Expr V O H) (arms : Arms V O H) :=
  (compile fuse src false m (m+1)).1 ++
    (compile fuse (dispatch m arms) true 0 (m+1)).1

theorem Checked.build (ok : Checked host m Γ arms)
    (bd : ∀ i ∈ Γ, i < m) {src : Expr V O H}
    (sc : Scoped (semantics host).toPatterns m Γ src) :
    Builds (semantics host) fuse (m+1) Γ (BranchSlots.select src m arms) (withKey fuse m src arms) :=
  .into (writer host m) bd (Nat.lt_succ_self _) sc (.regular ok.dispatch)

theorem Checked.lower (ok : Checked host m Γ arms)
    (bd : ∀ i ∈ Γ, i < m) {src : Expr V O H}
    (sc : Scoped (semantics host).toPatterns m Γ src)
    (ans : H → List V → Option V) {r t : Regs V} (same : ∀ i ∈ Γ, r i = t i) :
    answer (exec (semantics host) ans (withKey fuse m src arms) r) =
      (eval (semantics host) ans t src).bind (fun x => result host ans x.1 arms x.2) := by
  have built := ok.build fuse bd sc
  rw [(built.correct ans (fun i h => Nat.lt_succ_of_lt (bd i h)) same).answer_eq]
  exact ok.select ans bd (fun h => (Nat.lt_irrefl _) (bd _ h)) _ _

end BranchSlots
end Mettapedia.Machines.RegisterCode
