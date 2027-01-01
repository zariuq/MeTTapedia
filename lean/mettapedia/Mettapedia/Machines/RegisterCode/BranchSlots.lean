module

public import Mettapedia.Machines.RegisterCode.TailRegionLoop

/-!
# Single evaluation of a ground key, with lexical slots

A fresh variable names the key. A variable in scope compares against
its existing value. A literal compares against itself. This distinction
is made by the binding analysis, independent of the old bits at a slot.

The target uses ordinary bindings and conditionals of `RegisterCode`.
In the source selection below the key is a value and the arms form an
ordered list. There is no fall-through from the selected body, even if
that body later declines. An unavailable comparison or a missing arm
declines this deterministic region. Empty-answer arms, open unification
and multiple answers require their own source machinery.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RegisterCode.BranchSlots

variable {V O H : Type}

inductive Op (O : Type) where
  | primitive (op : O)
  | equal
  | decline

abbrev Expr (V O H : Type) := Node V (Op O) Nat H
abbrev Entry (V O H : Type) := Entered V V (Op O) Nat H

/-- A host with arbitrary partial primitive operations and two
distinguishable truth values. -/
structure Host (V O H : Type) where
  primitive : O → List V → Option V
  flag : Bool → V
  truth : V → Option Bool
  decode : ∀ b, truth (flag b) = some b
  enter : H → List V → Option (Entry V O H)

variable [DecidableEq V] (host : Host V O H)

def semantics : Sem V V (Op O) Nat H where
  patReads _ := []
  patSlots i := [i]
  lit := id
  op
    | .primitive o, xs => host.primitive o xs
    | .equal, [v,w] => some (host.flag (decide (v = w)))
    | _, _ => none
  truth := host.truth
  bindLet i v r := some (Function.update r i (some v))
  bindLet_frame := by
    intro p v r t h i other
    cases h
    exact Function.update_of_ne (by simpa using other) _ _
  bindLet_local := by
    intro p v r t _
    refine Option.Rel.some fun i h => ?_
    cases List.mem_singleton.mp h
    simp
  enter := host.enter

inductive Pattern (V : Type) where
  | fresh (slot : Nat)
  | known (value : Operand V)

abbrev Arms (V O H : Type) := List (Pattern V × Expr V O H)

/-- The reference selection on an already computed key. -/
def choose (r : Regs V) (key : V) : Arms V O H → Option (Regs V × Expr V O H)
  | [] => none
  | (.fresh dst,body) :: _ => some (Function.update r dst (some key),body)
  | (.known expected,body) :: rest => (read (semantics host) r expected).bind fun v =>
      if key = v then some (r,body) else choose r key rest

/-- The suffix after the first fresh-variable arm is unreachable. -/
def dispatch (held : Nat) : Arms V O H → Expr V O H
  | [] => .op .decline []
  | (.fresh dst,body) :: _ => .bind (.slot held) dst body
  | (.known v,body) :: rest =>
      .ite (.op .equal [.slot held,TailRegion.leaf v]) body (dispatch held rest)

def select (key : Expr V O H) (held : Nat) (arms : Arms V O H) : Expr V O H :=
  .bind key held (dispatch held arms)

variable (ans : H → List V → Option V)

theorem dispatch_exact (r : Regs V) (key : V) (held : Nat) (set : r held = some key) :
    ∀ arms : Arms V O H,
      eval (semantics host) ans r (dispatch held arms) =
        (choose host r key arms).bind (fun t => eval (semantics host) ans t.1 t.2)
  | [] => by simp [dispatch,eval,evalList,semantics,choose]
  | (.fresh dst,body) :: _ => by
    rw [dispatch,eval,eval,set,choose]
    rfl
  | (.known value,body) :: rest => by
    rw [dispatch,eval,eval,evalList,eval,set]
    simp only [Option.map_some,Option.bind_some,evalList,TailRegion.leaf_eval,choose]
    cases read (semantics host) r value with
    | none => rfl
    | some v =>
      by_cases same : key = v
      · simp [semantics,same,host.decode]
      · simp only [Option.map_some,Option.bind_some,ite_eq_right same]
        change (some (host.flag (decide (key = v)))).bind
          (fun b => (host.truth b).bind fun f =>
            if f then eval (semantics host) ans r body
            else eval (semantics host) ans r (dispatch held rest)) = _
        simp only [Option.bind_some,host.decode,decide_eq_true_eq,ite_eq_right same]
        exact dispatch_exact r key held set rest

/-- The key producer is called once. The result is retained in a
private slot before the first test or transfer. -/
theorem select_exact (r : Regs V) (src : Expr V O H) (held : Nat) (arms : Arms V O H) :
    eval (semantics host) ans r (select src held arms) =
      (eval (semantics host) ans r src).bind fun t =>
        (choose host (Function.update t.2 held (some t.1)) t.1 arms).bind fun a =>
          eval (semantics host) ans a.1 a.2 := by
  rw [select,eval]
  cases eval (semantics host) ans r src with
  | none => rfl
  | some t => exact dispatch_exact host ans _ t.1 held (Function.update_self ..) arms

/-- Observable results of a term with a given set of available inputs
are independent of any previous use of the other local slots. -/
theorem local_result {m : Nat} {Γ : Finset Nat} {r t : Regs V} {e : Expr V O H}
    (sc : Scoped (semantics host).toPatterns m Γ e) (bd : ∀ i ∈ Γ, i < m)
    (same : ∀ i ∈ Γ, r i = t i) :
    (eval (semantics host) ans r e).map Prod.fst =
      (eval (semantics host) ans t e).map Prod.fst := by
  let code := (compile (fun _ _ => false) e true 0 m).1
  have bridge (u : Regs V) (agree : ∀ i ∈ Γ, r i = u i) :
      answer (exec (semantics host) ans code r) =
        (eval (semantics host) ans u e).map Prod.fst :=
    (lower_answers _ _ _ sc bd agree le_rfl).answer_eq
  exact (bridge r (fun _ _ => rfl)).symm.trans (bridge t same)

/-- Arm bodies see the outer variables and at most one new binding.
Unused arms after the first unconditional binding are unreachable. -/
inductive Checked (m : Nat) (Γ : Finset Nat) : Arms V O H → Prop
  | nil : Checked m Γ []
  | take {i body rest} (room : i < m) (fresh : i ∉ Γ)
      (sc : Scoped (semantics host).toPatterns m (Γ ∪ {i}) body) :
      Checked m Γ ((.fresh i,body) :: rest)
  | test {arg : Operand V} {body rest} (available : arg.regs ⊆ Γ)
      (sc : Scoped (semantics host).toPatterns m Γ body)
      (tail : Checked m Γ rest) :
      Checked m Γ ((.known arg,body) :: rest)

def result (key : V) (arms : Arms V O H) (r : Regs V) :=
  (choose host r key arms).bind fun a => (eval (semantics host) ans a.1 a.2).map Prod.fst

variable {host : Host V O H} {m held : Nat} {Γ : Finset Nat} {arms : Arms V O H}

theorem Checked.agrees (ok : Checked host m Γ arms) (key : V) (bd : ∀ i ∈ Γ, i < m)
    {r t : Regs V} (same : ∀ i ∈ Γ, r i = t i) :
    result host ans key arms r = result host ans key arms t := by
  induction ok with
  | nil => rfl
  | @take i body rest room _ sc =>
    apply local_result host ans sc
    · simpa using And.intro room bd
    · intro j hj
      rcases Finset.mem_union.mp hj with outer | here
      · by_cases eq : j = i
        · simp [eq]
        · simpa [eq] using same j outer
      · simp [(Finset.mem_singleton.mp here)]
  | test can sc _ ih =>
    unfold result at *
    rw [choose,choose,read_congr (semantics host) (fun i h => same i (can h))]
    cases read (semantics host) t _ with
    | none => rfl
    | some v =>
      by_cases this : key = v
      · simpa only [Option.bind_some,ite_eq_left this] using local_result host ans sc bd same
      · simpa only [Option.bind_some,ite_eq_right this] using ih

/-- Single evaluation and first-match semantics in the observable result.
The key slot is no longer present in the reference selection. -/
theorem Checked.select (ok : Checked host m Γ arms) (bd : ∀ i ∈ Γ, i < m)
    (fresh : held ∉ Γ) (r : Regs V) (src : Expr V O H) :
    (eval (semantics host) ans r (BranchSlots.select src held arms)).map Prod.fst =
      (eval (semantics host) ans r src).bind (fun t => result host ans t.1 arms t.2) := by
  rw [select_exact]
  cases eval (semantics host) ans r src with
  | none => rfl
  | some t =>
    rw [Option.bind_some,Option.bind_some,Option.map_bind]
    apply ok.agrees ans t.1 bd
    intro i hi
    exact Function.update_of_ne (by rintro rfl; exact fresh hi) _ _

end Mettapedia.Machines.RegisterCode.BranchSlots
