module

public import Mettapedia.Machines.TIsa.Funded.Lower

/-!
# Every maximal resource run gives the word machine's observation

Reserve control points zero and one for return and fall-through, and
allocate the program from point two. No firing can start at either exit.
The edge semantics is the resource calculus's ordinary rewrite relation
on multisets. A run exists, every prefix can finish, no infinite run is
possible, and terminal reachability characterizes exactly one multiset.
No fairness or scheduler hypothesis is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Regions

open SourceSyntax WordExecution Cells CellEffects Control StatementEdges WordStatementEdges

open Relation (ReflTransGen)

abbrev Resources := Multiset (Cell Address)
abbrev Image := Address → Word

/-- The state cells are those of the final word machine. A normal
fall-through has no return value. A return must publish both its status
and the value in its result register. Internal counters are private. -/
def Describes : Flow → Image → Prop
  | .continuing t, image =>
    ∃ r status value, image = config 1 (cells t) r status value
  | .returned code value t, image =>
    ∃ r, image = config 0 (cells t) r code.word value

def Rewrite (g : Graph) := (StatementEdges.system g).theory.rewrites

def Final (g : Graph) (z : Resources) : Prop := ∀ w, ¬ Rewrite g z w

/-- An exiting branch cannot be mistaken for a back edge. -/
theorem terminal {g : Graph} {n : ℕ} (placed : Placed g 2 n) (room : n ≤ 2 ^ 64)
    {f : Flow} {z : Image} (describes : Describes f z) (keys : Keys) :
    Final g (encode keys z) := by
  intro w step
  obtain ⟨e,after,member,_,guarded,_⟩ := rewrites_overwrite step
  obtain ⟨active,i,lo,hi,pc⟩ := placed.starts e member
  have started := ((Edge.guard_iff e z after).mp guarded).1
  rw [active,pc] at started
  cases f with
  | continuing =>
    obtain ⟨r,st,v,rfl⟩ := describes
    exact pointAt_ne (n := 1) (m := i) (by decide) (by omega) (by omega) started
  | returned =>
    obtain ⟨r,rfl⟩ := describes
    exact pointAt_ne (n := 0) (m := i) (by decide) (by omega) (by omega) started

/-- Strong normalization on the reachable part, including intermediate
states that may be paused between two machine instructions. -/
theorem terminating {g : Graph} (det : Deterministic g)
    {keys : Keys} {a : Image} {x z : Resources}
    (seen : ReflTransGen (Rewrite g) (encode keys a) x)
    (toEnd : ReflTransGen (Rewrite g) x z) (last : Final g z) :
    Acc (fun next here => Rewrite g here next) x := by
  induction toEnd using Relation.ReflTransGen.head_induction_on with
  | refl => exact .intro _ (fun y step => (last y step).elim)
  | @head src mid step _ ih =>
    refine .intro _ ?_
    intro other firing
    obtain ⟨c,eq⟩ := reachable_encoded seen
    subst src
    have same := rewrites_unique det firing step
    subst other
    exact ih (seen.tail step)

/-- The observer sees the source program's own outcome, even if it
is an early return, invalid input, exhaustion, or arithmetic overflow. -/
structure Exact (g : Graph) (keys : Keys) (initial : Image) (f : Flow) (z : Image) : Prop where
  describes : Describes f z
  reaches : Chain g keys initial z
  continues : ∀ x, ReflTransGen (Rewrite g) (encode keys initial) x →
    ReflTransGen (Rewrite g) x (encode keys z)
  terminates : ∀ x, ReflTransGen (Rewrite g) (encode keys initial) x →
    Acc (fun next here => Rewrite g here next) x
  precisely : ∀ x, (ReflTransGen (Rewrite g) (encode keys initial) x ∧ Final g x) ↔
    x = encode keys z

theorem exact_of_chain {g : Graph} {n : ℕ} (placed : Placed g 2 n) (room : n ≤ 2 ^ 64)
    {keys : Keys} {f : Flow} {initial z : Image} (describes : Describes f z)
    (chain : Chain g keys initial z) : Exact g keys initial f z := by
  have det := placed.deterministic room
  have last := terminal placed room describes keys
  have more : ∀ x, ReflTransGen (Rewrite g) (encode keys initial) x →
      ReflTransGen (Rewrite g) x (encode keys z) :=
    fun _ path => prefix_of_terminal det path chain last
  refine ⟨describes,chain,more,fun _ p => terminating det p (more _ p) last,?_⟩
  intro x
  constructor
  · rintro ⟨path,stuck⟩
    rcases Relation.ReflTransGen.cases_head (more _ path) with done | ⟨y,step,_⟩
    · exact done
    · exact (stuck y step).elim
  · rintro rfl
    exact ⟨chain,last⟩

namespace Lowering

variable {b : OpenBlock} (p : Lowering 0 b)

def graph : Graph := p.build 2 1 1

/-- Any finite cell set providing the program's support suffices. -/
theorem exact (room : 2 + p.width ≤ 2 ^ 64) {keys : Keys} (inside : Inside p.graph keys)
    (s : State) (r : Bank) (status payload : Word) :
    ∃ z, Exact p.graph keys (config 2 (cells s) r status payload) (b.close.run s) z := by
  let ctx : Context := ⟨0,p.graph,keys,inside,0⟩
  have run := (p.opens ctx 2 1 1 rfl (Nat.zero_le 2) (fun _ m => m)).close s r status payload
  have placed : Placed p.graph 2 (2 + p.width) := p.placed 2 1 1
  cases finished : b.close.run s with
  | continuing t =>
    rw [finished] at run
    obtain ⟨r',tag,v,_,chain⟩ := run
    exact ⟨_,exact_of_chain placed room ⟨r',tag,v,rfl⟩ chain⟩
  | returned tag v t =>
    rw [finished] at run
    obtain ⟨r',_,chain⟩ := run
    exact ⟨_,exact_of_chain placed room ⟨r',rfl⟩ chain⟩

/-- The uniform word window supplies that support, for every target
family and every nesting of the two kinds of loops. -/
theorem lower_exact {E : Type} (target : Family E 0) (term : Extended.Form E)
    (room : 2 + (lower target term).width ≤ 2 ^ 64)
    (s : State) (r : Bank) (status payload : Word) :
    let code := lower target term
    ∃ z, Exact code.graph (window (2 + code.width)) (config 2 (cells s) r status payload)
      ((Extended.meaning target.operation term).close.run s) z :=
  (lower target term).exact room (((lower target term).placed 2 1 1).inside _ le_rfl) s r status payload

end Lowering
end Mettapedia.Machines.TIsa.FundedLoop.Regions
