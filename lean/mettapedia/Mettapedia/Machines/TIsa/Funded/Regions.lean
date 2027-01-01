module

public import Mettapedia.Machines.TIsa.FundedEmbedding
public import Mettapedia.Machines.TIsa.WordStatementDeterminism

/-!
# Composable control regions for funded programs

The graph uses the ordinary machine's cells, activations and finite
recipes. Number the starting points of successive regions consecutively.
Two labels are passed to an open region. The ordinary successor need
not be the loop exit. Targets can share a label even when their sources
must be disjoint.

A closed region runs to its successor or returns. An open region runs
to the exit or into its supplied next-entry continuation. At this
boundary the continuation may rely on the receipt law. This is what
allows a proof for a finite piece of code to be reused on a back edge.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Regions

open SourceSyntax WordExecution Cells CellEffects Control StatementEdges WordStatementEdges

abbrev Graph := Edges WordCell
abbrev Address := Location (Slot WordCell)
abbrev Keys := Finset Address
abbrev Bank := ℕ → Word

/-- All edge sources, including exceptional alternatives, fit in the
allocated interval. Every cell mentioned by an edge is present in any
sufficiently large window. -/
structure Placed (g : Graph) (lo hi : ℕ) : Prop where
  positive : lo < hi
  starts : ∀ e, g e → e.activation = 0 ∧ ∃ i, lo ≤ i ∧ i < hi ∧ e.point = pointAt i
  deterministic : hi ≤ 2 ^ 64 → Deterministic g
  inside : ∀ n, hi ≤ n → Inside g (window n)

variable {a b c : ℕ} {u v : Graph}

theorem Placed.join (left : Placed u a b) (right : Placed v b c) :
    Placed (u.union v) a c where
  positive := left.positive.trans right.positive
  starts e mem := by
    rcases mem with mem | mem
    · obtain ⟨act,i,low,high,eq⟩ := left.starts e mem
      exact ⟨act,i,low,high.trans right.positive,eq⟩
    · obtain ⟨act,i,low,high,eq⟩ := right.starts e mem
      exact ⟨act,i,left.positive.le.trans low,high,eq⟩
  deterministic bound := by
    refine Deterministic.union (left.deterministic (right.positive.le.trans bound))
      (right.deterministic bound) (fun e h => (left.starts e h).1)
        (fun e h => (right.starts e h).1) ?_
    intro e f l r
    obtain ⟨_,i,_,high,x⟩ := left.starts e l
    obtain ⟨_,j,low,last,y⟩ := right.starts f r
    rw [x,y]
    exact pointAt_ne (by omega) (by omega) (by omega)
  inside n bound e mem := by
    rcases mem with mem | mem
    · exact left.inside n (right.positive.le.trans bound) _ mem
    · exact right.inside n bound _ mem

theorem single {g : Graph} {n : ℕ}
    (starts : ∀ e, g e → e.activation = 0 ∧ e.point = pointAt n)
    (det : Deterministic g) (inside : ∀ l, Inside g (window l)) : Placed g n (n+1) :=
  ⟨Nat.lt_succ_self _, fun e h => ⟨(starts e h).1,n,le_rfl,Nat.lt_succ_self _,(starts e h).2⟩,
    fun _ => det, fun l _ => inside l⟩

/-- A configurable graph context. Callers may install other edges, for
example those to which a region transfers at its exits. -/
structure Context where
  halt : Word
  edges : Graph
  keys : Keys
  inside : Inside edges keys
  keep : ℕ

namespace Context

variable (ctx : Context)

abbrev Has (g : Graph) := ∀ e, g e → ctx.edges e

theorem has_left (h : ctx.Has (u.union v)) : ctx.Has u := fun e m => h e (.inl m)
theorem has_right (h : ctx.Has (u.union v)) : ctx.Has v := fun e m => h e (.inr m)
theorem contains {g : Graph} (h : ctx.Has g) : Inside g ctx.keys :=
  fun e m => ctx.inside _ (h e m)

/-- The target statement graph records every return status and payload.
The caller's outer loop slots below `keep` survive the execution. -/
abbrev Runs (atPC exit : Word) (s : State) (flow : Flow) : Prop :=
  ∀ (r : Bank) (status payload : Word),
    Ends (layout ctx.halt) (encoding ctx.halt) ctx.edges ctx.keys
      (config atPC (cells s) r status payload) exit ctx.keep r flow

def Closed (pc exit : Word) (code : Block) : Prop :=
  ∀ s, ctx.Runs pc exit s (code.run s)

def Open (pc next exit : Word) (code : OpenBlock) : Prop :=
  ∀ (k : Block) (s : State),
    (∀ t, (Valid s → Paid s t) → ctx.Runs next exit t (k.run t)) →
    ctx.Runs pc exit s ((code.plug k).run s)

variable {ctx} {pc next exit : Word} {x : Block} {y : OpenBlock}

theorem Open.close (ran : ctx.Open pc exit exit y) :
    ctx.Closed pc exit y.close := by
  intro s
  apply ran
  intro t _ r status payload
  exact ⟨r,status,payload,fun _ _ => rfl,.refl⟩

theorem sequence {s : State} {k : Block}
    (first : ctx.Closed pc next x)
    (thenRuns : ∀ t, (Valid s → Paid s t) → ctx.Runs next exit t (k.run t)) :
    ctx.Runs pc exit s ((x.run s).thenContinue k.run) := by
  intro r status payload
  have one := first s r status payload
  cases done : x.run s with
  | returned tag result t =>
    rw [done] at one
    exact one
  | continuing t =>
    rw [done] at one
    obtain ⟨r',status',payload',kept,chain⟩ := one
    have pay : Valid s → Paid s t := by
      intro h
      have p := x.paid s h
      rw [done] at p
      exact p
    have more := thenRuns t pay r' status' payload'
    exact (Ends.prepend chain more).rebase le_rfl kept

theorem Closed.atom (ran : ctx.Closed pc next x) :
    ctx.Open pc next exit (OpenBlock.atom x) := by
  intro k s cont
  exact sequence (s := s) ran cont

theorem compose {mid : Word} (left : ctx.Closed pc mid x)
    (right : ctx.Open mid next exit y) :
    ctx.Open pc next exit (.seq x y) := by
  intro k s cont
  apply sequence (k := y.plug k) (s := s) left
  intro t before
  apply right
  intro u after
  exact cont u (fun h => (before h).trans (after (before h).valid))

end Context

/-- `width` counts distinct program points, not code bytes or data
accesses. There is no global bound on the number of cases per point. -/
structure Lowering (halt : Word) (code : OpenBlock) where
  width : ℕ
  build : ℕ → Word → Word → Graph
  placed : ∀ base next exit, Placed (build base next exit) base (base+width)
  opens : ∀ (ctx : Context) (base : ℕ) (next exit : Word),
    ctx.halt = halt → ctx.keep ≤ base → ctx.Has (build base next exit) →
      ctx.Open (pointAt base) next exit code

end Mettapedia.Machines.TIsa.FundedLoop.Regions
