module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceInterchange
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrefixExchangeOrbit

/-! # The finite reference is licensed by the actual guarded Transform diamond
A positive oracle entry carries an executable prefix and a guarded
two-firing exchange at that prefix. No name for a control state, comparison
of final stores, or disjointness of writes is substituted for admission.
The resulting class preserves every observation licensed by TraceInterchange. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedTraceClasses
open RuleDomains RuleDomains.Interchange RuleDomains.TraceInterchange RulePositions Publication
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
variable {I Obj O : Type} [DecidableEq O] {H : Obj → Obj → Type} (X : Interface.Frames (@Values Obj) H)
    {ds : Rules Obj} {a : Obj} {m : Policy} {can : Write O → Bool} {k : EquationStore Tree} {s : Store O}

private theorem after (p : Run X m can k s prior k' s')
    (tile : Exchange X m can k' s' l r) : Exchange X m can k s (prior++l) (prior++r) := by
  induction p with
  | nil => exact tile
  | cons yes step _ ih => exact .later yes step (ih tile)

private theorem before (tile : Exchange X m can k s l r) (suffix : List (Prepared X ds O a)) :
    Exchange X m can k s (l++suffix) (r++suffix) := by
  induction tile with
  | swap x y tail hx hy lx ry sep uv vu joint => exact .swap x y (tail++suffix) hx hy lx ry sep uv vu joint
  | later yes step _ ih => exact .later yes step ih

private theorem factor {oracle : PrefixExchange.Oracle I} {pre l r : List I} (edge : PrefixExchange.Edge oracle pre l r) :
    ∃ ys u v tail, l = ys++u::v::tail ∧ r = ys++v::u::tail ∧ oracle (pre++ys) u v = true := by
  induction edge with
  | here pre u v tail ok => exact ⟨[],u,v,tail,rfl,rfl,by simpa using ok⟩
  | next pre a _ ih =>
    obtain ⟨ys,u,v,tail,rfl,rfl,ok⟩ := ih
    exact ⟨a::ys,u,v,tail,rfl,rfl,by simpa using ok⟩

def Checked (decode : I → Prepared X ds O a) (oracle : PrefixExchange.Oracle I)
    (m : Policy) (can : Write O → Bool) (k : EquationStore Tree) (s : Store O) : Prop :=
  ∀ pre u v, oracle pre u v = true → ∃ k' s', Run X m can k s (pre.map decode) k' s' ∧
    Exchange X m can k' s' [decode u,decode v] [decode v,decode u]

theorem local_to_guarded (decode : I → Prepared X ds O a) (oracle : PrefixExchange.Oracle I)
    (valid : Checked X decode oracle m can k s) {l r : List I} (edge : PrefixExchange.Edge oracle [] l r) :
    Exchange X m can k s (l.map decode) (r.map decode) := by
  obtain ⟨ys,u,v,tail,rfl,rfl,ok⟩ := factor edge
  obtain ⟨_,_,prefixRun,tile⟩ := valid ys u v ok
  simpa only [List.map_append,List.map_cons,List.cons_append,List.nil_append]
    using after X prefixRun (before X tile (tail.map decode))

theorem class_to_guarded (decode : I → Prepared X ds O a) (oracle : PrefixExchange.Oracle I)
    (valid : Checked X decode oracle m can k s) {l r : List I} (path : PrefixExchange.Reach oracle l r) :
    Relation.EqvGen (Exchange X m can k s) (l.map decode) (r.map decode) := by
  induction path with
  | refl => exact .refl _
  | tail _ edge ih => exact .trans _ _ _ ih (.rel _ _ (local_to_guarded X decode oracle valid edge))

theorem representative_end [LinearOrder I] (decode : I → Prepared X ds O a) (oracle : PrefixExchange.Oracle I)
    (valid : Checked X decode oracle m can k s) (word : List I) (obs : EquationStore Tree → Store O → Prop)
    (stable : ∀ {l l' : EquationStore Tree} (t : Store O), l.Perm l' → (obs l t ↔ obs l' t)) :
    End X m can k s (word.map decode) obs ↔ End X m can k s ((PrefixExchange.representative oracle word).map decode) obs := by
  apply end_invariant X m can k s (class_to_guarded X decode oracle valid _) obs stable
  exact (PrefixExchange.orbit_exact ..).mp (Finset.min'_mem ..)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedTraceClasses
