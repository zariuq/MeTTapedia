module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedFiringDiamond
/-! # Finite firing histories modulo guarded adjacent exchanges
A square is certified at its prefix, not merely by looking at two rule
names. Continuations are transported across a permutation of accumulated
equations, which also preserves which terms freshness can inspect. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.TraceInterchange
open Interface Publication RulePositions Interchange
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
variable {Obj O : Type} [DecidableEq O] {H : Obj → Obj → Type} (X : Frames (@Values Obj) H)
    {a : Obj} {ds : Rules Obj}

private theorem perm_models {k l : EquationStore Tree} (p : k.Perm l) {b : Obj} (σ : H a b) :
    X.Models σ k ↔ X.Models σ l := ⟨fun h e mem => h e (p.mem_iff.mpr mem),fun h e mem => h e (p.mem_iff.mp mem)⟩

set_option backward.isDefEq.respectTransparency false in
theorem ready_perm (m : Policy) {k l : EquationStore Tree} (p : k.Perm l) (s : Store O) (f : Prepared X ds O a)
    (ready : Ready X m k s f) : Ready X m l s f := by
  let old := entered m a k s
  let new_ := entered m a l s
  have info : (f.event.information X old).Perm (f.event.information X new_) := by
    change (f.event.information X (entered m a k s)).Perm _
    rw [information_eq,show f.event.information X new_ = l ++ contribution X m s f.event from information_eq ..]
    exact p.append_right _
  obtain ⟨checked,⟨⟨fresh,shape⟩,enabled,sol,guards⟩⟩ := ready
  refine ⟨checked,⟨⟨?_,shape⟩,enabled,?_,?_⟩⟩
  · intro b g h
    obtain ⟨u,kept,rest⟩ := fresh b g h
    refine ⟨u,fun t mentions => kept t ?_,rest⟩
    change t ∈ k.map Prod.fst ∨ t ∈ k.map Prod.snd ∨ _
    change t ∈ l.map Prod.fst ∨ t ∈ l.map Prod.snd ∨ _ at mentions
    simpa only [(p.map Prod.fst).mem_iff,(p.map Prod.snd).mem_iff,entered,expose,visible] using mentions
  · obtain ⟨b,σ,model⟩ := sol; exact ⟨b,σ,(perm_models X info σ).mp model⟩
  · intro b σ model; exact guards b σ ((perm_models X info σ).mpr model)

inductive Run (m : Policy) (can : Write O → Bool) : EquationStore Tree → Store O →
    List (Prepared X ds O a) → EquationStore Tree → Store O → Prop where
  | nil : Run m can k s [] k s
  | cons : Ready X m k s f → Batch can s f.edits t →
      Run m can (k ++ contribution X m s f.event) t fs l u → Run m can k s (f::fs) l u

theorem transport {m : Policy} {can : Write O → Bool} {k k' l : EquationStore Tree} {s u : Store O}
    {fs : List (Prepared X ds O a)} (h : Run X m can k s fs l u) (perm : k.Perm k') :
    ∃ l', Run X m can k' s fs l' u ∧ l.Perm l' := by
  induction h generalizing k' with
  | nil => exact ⟨_,.nil,perm⟩
  | cons ready step _ ih =>
    obtain ⟨l',rest,eq⟩ := ih (perm.append_right _)
    exact ⟨l',.cons (ready_perm X _ perm _ _ ready) step rest,eq⟩

theorem denotes {m : Policy} {can : Write O → Bool} {k l : EquationStore Tree} {s t : Store O}
    {fs : List (Prepared X ds O a)} (run : Run X m can k s fs l t) :
    Relation.ReflTransGen (fun u v => Fires (E := Extensions.identity.{0,0,0,0} X) (.parts m ds) X u v can)
      (state a k s) (state a l t) := by
  induction run with
  | nil => exact .refl
  | cons ready step _ ih => exact Relation.ReflTransGen.head (fires_of_ready X _ _ _ _ _ _ ready step) ih

/-- Only certificates that can be justified at the concrete prefix generate
an adjacent exchange. Guard checks and joint satisfiability are not inferred
from disjoint writes. -/
inductive Exchange (m : Policy) (can : Write O → Bool) : EquationStore Tree → Store O →
    List (Prepared X ds O a) → List (Prepared X ds O a) → Prop where
  | swap (u v : Prepared X ds O a) (tail : List (Prepared X ds O a))
      (readyU : Ready X m k s u) (readyV : Ready X m k s v)
      (lu : Batch can s u.edits l) (rv : Batch can s v.edits r)
      (split : ∀ e ∈ u.edits, ∀ g ∈ v.edits, separated e.address g.address = true)
      (uv : Retains X m k (contribution X m s u.event) s l v ut)
      (vu : Retains X m k (contribution X m s v.event) s r u vt)
      (joint : X.Solvable (a := a) ((k ++ contribution X m s u.event) ++ contribution X m s v.event)) :
      Exchange m can k s (u::v::tail) (v::u::tail)
  | later (ready : Ready X m k s f) (step : Batch can s f.edits s')
      (below_ : Exchange m can (k ++ contribution X m s f.event) s' fs gs) :
      Exchange m can k s (f::fs) (f::gs)

private theorem unique_end {can : Write O → Bool} {es : List (Write O)} {s t u : Store O}
    (l : Batch can s es t) (r : Batch can s es u) : t = u :=
  Option.some.inj (((batch_exact ..).mpr l).symm.trans ((batch_exact ..).mpr r))

theorem exchange_run {m : Policy} {can : Write O → Bool} {k l : EquationStore Tree} {s out : Store O}
    {fs gs : List (Prepared X ds O a)} (ex : Exchange X m can k s fs gs) (run : Run X m can k s fs l out) :
    ∃ l', Run X m can k s gs l' out ∧ l.Perm l' := by
  induction ex generalizing l out with
  | @swap k₀ s₀ l₀ r₀ ut vt u v tail hu hv lu rv apart uv vu joint =>
    obtain ⟨t,⟨readyV,second⟩,⟨readyU,last⟩,_,_,_,_,perm,_⟩ :=
      diamond X u v can hu hv lu rv apart uv vu joint
    cases run with
    | cons _ lstep afterU =>
      cases unique_end lu lstep
      cases afterU with
      | cons _ vstep afterV =>
        cases unique_end second vstep
        obtain ⟨_,deltaV⟩ := residual X hv uv joint
        have joint' : X.Solvable (a := a) ((k₀++contribution X m s₀ v.event)++contribution X m s₀ u.event) := by
          obtain ⟨b,σ,yes⟩ := joint
          exact ⟨b,σ,(perm_models X perm σ).mp yes⟩
        obtain ⟨_,deltaU⟩ := residual X hu vu joint'
        obtain ⟨l',run',eq⟩ := transport X (k' := (k₀++contribution X m s₀ v.event)++contribution X m r₀ u.event) afterV (by rw [deltaV,deltaU]; exact perm)
        exact ⟨l',.cons hv rv (.cons readyU last run'),eq⟩
  | later h step _ ih =>
    cases run with
    | cons _ other rest =>
      cases unique_end step other
      obtain ⟨l',next,perm⟩ := ih rest
      exact ⟨l',.cons h step next,perm⟩

def End (m : Policy) (can : Write O → Bool) (k : EquationStore Tree) (s : Store O)
    (fs : List (Prepared X ds O a)) (obs : EquationStore Tree → Store O → Prop) : Prop :=
  ∃ l t, Run X m can k s fs l t ∧ obs l t

theorem exchange_symm {m : Policy} {can : Write O → Bool} {k : EquationStore Tree} {s : Store O}
    {fs gs : List (Prepared X ds O a)} (ex : Exchange X m can k s fs gs) : Exchange X m can k s gs fs := by
  induction ex with
  | @swap k₀ s₀ l₀ r₀ ut vt u v tail hu hv lu rv apart uv vu joint =>
    have back : ∀ g ∈ v.edits, ∀ e ∈ u.edits, separated g.address e.address = true := by
      intro g hg e he
      simp only [separated,Bool.or_eq_true,bne_iff_ne] at apart ⊢
      simpa only [ne_comm,Bool.and_comm] using apart e he g hg
    refine Exchange.swap _ _ _ hv hu rv lu back vu uv ?_
    obtain ⟨b,σ,ok⟩ := joint
    have pe : ((k₀++contribution X m s₀ u.event)++contribution X m s₀ v.event).Perm
        ((k₀++contribution X m s₀ v.event)++contribution X m s₀ u.event) := by
      simp only [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm
    exact ⟨b,σ,(perm_models X pe σ).mp ok⟩
  | later h step _ ih => exact .later h step ih

/-- Any predicate of the final data and unordered knowledge descends to
the trace equivalence. No assertion about an order-sensitive observer. -/
theorem end_invariant (m : Policy) (can : Write O → Bool) (k : EquationStore Tree) (s : Store O)
    {fs gs : List (Prepared X ds O a)} (trace : Relation.EqvGen (Exchange X m can k s) fs gs)
    (obs : EquationStore Tree → Store O → Prop)
    (invariant : ∀ {l l' : EquationStore Tree} (t : Store O), l.Perm l' → (obs l t ↔ obs l' t)) :
    End X m can k s fs obs ↔ End X m can k s gs obs := by
  have single {f g : List (Prepared X ds O a)} (edge : Exchange X m can k s f g) : End X m can k s f obs → End X m can k s g obs := by
    rintro ⟨l,t,r,ok⟩
    obtain ⟨l',r',perm⟩ := exchange_run X edge r
    exact ⟨l',t,r',(invariant t perm).mp ok⟩
  induction trace with
  | rel _ _ h => exact ⟨single h,single (exchange_symm X h)⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h j => exact h.trans j

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.TraceInterchange
