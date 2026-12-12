module

public import Mettapedia.GSLT.Control.ReferenceEvaluationMachine

/-! # Inverting the generated strategy at dispatch constructors

The saved store is a passive operand. The guard or trial is its first and
only strict operand. A guest constructor with no declared strict positions
is evaluated solely by its root rewrites.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchStrategyContexts
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Control (Declaration TermView)
theorem lowered_cases {V : TermView} [DecidableEq V.Con] (d : Declaration V) (root : V.Term → V.Term → Prop)
    (s u : V.Term) : d.Lowered root s u ↔ (d.Ready s ∧ root s u) ∨
      ∃ (c : V.Con) (args : List V.Term) (i q : Nat) (x y : V.Term), s = V.build c args ∧ (d.strict c)[i]? = some q ∧
        (∀ j : Nat, j < i → ∀ q' : Nat, (d.strict c)[j]? = some q' → ∃ v, args[q']? = some v ∧ d.isValue v = true) ∧
        args[q]? = some x ∧ d.Lowered root x y ∧ u = V.build c (args.set q y) := by
  constructor
  · intro step
    cases step with
    | rule ready contracted => exact Or.inl ⟨ready,contracted⟩
    | congruence slot earlier arg nested => exact Or.inr ⟨_,_,_,_,_,_,rfl,slot,earlier,arg,nested,rfl⟩
  · rintro (⟨ready,act⟩ | ⟨_,_,_,_,_,_,rfl,slot,earlier,arg,nested,rfl⟩)
    · exact .rule ready act
    · exact .congruence slot earlier arg nested

variable (d : Declaration TermView.ofPattern) (root : Pattern → Pattern → Prop)

theorem root_iff (c : String) (xs : List Pattern) (quiet : d.strict c = []) (u : Pattern) :
    d.Lowered root (.apply c xs) u ↔ root (.apply c xs) u := by
  constructor
  · intro step
    rcases (lowered_cases (V := TermView.ofPattern) d root _ u).mp step with ⟨_,contracted⟩ | ⟨op,as,i,q,_,_,head,slot,_⟩
    · exact contracted
    · obtain ⟨rfl,rfl⟩ := Pattern.apply.inj head
      simp [quiet] at slot
  · intro contracted
    exact .rule (Declaration.ready_of_lazy (V := TermView.ofPattern) (t := .apply c xs) rfl quiet) contracted

theorem first_iff (c : String) (t w u : Pattern) (strict : d.strict c = [0]) :
    d.Lowered root (.apply c [t,w]) u ↔
      (d.isValue t = true ∧ root (.apply c [t,w]) u) ∨ ∃ v, d.Lowered root t v ∧ u = .apply c [v,w] := by
  constructor
  · intro step
    rcases (lowered_cases (V := TermView.ofPattern) d root _ u).mp step with ⟨ready,contracted⟩ | ⟨op,as,i,q,x,y,head,strictAt,_,atArg,one,rfl⟩
    ·
      have member : 0 ∈ d.strict c := by simp [strict]
      obtain ⟨val,get,good⟩ := ready c [t,w] rfl 0 member
      exact .inl ⟨(Option.some.inj get) ▸ good,contracted⟩
    · obtain ⟨rfl,rfl⟩ := Pattern.apply.inj head
      have slot : q = 0 := List.mem_singleton.mp (strict ▸ List.mem_of_getElem? strictAt)
      subst q
      have eq : t = x := Option.some.inj atArg
      subst x
      exact .inr ⟨_,one,rfl⟩
  · rintro (⟨good,contracted⟩ | ⟨v,inner,rfl⟩)
    · refine .rule ?_ contracted
      intro op args view q mem
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj view)
      obtain rfl : q = 0 := List.mem_singleton.mp (strict ▸ mem)
      exact ⟨t,rfl,good⟩
    · exact .congruence (by simp [strict] : (d.strict c)[0]? = some 0) (by intro j h; omega)
        (show ([t,w] : List Pattern)[0]? = some t from rfl) inner

end Mettapedia.GSLT.Compilation.DispatchStrategyContexts
