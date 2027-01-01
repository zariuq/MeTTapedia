module

public import Mettapedia.GSLT.LanguageDef.OracleProgramsExecution

/-!
# Deterministic realization of an oracle relation

A single deterministic handler can realize a relational specification exactly when a
request at a world determines its returned pattern and its next world, wherever
it is enabled. This existence statement uses choice for arbitrary relations.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.OraclePrograms

open Mettapedia.OSLF.MeTTaIL.Syntax
open OracleExtension OracleRealization OracleTraces

universe u
variable {L : LanguageDef.Source} {lib : AdmittedLibrary L} {W : Type u}

def Determinate (allows : Behavior lib W) : Prop :=
  ∀ (w : W) (q : Request lib) (r s : Pattern) (u v : W),
    allows w (q.record r) u → allows w (q.record s) v → r = s ∧ u = v

theorem exact_handler_iff (allows : Behavior lib W) :
    (∃ h : Handler lib W, ∀ w e v, h e.declaration e.arguments w = some (e.result,v) ↔ allows w e v)
      ↔ Determinate allows := by
  constructor
  · rintro ⟨h,meets⟩ w q r s u v hr hs
    have one := (meets w (q.record r) u).mpr hr
    have two := (meets w (q.record s) v).mpr hs
    exact Prod.mk.inj (Option.some.inj (one.symm.trans two))
  · intro unique
    classical
    let candidates := fun (q : Request lib) (w : W) (p : Pattern × W) => allows w (q.record p.1) p.2
    let chooseReply := fun (q : Request lib) (w : W) =>
      if possible : ∃ p, candidates q w p then some possible.choose else none
    refine ⟨fun op args w => chooseReply ⟨op,args⟩ w,?_⟩
    rintro w ⟨op,args,r⟩ v
    let q : Request lib := ⟨op,args⟩
    change chooseReply q w = some (r,v) ↔ allows w (q.record r) v
    by_cases possible : ∃ p, candidates q w p
    · simp only [chooseReply,dite_eq_left possible,Option.some.injEq]
      have chosen := possible.choose_spec
      constructor
      · intro h
        have eq : possible.choose = (r,v) := h
        simpa [candidates,eq] using chosen
      · intro permitted
        obtain ⟨hr,hv⟩ := unique w q _ _ _ _ chosen permitted
        exact Prod.ext hr hv
    · simp only [chooseReply,dite_eq_right possible,reduceCtorEq,false_iff]
      exact fun permitted => possible ⟨(r,v),permitted⟩

end Mettapedia.GSLT.LanguageDef.OraclePrograms
