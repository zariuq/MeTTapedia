module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedHeaderSupport

/-!
# Instantiated dependent provider headers

The table key is the selected judgment name paired with all field
sorts in declaration order. Later fields see the earlier values of
this very row. The same telescope substitutions drive formation
replay, so an arbitrary string encoding of an index is unnecessary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Motion

variable {ds ts us : Signature} {n m : Nat}

def generic (decl : Declaration) : List (Term decl.count) := forward decl.telescope.lookup

def sorts (q : Call ds n) : List (Term n) :=
  List.ofFn fun i : Fin (ds.get q.index).count => subst q.values ((ds.get q.index).telescope.lookup i.rev)

def key (q : Call ds n) : String × List (Term n) :=
  ((ds.get q.index).header.name,sorts q)

theorem sorts_eq (q : Call ds n) :
    sorts q = (generic (ds.get q.index)).map (subst q.values) := by
  simp [generic,sorts,forward,List.map_ofFn,Function.comp_def]

theorem width (q : Call ds n) : (sorts q).length = (forward q.values).length := by
  simp [sorts,forward]

theorem requirements (q : Call ds n) (Γ : Context n) :
    q.requirements Γ =
      .scope Γ :: List.ofFn fun i : Fin (ds.get q.index).count =>
        Check.field Γ (q.values i.rev) ((sorts q).get ⟨i.val,by simp [sorts]⟩) := by
  simp [Call.requirements,slots,sorts]

theorem atSub (q : Call ds n) (σ : Assignment n m) :
    sorts (q.atSub σ) = (sorts q).map (subst σ) := by
  simp [sorts,Call.atSub,List.map_ofFn,Function.comp_def,subst_comp]

theorem key_sub (q : Call ds n) (σ : Assignment n m) :
    key (q.atSub σ) = ((key q).1,(key q).2.map (subst σ)) := by
  rw [key,atSub];rfl

theorem image (f : Templates ds ts) (q : Call ds n) :
    sorts (f.call q) = (sorts (f.body q.index)).map (subst (f.arguments q.values)) :=
  atSub _ _

theorem key_image (f : Templates ds ts) (q : Call ds n) :
    key (f.call q) =
      ((key (f.body q.index)).1,(sorts (f.body q.index)).map (subst (f.arguments q.values))) := by
  rw [key,image];rfl

theorem key_natural (f : Templates ds ts) (q : Call ds n) (σ : Assignment n m) :
    key (f.call (q.atSub σ)) =
      ((key (f.call q)).1,(key (f.call q)).2.map (subst (f.arguments σ))) := by
  rw [f.atSub,key_sub]

theorem key_comp (f : Templates ds ts) (g : Templates ts us) (q : Call ds n) :
    key ((f.thenMap g).call q) = key (g.call (f.call q)) := by rw [Templates.composite]

theorem typed {L K : Language} {f : Templates L.judgments K.judgments}
    (good : Typed (L := L) (K := K) f) (q : Call L.judgments n) (Γ : Context n)
    (seen : Valid L.entry (q.requirements Γ)) :
    let r := f.call q
    (∃ h, replay K.entry (r.requirements (Γ.mapConst f.names)) h) ∧
    ∀ i : Fin (K.judgments.get r.index).count,
      FormationSensitive.Typing (rules K.entry) (Γ.mapConst f.names)
        (r.values i.rev) ((key r).2.get ⟨i.val,by simp [key,sorts]⟩) := by
  have valid := good.requirements seen
  refine ⟨(replay_iff ..).mpr valid,?_⟩
  intro i
  simp only [key,sorts,List.get_eq_getElem,List.getElem_ofFn]
  exact ((slots_iff ..).mp valid).2 i.rev

#print axioms requirements
#print axioms key_natural
#print axioms typed

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers
