module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentCalls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsMeaning

/-!
# Telescope premises as calls

One declaration gives one entry, irrespective of how many assumptions
are in scope. A separate entry cites a hypothesis by position. The
request at each ordinary port extends the object context, weakens the
inherited hypotheses and prepends just that port's assumptions. The
next port starts again from the caller's context.

For the inference language the order is the list of authored premise
occurrences. Reading a local instance uses the supplied model of terms
and side conditions. Searching for such instances is a separate question.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TelescopeCalls

open Mettapedia.TypeTheory.JudgmentDerivation
open Mettapedia.TypeTheory.ParametricJudgment
open Mettapedia.TypeTheory.TelescopeJudgment
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open JudgmentCalls

variable {C : Contexts.{0}} {J : Judgments C} {S T : TSignature C J}

/-- The chosen order is independent of the ambient hypotheses. -/
structure Order (σ : TSignature C J) where
  count : σ.Op → Nat
  port : ∀ o, Fin (count o) ≃ σ.Slot o

def emptyPorts (α : Type) [IsEmpty α] : Fin 0 ≃ α :=
  ⟨Fin.elim0,isEmptyElim,fun i => i.elim0,fun x => isEmptyElim x⟩

def Order.sum (first : Order S) (second : Order T) :
    Order (Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.sum S T) where
  count o := match o with | .inl a => first.count a | .inr b => second.count b
  port o := match o with | .inl a => first.port a | .inr b => second.port b

variable (W : Weakening C) (ports : Order S)

def layout : Layout (S.signature W.wk) where
  Site := Option S.Op
  site r := match r with | .inl _ => none | .inr p => some p.1
  count r := match r with | .inl _ => 0 | .inr p => ports.count p.1
  port r := match r with | .inl _ => emptyPorts PEmpty | .inr p => ports.port p.1

def run := returns (layout W ports)

theorem run_iff (p : Sequent J) (t : Tree (S.signature W.wk)) :
    run W ports p t ↔ ∃! d : Derivation (S.signature W.wk) p, emit (layout W ports) d = t :=
  returns_iff _ _ _

theorem derives_iff (p : Sequent J) :
    (∃ t, run W ports p t) ↔ Nonempty (Derivation (S.signature W.wk) p) :=
  answers_iff _ _

theorem run_emit {p : Sequent J} (d : Derivation (S.signature W.wk) p) :
    run W ports p (emit (layout W ports) d) :=
  (run_iff W ports _ _).mpr ⟨d,rfl,fun _ e => emit_injective _ e⟩

theorem assumption {p : Sequent J} (pos : Var p.hyps p.concl) :
    run W ports p (.node p (.inl pos) []) := by
  exact run_emit W ports (S.hyp pos)

theorem distinct {p : Sequent J} (a b : Var p.hyps p.concl) (ne : a ≠ b) :
    emit (layout W ports) (S.hyp a) ≠ emit (layout W ports) (S.hyp b) := by
  intro same
  have eq := Derivation.node.inj (emit_injective (layout W ports) same)
  exact ne (Sum.inl.inj eq.1)

def atPort (p : Sequent J) (o : S.Op) (inst : S.Inst o p.concl) (u : S.Slot o) : Sequent J :=
  ⟨C.extAll p.vars (S.binds o u),
   S.assumes inst u ++ weakenHyps W.wk (S.binds o u) p.hyps, S.premise inst u⟩

/-- This is the body the common compiler actually enters. -/
theorem body_at (p : Sequent J) (o : S.Op) (inst : S.Inst o p.concl) :
    body (layout W ports) (j := p) (.inr ⟨o,inst⟩) =
      ask (S := S.signature W.wk) (fun i => atPort (S := S) W p o inst (ports.port o i))
        (fun children => .yield (.node p (.inr ⟨o,inst⟩) children)) := rfl

/-- Transport a returned answer along a morphism of object contexts. -/
theorem reindex {p : Sequent J} {t : Tree (S.signature W.wk)} (hit : run W ports p t)
    {Δ : C.Ctx} (f : C.Hom p.vars Δ) :
    ∃ t', run W ports ⟨Δ,p.hyps.map (J.act f),J.act f p.concl⟩ t' := by
  obtain ⟨d,_,_⟩ := (run_iff W ports p t).mp hit
  exact ⟨_,run_emit W ports (S.subst W d f)⟩

/-- Substitute independently returned proofs for the assumptions.
The lift under a premise preserves its own local hypotheses. -/
theorem cut {p : Sequent J} {t : Tree (S.signature W.wk)} (hit : run W ports p t)
    (newHyps : List (J.J p.vars))
    (fill : ∀ {a : J.J p.vars}, Var p.hyps a → ∃ u, run W ports ⟨p.vars,newHyps,a⟩ u) :
    ∃ u, run W ports ⟨p.vars,newHyps,p.concl⟩ u := by
  obtain ⟨d,_,_⟩ := (run_iff W ports p t).mp hit
  exact ⟨_,run_emit W ports (S.cut W d (Hs' := newHyps)
    (fun pos => Classical.choice ((derives_iff W ports _).mp (fill pos))))⟩

namespace Authored

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments

variable (M : Model) (decls : List Declaration) (rules : List Inference)

def order : Order (signature M decls rules) where
  count o := (slots (rules.get o)).length
  port _ := Equiv.refl _

def compiled := layout weakening (order M decls rules)

theorem answered (p : Sequent (judgments M decls)) :
    (∃ t, returns (compiled M decls rules) p t) ↔
      Nonempty (Derivation ((signature M decls rules).signature weakening.wk) p) :=
  answers_iff _ _

end Authored

#print axioms derives_iff
#print axioms distinct
#print axioms cut
#print axioms reindex
#print axioms Authored.answered

end Mettapedia.GSLT.Compilation.Correctness.TelescopeCalls
