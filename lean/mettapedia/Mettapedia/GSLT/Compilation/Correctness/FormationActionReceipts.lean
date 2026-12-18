module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionComposition
public import Mettapedia.GSLT.Compilation.Correctness.FormationLawContexts

/-!
# Replayable records of the transported declarations
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Transport

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTypeContext)

open Mettapedia.TypeTheory.JudgmentDerivation (Algebra Derivation interpret)
open Mettapedia.TypeTheory.TelescopeJudgment (Var)
open Judgments.Meaning (Instance slots Judgment)
open DirectedEventually (Eventually)

abbrev Stage.receipt (P : Stage) := Receipt P.model

namespace Stage

variable {P : Stage}

def reporting (P : Stage) (n : Nat) : Algebra P.source where
  Carrier _ := P.receipt
  conclude {_q} r sub :=
    match r,sub with
    | .inl pos,_ => .localAt pos.idx
    | .inr ⟨i,u⟩,kids =>
      .rule i.val u.assign n (List.ofFn (n := (slots (P.rules.get i)).length) kids)

/-- The counter schedules operational tests. All choices of declarations,
assignments, local hypotheses and subproofs come from the supplied proof. -/
def report (n : Nat) {q : P.goal} (d : Derivation P.source q) : P.receipt :=
  interpret (reporting P n) d

theorem report_cast (n : Nat) {q r : P.goal} (eq : q = r) (d : Derivation P.source q) :
    report n (P := P) (cast (congrArg (Derivation P.source) eq) d) =
      report n (P := P) d := by cases eq; rfl

theorem report_node (n : Nat) {q : P.goal} (i : Fin P.rules.length)
    (u : Instance P.model P.heads (P.rules.get i) q.concl)
    (kids : ∀ k, Derivation P.source (Arrow.child q i u k)) :
    report n (P := P) (q := q) (.node (.inr ⟨i,u⟩) kids) =
      .rule i.val u.assign n (List.ofFn fun k => report n (P := P) (kids k)) := rfl

private theorem sequence {cs : List P.receipt} {qs : List P.goal}
    (seen : List.Forall₂ (fun e q => P.replay e q = true) cs qs) :
    Replay.sequence P.tests P.heads P.rules cs qs := by
  induction seen with
  | nil => rfl
  | cons first _ ih =>
    rw [Replay.sequence]
    exact Bool.and_eq_true_iff.mpr ⟨first,ih⟩

private theorem atNode {q : P.goal} (i : Fin P.rules.length)
    (u : Instance P.model P.heads (P.rules.get i) q.concl)
    (kids : ∀ k, Derivation P.source (Arrow.child q i u k))
    (ih : ∀ k, Eventually (fun n => P.replay (report n (P := P) (kids k))
      (Arrow.child q i u k) = true)) :
    Eventually (fun n => P.replay (report n (P := P) (q := q) (.node (.inr ⟨i,u⟩) kids)) q = true) := by
  have every := Eventually.forall_mem
    (p := fun k n => P.replay (report n (P := P) (kids k)) (Arrow.child q i u k) = true)
    (xs := List.finRange (slots (P.rules.get i)).length) (fun k _ => ih k)
  have checked : Eventually (fun n =>
      InferenceSearch.check P.tests P.heads (P.rules.get i) q.concl u.assign n = some u) :=
    InferenceSearch.eventually_checked P.tests P.heads u
  refine (checked.and every).mono ?_
  rintro n ⟨head,all⟩
  rw [report_node]
  have sub : Replay.sequence P.tests P.heads P.rules
      (List.ofFn fun k => report n (P := P) (kids k)) (Replay.children P.heads P.rules q i u) := by
    apply sequence
    change List.Forall₂ _ _ (List.ofFn (Arrow.child q i u))
    rw [List.forall₂_iff_get]
    refine ⟨by simp,fun k le lt => ?_⟩
    rw [List.get_ofFn,List.get_ofFn]
    exact all _ (List.mem_finRange _)
  obtain ⟨k,le⟩ := i
  change Replay.verify P.tests P.heads P.rules _ _ = _
  erw [Replay.verify,dite_eq_left le]
  change InferenceSearch.check P.tests P.heads _ _ _ _ = some _ at head
  simp only [head]
  exact sub

theorem eventually {q : P.goal} (d : Derivation P.source q) :
    Eventually fun n => P.replay (report n (P := P) d) q = true := by
  refine Mettapedia.TypeTheory.JudgmentDerivation.Derivation.rec (S := P.source)
    (motive := fun q d => Eventually fun n => P.replay (report n (P := P) d) q = true) ?_ d
  intro q step kids ih
  rcases step with pos | ⟨i,u⟩
  · exact ⟨0,fun _ _ => List.any_eq_true.mpr ⟨pos,
      InferenceSearch.position_mem (α := Judgment P.model P.heads) pos,beq_iff_eq.mpr rfl⟩⟩
  · exact atNode i u kids ih

#print axioms eventually

end Stage

namespace Arrow

variable {P Q R : Stage} (f : Arrow P Q) (g : Arrow Q R)

def forward (n : Nat) : P.receipt → Q.receipt
  | .localAt i => .localAt i
  | .rule i a _ cs => .rule (f.index i) (assignment f.symbols a) n (cs.map (forward n))

def enabled : P.receipt → Bool
  | .localAt _ => true
  | .rule i a _ cs =>
    (P.rules[i]?.any (allowed f.symbols a)) && cs.all enabled

theorem forward_comp (n m : Nat) (c : P.receipt) :
    g.forward m (f.forward n c) = (f.comp g).forward m c := by
  induction c using forward.induct (P := P) with
  | case1 => rw [forward,forward,forward]
  | case2 i a k cs ih =>
    erw [forward,forward,forward]
    have same := List.map_congr_left (f := g.forward m ∘ f.forward n)
      (g := (f.comp g).forward m) ih
    rw [List.map_map,same]
    exact congrArg (fun b => Receipt.rule _ b _ _)
      (assignment_comp f.symbols g.symbols a).symm

theorem enabled_comp (n : Nat) (c : P.receipt) :
    (f.comp g).enabled c ↔ f.enabled c ∧ g.enabled (f.forward n c) := by
  induction c using forward.induct (P := P) with
  | case1 => simp [enabled,forward]
  | case2 i a k cs ih =>
    erw [enabled,enabled,forward,enabled]
    cases found : P.rules[i]? with
    | none => simp
    | some r =>
      have each : cs.all (f.comp g).enabled ↔ cs.all f.enabled ∧
          (cs.map (f.forward n)).all g.enabled := by
        rw [List.all_eq_true,List.all_eq_true,List.all_eq_true,List.forall_mem_map]
        exact ⟨fun h => ⟨fun c m => ((ih c m).mp (h c m)).1,
          fun c m => ((ih c m).mp (h c m)).2⟩,
          fun ⟨h,l⟩ c m => (ih c m).mpr ⟨h c m,l c m⟩⟩
      rw [f.rule found]
      change (allowed (f.symbols.comp g.symbols) a r && _) = true ↔ _
      erw [Bool.and_eq_true_iff,allowed_comp f.symbols g.symbols f.operations,each,
        Bool.and_eq_true_iff,Bool.and_eq_true_iff]
      exact and_and_and_comm

#print axioms forward_comp
#print axioms enabled_comp

end Arrow

end Transport

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
