module

public import Mettapedia.OSLF.Syntax.GeneratedModalAdequacy
public import Mettapedia.OSLF.Syntax.ModalityAndObservation

/-!
# An infinite set of replies with one reply per environment

The chosen position of the rule x | y ↦ y is the left component.
A question at that position can return every closed process. Supplying
the rely environment fixes the right component, hence the reply.
This tests adequacy beyond finite branching of the union of the labels.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.GeneratedModal.Controls

open ParallelFragment

abbrev Proc := Term psig [] PSrt.proc

def keepRight : PositionedRewrite pSig := {dropRight with rhs := Term.var (.succ .zero)}

def process : Presentation psig := ⟨pmetas, ac1, [keepRight]⟩

abbrev idx : Fin process.rules.length := ⟨0, by decide⟩

def fires (x y : Proc) : RuleInstance pmetas keepRight := ⟨emptyBody, sub2 x y⟩

theorem relies : keepRight.RelyParameter (Var.succ .zero) := by
  unfold PositionedRewrite.RelyParameter
  decide +kernel

theorem independent : ¬keepRight.RelyParameter .zero := by
  unfold PositionedRewrite.RelyParameter
  decide +kernel

def reply (env : RelyEnv keepRight) : Proc := env _ (.succ .zero) relies

theorem requested (env : RelyEnv keepRight) (x y : Proc) :
    (Label.supplied (P := process) idx env).step x y ↔ y = reply env := by
  constructor
  · rintro ⟨I,realises,_,target⟩
    exact target.symm.trans (realises _ _ relies)
  · rintro rfl
    refine ⟨fires x (reply env), ?_, rfl, rfl⟩
    intro s v h
    match v with
    | .zero => exact False.elim (independent h)
    | .succ .zero => rfl
    | .succ (.succ w) => nomatch w

theorem every_reply (x y : Proc) : StepsFromPosition keepRight (fun v => v = y) x :=
  ⟨fires x y, rfl, rfl⟩

theorem infinite_replies (x : Proc) :
    Set.Infinite {y : Proc | StepsFromPosition keepRight (fun v => v = y) x} := by
  have inj : Function.Injective (pow 0) := by
    intro m n eq
    have counts := congrArg (countOut 0) eq
    simpa [countOut_pow] using counts
  exact (Set.infinite_range_of_injective inj).mono (fun y _ => every_reply x y)

def rightPart : Proc → Proc
  | .op POp.par (.cons _ (.cons y .nil)) => y
  | .op POp.nul args => .op POp.nul args
  | .op (POp.out n) args => .op (POp.out n) args
  | .var v => nomatch v

theorem root_result (x y : Proc) (step : RootStep keepRight x y) : rightPart x = y := by
  obtain ⟨I, rfl, rfl⟩ := step
  rfl

theorem unique_label (i : Fin process.rules.length) : i = idx :=
  Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show i.val < 1 from i.isLt)))

theorem functional (l : Label process) (x : Term psig [] l.input)
    (y z : Term psig [] l.output) (s : l.step x y) (t : l.step x z) : y = z := by
  cases l with
  | root i =>
    have same := unique_label i
    subst i
    exact (root_result _ _ s).symm.trans (root_result _ _ t)
  | supplied i env =>
    have same := unique_label i
    subst i
    exact ((requested env _ _).mp s).trans ((requested env _ _).mp t).symm

/-- This policy notices the presence of the third kind of output. -/
inductive Test where | third

def observes : Test → State psig → Prop
  | .third, ⟨_,x⟩ => 0 < countOut 2 x

theorem adequate_here (x y : Proc) :
    Equivalent observes process x y ↔
      (system process observes).Bisimilar (⟨_,x⟩ : State psig) (⟨_,y⟩ : State psig) :=
  adequate observes
    ((system process observes).imageFiniteBisimilar_of_imageFiniteModulo
      (finite_of_functional observes functional)) x y

/-- There is a reply with the third output. A particular supplied
environment can still force a different answer. -/
theorem selected_without_rely (x : Proc) :
    let env := relyEnvOf (P := keepRight) (sub2 x (u 0))
    holds observes (P := process) (.selected idx (.atom .third)) x ∧
      ¬ holds observes (P := process) (.rely idx (pin idx env) (.atom .third)) x := by
  intro env
  constructor
  · exact ⟨fires x (u 2), rfl, by change 0 < countOut 2 (u 2); decide +kernel⟩
  · intro step
    obtain ⟨y, hy, hit⟩ := (pin_iff (P := process) idx env _ x).mp step
    obtain rfl := (requested env x y).mp hy
    exact (by decide +kernel : ¬0 < countOut 2 (u 0)) hit

/-- Raw possibilities do not descend automatically. The unit exposes a
rule at the root of one representative but not at the other. -/
theorem unit_changes_root :
    EqClosure process.eqs (parT (u 0) nulT) (u 0) ∧
    ¬ Equivalent observes process (parT (u 0) nulT) (u 0) := by
  refine ⟨parUnitR _ , ?_⟩
  intro agree
  have enabled : holds observes (P := process) (.root idx .top) (parT (u 0) nulT) :=
    ⟨nulT, ⟨fires (u 0) nulT, rfl, rfl⟩, trivial⟩
  obtain ⟨_, ⟨_, eq, _⟩, _⟩ := (agree (.root idx .top)).mp enabled
  exact (by decide : true ≠ false) (congrArg headIsPar eq)

def output (i : Fin 3) : State psig := ⟨PSrt.proc, u i⟩

theorem output_requests (i j : Fin 3) (l : Label process) (z : State psig)
    (step : act l (output i) z) : act l (output j) z := by
  cases l with
  | root k =>
    have same := unique_label k
    subst k
    obtain ⟨_, _, I, left, _⟩ := (act_from (.root idx) (u i) z).mp step
    exact False.elim ((by decide : true ≠ false) (congrArg headIsPar left))
  | supplied k env =>
    have same := unique_label k
    subst k
    obtain ⟨v,rfl,hv⟩ := (act_from (.supplied idx env) (u i) z).mp step
    exact (act_from (.supplied idx env) (u j) _).mpr
      ⟨v,rfl,(requested env (u j) v).mpr ((requested env (u i) v).mp hv)⟩

/-- Different equation classes can still agree under this observation
policy. Every supplied request can be matched with the very same reply. -/
theorem distinct_but_equivalent :
    ¬ EqClosure ac1 (u 0) (u 1) ∧ Equivalent observes process (u 0) (u 1) := by
  refine ⟨?_, (adequate_here _ _).mpr ?_⟩
  · intro eq
    exact countOut_separates (countOut_invariant 1 eq).symm
  · let R := fun a b => a = b ∨ (a = output 0 ∧ b = output 1)
    refine ⟨R, ⟨?_, ?_, ?_⟩, Or.inr ⟨rfl,rfl⟩⟩
    · rintro a b (rfl | ⟨rfl,rfl⟩) l c h
      · exact ⟨c,h,Or.inl rfl⟩
      · exact ⟨c,output_requests 0 1 l c h,Or.inl rfl⟩
    · rintro a b (rfl | ⟨rfl,rfl⟩) l c h
      · exact ⟨c,h,Or.inl rfl⟩
      · exact ⟨c,output_requests 1 0 l c h,Or.inl rfl⟩
    · rintro a b (rfl | ⟨rfl,rfl⟩) test
      · exact Iff.rfl
      · cases test
        change (0 < countOut 2 (u 0) ↔ 0 < countOut 2 (u 1))
        decide +kernel

end Mettapedia.OSLF.Binding.GeneratedModal.Controls
