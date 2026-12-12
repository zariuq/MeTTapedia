module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordReadings

/-! # The local application words implement the seven application equations

The comparison permits any subsidiary returning the specified partial
results. In the hybrid applicative neutral branch the second pass over
the function preserves its neutral head, so the final root attempt fails.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.SestoftAgreement
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Substitution
open Control.Sestoft
open Control.LocalStrategy (Word)
open Control.LocalStrategy.Depth (body)
namespace Equation
variable {p : Program} {s : Bool}
abbrev Native := Control.LocalStrategy.Depth.Calls String Witness Pattern
abbrev Paper := Calls Witness

def Agrees (p : Program) (s : Bool) (native : Native) (paper : Paper) :=
  ∀ m t, available p m = true → Term s t → native m.key t = paper m t

private theorem resume_congr {r : Answer Witness} {f g : Pattern → Answer Witness}
    (eq : ∀ w v, r = some (w,v) → f v = g v) : resume r f = resume r g := by
  cases h : r with
  | none => rfl
  | some pair =>
    obtain ⟨w,v⟩ := pair
    simp [resume,eq w v h]

private theorem resume_return (r : Answer Witness) (g : Pattern → Pattern) :
    resume r (fun x => inject (g x)) = r.map (fun (w,v) => (w,g v)) := by
  cases r with
  | none => rfl
  | some pair => cases pair; simp [resume,inject]

private theorem resume_pure (t : Pattern) (k : Pattern → Answer Witness) :
    resume (inject t) k = k t := by
  cases h : k t with
  | none => simp [resume,inject,h]
  | some v => cases v; simp [resume,inject,h]

private theorem end_ (law : Laws p s) (native : Native) {m} (allowed : available p m = true) (t : Pattern) :
    body p.interface native m.key t [] = inject t := by simp [body,law.accepts allowed,inject]

private theorem fn (law : Laws p s) (native : Native) (m : Reading) (f a) (sub : Option String) (rest : Word) :
    body p.interface native m.key (app s f a) (.field "function" sub :: rest) =
    resume (native (sub.getD m.key) f) (fun v => body p.interface native m.key (app s v a) rest) := by
  simp only [body,Control.LocalStrategy.Depth.descend,law.funPlace]; rfl

private theorem arg (law : Laws p s) (native : Native) (m : Reading) (f a) (rest : Word) :
    body p.interface native m.key (app s f a) (.field "argument" none :: rest) =
    resume (native m.key a) (fun v => body p.interface native m.key (app s f v) rest) := by
  simp only [body,Control.LocalStrategy.Depth.descend,law.argPlace]; rfl

private theorem hit (law : Laws p s) (native : Native) (m : Reading) (d b a) (rest : Word) :
    body p.interface native m.key (app s (lam d b) a) (.root :: rest) =
    (native m.key (instantiateBVar a b)).map (fun (w,v) => (witness s d b a :: w,v)) := by
  simp only [body,law.scan,root_abs]

private theorem miss (law : Laws p s) (native : Native) (m : Reading) {f} (pureHead : Neutral s f) (a) (rest : Word) :
    body p.interface native m.key (app s f a) (.root :: rest) = body p.interface native m.key (app s f a) rest := by
  rw [body,law.scan,root_neutral s pureHead]
  rfl

private def remainder : Reading → Word
  | .byName | .headSpine => [.root]
  | .byValue | .applicative => [.field "argument",.root]
  | .normal | .hybridNormal => [.root,.field "function",.field "argument"]
  | .hybridApplicative => [.guarded ⟨"function","Lam",false⟩ "function",.field "argument",.root]

private theorem beginApp (law : Laws p s) (native : Native) (m : Reading) (f a) :
    body p.interface native m.key (app s f a) (applicationWord m) =
      resume (native m.subsidiary.key f) (fun v => body p.interface native m.key (app s v a) (remainder m)) := by
  cases m <;> apply fn law

private theorem guard_lam (law : Laws p s) (native : Native) (m : Reading) (d b a) (rest : Word) :
    body p.interface native m.key (app s (lam d b) a) (.guarded ⟨"function","Lam",false⟩ "function" none :: rest) =
    body p.interface native m.key (app s (lam d b) a) rest := by
  simp only [body,Control.LocalStrategy.test,law.funPlace,Option.map_some]
  rfl

private theorem guard_neutral (law : Laws p s) (native : Native) (m : Reading) {f} (neutral : Neutral s f) (a) (rest : Word) :
    body p.interface native m.key (app s f a) (.guarded ⟨"function","Lam",false⟩ "function" none :: rest) =
    resume (native m.key f) (fun v => body p.interface native m.key (app s v a) rest) := by
  simp only [body,Control.LocalStrategy.test,law.funPlace,Option.map_some,neutral_head neutral,beq_self_eq_true]
  simp [Control.LocalStrategy.Depth.descend,law.funPlace]
  rfl

private theorem absBranch (law : Laws p s) {native : Native} {paper : Paper} (agrees : Agrees p s native paper)
    (ok : Admissible s paper) (m : Reading) (allowed : available p m = true) (d : Option String)
    {b a} (bt : Term s b) (at_ : Term s a) :
    body p.interface native m.key (app s (lam d b) a) (remainder m) =
    resume (optional m.strictBeta paper m a) (fun u =>
      (paper m (instantiateBVar u b)).map (fun (w,z) => (witness s d b u :: w,z))) := by
  have fire (u : Pattern) (ut : Term s u) (rest : Word) :
      body p.interface native m.key (app s (lam d b) u) (.root :: rest) =
        (paper m (instantiateBVar u b)).map (fun (w,z) => (witness s d b u :: w,z)) := by
    rw [hit law,agrees m (instantiateBVar u b) allowed (bt.substitute ut 0)]
  have strict (rest : Word) :
      body p.interface native m.key (app s (lam d b) a) (.field "argument" none :: .root :: rest) =
      resume (paper m a) (fun u => (paper m (instantiateBVar u b)).map (fun (w,z) => (witness s d b u :: w,z))) := by
    rw [arg law,agrees m a allowed at_]
    exact resume_congr fun w u returned => fire u (ok m a w u at_ returned).1 rest
  cases m <;> simp only [Reading.strictBeta,Control.Sestoft.optional,remainder,Bool.false_eq_true,ite_true,ite_false,resume_pure]
  all_goals first | exact fire a at_ _ | exact strict _ | (rw [guard_lam law]; exact strict _)

private theorem neutralBranch (law : Laws p s) {native : Native} {paper : Paper} (agrees : Agrees p s native paper)
    (ok : Admissible s paper) (m : Reading) (allowed : available p m = true) {f a}
    (ft : Term s f) (neutral : Neutral s f) (at_ : Term s a) :
    body p.interface native m.key (app s f a) (remainder m) =
      resume (optional m.finishHead paper m f) (fun g =>
        (optional m.finishArg paper m a).map (fun (w,u) => (w,app s g u))) := by
  have last (g : Pattern) :
      body p.interface native m.key (app s g a) [.field "argument"] =
      (paper m a).map (fun (w,u) => (w,app s g u)) := by
    rw [arg law,agrees m a allowed at_]
    simpa only [end_ law native allowed] using resume_return (paper m a) (app s g)
  have lastRoot (g : Pattern) (ng : Neutral s g) :
      body p.interface native m.key (app s g a) [.field "argument",.root] =
      (paper m a).map (fun (w,u) => (w,app s g u)) := by
    rw [arg law,agrees m a allowed at_]
    simpa only [miss law native m ng,end_ law native allowed] using resume_return (paper m a) (app s g)
  have again : body p.interface native m.key (app s f a) [.root,.field "function",.field "argument"] =
      resume (paper m f) (fun g => (paper m a).map (fun (w,u) => (w,app s g u))) := by
    rw [miss law native m neutral,fn law]
    simp only [Option.getD_none,agrees m f allowed ft]
    exact resume_congr fun _ g _ => last g
  have guarded : body p.interface native m.key (app s f a)
      [.guarded ⟨"function","Lam",false⟩ "function",.field "argument",.root] =
      resume (paper m f) (fun g => (paper m a).map (fun (w,u) => (w,app s g u))) := by
    rw [guard_neutral law native m neutral,agrees m f allowed ft]
    exact resume_congr fun w g h => lastRoot g ((ok m f w g ft h).2.2 neutral)
  have simple : body p.interface native m.key (app s f a) [.root] = inject (app s f a) := by
    rw [miss law native m neutral,end_ law native allowed]
  cases m <;> simp only [remainder,Reading.finishHead,Reading.finishArg,Control.Sestoft.optional,Bool.false_eq_true,ite_true,ite_false,resume_pure]
  all_goals first | exact simple | exact lastRoot f neutral | exact again | exact guarded

theorem app_equation (law : Laws p s) {native : Native} {paper : Paper} (agrees : Agrees p s native paper)
    (ok : Admissible s paper) (m : Reading) (allowed : available p m = true) {f a}
    (ft : Term s f) (at_ : Term s a) :
    body p.interface native m.key (app s f a) (applicationWord m) = application s (witness s) paper m f a := by
  rw [beginApp law,agrees m.subsidiary f (law.subsidiary allowed) ft]
  unfold application
  apply resume_congr
  intro w v first
  obtain ⟨vt,form_,_⟩ := ok _ _ _ _ ft first
  cases view : abs? v with
  | some pair =>
    obtain ⟨d,b⟩ := pair
    obtain rfl := abs?_eq.mp view
    exact absBranch law agrees ok m allowed d vt.body at_
  | none =>
    have n : Neutral s v := form_.resolve_left (by rintro ⟨d,b,rfl⟩; cases view)
    exact neutralBranch law agrees ok m allowed vt n at_

end Equation
end Mettapedia.GSLT.Compilation.EvaluationLocalWords.SestoftAgreement
