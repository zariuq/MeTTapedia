module

public import Mettapedia.Machines.TIsa.EquationCompiler.FrameImage

/-!
# Successful assignments in the region language

This relation checks syntax once. It does not import an execution of
the source program. The region expression for an arithmetic operation
uses the low word. The adequacy theorem applies on a successful path
of the checked source. When arithmetic hands back, the low word on its
own does not implement that exit. A separate overflow edge is necessary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Image

open RegionWords (Store Cmd Run Binding)

variable {n : Nat} {w : Window} {x y : Values} {s : Store n} {tail : Bool}

def low : Checked.Op → Binary
  | .plus => .add
  | .minus => .sub
  | .times => .mulLo

inductive Operator : (Word → Word → Option Word) → RegionWords.Op → Prop where
  | pure (op : RegionWords.Op) : Operator (fun x y => some (op.eval x y)) op
  | signed (op : Checked.Op) : Operator (Checked.machine op) (.binary (low op))

theorem Operator.ok {f : Word → Word → Option Word} {op : RegionWords.Op} {a b v : Word}
    (which : Operator f op) (success : f a b = some v) : op.eval a b = v := by
  cases which with
  | pure => exact Option.some.inj success
  | signed k =>
    cases k with
    | plus =>
      rw [Checked.machine,SignedOverflow.checkedAdd_eq] at success
      split at success
      · contradiction
      · exact Option.some.inj success
    | minus =>
      rw [Checked.machine,SignedOverflow.checkedSub_eq] at success
      split at success
      · contradiction
      · exact Option.some.inj success
    | times =>
      simp only [Checked.machine,SignedArithmetic.product] at success
      split at success
      · contradiction
      · exact Option.some.inj success

inductive Formula (w : Window) (n : Nat) :
    Expr Place Word → RegionWords.Expr n → Prop where
  | num (k) : Formula w n (.num k) (.const k)
  | reg (i : Fin n) : Formula w n (.var (.reg i.val)) (.var i)
  | frame (i : Nat) (within : i < w.size) :
    Formula w n (.var (.frame i)) (.get w.view (.const (index i)))
  | pair {f op a b u v} : Operator f op → Formula w n a u → Formula w n b v →
    Formula w n (.pair f a b) (.pair op u v)

theorem Formula.eval {e : Expr Place Word} {a : RegionWords.Expr n} {v : Word}
    (translated : Formula w n e a) (m : Represents w x s) (done : e.eval x = some v) :
    a.eval s = some v := by
  induction translated generalizing v with
  | num => exact done
  | reg i => exact (congrArg some (m.regs i)).trans done
  | frame i hi => exact (m.words i hi).trans done
  | pair op _ _ l r =>
    obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨b,hb,finish⟩ := Option.bind_eq_some_iff.mp rest
    rw [RegionWords.Expr.eval_pair,l ha,r hb,Option.bind_some,Option.map_some,op.ok finish]

def nonzero (v : Word) : Bool := v != 0

/-- Both an already computed Boolean and comparison with a literal
can directly control the branch. -/
inductive Test (w : Window) (n : Nat) :
    Expr Place Word → (Word → Bool) → RegionWords.Expr n → Prop where
  | word {a e} : Formula w n a e → Test w n a nonzero e
  | compare {a e} (op : Comparison) (k : Word) : Formula w n a e →
    Test w n a (fun x => op.evaluate x k) (.pair (.compare op) e (.const k))

theorem Test.branch {a : Expr Place Word} {truth : Word → Bool} {e : RegionWords.Expr n}
    (test : Test w n a truth e) (m : Represents w x s)
    {v : Word} (ok : a.eval x = some v) :
    ∃ r, e.eval s = some r ∧ (r = 0 ↔ truth v = false) := by
  cases test with
  | word h => exact ⟨v,h.eval m ok,by simp [nonzero]⟩
  | compare op k h =>
    refine ⟨booleanWord (op.evaluate v k),?_,?_⟩
    · rw [RegionWords.Expr.eval_pair,h.eval m ok]; rfl
    · change booleanWord (op.evaluate v k) = 0 ↔ op.evaluate v k = false
      cases op.evaluate v k <;> decide

inductive Translate (w : Window) (n : Nat) :
    {tail : Bool} → Block Place Word → Cmd n tail → Prop where
  | skip {t : Bool} : Translate w n (tail := t) .skip .skip
  | reg {t : Bool} {a e} (i : Fin n) : Formula w n a e →
    Translate w n (tail := t) (.set (.reg i.val) a) (.set i e)
  | frame {t : Bool} {a e} (i : Nat) : i < w.size → Formula w n a e →
    Translate w n (tail := t) (.set (.frame i) a) (.put w.view (.const (index i)) e)
  | seq {t : Bool} {a b c d} : Translate w n (tail := false) a c →
    Translate w n (tail := t) b d → Translate w n (.seq a b) (.seq c d)
  | branch {t : Bool} {e p f a b c d} : Test w n e p f →
    Translate w n (tail := t) a c → Translate w n (tail := t) b d →
    Translate w n (.branch e p a b) (.branch f c d)
  | decline {t : Bool} : Translate w n (tail := t) .decline (.ret (.const 2))

theorem Translate.exec {b : Block Place Word} {cmd : Cmd n tail}
    (translation : Translate w n b cmd) (m : Represents w x s) (ok : b.run x = some y) :
    ∃ t, Run Binding.slot cmd s t .next ∧ Represents w y t ∧
      t.heap.budget = s.heap.budget ∧ t.heap.spent = s.heap.spent := by
  induction translation generalizing x y s with
  | skip =>
    cases ok
    exact ⟨_,.skip _ _,m,rfl,rfl⟩
  | reg i rhs =>
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨_,.set rfl (rhs.eval m hv),m.update_reg i v,rfl,rfl⟩
  | frame i bound rhs =>
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp ok
    refine ⟨_,.put ?_,m.update_frame bound v,rfl,rfl⟩
    have read := rhs.eval m hv
    unfold RegionWords.Expr.eval at read
    rw [read]
    exact m.fits.put bound v
  | seq _ _ first second =>
    obtain ⟨z,f,g⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,firstRun,mu,bu,su⟩ := first m f
    obtain ⟨t,secondRun,mt,bt,st⟩ := second mu g
    exact ⟨t,.seq firstRun secondRun,mt,bt.trans bu,st.trans su⟩
  | branch test _ _ yes no =>
    obtain ⟨v,hv,fire⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨r,read,truth⟩ := test.branch m hv
    split at fire
    · rename_i h
      obtain ⟨t,run,mt,bt,st⟩ := yes m fire
      refine ⟨t,.branch read ?_,mt,bt,st⟩
      rw [ite_eq_right (show r ≠ 0 from fun eq => by simp [h] at truth; exact truth eq)]
      exact run
    · rename_i h
      obtain ⟨t,run,mt,bt,st⟩ := no m fire
      refine ⟨t,.branch read ?_,mt,bt,st⟩
      rw [ite_eq_left (truth.mpr (Bool.eq_false_iff.mpr h))]
      exact run
  | decline => cases ok

end Mettapedia.Machines.TIsa.EquationCompiler.Image
