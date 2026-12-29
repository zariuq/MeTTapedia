module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ValuedNativeFrame

/-!
# The graded native modal calculus inside every complete truth lattice

The source uses the existing OSLF generators for tests, labels, graded
modalities in either direction, singleton and binder projections, sorted
quantification, and nested fixed points. Registers are reversed once
when translating the de Bruijn index convention.

On ordinary two-valued inputs the resulting program always yields an
extreme truth value. Least and greatest fixed points commute with this
embedding by its two distinct adjoints. This comparison therefore also
covers lattices with intermediate or incomparable truth values.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued

universe u v w z a b

namespace Native

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Coordination

variable {X : Type z} {V : Type a} {n : ℕ}

inductive Query : ℕ → Type where
  | top {n : ℕ} : Query n
  | bot {n : ℕ} : Query n
  | atom {n : ℕ} (p : Bool × Test) : Query n
  | variableAt {n : ℕ} (i : Fin n) : Query n
  | both {n : ℕ} (p q : Query n) : Query n
  | either {n : ℕ} (p q : Query n) : Query n
  | modal {n : ℕ} (m : Mode) (l : Label) (p : Query n) : Query n
  | fixed {n : ℕ} (m : Fixpoint) (p : Query (n+1)) : Query n

def Query.formula : {n : ℕ} → Query n → Formula n
  | _,.top => .top
  | _,.bot => .bot
  | _,.atom p => p.2.read p.1
  | _,.variableAt i => .var i
  | _,.both p q => .and p.formula q.formula
  | _,.either p q => .or p.formula q.formula
  | _,.modal m l p => l.read m p.formula
  | _,.fixed .least p => .mu p.formula
  | _,.fixed .greatest p => .nu p.formula

def Query.program [Lattice V] [BoundedOrder V] : {n : ℕ} → Query n → Term (Bool × Test) Label V n
  | _,.top => constant ⊤
  | _,.bot => constant ⊥
  | _,.atom p => .atom p
  | _,.variableAt i => .var (Fin.rev i)
  | _,.both p q => binary (· ⊓ ·) inf_le_inf p.program q.program
  | _,.either p q => binary (· ⊔ ·) sup_le_sup p.program q.program
  | _,.modal m l p => .modal m l p.program
  | _,.fixed m p => .block m (0 : Fin 1) (fun _ => p.program)

variable (S : NativeStructure X) (env : Parameters X n)

def transform (p : Formula (n+1)) : Set X →o Set X where
  toFun t := {x | S.sat (env.extend t) p x}
  monotone' := fun _ _ h _ seen => S.sat_mono p (env.extend_sub h) _ seen

theorem least_iff (p : Formula (n+1)) (x : X) :
    x ∈ (transform S env p).lfp ↔ S.sat env (.mu p) x := by
  constructor
  · intro h closed keep
    exact (transform S env p).lfp_le (fun _ seen => keep _ seen) h
  · intro h
    exact h _ (fun _ seen => (transform S env p).map_lfp.le seen)

theorem greatest_iff (p : Formula (n+1)) (x : X) :
    x ∈ (transform S env p).gfp ↔ S.sat env (.nu p) x := by
  constructor
  · intro h
    exact ⟨_,h,fun _ seen => (transform S env p).map_gfp.ge seen⟩
  · rintro ⟨closed,h,keep⟩
    exact (transform S env p).le_gfp (fun _ seen => keep _ seen) h

variable [CompleteLattice V]

noncomputable def embed (s : Set X) (x : X) : V := crisp (x ∈ s)

theorem upper :
    GaloisConnection (embed : Set X → X → V) (fun f => {x | ⊤ ≤ f x}) := by
  intro s f
  constructor
  · intro h x mem
    change ⊤ ≤ f x
    simpa [embed,crisp,mem] using h x
  · intro h x
    by_cases mem : x ∈ s
    · simpa [embed,crisp,mem] using (show ⊤ ≤ f x from h mem)
    · simp [embed,crisp,mem]

theorem lower :
    GaloisConnection (fun f : X → V => {x | f x ≠ ⊥}) embed := by
  intro f s
  constructor
  · intro h x
    by_cases eq : f x = ⊥
    · simp [eq]
    · have mem := h (show x ∈ {y | f y ≠ ⊥} from eq)
      simp [embed,crisp,mem]
  · intro h x ne
    by_contra absent
    have le := h x
    simp [embed,crisp,absent] at le
    exact ne le

noncomputable def encode (env : Parameters X n) : Env X V n :=
  fun i => embed (env (Fin.rev i))

theorem encode_extend (s : Set X) :
    encode (V := V) (env.extend s) = push (encode env) (embed s) := by
  funext i
  unfold push
  cases i using Fin.addCases with
  | left i =>
    rw [old]
    change embed ((env.extend s) i.castSucc.rev) = embed (env i.rev)
    rw [Fin.rev_castSucc]
    simp [Mettapedia.OSLF.NativeTypes.GeneratedLogic.Env.extend]
  | right i =>
    rw [new,Subsingleton.elim i (0 : Fin 1)]
    change embed ((env.extend s) (Fin.last n).rev) = embed s
    rw [Fin.rev_last]
    rfl

noncomputable def observations (p : Bool × Test) (x : X) : V := crisp (signed S p x)

theorem crisp_inf_pair (p q : Prop) : (crisp p ⊓ crisp q : V) = crisp (p ∧ q) := by
  by_cases a : p <;> by_cases b : q <;> simp [crisp,a,b]

theorem crisp_sup_pair (p q : Prop) : (crisp p ⊔ crisp q : V) = crisp (p ∨ q) := by
  by_cases a : p <;> by_cases b : q <;> simp [crisp,a,b]

theorem agreement (q : Query n) :
    (valued (frame S) (observations (V := V) S)).eval q.program (encode env) =
      fun x => crisp (S.sat env q.formula x) := by
  induction q with
  | top =>
    rw [Query.program,constant_eval,Query.formula]
    simp [NativeStructure.sat,crisp]
  | bot =>
    rw [Query.program,constant_eval,Query.formula]
    simp [NativeStructure.sat,crisp]
  | atom p =>
    rw [Query.program,Model.eval,Query.formula]
    funext x
    rw [test_iff]
    rfl
  | variableAt i =>
    rw [Query.program,Model.eval,Query.formula]
    change embed (env i.rev.rev) = _
    rw [Fin.rev_rev]
    rfl
  | both p q i j =>
    rw [Query.program,binary_eval (mono := inf_le_inf),i env,j env,Query.formula]
    exact funext fun _ => crisp_inf_pair _ _
  | either p q i j =>
    rw [Query.program,binary_eval (mono := sup_le_sup),i env,j env,Query.formula]
    exact funext fun _ => crisp_sup_pair _ _
  | modal m l p ih =>
    rw [Query.program,modal_eval,ih env,Query.formula]
    exact funext fun x => grade S env m l p.formula x
  | fixed mode p ih =>
    rw [Query.program,single_block]
    let F := transform S env p.formula
    let G := scalar ((valued (frame S) (observations (V := V) S)).eval p.program) (encode env)
    have commute (s : Set X) : embed (F s) = G (embed s) := by
      change embed (F s) = (valued (frame S) (observations (V := V) S)).eval p.program
        (push (encode env) (embed s))
      rw [← encode_extend,ih]
      rfl
    cases mode with
    | least =>
      change G.lfp = _
      rw [← CoalitionLogic.lfp_transfer_of_rightAdjoint upper F G commute,Query.formula]
      exact funext fun x => congrArg crisp (propext (least_iff S env p.formula x))
    | greatest =>
      change G.gfp = _
      rw [← CoalitionLogic.gfp_transfer_of_leftAdjoint lower F G commute,Query.formula]
      exact funext fun x => congrArg crisp (propext (greatest_iff S env p.formula x))

theorem at_nonbottom {t : V} (positive : t ≠ ⊥) (q : Query n) (x : X) :
    t ≤ (valued (frame S) (observations S)).eval q.program (encode env) x ↔ S.sat env q.formula x := by
  rw [agreement]
  by_cases yes : S.sat env q.formula x <;> simp [crisp,yes,positive]

end Native
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued
