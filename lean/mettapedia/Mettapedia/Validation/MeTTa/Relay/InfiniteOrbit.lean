module

public import Mettapedia.Validation.MeTTa.Relay.IntegerRegion
public import Mettapedia.Computability.DiscreteRay
public import Mettapedia.Logic.LP.SuccessorModels

/-!
# An infinite orbit of a submitted integer method

The program has the same source semantics as register review. A prefix
ends at a point of an arithmetic progression. Abstract evaluation must
establish one formula for the successor at *every* index. The syntax of
a guard is not a license to choose the branch taken by a sample.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.InfiniteOrbit

open Mettapedia.Languages.MeTTa.Relay.IntegerMethod
open Mettapedia.Machines.RegisterCode
open Mettapedia.Computability.DiscreteRay

/-- An abstract value denotes a family of answers, indexed over all naturals. -/
inductive Form where
  | line (base stride : ℤ)
  | flag (test : Bool)
  deriving DecidableEq

def atIndex (k : ℕ) : Form → Value
  | .line a b => .num (a + b*k)
  | .flag t => .flag t

def less (a b : ℤ) : Option Bool :=
  if a < 0 then if b ≤ 0 then some true else none
  else if 0 ≤ b then some false else none

def zeroTest (a b : ℤ) : Option Bool :=
  if b = 0 then some (decide (a = 0))
  else if (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) ∨ ¬b ∣ a then some false else none

theorem less_sound {a b : ℤ} {t : Bool} (k : ℕ) (ok : less a b = some t) :
    t = decide (a + b*k < 0) := by
  unfold less at ok
  split_ifs at ok
  · rename_i ha hb
    have := mul_nonpos_of_nonpos_of_nonneg hb (Int.natCast_nonneg k)
    cases ok
    simp [show a + b*k < 0 by omega]
  · rename_i ha hb
    have := mul_nonneg hb (Int.natCast_nonneg k)
    cases ok
    simp [show ¬ a + b*k < 0 by omega]

theorem zero_sound {a b : ℤ} {t : Bool} (k : ℕ) (ok : zeroTest a b = some t) :
    t = decide (a + b*k = 0) := by
  unfold zeroTest at ok
  split at ok
  · rename_i h; subst b
    simpa using ok.symm
  split at ok
  · rename_i impossible
    have ne : a + b*k ≠ 0 := by
      intro sum
      rcases impossible with ⟨_,hb⟩ | ⟨_,hb⟩ | miss
      · have := mul_nonneg hb.le (Int.natCast_nonneg k); omega
      · have := mul_nonpos_of_nonpos_of_nonneg hb.le (Int.natCast_nonneg k); omega
      · exact miss ⟨-(k:ℤ), by rw [mul_neg]; omega⟩
    cases ok
    simp [ne]
  · contradiction

def op (o : Op) (a b c d : ℤ) : Option Form :=
  match o with
  | .add => some (.line (a+c) (b+d))
  | .sub => some (.line (a-c) (b-d))
  | .mul => if b = 0 ∨ d = 0 then some (.line (a*c) (a*d+b*c)) else none
  | .lt => (less (a-c) (b-d)).map .flag
  | .le => (less (a-c-1) (b-d)).map .flag
  | .gt => (less (c-a) (d-b)).map .flag
  | .ge => (less (c-a-1) (d-b)).map .flag
  | .eq => (zeroTest (a-c) (b-d)).map .flag

theorem op_sound {o : Op} {a b c d : ℤ} {val : Form}
    (k : ℕ) (ok : op o a b c d = some val) :
    arithmetic (a+b*k) (c+d*k) o = atIndex k val := by
  cases o <;> simp only [op, Option.map_eq_some_iff, Option.some.injEq] at ok
  · subst val; simp [arithmetic, atIndex]; ring
  · subst val; simp [arithmetic, atIndex]; ring
  · split at ok
    · rename_i h
      cases ok
      rcases h with rfl | rfl <;> simp [arithmetic, atIndex] <;> ring
    · contradiction
  all_goals
    obtain ⟨t,test,rfl⟩ := ok
    first | rw [less_sound k test] | rw [zero_sound k test]
    simp [arithmetic,atIndex, sub_mul]
    omega

variable {H : Type}

def analyze (input : Form) : Body H → Option Form
  | .lit n => some (.line n 0)
  | .slot 0 => some input
  | .op f [x,y] => do
    let .line a b ← analyze input x | none
    let .line c d ← analyze input y | none
    op f a b c d
  | .ite p yes no => do
    let .flag t ← analyze input p | none
    if t then analyze input yes else analyze input no
  | _ => none

theorem analyze_sound {input out : Form} {e : Body H} {r : Regs Value} (k : ℕ)
    (l : Lookup H) (calls : H → List Value → Option Value)
    (slot : r 0 = some (atIndex k input)) (ok : analyze input e = some out) :
    eval (semantics l) calls r e = some (atIndex k out,r) := by
  induction e using analyze.induct generalizing out with
  | case1 n =>
    simp [analyze] at ok
    subst out
    simp [eval,semantics,atIndex]
  | case2 =>
    simp [analyze] at ok
    subst out
    simp [eval,slot]
  | case3 f x y ix iy =>
    rw [analyze] at ok
    obtain ⟨left,hx,rest⟩ := Option.bind_eq_some_iff.mp ok
    cases left with
    | flag => contradiction
    | line a b =>
      obtain ⟨right,hy,result⟩ := Option.bind_eq_some_iff.mp rest
      cases right with
      | flag => contradiction
      | line c d =>
        have exactOp : (semantics l).op f [.num (a+b*k), .num (c+d*k)] =
            some (atIndex k out) := congrArg some (op_sound k (o:=f) (a:=a) (b:=b) (c:=c) (d:=d) result)
        simp only [eval,evalList,ix hx,iy hy,atIndex,Option.bind_some,Option.map_some,exactOp]
  | case4 p yes no ip it iff' =>
    rw [analyze] at ok
    obtain ⟨guardVal,test,rest⟩ := Option.bind_eq_some_iff.mp ok
    cases guardVal with
    | line => contradiction
    | flag t =>
      have truth : (semantics l).truth (.flag t) = some t := rfl
      simp only [eval, ip test, atIndex, truth, Option.bind_some]
      cases t
      · exact iff' rest
      · exact it rest
  | case5 => rw [analyze] at ok <;> first | assumption | contradiction

structure Witness where
  path : List ℕ
  anchor : ℕ
  stride : ℕ
  factor : ℕ

/-- The path excludes its endpoint. Reads are concrete singleton valuations. -/
def leads (e : Body H) (a : ℕ) : ℕ → List ℕ → Bool
  | seed, [] => decide (seed = a)
  | seed, x :: xs =>
    decide (seed = x) &&
    match analyze (.line x 0) e with
    | some (.line y 0) => decide (0 ≤ y) && leads e a y.toNat xs
    | _ => false

def verify (e : Body H) (seed : ℕ) (w : Witness) : Bool :=
  decide (0 < w.stride ∧ 0 < w.factor) &&
  leads e w.anchor seed w.path &&
  decide (analyze (.line w.anchor w.stride) e =
    some (.line (w.anchor + w.stride : ℕ) (w.stride * w.factor : ℕ)))

def inputRegs (x : ℕ) : Regs Value := fun i => [Value.num x][i]?

variable (l : Lookup H) (calls : H → List Value → Option Value)

def Step (e : Body H) (x y : ℕ) : Prop :=
  eval (semantics l) calls (inputRegs x) e = some (.num y,inputRegs x)

theorem deterministic {e : Body H} {x y z : ℕ}
    (hy : Step l calls e x y) (hz : Step l calls e x z) : y = z := by
  simpa using hy.symm.trans hz

theorem on_ray {e : Body H} {seed : ℕ} {w : Witness}
    (ok : verify e seed w = true) (k : ℕ) :
    Step l calls e (point w.anchor w.stride k)
      (point w.anchor w.stride (Mettapedia.Computability.DiscreteRay.next w.factor k)) := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  have slot : inputRegs (point w.anchor w.stride k) 0 =
      some (atIndex k (.line w.anchor w.stride)) := by
    simp [inputRegs,atIndex,point]
  have result := analyze_sound k l calls slot ok.2
  unfold Step
  rw [result]
  simp [atIndex,point,Mettapedia.Computability.DiscreteRay.next]
  ring

def reachable (e : Body H) (seed : ℕ) : Set ℕ :=
  {x | Relation.ReflTransGen (Step l calls e) seed x}

theorem reachable_tail {e : Body H} {seed : ℕ} {w : Witness}
    (ok : verify e seed w = true) :
    reachable l calls e w.anchor = tailSet w.anchor w.stride w.factor := by
  ext x
  constructor
  · intro h
    change Relation.ReflTransGen _ _ x at h
    induction h with
    | refl => exact ⟨0, by simp [index,point]⟩
    | tail _ step ih =>
      obtain ⟨t,rfl⟩ := ih
      exact ⟨t+1,deterministic l calls (on_ray l calls ok _) step⟩
  · rintro ⟨t,rfl⟩
    change Relation.ReflTransGen _ _ _
    induction t with
    | zero => simp [index, point]; exact .refl
    | succ t ih => exact ih.tail (on_ray l calls ok _)

theorem reachable_path {e : Body H} {a seed : ℕ} {path : List ℕ}
    (ok : leads e a seed path = true) (x : ℕ) :
    x ∈ reachable l calls e seed ↔ x ∈ path ∨ x ∈ reachable l calls e a := by
  induction path generalizing seed with
  | nil =>
    simp [leads] at ok
    simp [ok]
  | cons y ys ih =>
    rw [leads,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,ok⟩ := ok
    split at ok
    · rename_i z computed
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      have slot : inputRegs seed 0 = some (atIndex 0 (.line seed 0)) := by
        simp [inputRegs,atIndex]
      have result := analyze_sound 0 l calls slot computed
      have first : Step l calls e seed z.toNat := by
        simpa [Step,atIndex,Int.toNat_of_nonneg ok.1] using result
      rw [List.mem_cons,or_assoc,← ih ok.2]
      constructor
      · intro path
        rcases Relation.ReflTransGen.cases_head path with eq | ⟨v,hv,rest⟩
        · exact .inl eq.symm
        · rw [deterministic l calls first hv]
          exact .inr rest
      · rintro (rfl | path)
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.head first path
    · contradiction

theorem reach_iff {e : Body H} {seed : ℕ} {w : Witness}
    (ok : verify e seed w = true) (x : ℕ) :
    x ∈ reachable l calls e seed ↔
      x ∈ w.path ∨ x ∈ tailSet w.anchor w.stride w.factor := by
  rw [← reachable_tail l calls ok]
  simp only [verify,Bool.and_eq_true] at ok
  exact reachable_path l calls ok.1.2 _

theorem infinite_reach {e : Body H} {seed : ℕ} {w : Witness}
    (ok : verify e seed w = true) : (reachable l calls e seed).Infinite := by
  have pos := ok
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at pos
  exact (tail_infinite w.anchor pos.1.1.1 pos.1.1.2).mono fun x hx =>
    (reach_iff l calls ok x).mpr (.inr hx)

def visited (w : Witness) (x fuel : ℕ) :=
  if x ∈ w.path then some true else contains w.anchor w.stride w.factor fuel x

theorem visited_iff {e : Body H} {seed x fuel : ℕ} {w : Witness} {b : Bool}
    (ok : verify e seed w = true) (got : visited w x fuel = some b) :
    b = true ↔ x ∈ reachable l calls e seed := by
  rw [reach_iff l calls ok]
  unfold visited at got
  split at got
  · rename_i h; cases got; simp [h]
  · rename_i h
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    simpa [h] using contains_sound ok.1.1.1 ok.1.1.2 got

/-- The arithmetic model and the plan must refer to the same entry.
A word overflow cannot truncate the orbit: the ordinary exact semantics
supplies the value whenever the fast part declines. -/
theorem delivered [DecidableEq H] {d : IntegerRegion.Source H} {p : IntegerRegion.Region H}
    {h : H} {e : Body H} {seed : ℕ} {w : Witness}
    (entry : d h = some (1,e)) (reviewed : IntegerRegion.accepts d p = true)
    (ok : verify e seed w = true) (k fuel : ℕ) :
    IntegerRegion.deliver d p (fuel+1) h [.num (point w.anchor w.stride k)] =
      some (.num (point w.anchor w.stride (Mettapedia.Computability.DiscreteRay.next w.factor k))) := by
  rw [IntegerRegion.deliver_exact reviewed, nodeAnswer]
  have result := on_ray (IntegerRegion.library d)
    (nodeAnswer (semantics (IntegerRegion.library d)) fuel) ok k
  unfold Step inputRegs at result
  change (IntegerRegion.library d h _).bind _ = _
  simp [IntegerRegion.library,entry,result]

/-- The caller asks about the distinguished unary entry. The entry
must be physically present, not merely absent from a partial region. -/
def accepts [DecidableEq H] (d : IntegerRegion.Source H) (p : IntegerRegion.Region H)
    (h : H) (seed : ℕ) (w : Witness) : Bool :=
  p.any (fun row => decide (row.1 = h)) &&
  IntegerRegion.accepts d p &&
  match d h with
  | some (1,e) => verify e seed w
  | _ => false

theorem certificate [DecidableEq H] {d : IntegerRegion.Source H} {p : IntegerRegion.Region H}
    {h : H} {seed : ℕ} {w : Witness} (ok : accepts d p h seed w = true) :
    ∃ e, d h = some (1,e) ∧ (reachable l calls e seed).Infinite ∧
      (∀ x fuel b, visited w x fuel = some b → (b = true ↔ x ∈ reachable l calls e seed)) ∧
      ∀ k fuel, IntegerRegion.deliver d p (fuel+1) h [.num (point w.anchor w.stride k)] =
        some (.num (point w.anchor w.stride (Mettapedia.Computability.DiscreteRay.next w.factor k))) := by
  simp only [accepts,Bool.and_eq_true] at ok
  obtain ⟨⟨_,reviewed⟩,verified⟩ := ok
  split at verified
  · rename_i e entry
    exact ⟨e,entry,infinite_reach l calls verified,
      fun _ _ _ => visited_iff l calls verified, delivered entry reviewed verified⟩
  · contradiction

open Mettapedia.Logic.LP.ClauseModels

/-- On the set of actual carrier states, the interpreted function is
exactly one program step. This is not a finite-prefix model. -/
theorem models {e : Body H} {seed : ℕ} {w : Witness}
    (ok : verify e seed w = true) :
    let D := ↥(Set.range (point w.anchor w.stride))
    ∃ (z : D) (f : D → D), z.val = w.anchor ∧
      @Models Successor.signature Successor.clauses D (Successor.interpretation z f) ∧
      ∀ x : D, Step l calls e x.val (f x).val := by
  have pos := ok
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at pos
  let view := Equiv.ofInjective (point w.anchor w.stride)
    (point_injective _ pos.1.1.1)
  refine ⟨view 0, fun x => view (Mettapedia.Computability.DiscreteRay.next w.factor (view.symm x)),
      by simp [view,point], Successor.relabel pos.1.1.2 view, ?_⟩
  intro x
  obtain ⟨k,rfl⟩ := view.surjective x
  simp only [Equiv.symm_apply_apply]
  exact on_ray l calls ok k

namespace Controls

def branch : Body ℕ := .op .add [.op .mul [.lit 2,.slot 0],.lit 1]
def binary : Witness := ⟨[],0,1,2⟩

theorem grows : verify branch 0 binary = true := by
  simp [verify,leads,branch,binary,analyze,op]

theorem skips : visited binary 2 2 = some false := by decide

theorem altered : verify branch 0 ⟨[],0,1,3⟩ = false := by
  simp [verify,leads,branch,analyze,op]

end Controls

end Mettapedia.Validation.MeTTa.Relay.InfiniteOrbit
