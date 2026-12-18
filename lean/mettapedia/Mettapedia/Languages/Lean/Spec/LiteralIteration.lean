module

public import Mettapedia.Languages.Lean.Spec.LiteralAdmission

/-!
# Literal computations with a finite path to a fixed point

Suppose `f x 0` is `x` and `f x (k+1)` is `g (f x k) d`. Two open
equations and a finite list of closed applications of `g` suffice to
compare `f m n` for every `n` at this particular `m`. The last value
must be checked against one more application of `g`.

The path supplies candidate values. The proof uses the actual typed
equations of both constants in the environment. It gives no license
to evaluate `g` on other arguments or to evaluate `f` at a different
starting value.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LiteralIteration

open Lean4Lean NatLitArith
open Check (Res)

/-- The path lists the successive values *after* the starting value.
Reading it takes at most its length, even for an enormous index. -/
def value (m : Nat) : List Nat → Nat → Nat
  | [], _ => m
  | _ :: _, 0 => m
  | x :: xs, n+1 => value x xs n
termination_by structural path _ => path

theorem initial (m : Nat) (path : List Nat) : value m path 0 = m := by
  cases path <;> rfl

theorem stable {n : Nat} (m : Nat) (path : List Nat) (enough : path.length ≤ n) :
    value m path n = value m path path.length := by
  induction path generalizing m n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => simp at enough
    | succ k => exact ih x (Nat.le_of_succ_le_succ enough)

/-- A single proposed application to be checked at the fixed parameter `d`. -/
def edge (g : Name) (d x y : Nat) : OpClaim :=
  ⟨[],app2 g (litE x) (litE d),litE y,natE⟩

def transitions (g : Name) (d m : Nat) : List Nat → List OpClaim
  | [] => [edge g d m m]
  | x :: xs => edge g d m x :: transitions g d x xs

theorem consecutive (g : Name) (d m : Nat) (path : List Nat) (n : Nat) :
    edge g d (value m path n) (value m path (n+1)) ∈ transitions g d m path := by
  induction path generalizing m n with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    cases n with
    | zero => rw [value, value, initial]; exact List.mem_cons_self
    | succ k => exact List.mem_cons_of_mem _ (ih x k)

/-- The open recurrence uses de Bruijn indices 1 for the starting
value and 0 for the number of completed steps. -/
def recurrence (f g : Name) (d : Nat) : List OpClaim :=
  recClaims f natName (.bvar 0) (app2 g (app2 f (.bvar 1) (.bvar 0)) (litE d))

def binary (g : Name) : OpClaim :=
  ⟨[],.const g [],.const g [],binTy natE⟩

/-- The two constructor types, the two operation types, the two
defining equations, all transitions and the final fixed point. -/
def claims (f g : Name) (d m : Nat) (path : List Nat) : List OpClaim :=
  litClaims ++ [binary g] ++ recurrence f g d ++ transitions g d m path

theorem claims_length (f g : Name) (d m : Nat) (path : List Nat) :
    (claims f g d m path).length = path.length + 7 := by
  have count : (transitions g d m path).length = path.length + 1 := by
    induction path generalizing m <;> simp [transitions, *]
  simp [claims,litClaims,recurrence,recClaims,count]

variable {f g : Name} {d m : Nat} {path : List Nat}
  {E : Env} {eqs : Equation → Prop} {U : Nat}
  {ext : Bool} {pg : ProjGuardPolicy} {s : Lean.DefinitionSafety}

/-- Derive the entire row at one starting value. Every equality used
here is checked at its own context, including the open recurrence. -/
theorem derive (enabled : ext = true) (nat : E.lookup natName = some natInductInfo)
    (closed : EnvClosed E eqs)
    (proved : ∀ c ∈ claims f g d m path, c.Holds ext pg E eqs U s)
    (Γ : List LocalDecl) (n : Nat) :
    TypedDefEq ext pg E eqs U s Γ (app2 f (litE m) (litE n)) (litE (value m path n)) natE := by
  have S : Setting ext pg E eqs U s :=
    ⟨enabled,nat,closed,proved ⟨[],zeroE,zeroE,natE⟩ (by simp [claims,litClaims]),
      proved ⟨[],succC,succC,.forallE natE natE⟩ (by simp [claims,litClaims])⟩
  have hg := proved (binary g) (by simp [claims])
  have laws : ∀ c ∈ recurrence f g d, c.Holds ext pg E eqs U s :=
    fun c hc => proved _ (by simp [claims,hc])
  obtain ⟨hf,base,next⟩ := Setting.recClaims_holds laws
  suffices atStart : TypedDefEq ext pg E eqs U s [] (app2 f (litE m) (litE n))
      (litE (value m path n)) natE from atStart.append Γ
  induction n with
  | zero =>
    rw [initial]
    exact .trans (app2_congr hf (S.litT [] m) (S.lit [] 0)) (S.inst1 base m)
  | succ k ih =>
    have step := proved _ (List.mem_append_right _ (consecutive g d m path k))
    exact .trans (app2_congr hf (S.litT [] m) (S.lit [] (k+1)))
      (.trans (S.inst2 next m k) (.trans (app2_congr hg ih (S.litT [] d)) step))

/-- The finite check uses no arithmetic operations, including the
operation under investigation. Preserve refusal and fuel exhaustion. -/
def replay (E : Env) (eqL : List Equation) (fuel : Nat) : List OpClaim → Res Unit
  | [] => .ok ()
  | c :: cs =>
    (Check.checkRes true .strictNeverZero E eqL [] 0 .safe fuel
      (c.ctx.map .cdecl) c.lhs c.rhs c.ty).bind fun _ => replay E eqL fuel cs

def check (E : Env) (eqL : List Equation) (fuel : Nat) (cs : List OpClaim) : Res Unit :=
  match E.lookup natName with
  | none => .no
  | some ci => (Res.guard ci.isNatInductB).bind fun _ => replay E eqL fuel cs

variable {eqL : List Equation} {fuel : Nat} {cs : List OpClaim}

theorem check_mono {more : Nat} (le : fuel ≤ more) :
    (check E eqL fuel cs).Le (check E eqL more cs) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold check
  split
  · exact .refl _
  · apply Res.bind_le (.refl _)
    intro _
    induction cs with
    | nil => exact .refl _
    | cons c cs ih => exact Res.bind_le (Check.checkRes_le fuel k _ _ _ _) fun _ => ih

private theorem replay_sound (allowed : ∀ df ∈ eqL, eqs df)
    (ok : replay E eqL fuel cs = .ok ()) :
    ∀ c ∈ cs, c.Holds true .strictNeverZero E eqs 0 .safe := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨_,first,rest⟩ := Res.bind_eq_ok ok
    rw [List.forall_mem_cons]
    exact ⟨Check.check_sound (fuel := fuel) (arithL := []) allowed (fun _ h => nomatch h)
      (congrArg Res.isOk first),ih rest⟩

theorem check_sound (allowed : ∀ df ∈ eqL, eqs df) (ok : check E eqL fuel cs = .ok ()) :
    E.lookup natName = some natInductInfo ∧
      ∀ c ∈ cs, c.Holds true .strictNeverZero E eqs 0 .safe := by
  unfold check at ok
  split at ok
  · cases ok
  · next ci lookup =>
    obtain ⟨_,guarded,rest⟩ := Res.bind_eq_ok ok
    exact ⟨lookup.trans (congrArg some (ConstInfo.isNatInductB_iff.mp
      (Res.guard_eq_ok guarded))),replay_sound allowed rest⟩

/-- One successful bounded replay supplies every index, under arbitrary
binders and at every later universe arity and safety. -/
theorem checked (closed : EnvClosed E eqs) (allowed : ∀ df ∈ eqL, eqs df)
    (ok : check E eqL fuel (claims f g d m path) = .ok ())
    (U : Nat) (s : Lean.DefinitionSafety) (Γ : List LocalDecl) (n : Nat) :
    TypedDefEq true .strictNeverZero E eqs U s Γ
      (app2 f (litE m) (litE n)) (litE (value m path n)) natE := by
  obtain ⟨nat,proved⟩ := check_sound allowed ok
  have atZero := derive rfl nat closed proved [] n
  exact ((TypedDefEq.instL_strict (U' := U) (us := []) (by simp) atZero).safeMono s).append Γ

/-- Reuse a checked path after growing the environment. The operands
may be open terms. Their conversions to the certified starting value
and the requested index are supplied in the actual caller context. -/
theorem later {E' : Env} {eqs' : Equation → Prop} {Γ : List LocalDecl}
    {x y : Expr} {n : Nat}
    (closed : EnvClosed E eqs) (allowed : ∀ df ∈ eqL, eqs df)
    (ok : check E eqL fuel (claims f g d m path) = .ok ())
    (extendsEnv : E.LE E') (extendsEq : ∀ df, eqs df → eqs' df)
    (left : TypedDefEq true .strictNeverZero E' eqs' U s Γ x (litE m) natE)
    (right : TypedDefEq true .strictNeverZero E' eqs' U s Γ y (litE n) natE) :
    TypedDefEq true .strictNeverZero E' eqs' U s Γ
      (app2 f x y) (litE (value m path n)) natE := by
  have declared : TypedHasType true .strictNeverZero E eqs 0 .safe [] (.const f []) (binTy natE) :=
    (check_sound allowed ok).2 (binary f) (by simp [claims,binary,recurrence,recClaims,natE])
  have op : TypedHasType true .strictNeverZero E eqs U s Γ (.const f []) (binTy natE) :=
    ((TypedDefEq.instL_strict (U' := U) (us := []) (by simp) declared).safeMono s).append Γ
  exact .trans (.appDF (.appDF (op.envMono extendsEnv.lookup extendsEq) left) right)
    ((checked closed allowed ok U s Γ n).envMono extendsEnv.lookup extendsEq)

/-- A numerical check on the supplied path, independent of the term
judgments. It identifies the computed row with the ordinary right shift. -/
def halving (m : Nat) : List Nat → Bool
  | [] => m == 0
  | x :: xs => x == m / 2 && halving x xs

theorem halving_value (ok : halving m path = true) (n : Nat) :
    value m path n = m >>> n := by
  induction path generalizing m n with
  | nil =>
    have zero : m = 0 := beq_iff_eq.mp ok
    rw [zero,Nat.zero_shiftRight]
    rfl
  | cons x xs ih =>
    rw [halving,Bool.and_eq_true,beq_iff_eq] at ok
    cases n with
    | zero => rfl
    | succ k =>
      rw [value,ih ok.2,ok.1,Nat.shiftRight_succ_inside]

/-- At the certified starting value, the result at every index has the
usual numerical meaning. The finite division checks remain necessary. -/
theorem shiftRight (closed : EnvClosed E eqs) (allowed : ∀ df ∈ eqL, eqs df)
    (ok : check E eqL fuel (claims `Nat.shiftRight `Nat.div 2 m path) = .ok ())
    (halves : halving m path = true)
    (U : Nat) (s : Lean.DefinitionSafety) (Γ : List LocalDecl) (n : Nat) :
    TypedDefEq true .strictNeverZero E eqs U s Γ
      (app2 `Nat.shiftRight (litE m) (litE n)) (litE (m >>> n)) natE := by
  rw [← halving_value halves n]
  exact checked closed allowed ok U s Γ n

/-- The six divisions and the final fixed point for the starting value 42.
The two open equations for the shift itself must also be verified. -/
def shiftRight42 : List OpClaim :=
  claims `Nat.shiftRight `Nat.div 2 42 [21,10,5,2,1,0]

theorem shiftRight42_zero (closed : EnvClosed E eqs) (allowed : ∀ df ∈ eqL, eqs df)
    (ok : check E eqL fuel shiftRight42 = .ok ())
    (U : Nat) (s : Lean.DefinitionSafety) (Γ : List LocalDecl) {n : Nat} (enough : 6 ≤ n) :
    TypedDefEq true .strictNeverZero E eqs U s Γ
      (app2 `Nat.shiftRight (litE 42) (litE n)) (litE 0) natE := by
  have typed := checked closed allowed ok U s Γ n
  rw [stable _ _ enough] at typed
  exact typed

#print axioms derive
#print axioms check_mono
#print axioms checked
#print axioms later
#print axioms shiftRight
#print axioms shiftRight42_zero

end Mettapedia.Languages.Lean.Spec.LiteralIteration
