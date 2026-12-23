module

public import Mettapedia.Languages.Lean.Spec.Versions.HeadMachine
public import Mettapedia.Languages.Lean.Spec.Check

/-!
# Checked blocks of head contractions

Open the maximal application of consecutive lambda binders in a
single region. Before the machine runs, check the telescope, the body
in its original context, and the arguments at the successive domains.
The output equation follows from typed simultaneous substitution.

Any oversaturating arguments are retained and checked at the residual
function type. Local definitions likewise enter the delayed machine
with a typed value. Other head operations go to the corresponding
specified rules, including a recursor's major premise and projections.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.HeadMachine.Checked

open Expr Check
open NatLitArith (NatOp)
open _root_.Lean (DefinitionSafety)
open Mettapedia.Machines.Delayed (advance load)

variable {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ Δ As as σ : List Expr}
    {b f g x y T R : Expr} {rec : Task → Res Expr}

local notation "J" => TypedDefEq true pg E eqs U safety

/-- Infer a telescope of domains in their successive contexts. -/
def binders (rec : Task → Res Expr) : List Expr → List Expr → Res (List Expr)
  | Γ,[] => .ok Γ
  | Γ,A::As =>
    (rec (.synth (Γ.map .cdecl) A A)).bind fun S =>
    (toSort rec (Γ.map .cdecl) S).bind fun _ => binders rec (A::Γ) As

theorem binders_sound (sound : ResSound true pg E eqs U safety rec)
    (accepted : binders rec Γ As = .ok Δ) :
    Domains true pg E eqs U safety Γ As Δ := by
  induction As generalizing Γ with
  | nil => cases accepted; exact .nil
  | cons A As ih =>
    rw [binders] at accepted
    obtain ⟨_,ty,more⟩ := Res.bind_eq_ok accepted
    obtain ⟨_,sort,rest⟩ := Res.bind_eq_ok more
    exact .cons (toSort_sound sound sort _ _ (sound _ _ ty)) (ih rest)

/-- The domain of each argument may depend on all preceding arguments. -/
def parameters (rec : Task → Res Expr) (Γ : List Expr) :
    List Expr → List Expr → List Expr → Res Unit
  | _,[],[] => .ok ()
  | σ,A::As,a::as =>
    (typedAt rec (Γ.map .cdecl) a (A.substAll σ 0)).bind fun _ =>
    parameters rec Γ (a::σ) As as
  | _,_,_ => .no

theorem parameters_sound (sound : ResSound true pg E eqs U safety rec) {u : Unit}
    (accepted : parameters rec Γ σ As as = .ok u) :
    Arguments true pg E eqs U safety Γ 0 σ As as := by
  induction As generalizing σ as with
  | nil =>
    cases as with
    | nil => exact .nil
    | cons => contradiction
  | cons A As ih =>
    cases as with
    | nil => contradiction
    | cons a as =>
      rw [parameters] at accepted
      obtain ⟨_,typed,rest⟩ := Res.bind_eq_ok accepted
      exact .cons (typedAt_sound sound typed) (ih rest)

/-- Apply remaining arguments without reducing them. -/
def moreArgs (rec : Task → Res Expr) (Γ : List Expr) : Expr → List Expr → Res Expr
  | T,[] => .ok T
  | T,a :: as =>
    (argJ rec (Γ.map .cdecl) T a a).bind fun B => moreArgs rec Γ B as

/-- The checker's existing congruence procedure carries both partial
applications. Their types suffice for the successive checks. -/
theorem moreArgs_eq (rec : Task → Res Expr) (Γ : List Expr) (f g T : Expr) (as : List Expr) :
    moreArgs rec Γ T as = spineCong rec (Γ.map .cdecl) f g T as := by
  induction as generalizing f g T with
  | nil => rfl
  | cons a as ih =>
    rw [moreArgs,spineCong]
    congr 1
    funext R
    exact ih _ _ _

theorem moreArgs_sound (sound : ResSound true pg E eqs U safety rec)
    (typed : J (Γ.map .cdecl) f g T) (ok : moreArgs rec Γ T as = .ok R) :
    J (Γ.map .cdecl) (f.appN as) (g.appN as) R :=
  spineCong_sound sound typed ((moreArgs_eq rec Γ f g T as) ▸ ok)

private theorem open_telescope (As : List Expr) (b a : Expr) (k : Nat) :
    (lamTel As b).inst a k = lamTel (instTel a k As) (b.inst a (k + As.length)) := by
  induction As generalizing k with
  | nil => rfl
  | cons A As ih =>
    simp only [lamTel,inst,instTel,ih,List.length_cons]
    rw [show k + (As.length + 1) = k + 1 + As.length by omega]

/-- At the arity of the telescope, the operational reference reduces
the same body also when the head has caller-local variables. -/
theorem betaN_eq (As as : List Expr) (b : Expr) (count : As.length = as.length) :
    betaN (lamTel As b) as = substArgs b as := by
  induction as generalizing As b with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp count
    simp [lamTel,betaN,appN,substArgs]
  | cons a as ih =>
    cases As with
    | nil => contradiction
    | cons A As =>
      have size := Nat.succ.inj count
      rw [lamTel,betaN,open_telescope,Nat.zero_add,size,substArgs]
      exact ih _ _ (by simp [size])

structure Segment where
  domains : List Expr
  body : Expr
  supplied : List Expr
  rest : List Expr

def peel : Expr → List Expr → Segment
  | .lam A b,a::as =>
    let s := peel b as
    { s with domains := A :: s.domains, supplied := a :: s.supplied }
  | e,args => ⟨[],e,[],args⟩

def Segment.input (s : Segment) := (lamTel s.domains s.body).appN (s.supplied ++ s.rest)

theorem peel_parts (f : Expr) (as : List Expr) :
    lamTel (peel f as).domains (peel f as).body = f ∧
    (peel f as).supplied ++ (peel f as).rest = as := by
  induction as generalizing f with
  | nil => cases f <;> exact ⟨rfl,rfl⟩
  | cons a as ih =>
    cases f with
    | lam A b =>
      obtain ⟨fn,args⟩ := ih b
      exact ⟨congrArg (Expr.lam A) fn,congrArg (List.cons a) args⟩
    | _ => exact ⟨rfl,rfl⟩

theorem peel_input (f : Expr) (as : List Expr) : (peel f as).input = f.appN as := by
  rw [Segment.input,(peel_parts f as).1,(peel_parts f as).2]

/-- The transition budget for the region is a function of its spine
length alone. The returned state retains the surrounding open indices. -/
def delayed (s : Segment) : Res Expr :=
  let n := s.supplied.length
  Res.ofOption ((advance inspect (n+n) (load ((lamTel s.domains s.body).appN s.supplied))).map
    language.readback)

theorem delayed_eq (s : Segment) (h : s.domains.length = s.supplied.length) :
    delayed s = .ok (s.body.substAll s.supplied.reverse 0) := by
  have move := telescope s.body s.domains s.supplied h 0
  rw [liftN_zero] at move
  simp only [delayed,move,Option.map_some,residual_read,Res.ofOption]

/-- Independently of typing, readback agrees with sequential instantiation. -/
theorem delayed_sequential (s : Segment) (h : s.domains.length = s.supplied.length) :
    delayed s = .ok (substArgs s.body s.supplied) := by
  rw [delayed_eq s h,substAll_eq_substArgs,liftN_zero]

def beta (openMany : Segment → Res Expr) (rec : Task → Res Expr) (Γ : List Expr) (s : Segment) : Res (Expr × Expr) :=
  (binders rec Γ s.domains).bind fun Δ =>
  (rec (.synth (Δ.map .cdecl) s.body s.body)).bind fun T =>
  (parameters rec Γ [] s.domains s.supplied).bind fun _ =>
  (openMany s).bind fun y =>
  (moreArgs rec Γ (T.substAll s.supplied.reverse 0) s.rest).map fun R =>
    (y.appN s.rest,R)

theorem beta_sound (closed : EnvClosed E eqs) (sound : ResSound true pg E eqs U safety rec)
    {s : Segment} (accepted : beta delayed rec Γ s = .ok (y,T)) :
    J (Γ.map .cdecl) s.input y T := by
  unfold beta at accepted
  obtain ⟨Δ,domains,more⟩ := Res.bind_eq_ok accepted
  obtain ⟨B,body,more⟩ := Res.bind_eq_ok more
  obtain ⟨_,args,more⟩ := Res.bind_eq_ok more
  obtain ⟨_,answer,last⟩ := Res.bind_eq_ok more
  obtain ⟨_,rest,eq⟩ := Res.map_eq_ok last
  have inputs := parameters_sound sound args
  have count := length_eq inputs
  rw [delayed_eq s count] at answer
  cases answer
  cases eq
  have typed := TypedDefEq.betas closed (k := 0) (Γ := Γ) (Nat.zero_le _)
    (binders_sound sound domains) (b := s.body) (T := B) (sound _ _ body) inputs
  rw [liftN_zero] at typed
  rw [Segment.input,appN_append]
  exact moreArgs_sound sound typed rest

def zeta (rec : Task → Res Expr) (Γ : List Expr) (A v b : Expr) (args : List Expr) :
    Res (Expr × Expr) :=
  (typedAt rec (Γ.map .cdecl) v A).bind fun _ =>
  (rec (.synth (.ldecl A v :: Γ.map .cdecl) b b)).bind fun B =>
  (moreArgs rec Γ (B.inst v) args).map fun R =>
    ((language.readback (Mettapedia.Machines.Delayed.residual b [v])).appN args,R)

theorem zeta_sound (sound : ResSound true pg E eqs U safety rec)
    {A v : Expr} (accepted : zeta rec Γ A v b as = .ok (y,T)) :
    J (Γ.map .cdecl) ((Expr.letE A v b).appN as) y T := by
  unfold zeta at accepted
  obtain ⟨_,val,more⟩ := Res.bind_eq_ok accepted
  obtain ⟨B,body,more⟩ := Res.bind_eq_ok more
  obtain ⟨_,rest,eq⟩ := Res.map_eq_ok more
  rw [Mettapedia.Machines.Delayed.Language.residual_read] at eq
  change ((b.substAll [v] 0).appN as,_) = _ at eq
  rw [substAll_cons,substAll_nil,liftN_zero] at eq
  cases eq
  exact moreArgs_sound sound (.zeta (B := B) rfl (typedAt_sound sound val) (sound _ _ body)) rest

/-- All other head rules retain the original checked premises. -/
def region (openMany : Segment → Res Expr) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation) (arithL : List NatOp)
    (U : Nat) (safety : DefinitionSafety) (rec : Task → Res Expr)
    (Γ : List Expr) (e : Expr) : Res (Expr × Expr) :=
  match spine e [] with
  | (.lam A b,x :: xs) => beta openMany rec Γ (peel (.lam A b) (x::xs))
  | (.letE A v b,args) => zeta rec Γ A v b args
  | _ => stepJ true pg E eqL arithL U safety rec (Γ.map .cdecl) true false e

variable {eqL : List Equation} {arithL : List NatOp}

theorem region_sound (closed : EnvClosed E eqs) (sound : ResSound true pg E eqs U safety rec)
    (hL : ∀ df ∈ eqL, eqs df) (hA : ∀ op ∈ arithL, op.Family true pg E eqs U safety)
    (accepted : region delayed pg E eqL arithL U safety rec Γ x = .ok (y,T)) :
    J (Γ.map .cdecl) x y T := by
  unfold region at accepted
  split at accepted
  · rename_i h
    have result := beta_sound closed sound accepted
    rw [peel_input,Check.spine_eq h] at result
    exact result
  · rename_i h
    have result := zeta_sound sound accepted
    rw [Check.spine_eq h] at result
    exact result
  · exact stepJ_sound sound hL hA accepted

theorem peel_length (f : Expr) (as : List Expr) :
    (peel f as).domains.length = (peel f as).supplied.length := by
  induction as generalizing f with
  | nil => cases f <;> rfl
  | cons a as ih =>
    cases f with
    | lam A b => exact congrArg Nat.succ (ih b)
    | _ => rfl

def eager (s : Segment) : Res Expr := .ok (betaN (lamTel s.domains s.body) s.supplied)

/-- The same step for every choice of premise search, including
unsuccessful searches and incomplete computations. -/
theorem region_eq (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation) (arithL : List NatOp)
    (U : Nat) (safety : DefinitionSafety) (rec : Task → Res Expr) (Γ : List Expr) :
    region delayed pg E eqL arithL U safety rec Γ =
      region eager pg E eqL arithL U safety rec Γ := by
  funext e
  unfold region
  split
  · simp only [beta,eager,delayed_sequential _ (peel_length _ _),betaN_eq _ _ _ (peel_length _ _)]
  · rfl
  · rfl

/-- Chain checked operations at a common type. A terminal result is
relative to the supplied rule search. Exhaustion never yields an
answer, even when it occurs after several successful regions. -/
def chain (rec : Task → Res Expr) (Γ : List Expr) (op : Expr → Res (Expr × Expr))
    (T : Expr) : Nat → Expr → Res Expr
  | 0,_ => .out
  | n+1,x =>
    (op x).bindElse
      (fun p => (conv rec (Γ.map .cdecl) p.2 T).bind fun _ => chain rec Γ op T n p.1)
      (fun _ => .ok x)

theorem chain_sound (sound : ResSound true pg E eqs U safety rec)
    {op : Expr → Res (Expr × Expr)}
    (acts : ∀ {e z A}, op e = .ok (z,A) → J (Γ.map .cdecl) e z A)
    {n : Nat} (accepted : chain rec Γ op T n x = .ok y)
    (before : J (Γ.map .cdecl) f x T) : J (Γ.map .cdecl) f y T ∧ op y = .no := by
  induction n generalizing x with
  | zero => contradiction
  | succ n ih =>
    rw [chain] at accepted
    rcases Res.bindElse_eq_ok accepted with ⟨⟨z,A⟩,atStep,rest⟩ | ⟨terminal,eq⟩
    · obtain ⟨_,convert,next⟩ := Res.bind_eq_ok rest
      exact ih next (.trans before (conv_sound sound convert _ _ (acts atStep)))
    · cases eq
      exact ⟨before,terminal⟩

/-- The caller supplies the type of the input. All typing and conversion
premises are discharged by the existing sound search. -/
def execute (openMany : Segment → Res Expr) (pg : ProjGuardPolicy) (E : Env)
    (eqL : List Equation) (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety)
    (premises steps : Nat) (Γ : List Expr) (x T : Expr) : Res Expr :=
  let search := Check.run true pg E eqL arithL U safety premises
  (typedAt search (Γ.map .cdecl) x T).bind fun _ =>
    chain search Γ (region openMany pg E eqL arithL U safety search Γ) T steps x

theorem execute_eq (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation) (arithL : List NatOp)
    (U : Nat) (safety : DefinitionSafety) (premises steps : Nat) (Γ : List Expr) (x T : Expr) :
    execute delayed pg E eqL arithL U safety premises steps Γ x T =
    execute eager pg E eqL arithL U safety premises steps Γ x T := by
  simp only [execute,region_eq]

theorem execute_sound (closed : EnvClosed E eqs)
    (hL : ∀ df ∈ eqL, eqs df) (hA : ∀ op ∈ arithL, op.Family true pg E eqs U safety)
    {premises steps : Nat}
    (accepted : execute delayed pg E eqL arithL U safety premises steps Γ x T = .ok y) :
    J (Γ.map .cdecl) x y T ∧
    region delayed pg E eqL arithL U safety (Check.run true pg E eqL arithL U safety premises)
      Γ y = .no := by
  have sound := Check.run_sound hL hA premises
  obtain ⟨_,initial,rest⟩ := Res.bind_eq_ok accepted
  exact chain_sound sound (region_sound closed sound hL hA) rest (typedAt_sound sound initial)

end Mettapedia.Languages.Lean.Spec.HeadMachine.Checked
