module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionConversion

/-!
# Changing the context of a revision-sensitive derivation

Inserting declarations and supplying an argument have the same effect
on the shape of an inference. They differ at the variables. A single
induction moves derivations for both operations, retaining the actual
theory, permissions, guarded projections and the two fresh variables
of the uniqueness test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision
open Lean4Lean Expr
open _root_.Lean (DefinitionSafety Name)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ Δ : List LocalDecl}
    {x y T : Expr} {k : Nat}

inductive ContextAction
  | insert (n : Nat)
  | supply (a : Expr)

namespace ContextAction

def term : ContextAction → Nat → Expr → Expr
  | .insert n, k, e => e.liftN n k
  | .supply a, k, e => e.inst a k

def localDecl (o : ContextAction) (k : Nat) : LocalDecl → LocalDecl
  | .cdecl A => .cdecl (o.term k A)
  | .ldecl A v => .ldecl (o.term k A) (o.term k v)

variable (o : ContextAction) (k : Nat)

theorem closed {e : Expr} (h : e.ClosedN 0) : o.term k e = e := by
  cases o with
  | insert n => exact h.liftN_eq (Nat.zero_le _)
  | supply a => exact h.inst_eq' a k

theorem below {i : Nat} (h : i < k) : o.term k (.bvar i) = .bvar i := by
  cases o with
  | insert n => exact liftN_bvar_lt h n
  | supply a => exact inst_bvar_lt h a

theorem through (e : Expr) (n : Nat) :
    o.term (k + n) (e.liftN n) = (o.term k e).liftN n := by
  cases o with
  | insert m => exact liftN_liftN_comm e n m 0 k (Nat.zero_le _)
  | supply a => exact (liftN_inst_lo e a n 0 k (Nat.zero_le _)).symm

theorem put (b a : Expr) :
    o.term k (b.inst a) = (o.term (k+1) b).inst (o.term k a) := by
  cases o with
  | insert n => exact liftN_inst_zero b a n k
  | supply e => exact inst_inst_zero b a e k

theorem dependence (e : Expr) :
    (o.term (k+1) e).hasLooseBVar 0 = e.hasLooseBVar 0 := by
  cases o with
  | insert n => exact hasLooseBVar_liftN_lt e (Nat.succ_pos k) n
  | supply a => exact hasLooseBVar_inst_lt e a (Nat.succ_pos k)

theorem sort (u : VLevel) : o.term k (.sort u) = .sort u := by cases o <;> rfl
theorem const (c : Name) (ls : List VLevel) : o.term k (.const c ls) = .const c ls := by cases o <;> rfl
theorem lit (l : _root_.Lean.Literal) : o.term k (.lit l) = .lit l := by cases o <;> rfl
theorem app (f a : Expr) : o.term k (.app f a) = .app (o.term k f) (o.term k a) := by cases o <;> rfl
theorem proj (name : Name) (i : Nat) (e : Expr) :
    o.term k (.proj name i e) = .proj name i (o.term k e) := by cases o <;> rfl
theorem pi (a b : Expr) :
    o.term k (.forallE a b) = .forallE (o.term k a) (o.term (k+1) b) := by cases o <;> rfl
theorem lam (a b : Expr) :
    o.term k (.lam a b) = .lam (o.term k a) (o.term (k+1) b) := by cases o <;> rfl
theorem letE (a v b : Expr) :
    o.term k (.letE a v b) = .letE (o.term k a) (o.term k v) (o.term (k+1) b) := by cases o <;> rfl

theorem spine (c : Name) (ls : List VLevel) (xs : List Expr) :
    o.term k ((Expr.const c ls).appN xs) = (Expr.const c ls).appN (xs.map (o.term k)) := by
  rw [appN_hom _ (o.app k),const]

theorem component (xs : List Expr) (i : Nat) :
    (xs.map (o.term k)).getD i (.sort .zero) = o.term k (xs.getD i (.sort .zero)) :=
  getD_map_fix _ xs _ (o.sort k .zero) i

/-- Only assumptions and local definitions are supplied by the
context. A binder extends the source and target simultaneously. -/
structure Supports (t : Theory) (U : Nat) (s : DefinitionSafety)
    (R : Nat → List LocalDecl → List LocalDecl → Prop) : Prop where
  under : ∀ {k Γ Δ} (d : LocalDecl), R k Γ Δ → R (k+1) (d :: Γ) (o.localDecl k d :: Δ)
  variableAt : ∀ {k Γ Δ i A}, R k Γ Δ → LocalTyLookup Γ i A →
    Derives t U s Δ (o.term k (.bvar i)) (o.term k (.bvar i)) (o.term k A)
  valueAt : ∀ {k Γ Δ i v A}, R k Γ Δ → LocalValLookup Γ i v A →
    Derives t U s Δ (o.term k (.bvar i)) (o.term k v) (o.term k A)

end ContextAction

open ContextAction

/-- Substitution and weakening preserve every feature check. In
particular, mapping the terms of a projection leaves the tested
dependency at position zero and the major's family unchanged. -/
theorem Derives.transport (closed : EnvClosed t.visible t.equations)
    {o : ContextAction} {R : Nat → List LocalDecl → List LocalDecl → Prop}
    (laws : o.Supports t U s R) (h : Derives t U s Γ x y T) :
    ∀ {k Δ}, R k Γ Δ → Derives t U s Δ (o.term k x) (o.term k y) (o.term k T) := by
  induction h with
  | bvar hl => exact fun W => laws.variableAt W hl
  | bvarZeta hl => exact fun W => laws.valueAt W hl
  | symm _ ih => exact fun W => .symm (ih W)
  | trans _ _ left right => exact fun W => .trans (left W) (right W)
  | sortDF wf wf' eq =>
    intro k Δ _
    simp only [o.sort]
    exact .sortDF wf wf' eq
  | constDF hc allowed scope left right len levels =>
    intro k Δ _
    rw [o.const,o.const,o.closed k ((closed.type_closed hc).instL _)]
    exact .constDF hc allowed scope left right len levels
  | appDF _ _ fn arg =>
    intro k Δ W
    have f := fn W
    rw [o.pi] at f
    rw [o.app,o.app,o.put]
    exact .appDF f (arg W)
  | lamDF _ _ dom body =>
    intro k Δ W
    rw [o.lam,o.lam,o.pi]
    exact .lamDF (by simpa only [o.sort] using dom W) (body (laws.under _ W))
  | forallEDF _ _ dom body =>
    intro k Δ W
    rw [o.pi,o.pi,o.sort]
    exact .forallEDF (by simpa only [o.sort] using dom W)
      (by simpa only [o.sort,ContextAction.localDecl] using body (laws.under _ W))
  | defeqDF _ _ cv proof =>
    intro k Δ W
    have eq := cv W
    rw [o.sort] at eq
    exact .defeqDF eq (proof W)
  | beta _ _ body arg =>
    intro k Δ W
    rw [o.app,o.lam,o.put,o.put]
    exact .beta (body (laws.under _ W)) (arg W)
  | eta _ fn =>
    intro k Δ W
    have typed := fn W
    rw [o.pi] at typed
    rw [o.lam,o.app,o.pi,o.below _ (Nat.succ_pos k),Expr.lift,o.through]
    exact .eta typed
  | proofIrrel _ _ _ dom left right =>
    intro k Δ W
    exact .proofIrrel (by simpa only [o.sort] using dom W) (left W) (right W)
  | delta hc allowed body level value args len =>
    intro k Δ _
    rw [o.const,o.closed k ((closed.type_closed hc).instL _),
      o.closed k ((closed.value_closed hc body).instL _)]
    exact .delta hc allowed body level value args len
  | extra law allowed left right level args len =>
    intro k Δ _
    obtain ⟨hl,hr,ht⟩ := closed.eqn_closed law
    rw [o.closed k (hl.instL _),o.closed k (hr.instL _),o.closed k (ht.instL _)]
    exact .extra law allowed left right level args len
  | letDF _ _ _ dom val body =>
    intro k Δ W
    have eq := dom W
    rw [o.sort] at eq
    rw [o.letE,o.letE,o.put]
    exact .letDF eq (val W) (body (laws.under _ W))
  | zeta _ _ val body =>
    intro k Δ W
    rw [o.letE,o.put,o.put]
    exact .zeta (val W) (body (laws.under _ W))
  | natLitDF found _ ih =>
    intro k Δ W
    have proof := ih W
    simp only [o.lit,o.const,o.closed k (natLitToConstructor_closed _ 0)] at proof ⊢
    exact .natLitDF found proof
  | strLitDF rev found _ ih =>
    intro k Δ W
    have proof := ih W
    simp only [o.lit,o.const,o.closed k (strLitToConstructor_closed _ 0)] at proof ⊢
    exact .strLitDF rev found proof
  | @projDF Γ tn _ T _ _ _ _ _ _ _ _ _ _ _ i ls params indices e _ _ _
      _ ΔC v w BC tys doms bodies last
      enabled name ctor arity _ len small np ni ls1 ls2 bounds levels _ _
      nt nd nb start steps next _ final _ valid head sortEq subject depends field =>
    intro k Δ W
    have target := subject W
    have kind := sortEq W
    have fld := field W
    rw [o.spine,List.map_append] at target
    simp only [o.spine,List.map_append,o.sort] at kind
    rw [o.sort] at fld
    rw [o.proj,o.proj]
    refine .projDF (vT := w) (rTys := tys.map (o.term k)) (stepDoms := doms.map (o.term k))
      (stepBodies := bodies.map (o.term (k+1))) (finalBody := o.term (k+1) last)
      enabled name ctor arity ?_ len small (by simpa using np) (by simpa using ni)
      ls1 ls2 bounds levels kind target (by simpa using nt) (by simpa using nd)
      (by simpa using nb) ?_ ?_ ?_ ?_ ?_ fld valid
    · intro hidden
      have proof := head hidden W
      have full : T.ClosedN 0 := closed.type_closed name
      rw [o.closed k (full.instL _),
        o.closed k ((arity.closed (closed.type_closed name)).instL _),o.sort] at proof
      exact proof
    · rw [List.getElem?_map,start,Option.map_some]
      exact congrArg some (o.closed k ((closed.type_closed ctor).instL ls))
    · intro j
      rw [List.getElem?_map,steps j,Option.map_some,o.pi,o.component,o.component]
    · intro j
      rw [List.getElem?_map,next j,Option.map_some,o.put,o.component,
        ← projArgs_map (o.term k) tn params i e (fun j => o.proj k tn j e),o.component]
    · intro j before guard uses
      rw [o.component,o.dependence] at uses
      rw [o.component]
      simpa only [o.sort] using depends j before guard uses W
    · rw [List.getElem?_map,final,Option.map_some,o.pi]
  | @projBeta Γ tn _ T _ _ _ _ _ _ _ _ _ _ _ _ ls args _ _ _ _ tys doms bodies
      enabled name ctor len levels small size val nt nd nb start steps next _ _ _
      typed project value =>
    intro k Δ W
    have h := project W
    simp only [o.proj,o.spine] at h ⊢
    refine .projBeta (aTys := tys.map (o.term k)) (aDoms := doms.map (o.term k))
      (aBodies := bodies.map (o.term (k+1))) enabled name ctor len levels small
      (by simpa using size) ?_ (by simpa using nt) (by simpa using nd) (by simpa using nb)
      ?_ ?_ ?_ ?_ h (value W)
    · rw [List.getElem?_map,val,Option.map_some]
    · rw [List.getElem?_map,start,Option.map_some]
      exact congrArg some (o.closed k ((closed.type_closed ctor).instL ls))
    · intro j
      rw [List.getElem?_map,steps j,Option.map_some,o.pi,o.component,o.component]
    · intro j
      rw [List.getElem?_map,next j,Option.map_some,o.put,o.component,o.component]
    · intro j
      rw [o.component,o.component]
      exact typed j W
  | @structEta Γ tn _ _ _ _ _ _ _ _ _ nf _ _ params e _ _
      enabled name ctor len levels size _ _ obj fields =>
    intro k Δ W
    have h := obj W
    have all := fields W
    rw [o.spine] at h
    simp only [o.spine,projArgs_map (o.term k) tn params nf e (fun j => o.proj k tn j e)] at all ⊢
    exact .structEta enabled name ctor len levels (by simpa using size) h all
  | @unique Γ A _ _ rev _ _ _ left right generic =>
    intro k Δ W
    have pair := generic (laws.under (.cdecl A.lift) (laws.under (.cdecl A) W))
    rw [o.below _ (by omega),o.below _ (by omega),Nat.add_assoc,o.through k A 2] at pair
    simp only [ContextAction.localDecl,Expr.lift,o.through] at pair
    exact .unique rev (left W) (right W) pair


theorem Derives.weakN (closed : EnvClosed t.visible t.equations) (h : Derives t U s Γ x y T)
    {n : Nat} (W : LiftCtx n k Γ Δ) :
    Derives t U s Δ (x.liftN n k) (y.liftN n k) (T.liftN n k) := by
  have law : (ContextAction.insert n).Supports t U s (LiftCtx n) := {
    under d w := by cases d <;> exact w.succ
    variableAt w var := .bvar (LocalTyLookup.weakN w var)
    valueAt w val := .bvarZeta (LocalValLookup.weakN w val) }
  exact h.transport closed law W

theorem Derives.weak (closed : EnvClosed t.visible t.equations) (d : LocalDecl)
    (h : Derives t U s Γ x y T) :
    Derives t U s (d :: Γ) x.lift y.lift T.lift :=
  h.weakN closed LiftCtx.one

/-- A hypothesis accepts a term of its type. Replacing a local definition
also requires the new term to agree with its specified value. -/
def Supplies (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (a : Expr) : LocalDecl → Prop
  | .cdecl A => Derives t U s Γ a a A
  | .ldecl A b => Derives t U s Γ a b A

variable {base : List LocalDecl} {d : LocalDecl} {a : Expr}

/-- The two lookup judgments transform together. Passing a newer binder
weakens the supplied term and substitutes in that binder's own type. -/
theorem Supplies.lookups (closed : EnvClosed t.visible t.equations) (ok : Supplies t U s base a d)
    (W : InstCtx base d a k Γ Δ) :
    (∀ {i A}, LocalTyLookup Γ i A →
      Derives t U s Δ ((Expr.bvar i).inst a k) ((Expr.bvar i).inst a k) (A.inst a k)) ∧
    (∀ {i v A}, LocalValLookup Γ i v A →
      Derives t U s Δ ((Expr.bvar i).inst a k) (v.inst a k) (A.inst a k)) := by
  induction W with
  | zero =>
    constructor
    · intro i A atIndex
      cases atIndex with
      | zeroC =>
        rw [inst_bvar_self,liftN_zero,inst_lift_self]
        exact ok
      | zeroL =>
        rw [inst_bvar_self,liftN_zero,inst_lift_self]
        exact .trans ok (.symm ok)
      | succ earlier =>
        rw [inst_bvar_succ,inst_lift_self]
        exact .bvar earlier
    · intro i v A atIndex
      cases atIndex with
      | zero =>
        rw [inst_bvar_self,liftN_zero,inst_lift_self,inst_lift_self]
        exact ok
      | succ earlier =>
        rw [inst_bvar_succ,inst_lift_self,inst_lift_self]
        exact .bvarZeta earlier
  | @succ k _ inner entry _ ih =>
    have push (x y T : Expr) (h : Derives t U s inner (x.inst a k) (y.inst a k) (T.inst a k)) :=
      h.weak closed (entry.inst a k)
    constructor
    · intro i A atIndex
      cases atIndex with
      | @zeroC ty _ =>
        rw [inst_bvar_lt (Nat.succ_pos k),← liftN_inst_lo ty a 1 0 k (Nat.zero_le _)]
        exact .bvar .zeroC
      | @zeroL ty val _ =>
        rw [inst_bvar_lt (Nat.succ_pos k),← liftN_inst_lo ty a 1 0 k (Nat.zero_le _)]
        exact .bvar .zeroL
      | @succ _ _ i ty earlier =>
        have h := push (.bvar i) (.bvar i) ty (ih.1 earlier)
        rw [Expr.lift,Expr.lift,liftN_inst_lo _ a 1 0 k (Nat.zero_le _),
          liftN_inst_lo ty a 1 0 k (Nat.zero_le _),lift_bvar] at h
        exact h
    · intro i v A atIndex
      cases atIndex with
      | @zero ty val _ =>
        rw [inst_bvar_lt (Nat.succ_pos k),← liftN_inst_lo ty a 1 0 k (Nat.zero_le _),
          ← liftN_inst_lo val a 1 0 k (Nat.zero_le _)]
        exact .bvarZeta .zero
      | @succ _ _ i val ty earlier =>
        have h := push (.bvar i) val ty (ih.2 earlier)
        simp only [Expr.lift,liftN_inst_lo _ a 1 0 k (Nat.zero_le _),lift_bvar] at h
        exact h

theorem Derives.supply (closed : EnvClosed t.visible t.equations) (ok : Supplies t U s base a d)
    (h : Derives t U s Γ x y T) (W : InstCtx base d a k Γ Δ) :
    Derives t U s Δ (x.inst a k) (y.inst a k) (T.inst a k) := by
  have law : (ContextAction.supply a).Supports t U s (InstCtx base d a) := {
    under d w := by cases d <;> exact w.succ
    variableAt w := (ok.lookups closed w).1
    valueAt w := (ok.lookups closed w).2 }
  exact h.transport closed law W

theorem Derives.inst_cdecl (closed : EnvClosed t.visible t.equations)
    (h : Derives t U s (.cdecl T :: Γ) x y a) {v : Expr} (argument : Derives t U s Γ v v T) :
    Derives t U s Γ (x.inst v) (y.inst v) (a.inst v) :=
  h.supply closed (d := .cdecl T) argument .zero

theorem Derives.inst_ldecl (closed : EnvClosed t.visible t.equations)
    {v w : Expr} (h : Derives t U s (.ldecl T w :: Γ) x y a)
    (argument : Derives t U s Γ v w T) :
    Derives t U s Γ (x.inst v) (y.inst v) (a.inst v) :=
  h.supply closed (d := .ldecl T w) argument .zero

end Mettapedia.Languages.Lean.Spec.Revision
