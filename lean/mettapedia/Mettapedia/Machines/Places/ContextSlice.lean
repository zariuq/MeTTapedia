module

public import Mettapedia.Machines.Places.LeanReads
public import Mettapedia.Languages.Lean.Spec.RepeatedLet
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.Thin

/-!
# Computing a dependent slice from a thinning

A kept assumption must have a type in the smaller scope. A kept local
definition must also have a value there. The same test applies to the
subject, the other endpoint and the result type. Each check has an
inverse theorem. Thus a thinning proposed by an index can be checked
without trusting the index or guessing what to substitute at a hole.

As in the calculus of thinnings, a finite vector can leave a common
outer tail untouched. Only explicit kept bits license proof reads.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.ContextSlice

open Mettapedia.Languages.Lean.Spec Lean4Lean
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open ContextPlacement ContextReads LeanReads

def lower : List Gap → Expr → Option Expr
  | [], e => some e
  | g :: gs, e => (RepeatedLet.thin 1 e g.cut).bind (lower gs)

theorem lower_iff {p : List Gap} {e x : Expr} :
    lower p e = some x ↔ embed p x = e := by
  induction p generalizing e with
  | nil => simp [lower,embed,eq_comm]
  | cons g gs ih =>
    rw [lower, Option.bind_eq_some_iff]
    simp only [RepeatedLet.thin_iff, ih, embed]
    constructor
    · rintro ⟨_,rfl,rfl⟩
      rfl
    · exact fun h => ⟨_,h.symm,rfl⟩

def expand (p : List Gap) : LocalDecl → LocalDecl
  | .cdecl A => .cdecl (embed p A)
  | .ldecl A v => .ldecl (embed p A) (embed p v)

def restrict (p : List Gap) : LocalDecl → Option LocalDecl
  | .cdecl A => return .cdecl (← lower p A)
  | .ldecl A v => return .ldecl (← lower p A) (← lower p v)

theorem restrict_iff {p : List Gap} {d e : LocalDecl} :
    restrict p e = some d ↔ expand p d = e := by
  cases d <;> cases e <;>
    simp [restrict,expand,Bind.bind,Option.bind_eq_some_iff,lower_iff]

def under (p : List Gap) := p.map fun g => {g with cut := g.cut+1}

theorem under_place (p : List Gap) (Γ : List LocalDecl) (d : LocalDecl) :
    place (under p) (d :: Γ) = (place p Γ).map (fun Δ => expand p d :: Δ) := by
  induction p with
  | nil => cases d <;> rfl
  | cons g gs ih =>
    rw [show under (g :: gs) = {g with cut := g.cut+1} :: under gs from rfl, place, ih, place]
    cases place gs Γ with
    | none => rfl
    | some Δ =>
      change insertRow g.entry (g.cut+1) (expand gs d :: Δ) =
        (insertRow g.entry g.cut Δ).map _
      rw [insertRow]
      cases d <;> rfl

theorem under_slots (p : List Gap) : slot (under p) 0 = 0 ∧
    ∀ i, slot (under p) (i+1) = slot p i + 1 := by
  induction p with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons g gs ih =>
    rw [show under (g :: gs) = {g with cut := g.cut+1} :: under gs from rfl]
    simp only [slot, ih.1, ih.2, liftVar_zero, liftVar_succ, and_self, forall_const]

/-- Insertions from a bit vector are made from outside to inside.
Only skipped positions store their ambient declarations. -/
inductive Layout : Thin → List Gap → List LocalDecl → Prop where
  | outer {Γ : List LocalDecl} : Layout [] [] Γ
  | skip {θ p Γ} (d : LocalDecl) : Layout θ p Γ → Layout (false :: θ) (⟨0,d⟩ :: p) Γ
  | keep {θ p Γ} (d : LocalDecl) : Layout θ p Γ → Layout (true :: θ) (under p) (d :: Γ)

def split : Thin → List LocalDecl → Option (List Gap × List LocalDecl)
  | [], Δ => some ([],Δ)
  | _ :: _, [] => none
  | false :: θ, d :: Δ => do
    let (p,Γ) ← split θ Δ
    return (⟨0,d⟩ :: p,Γ)
  | true :: θ, e :: Δ => do
    let (p,Γ) ← split θ Δ
    return (under p,(← restrict p e) :: Γ)

variable {θ : Thin} {p q : List Gap} {Γ Δ Ω : List LocalDecl}

theorem split_sound (ok : split θ Δ = some (p,Γ)) :
    Layout θ p Γ ∧ place p Γ = some Δ := by
  induction θ generalizing Δ p Γ with
  | nil =>
    cases ok
    exact ⟨.outer, rfl⟩
  | cons b θ ih =>
    cases Δ with
    | nil => cases ok
    | cons d Δ =>
      cases b
      · simp only [split, Bind.bind, Option.bind_eq_some_iff] at ok
        obtain ⟨⟨qs,base⟩,smaller,out⟩ := ok
        cases out
        obtain ⟨plan,fits⟩ := ih smaller
        exact ⟨.skip d plan,by rw [place,fits]; rfl⟩
      · simp only [split, Bind.bind, Option.bind_eq_some_iff] at ok
        obtain ⟨⟨qs,base⟩,smaller,e,lowered,out⟩ := ok
        cases out
        obtain ⟨plan,fits⟩ := ih smaller
        exact ⟨.keep e plan,by rw [under_place,fits,restrict_iff.mp lowered]; rfl⟩

theorem Layout.complete (layout : Layout θ p Γ) (fits : place p Γ = some Δ) :
    split θ Δ = some (p,Γ) := by
  induction layout generalizing Δ with
  | outer =>
    cases fits
    rfl
  | @skip θ p Γ d _ ih =>
    rw [place, Option.bind_eq_some_iff] at fits
    obtain ⟨_,old,cons⟩ := fits
    cases cons
    rw [split,ih old]
    rfl
  | @keep θ p Γ d _ ih =>
    rw [under_place,Option.map_eq_some_iff] at fits
    obtain ⟨_,old,rfl⟩ := fits
    rw [split,ih old]
    simp [restrict_iff]

theorem split_iff : split θ Δ = some (p,Γ) ↔ Layout θ p Γ ∧ place p Γ = some Δ :=
  ⟨split_sound,fun h => h.1.complete h.2⟩

theorem Layout.select (layout : Layout θ p Γ) (i : Nat) :
    slot p i = Thin.sel θ i := by
  induction layout generalizing i with
  | outer => simp [slot]
  | skip d _ ih => rw [slot,liftVar_base',ih,Thin.sel_false]
  | keep d _ ih =>
    cases i with
    | zero => rw [(under_slots _).1,Thin.sel_true_zero]
    | succ i => rw [(under_slots _).2,ih,Thin.sel_true_succ]

theorem coverage {r : List (Nat × Aspect)} (layout : Layout θ p Γ)
    (read : r.all (fun ask => Thin.bit θ ask.1)) : Covered p r := by
  intro ask hit
  obtain ⟨i,_,slot⟩ := Thin.exists_sel_of_bit (List.all_eq_true.mp read _ hit)
  exact ⟨i,(layout.select i).trans slot⟩

/-- A definition and an assumption with the same type still differ. -/
def key : LocalDecl → Expr × Option Expr
  | .cdecl A => (A,none)
  | .ldecl A v => (A,some v)

theorem key_injective : Function.Injective key := by
  intro a b
  cases a <;> cases b <;> simp [key]

/-- A proposed thinning carries no authority. The proof's earlier
observations must be covered, the two complete dependent slices must
agree, and all three terms must live in that common scope. -/
def relocate (src dst : Thin) (source target : List LocalDecl)
    (needs : List (Nat × Aspect)) (l r T : Expr) : Option (Expr × Expr × Expr) := do
  let (p,Γ) ← split src source
  let (q,base') ← split dst target
  if needs.all (fun ask => Thin.bit src ask.1) && decide (Γ.map key = base'.map key) then
    let x ← lower p l
    let y ← lower p r
    let A ← lower p T
    some (embed q x,embed q y,embed q A)
  else none

variable {src dst : Thin} {needs : List (Nat × Aspect)} {l r T a b B : Expr}

/-- Exactly the pairs of layouts and the common judgment represented
by a successful proposal. -/
theorem relocate_iff :
    relocate src dst Δ Ω needs l r T = some (a,b,B) ↔
      ∃ (p q : List Gap) (Γ : List LocalDecl) (x y A : Expr),
        Layout src p Γ ∧ place p Γ = some Δ ∧ Layout dst q Γ ∧ place q Γ = some Ω ∧
        needs.all (fun ask => Thin.bit src ask.1) ∧
        embed p x = l ∧ embed p y = r ∧ embed p A = T ∧
        embed q x = a ∧ embed q y = b ∧ embed q A = B := by
  constructor
  · intro h
    simp only [relocate,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨p,Γ⟩,srcOk,⟨q,Θ⟩,dstOk,out⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at out
    split at out
    · rename_i ok
      have eq := List.map_injective_iff.mpr key_injective ok.2
      subst Θ
      simp only [Option.bind_eq_some_iff, lower_iff, Option.some.injEq, Prod.mk.injEq] at out
      obtain ⟨x,hx,y,hy,A,hA,rest⟩ := out
      exact ⟨p,q,Γ,x,y,A,(split_sound srcOk).1,(split_sound srcOk).2,
        (split_sound dstOk).1,(split_sound dstOk).2,ok.1,hx,hy,hA,rest⟩
    · cases out
  · rintro ⟨p,q,Γ,x,y,A,ps,hs,pt,ht,covered,rfl,rfl,rfl,rfl,rfl,rfl⟩
    unfold relocate
    rw [ps.complete hs,pt.complete ht]
    simp [covered, lower_iff]
    exact ⟨x,rfl,y,rfl,A,rfl,rfl,rfl,rfl⟩

/-- In particular, a change in permissions is outside this rule. -/
theorem accepted {J : List LocalDecl → Expr → Expr → Expr → Prop}
    (laws : Laws J) (checked : Uses view Δ needs (fun ctx => J ctx l r T))
    (ok : relocate src dst Δ Ω needs l r T = some (a,b,B)) : J Ω a b B := by
  obtain ⟨p,q,Γ,x,y,A,plan,source,_,target,kept,rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
    relocate_iff.mp ok
  exact place_checked laws source target checked (coverage plan kept)

namespace Examples

def propTy := Expr.sort .zero
def typeTy := Expr.sort (.succ .zero)
def source : List LocalDecl := [.ldecl propTy (.bvar 1),.cdecl typeTy,.cdecl propTy]
def target : List LocalDecl := [.cdecl typeTy,.ldecl propTy (.bvar 0),.cdecl propTy]

theorem through_let :
    relocate [true,false,true] [false,true,true] source target [(0,.definition)]
      (.bvar 0) (.bvar 2) propTy = some (.bvar 1,.bvar 2,propTy) := by rfl

theorem typed_result {t : Revision.Theory} (closed : EnvClosed t.visible t.equations)
    (U : Nat) (s : _root_.Lean.DefinitionSafety) :
    Revision.Derives t U s target (.bvar 1) (.bvar 2) propTy := by
  have lookup : LocalValLookup source 0 (.bvar 2) propTy := .zero
  exact accepted (revision closed) (value_at lookup) through_let

theorem dangling_body : split [true,false,false] source = none := by rfl

theorem stale_read :
    relocate [true,false,true] [false,true,true] source target [(1,.domain)]
      (.bvar 0) (.bvar 2) propTy = none := by rfl

theorem stale_type :
    relocate [true,false,true] [false,true,true] source target [(0,.domain)]
      (.bvar 0) (.bvar 0) (.bvar 1) = none := by rfl

theorem changed_implementation :
    let ctx := fun i => [LocalDecl.ldecl propTy (.bvar i),.cdecl propTy,.cdecl propTy]
    relocate [true,true,true] [true,true,true] (ctx 0) (ctx 1) [(0,.definition)]
      (.bvar 0) (.bvar 1) propTy = none := by rfl

end Examples

end Mettapedia.Machines.Places.ContextSlice
