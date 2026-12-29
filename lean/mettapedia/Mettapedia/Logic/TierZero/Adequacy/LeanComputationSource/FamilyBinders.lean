module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyHeader

/-!
# The public family variables under constructor binders

The environment that converts terms has one additional variable
per public type. An application of a type former at the common
parameters is the corresponding local variable, followed by its
indices. Later field binders raise these variables and leave the
order of the public row table unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding true
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding (Var)
open Mettapedia.Languages.Lean.Spec
open FieldIndices (Scope)
open Files (Names)
open FormationSpine (Header)
open HeaderScope (owners place)
open ReadbackScope (Reads)
open UnseenValues (expr)
open SelectedSpine (TermAt)
open ScopedConstructors (Owners liftOwners)
open _root_.Lean (Name)

namespace FamilyReading

noncomputable section

variable {N : Type} {U i j k m : Nat} {Ω Δ : List (Ty H Empty)}
    {src env : Scope (Names N) Ω} {ns : Owners Ω} {ps is : List Expr}
    {ts : List InductiveType} {h : Header (Names N) Ω Δ} {P : Name → Prop}
    {x : Var Ω expr} {y : Var Δ expr} {a : TermAt N Ω} {A : Expr} {d : InductDecl}
    {args : List (TermAt N Ω)}

theorem across (h : Header (Names N) Ω Δ) (known : env.localAt i = some (.var x)) :
    (atMembers h env).localAt (i + HeaderScope.parameters h + (owners h).length) =
      some (.var (place h x)) := by
  induction h generalizing i with
  | stop => exact known
  | parameter _ h ih =>
    have lifted : env.push.localAt (i+1) = some (.var (.succ x)) := by
      simp only [Scope.push,known]
      rfl
    have read := ih lifted
    rw [show i+1+HeaderScope.parameters h = i+(HeaderScope.parameters h+1) by omega] at read
    exact read
  | former _ h ih =>
    have lifted : env.push.localAt (i+1) = some (.var (.succ x)) := by
      simp only [Scope.push,known]
      rfl
    have read := ih lifted
    rw [show i+1+HeaderScope.parameters h+(owners h).length =
      i+HeaderScope.parameters h+((owners h).length+1) by omega] at read
    exact read

theorem at_slot (env : Scope (Names N) Ω) (bare : HeaderScope.parameters h = 0)
    (found : (owners h)[j]? = some y) :
    (atMembers h env).localAt ((owners h).length-1-j) = some (.var y) := by
  induction h generalizing j with
  | stop => cases found
  | parameter => cases bare
  | former _ tail ih =>
    rw [owners] at found ⊢
    rw [List.length_cons]
    cases j with
    | zero =>
      cases Option.some.inj found
      have read := across tail (i := 0) (env := env.push) (x := .zero) rfl
      rw [show HeaderScope.parameters tail = 0 from bare,Nat.add_zero,Nat.zero_add] at read
      exact read
    | succ j =>
      rw [show (owners tail).length + 1 - 1 - (j+1) = (owners tail).length-1-j by omega]
      exact ih env.push bare found

theorem positions (encoded : PublicHeader.write env ps ts = some ⟨Δ,h⟩)
    (found : (owners h)[j]? = some y) :
    j < ts.length ∧ (atMembers h env).localAt (ts.length-1-j) = some (.var y) := by
  induction ps generalizing Ω Δ with
  | nil =>
    obtain ⟨bare,count⟩ := PublicHeader.number_formers (env := env) (ts := ts) (p := h) encoded
    rw [← count]
    exact ⟨(List.getElem?_eq_some_iff.mp found).1,at_slot env bare found⟩
  | cons _ ps ih =>
    rw [PublicHeader.write] at encoded
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at encoded
    obtain ⟨_,_,⟨_,tail⟩,atTail,eq⟩ := encoded
    cases eq
    exact ih (env := env.push) (h := tail) atTail found

structure Sites (m k : Nat) (src env : Scope (Names N) Ω) (ns : Owners Ω) : Prop where
  gap : ScopeShift.Gap src env m k
  owner : ∀ ⦃j x⦄, ns[j]? = some x → j < m ∧ env.localAt (k+(m-1-j)) = some (.var x)

theorem initial (inputs : ∀ a ∈ ps, Scoped U P a) (scope : ∀ ty ∈ ts, Scoped U P (ProductFormation.signature ty))
    (encoded : PublicHeader.write env ps ts = some ⟨Δ,h⟩) :
    Layout U P env h (ps ++ FamilyDomains.staged 0 ts) ts ∧
      Sites ts.length 0 (HeaderScope.push h env) (atMembers h env) (owners h) := by
  obtain ⟨written,gap⟩ := parameters inputs scope encoded
  refine ⟨written,gap,?_⟩
  intro j x found
  rw [Nat.zero_add]
  exact positions encoded found

theorem Sites.push (whereAt : Sites m k src env ns) :
    Sites m (k+1) src.push env.push (liftOwners ns) := by
  refine ⟨whereAt.gap.push,?_⟩
  intro j y hit
  rw [liftOwners,List.getElem?_map] at hit
  obtain ⟨x,prior,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨bound,index⟩ := whereAt.owner prior
  refine ⟨bound,?_⟩
  rw [Nat.add_right_comm]
  simp only [Scope.push,index]
  rfl

theorem Sites.outside (whereAt : Sites m k src env ns)
    (scope : Scoped U P A) (written : src.write A = some a) :
    Reads U P env a (A.liftN m k) :=
  ⟨(Expr.levelWF_liftN ..).mpr scope.1,(Expr.namesIn_liftN ..).mpr scope.2,
    (whereAt.gap.write A).trans written⟩

theorem Sites.indices (whereAt : Sites m k src env ns) (head : Reads U P env a A)
    (scope : ∀ t ∈ is, Scoped U P t)
    (written : List.Forall₂ (fun e t => src.write e = some t) is args) :
    Reads U P env (Returned.indices a args) (A.appN (is.map (fun x => x.liftN m k))) := by
  induction written generalizing A a with
  | nil => exact head
  | cons first _ ih =>
    exact ih (ReadbackTerms.application head
      (whereAt.outside (scope _ List.mem_cons_self) first)) (fun _ h => scope _ (.tail _ h))

def localCall (d : InductDecl) (j k : Nat) (is : List Expr) :=
  (Expr.bvar (k+(d.ntypes-1-j))).appN (is.map fun x => x.liftN d.ntypes k)

theorem Sites.call (whereAt : Sites d.ntypes k src env ns) (bound : ns[j]? = some x)
    (scope : ∀ t ∈ is, Scoped U P t)
    (written : List.Forall₂ (fun e t => src.write e = some t) is args) :
    Reads U P env (Returned.indices (.var x) args) (localCall d j k is) :=
  whereAt.indices (A := .bvar _) ⟨by trivial,by trivial,(whereAt.owner bound).2⟩ scope written

theorem localCall.restore (pos : j < d.ntypes) (k : Nat) (is : List Expr) :
    (localCall d j k is).substAll (ProductFormation.values d) 0 k = d.typeApp j k is := by
  have original : (is.map (fun x => x.liftN d.ntypes k)).map (fun x => x.substAll (ProductFormation.values d) 0 k) = is := by
    rw [← ProductFormation.values_length d,List.map_map]
    simp only [Function.comp_def,ProductFormation.fillGap]
    exact List.map_id ..
  rw [localCall,FamilyAssignment.substAll_appN,original,Expr.substAll_bvar,
    ite_eq_right (by omega),Nat.add_sub_cancel_left,ProductFormation.at_family d j pos,
    Option.map_some,Option.getD_some,ProductFormation.family_shift,ProductFormation.family_appended]

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
