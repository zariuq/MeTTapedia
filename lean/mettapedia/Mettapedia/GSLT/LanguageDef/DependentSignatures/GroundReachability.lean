module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.HostedAppend
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.HostedAppend
public import Mettapedia.Logic.Relation.FiniteReachability
import all Mettapedia.Logic.Relation.FiniteReachability
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs
/-!
# Finite saturation of materialized dependent ground programs

Validate a finite pool once and saturate on the finite set consisting of the
initial term and the destinations of accepted pairs. Neither the source term
type nor its whole rewrite relation has to be finite.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.GroundReachability

open Mettapedia.GSLT.Compilation.OSLFReferenceOnTheStep (Encoding)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

variable {State Cert : Type} [DecidableEq State]

def checked (check : Cert → Option (State × State)) (pool : List Cert) : Finset (State × State) :=
  (pool.filterMap check).toFinset

@[simp] theorem mem_checked (check : Cert → Option (State × State)) (pool : List Cert) (s t : State) :
    (s,t) ∈ checked check pool ↔ ∃ c ∈ pool, check c = some (s,t) := by
  simp [checked,List.mem_filterMap]

def support (edges : Finset (State × State)) (s : State) : Finset State :=
  insert s (edges.image Prod.snd)

def targets (edges : Finset (State × State)) (s : State) (x : support edges s) :
    Finset (support edges s) :=
  (edges.attach.filter (fun e => e.val.1 = x.val)).image
    (fun e => ⟨e.val.2, Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd e.property)⟩)

private theorem mem_targets (edges : Finset (State × State)) (s : State) (x y : support edges s) :
    y ∈ targets edges s x ↔ (x.val,y.val) ∈ edges := by
  constructor
  · intro hit
    obtain ⟨⟨⟨u,v⟩,member⟩,ok,same⟩ := Finset.mem_image.mp hit
    have hu : u = x.val := (Finset.mem_filter.mp ok).2
    have hv : v = y.val := congrArg Subtype.val same
    exact hu ▸ hv ▸ member
  · intro edge
    apply Finset.mem_image.mpr
    exact ⟨⟨(x.val,y.val),edge⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,rfl⟩,Subtype.ext rfl⟩

def saturate (edges : Finset (State × State)) (s : State) : Finset State :=
  (Logic.Relation.reachSet (targets edges s) {⟨s,Finset.mem_insert_self ..⟩}).image Subtype.val

theorem mem_saturate (edges : Finset (State × State)) (s t : State) :
    t ∈ saturate edges s ↔ Relation.ReflTransGen (fun a b => (a,b) ∈ edges) s t := by
  constructor
  · intro mem
    obtain ⟨b,hit,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨a,initial,path⟩ := Logic.Relation.mem_reachSet_iff.mp hit
    obtain rfl := Finset.mem_singleton.mp initial
    exact Relation.ReflTransGen.lift Subtype.val (fun _ _ edge => (mem_targets ..).mp edge) _ _ path
  · intro path
    have lift : ∃ b : support edges s, b.val = t ∧ Relation.ReflTransGen
        (fun a c => c ∈ targets edges s a) ⟨s,Finset.mem_insert_self ..⟩ b := by
      induction path with
      | refl => exact ⟨_,rfl,.refl⟩
      | @tail u v _ edge ih =>
        obtain ⟨b,rfl,first⟩ := ih
        have inside : v ∈ support edges s :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd edge)
        exact ⟨⟨v,inside⟩,rfl,first.tail ((mem_targets ..).mpr edge)⟩
    obtain ⟨b,rfl,lifted⟩ := lift
    exact Finset.mem_image.mpr ⟨b,Logic.Relation.mem_reachSet_iff.mpr ⟨_,Finset.mem_singleton_self _,lifted⟩,rfl⟩

/-- Complete reachable endpoints of the finite checked program, including its initial state. -/
def endpoints (check : Cert → Option (State × State)) (pool : List Cert) (s : State) :=
  saturate (checked check pool) s

theorem mem_endpoints (check : Cert → Option (State × State)) (pool : List Cert) (s t : State) :
    t ∈ endpoints check pool s ↔ (Hosting.listed check pool).MultiStep s t := by
  rw [endpoints,mem_saturate]
  constructor
  · intro path
    induction path with
    | refl => exact .refl _
    | tail _ edge ih =>
      exact Compilation.Uniform.DemandTransformation.multiStep_trans ih
        (.step ((mem_checked ..).mp edge) (.refl _))
  · intro path
    refine @GSLT.MultiStep.rec (Hosting.listed check pool) (fun a b _ =>
      Relation.ReflTransGen (fun x y => (x,y) ∈ checked check pool) a b) (fun _ => .refl) ?_ _ _ path
    intro a b c edge _ ih
    exact ih.head ((mem_checked ..).mpr edge)

/-- A positive result persists under any enlargement of the pool. -/
theorem endpoints_mono (check : Cert → Option (State × State)) {p q : List Cert}
    (included : p ⊆ q) (s : State) : endpoints check p s ⊆ endpoints check q s := by
  intro t mem
  rw [endpoints,mem_saturate] at mem ⊢
  refine Relation.ReflTransGen.mono ?_ _ _ mem
  intro x y edge
  obtain ⟨c,member,ok⟩ := (mem_checked ..).mp edge
  exact (mem_checked ..).mpr ⟨c,included member,ok⟩

theorem encoded_iff (enc : Encoding State) (check : Cert → Option (State × State))
    (pool : List Cert) (B : Executable.Builtins) (s t : State) :
    t ∈ endpoints check pool s ↔ Relation.ReflTransGen
      (fun a b => b ∈ Executable.successors B (GroundProgram.emit enc check pool) a) (enc.store s) (enc.store t) :=
  (mem_endpoints ..).trans (GroundProgram.paths_iff ..)

/-- Every reachable raw Transform row, including its intermediate rows, lies
in the computed image. A row need not be assumed decodable to ask the question. -/
theorem row_iff (enc : Encoding State) (check : Cert → Option (State × State))
    (pool : List Cert) (B : Executable.Builtins) (s : State) (row : Expr) :
    row ∈ (endpoints check pool s).image enc.store ↔ Relation.ReflTransGen
      (fun a b => b ∈ Executable.successors B (GroundProgram.emit enc check pool) a) (enc.store s) row := by
  constructor
  · intro hit
    obtain ⟨t,mem,rfl⟩ := Finset.mem_image.mp hit
    exact (encoded_iff ..).mp mem
  · intro path
    induction path with
    | refl => exact Finset.mem_image.mpr ⟨s,(mem_endpoints ..).mpr (.refl _),rfl⟩
    | tail _ next ih =>
      obtain ⟨u,mem,rfl⟩ := Finset.mem_image.mp ih
      rw [GroundProgram.same_successors] at next
      obtain ⟨v,edge,rfl⟩ := List.mem_map.mp next
      have first := (mem_endpoints ..).mp mem
      have last : (Hosting.listed check pool).Step u v := (Hosting.mem_frontier ..).mp edge
      exact Finset.mem_image.mpr ⟨v,(mem_endpoints ..).mpr
        (Compilation.Uniform.DemandTransformation.multiStep_trans first (.step last (.refl _))),rfl⟩


/-- An increasing sequence of finite checks need only cover each accepted
step once. Every reachable endpoint then has a stage after which it is
always returned. This is a per-query statement. -/
theorem eventually_iff {S : GSLT} [DecidableEq S.Term]
    (check : Cert → Option (S.Term × S.Term)) (stages : Nat → List Cert)
    (grows : ∀ i j, i ≤ j → stages i ⊆ stages j)
    (exactly : ∀ s t, S.Step s t ↔ ∃ k, (s,t) ∈ checked check (stages k)) (s t : S.Term) :
    S.MultiStep s t ↔ ∃ k, ∀ j, k ≤ j → t ∈ endpoints check (stages j) s := by
  constructor
  · intro path
    induction path with
    | refl =>
      exact ⟨0,fun _ _ => (mem_endpoints ..).mpr (.refl _)⟩
    | @step x u y edge _ ih =>
      obtain ⟨i,member⟩ := (exactly x u).mp edge
      obtain ⟨k,rest⟩ := ih
      refine ⟨max i k,fun j hj => ?_⟩
      obtain ⟨c,inside,good⟩ := (mem_checked ..).mp member
      exact (mem_endpoints ..).mpr (.step ⟨c,grows i j ((Nat.le_max_left ..).trans hj) inside,good⟩
        ((mem_endpoints ..).mp (rest j ((Nat.le_max_right ..).trans hj))))
  · rintro ⟨k,after⟩
    have path := (mem_endpoints ..).mp (after k (Nat.le_refl k))
    refine @GSLT.MultiStep.rec (Hosting.listed check (stages k)) (fun a b _ => S.MultiStep a b)
      (fun a => @GSLT.MultiStep.refl S a) ?_ s t path
    intro a b z edge _ tail
    exact @GSLT.MultiStep.step S a b z ((exactly a b).mpr ⟨k,(mem_checked ..).mpr edge⟩) tail

/-- A sound finite pool decides unrestricted source reachability from a particular
seed exactly when its computed endpoints are closed under every source move.
Closure can hold even if the pool omits redundant edges and all distant components. -/
theorem exact_from_seed_iff_closed {S : GSLT} [DecidableEq S.Term]
    (check : Cert → Option (S.Term × S.Term)) (pool : List Cert)
    (sound : ∀ a b, (a,b) ∈ checked check pool → S.Step a b) (s : S.Term) :
    (∀ t, t ∈ endpoints check pool s ↔ S.MultiStep s t) ↔
      ∀ a ∈ endpoints check pool s, ∀ b, S.Step a b → b ∈ endpoints check pool s := by
  constructor
  · intro precise a mem b step
    exact (precise b).mpr (Compilation.Uniform.DemandTransformation.multiStep_trans ((precise a).mp mem)
      (@GSLT.MultiStep.step S a b b step (.refl _)))
  · intro closed t
    constructor
    · intro mem
      rw [endpoints,mem_saturate] at mem
      induction mem with
      | refl => exact .refl _
      | tail _ e first =>
        exact Compilation.Uniform.DemandTransformation.multiStep_trans first
          (@GSLT.MultiStep.step S _ _ _ (sound _ _ e) (.refl _))
    · intro path
      have preserved : ∀ a b, S.MultiStep a b → a ∈ endpoints check pool s → b ∈ endpoints check pool s := by
        intro a b reaches source
        induction reaches with
        | refl => exact source
        | step edge _ tail => exact tail (closed _ source _ edge)
      exact preserved s t path ((mem_endpoints ..).mpr (.refl _))

section Dependent
variable {H : Type} {R : Rules H} {n : Nat} [DecidableEq H] [DecidableRel R.headTyping]
variable [DecidablePred R.isUniverse] [∀ u v w, Decidable (R.join u v w)]
variable [DecidableRel R.cumulative] [DecidableRel R.headEq]

/-- For a supplied growing enumeration that eventually publishes every
validated endpoint pair, each finite run in the typed fibre is eventually
discovered. Duplicate certificates for the same pair are interchangeable. -/
theorem fiber_iff_eventually (D : StructuralConversionCode.RootDecoder R.computation)
    (E P : List (Schema H)) {Γ : Ctx H n} (A : Tm H n) (formed : Formed R Γ A)
    (eqs : ∀ e ∈ E, e.Qualified R) (rules : ∀ p ∈ P, p.Qualified R)
    (stages : Nat → List (Receipts.Move D E P Γ))
    (grows : ∀ i j, i ≤ j → stages i ⊆ stages j)
    (publishes : ∀ (c : Receipts.Move D E P Γ) u v, Receipts.Move.endpoints D A c = some (u,v) →
      ∃ k, (u,v) ∈ checked (Receipts.Move.endpoints D A) (stages k))
    (x y : (fiber R {e | e ∈ E} {p | p ∈ P} Γ A).Term) :
    (fiber R {e | e ∈ E} {p | p ∈ P} Γ A).MultiStep x y ↔
      ∃ k, ∀ j, k ≤ j → y.val ∈ endpoints (Receipts.Move.endpoints D A) (stages j) x.val := by
  refine (fiber_reach_iff R {e | e ∈ E} {p | p ∈ P} Γ A eqs rules formed x y).trans ?_
  let : DecidableEq (modulo R {e | e ∈ E} {p | p ∈ P} Γ A).Term :=
    inferInstanceAs (DecidableEq (Tm H n))
  apply eventually_iff (S := modulo R {e | e ∈ E} {p | p ∈ P} Γ A)
    (Receipts.Move.endpoints D A) stages grows
  intro u v
  obtain ⟨_,_,formation⟩ := formed
  refine (Receipts.move_iff D E P formation.context A u v).trans ?_
  constructor
  · rintro ⟨c,valid⟩; exact publishes c u v valid
  · rintro ⟨k,accepted⟩
    obtain ⟨c,_,valid⟩ := (mem_checked ..).mp accepted
    exact ⟨c,valid⟩
end Dependent

namespace Controls
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId NativeNaturalVectorFamilies
open HostedAppend HostedAppend.Addition

local instance : DecidableRel Programs.rules.headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred Programs.rules.isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (Programs.rules.join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel Programs.rules.cumulative :=
  fun u v => inferInstanceAs (Decidable (Tower.rules.cumulative u v))
local instance : DecidableRel Programs.rules.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

def addition (p : List RuleReceipt) := endpoints (Receipts.Move.endpoints Programs.decoder natTm) p first

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem addition_all : addition pool = {first,mid,last} := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem omitted_receipt : last ∉ addition (pool.take 1) ∧ last ∈ addition pool := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem unrelated_target : zeroTm ∉ addition pool := by decide +kernel

abbrev source := modulo Programs.rules {e | e ∈ eqs} {r | r ∈ decls} (.nil : Tower.Ctx 0) natTm

private theorem no_equations {a b : Tower.Tm 0}
    (eq : Equated Programs.rules {e | e ∈ eqs} .nil natTm a b) : a = b := by
  induction eq with
  | rel _ _ generator => obtain ⟨_,member,_⟩ := generator; cases member
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

private theorem move_shape {a b : Tower.Tm 0} (edge : source.Step a b) :
    ∃ m : Tower.Tm 0, a = Programs.add zeroTm m ∧ b = m := by
  obtain ⟨u,v,left,root,right⟩ := edge
  obtain ⟨r,member,σ,_,fromRule,toRule,_⟩ := root
  have same : r = CorpusSteps.Append.addZero := List.mem_singleton.mp member
  subst r
  exact ⟨σ ⟨0,by decide +kernel⟩,(no_equations left).trans fromRule,(no_equations right).symm.trans toRule⟩

/-- For the subsystem consisting of the single authored AddZero row, closure
under every source firing is established independently of certificate search. -/
theorem addition_source_exact (t : Tower.Tm 0) : t ∈ addition pool ↔ source.MultiStep first t := by
  let : DecidableEq source.Term := inferInstanceAs (DecidableEq (Tower.Tm 0))
  have sound (a b : Tower.Tm 0) (accepted : (a,b) ∈ checked (Receipts.Move.endpoints Programs.decoder natTm) pool) :
      source.Step a b := by
    obtain ⟨c,_,ok⟩ := (mem_checked ..).mp accepted
    exact (Receipts.move_iff Programs.decoder eqs decls FormationSensitive.ContextFormation.nil natTm a b).mpr ⟨c,ok⟩
  have closed (a : Tower.Tm 0) (inside : a ∈ addition pool) (b : Tower.Tm 0)
      (edge : source.Step a b) : b ∈ addition pool := by
    obtain ⟨m,lhs,rfl⟩ := move_shape edge
    rw [addition_all] at inside ⊢
    simp only [Finset.mem_insert,Finset.mem_singleton] at inside ⊢
    have inj {z z' : Tower.Tm 0} (h : Programs.add zeroTm z = Programs.add zeroTm z') : z = z' := by
      simpa [Programs.add,natEliminateApp] using h
    rcases inside with h | h | h
    · exact Or.inr (Or.inl (inj (lhs.symm.trans h)))
    · exact Or.inr (Or.inr (inj (lhs.symm.trans h)))
    · rw [h] at lhs
      cases lhs
  exact (exact_from_seed_iff_closed (S := source) _ pool sound first).mpr closed t

theorem source_cannot_reach_zero : ¬ source.MultiStep first zeroTm :=
  fun run => unrelated_target ((addition_source_exact _).mpr run)

end Controls

end Mettapedia.GSLT.LanguageDef.DependentSignatures.GroundReachability
