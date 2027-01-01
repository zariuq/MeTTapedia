module

public import Mettapedia.GSLT.Compilation.Correctness.BehavioralSearch
public import Mettapedia.GSLT.Compilation.Hosting.Soup.SourceBisimulation
public import Mettapedia.OSLF.MeTTaIL.LinearMatch
public import Mettapedia.OSLF.MeTTaIL.FixedInputAgreement
public import Mettapedia.OSLF.MeTTaIL.Complete.Inversion
public import Mettapedia.GSLT.Compilation.Correctness.ConditionalInputAgreement

/-!
# Exact behavior on a family of constructors

A projection is useful only when it accounts for both directions
of the transition relation. A finite family of heads can suffice
even when successive terms grow under binders without a bound.

A rewrite suggests a possible successor head. For each such suggestion
one rule must realize that head at every input of the given shape.
The realizing rule can be different from the one suggesting the edge.
The check concerns observation of branching, never the construction
of terms or the execution of the rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ConstructorBehavior

open Hosting.Soup (SourceBisimulation)
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open BehavioralSearch.Compiled

universe u v

section Transfer
variable {A : GSLT.{u}} {B : GSLT.{v}} (P : SourceBisimulation A B)
    {a b : A.Term} {x y : B.Term}

theorem transport (left : P.rel a x) (right : P.rel b y) :
    B.Bisimilar x y ↔ A.Bisimilar a b := by
  constructor
  · rintro ⟨R,⟨forth,back⟩,pair⟩
    refine ⟨fun i j => ∃ s t, P.rel i s ∧ P.rel j t ∧ R s t,
      ⟨?_,?_⟩,x,y,left,right,pair⟩
    · rintro i j ⟨s,t,first,second,h⟩ i' move
      obtain ⟨s',fire,atS⟩ := P.back first move
      obtain ⟨t',reply,r⟩ := forth h fire
      obtain ⟨j',edge,atT⟩ := P.forth second reply
      exact ⟨j',edge,s',t',atS,atT,r⟩
    · rintro i j ⟨s,t,first,second,h⟩ j' move
      obtain ⟨t',fire,atT⟩ := P.back second move
      obtain ⟨s',reply,r⟩ := back h fire
      obtain ⟨i',edge,atS⟩ := P.forth first reply
      exact ⟨i',edge,s',t',atS,atT,r⟩
  · rintro ⟨R,⟨forth,back⟩,pair⟩
    refine ⟨fun s t => ∃ i j, P.rel i s ∧ P.rel j t ∧ R i j,
      ⟨?_,?_⟩,a,b,left,right,pair⟩
    · rintro s t ⟨i,j,first,second,h⟩ s' move
      obtain ⟨i',fire,atS⟩ := P.forth first move
      obtain ⟨j',reply,r⟩ := forth h fire
      obtain ⟨t',edge,atT⟩ := P.back second reply
      exact ⟨t',edge,i',j',atS,atT,r⟩
    · rintro s t ⟨i,j,first,second,h⟩ t' move
      obtain ⟨j',fire,atT⟩ := P.forth second move
      obtain ⟨i',reply,r⟩ := back h fire
      obtain ⟨s',edge,atS⟩ := P.back first reply
      exact ⟨s',edge,i',j',atS,atT,r⟩

end Transfer

abbrev Key := String × Nat

def head : Pattern → Option Key
  | .apply f xs => some (f,xs.length)
  | _ => none

def formals (xs : List Pattern) : List String :=
  xs.filterMap fun
    | .fvar name => some name
    | _ => none

/-- A sufficient test for the existence of a match at every value
with the same outer constructor and arity. -/
def uniform (r : RewriteRule) : Bool :=
  match r.left with
  | .apply _ xs =>
    let ns := formals xs
    r.premises.isEmpty && r.bindings.isNone && decide (ns.Nodup ∧ ns.map Pattern.fvar = xs)
  | _ => false

theorem head_eq {s : Pattern} {a : Key} (h : head s = some a) :
    ∃ f args, s = .apply f args ∧ (f,args.length) = a := by
  cases s <;> simp [head] at h ⊢
  exact h

theorem no_binders (ns : List String) : binderFreeList (ns.map Pattern.fvar) = true := by
  induction ns <;> simp_all [binderFreeList,binderFree]

theorem uniform_match {r : RewriteRule} {s : Pattern} {a : Key}
    (ok : uniform r = true) (lh : head r.left = some a) (input : head s = some a) :
    r.premises = [] ∧ r.bindings = none ∧ readsByCapture r = true ∧
      ∃ bs, bs ∈ Inputs.schematic.matchLeft r s := by
  obtain ⟨h,args,shape,rfl⟩ := head_eq lh
  obtain ⟨k,values,rfl,same⟩ := head_eq input
  obtain ⟨rfl,lengths⟩ := Prod.mk.inj same.symm
  simp only [uniform,shape,Bool.and_eq_true,List.isEmpty_iff,Option.isNone_iff_eq_none,
    decide_eq_true_eq] at ok
  obtain ⟨⟨empty,decl⟩,nodup,eq⟩ := ok
  have free : binderFree r.left = true := by
    rw [shape,binderFree,← eq,no_binders]
  have count : (formals args).length = values.length := by
    rw [← lengths]
    exact (List.length_map (f := Pattern.fvar) (as := formals args)).symm.trans (congrArg List.length eq)
  obtain ⟨bs,found,_⟩ := LinearMatch.matchArgs_fvars _ _ nodup count
  rw [eq] at found
  have read := readsByCapture_of_binderFree decl (by
    simp [captureSites,captureSitesOf,empty,binderFree,binderFreeList,free])
  refine ⟨empty,decl,read,bs,(Fixed.included (leftByCapture_of_binderFree decl free) _).subset ?_⟩
  rw [matchRule_eq_matchPattern (leftByCapture_of_binderFree decl free), shape,matchPattern]
  simpa [lengths] using found

theorem match_head_at (mode : Inputs) {r : RewriteRule} {s : Pattern} {a : Key} {bs : Bindings}
    (lh : head r.left = some a) (hit : bs ∈ mode.matchLeft r s) : head s = some a := by
  obtain ⟨f,xs,shape,rfl⟩ := head_eq lh
  unfold Inputs.matchLeft at hit
  rw [shape] at hit
  cases s <;> simp only [matchPatternReading,List.not_mem_nil] at hit
  split at hit
  · rename_i h
    obtain ⟨fEq,same⟩ := Bool.and_eq_true_iff.mp h
    rw [head, beq_iff_eq.mp fEq, beq_iff_eq.mp same]
  · contradiction

theorem match_head {r : RewriteRule} {s : Pattern} {a : Key} {bs : Bindings}
    (lh : head r.left = some a) (hit : bs ∈ matchRule r s) : head s = some a :=
  match_head_at .literal lh hit

section Equations

variable (lang : LanguageDef.Source) (env : Engine.RelationEnv) {keys : List Key}

open Mettapedia.GSLT.LanguageDef.EquationSemantics (AlgebraRule DerivedInstance)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)

def observe (region : List Key) (x : Pattern) := (head x).filter (· ∈ region)

/-- A declaration can equate two unrelated heads outside the selected
region. Within the region it must leave the observable key fixed. -/
def compatible (region : List Key) (e : Equation) :=
  readsRaw e && (head e.left).isSome && (head e.right).isSome &&
    observe region e.left == observe region e.right

def respects (region : List Key) :=
  !lang.hasAlgebraDeclarations && lang.equations.all (compatible region)

theorem matched_key_with {x y : Pattern} {bs : Bindings} {compare : Pattern → Pattern → Bool}
    {read : OccurrenceReading}
    (known : (head x).isSome = true) (h : bs ∈ matchPatternReading compare read [] 0 x y) : head x = head y := by
  obtain ⟨_,lhs⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨f,xs,rfl,rfl⟩ := head_eq lhs
  cases y <;> simp only [matchPatternReading,List.not_mem_nil] at h
  split at h
  · rename_i cond
    obtain ⟨fEq,same⟩ := Bool.and_eq_true_iff.mp cond
    rw [head,head,beq_iff_eq.mp fEq,beq_iff_eq.mp same]
  · contradiction

theorem matched_key {x y : Pattern} {bs : Bindings}
    (known : (head x).isSome = true) (h : bs ∈ matchPattern x y) : head x = head y := by
  rw [← matchPatternReading_identity [] 0] at h
  exact matched_key_with known h

theorem built_key {x : Pattern} (known : (head x).isSome = true) (sites : Pattern) (bs : Bindings) :
    head (applyBindingsScoped sites bs 0 x) = head x := by
  obtain ⟨_,lhs⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨f,xs,rfl,rfl⟩ := head_eq lhs
  simp [head,applyBindingsScoped]

theorem equation_key (ok : respects lang keys = true) {x y : Pattern}
    (eq : AuthoredEquation env lang x y) : observe keys x = observe keys y := by
  have good (e : Equation) (mem : e ∈ lang.equations) :
      readsRaw e = true ∧ (head e.left).isSome = true ∧ (head e.right).isSome = true ∧
        observe keys e.left = observe keys e.right := by
    have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 e mem
    simpa only [compatible,Bool.and_eq_true,beq_iff_eq,and_assoc] using test
  cases eq with
  | forward mem _ hit _ =>
    obtain ⟨_,left,right,same⟩ := good _ mem
    unfold observe at same ⊢
    rw [← matched_key left hit,built_key right,same]
  | reverse mem _ hit _ =>
    obtain ⟨_,left,right,same⟩ := good _ mem
    unfold observe at same ⊢
    rw [← matched_key right hit,built_key left,same]
  | declared mem dep _ | premised mem dep _ _ =>
    have raw := (good _ mem).1
    rw [dep] at raw
    contradiction

theorem structural_key (ok : respects lang keys = true) {x y : Pattern}
    (eq : DerivedInstance lang x y) : head x = head y := by
  have impossible {r k a} (algebra : AlgebraRule lang r k a) : False := by
    have none := (Bool.and_eq_true_iff.mp ok).1
    have someLaw : lang.hasAlgebraDeclarations = true :=
      List.any_eq_true.mpr ⟨r,algebra.authored,by simp [algebra.declared]⟩
    simp [someLaw] at none
  cases eq with
  | flatten algebra _ _ | unitElim algebra _ _
  | singleton algebra _ _ | emptyUnit algebra _ _ => exact (impossible algebra).elim
  | _ => rfl

end Equations

end Mettapedia.GSLT.Compilation.Correctness.ConstructorBehavior

namespace Mettapedia.GSLT.Compilation.Correctness.ConstructorInvariants

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ConstructorBehavior

theorem arity (sites : Pattern) (bs : Bindings) (d : Nat)
    {xs ys : List Pattern} (built : applyBindingsMovedList? sites bs d xs = some ys) :
    ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    simp [applyBindingsMovedList?_nil] at built
    simp [← built]
  | cons x xs ih =>
    rw [applyBindingsMovedList?_cons] at built
    obtain ⟨z,_,rest⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨zs,ok,rfl⟩ := Option.map_eq_some_iff.mp rest
    exact congrArg Nat.succ (ih ok)

theorem moved_head {s v sites bs d} (known : (head s).isSome = true)
    (built : applyBindingsMoved? sites bs d s = some v) : head v = head s := by
  obtain ⟨k,h⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨f,xs,rfl,rfl⟩ := head_eq h
  rw [applyBindingsMoved?_apply] at built
  obtain ⟨ys,ok,rfl⟩ := Option.map_eq_some_iff.mp built
  rw [head,head,arity _ _ _ ok]

theorem output {r : RewriteRule} {bs : Bindings} {t : Pattern}
    (raw : r.bindings = none) (built : ruleReduct? r bs .schematic = some t)
    {b : Key} (rh : head r.right = some b) : head t = some b := by
  simp only [ruleReduct?,raw] at built
  exact (moved_head (by simp [rh]) built).trans rh

open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)

/-- A guard can enable a declaration only at the two heads that
declaration names. The conclusion is uniform in the approximation
of recursive conversion used while proving the guard. -/
theorem law_heads {l : LanguageDef.Source} {env : Engine.RelationEnv} {keys : List Key}
    {s t : Pattern} {T : Setoid Pattern} (ok : respects l keys = true)
    (h : EquationClosure.Edge .schematic env l T s t) :
    head s = head t ∨ ∃ e ∈ l.equations,
      (head s = head e.left ∧ head t = head e.right) ∨
      (head s = head e.right ∧ head t = head e.left) := by
  cases h with
  | apply ctx gen =>
    cases ctx with
    | hole =>
      simp only [OneHoleContext.fill]
      rcases gen with structural | ⟨e,mem,dir,d,instanceAt⟩
      · exact .inl (structural_key l ok structural)
      have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 e mem
      simp only [compatible,Bool.and_eq_true] at test
      have raw := test.1.1.1
      unfold EquationClosure.Instance at instanceAt
      dsimp only at instanceAt
      rw [ite_eq_left raw] at instanceAt
      obtain ⟨_,_,hit,_,_,_,built⟩ := instanceAt
      right
      refine ⟨e,mem,?_⟩
      cases dir with
      | forward => exact .inl ⟨(ConstructorBehavior.matched_key_with test.1.1.2 hit).symm,moved_head test.1.2 built⟩
      | reverse => exact .inr ⟨(ConstructorBehavior.matched_key_with test.1.2 hit).symm,moved_head test.1.1.2 built⟩
    | _ => left; simp [OneHoleContext.fill,head]

theorem law_transfer {l : LanguageDef.Source} {env : Engine.RelationEnv} {keys : List Key}
    {s t : Pattern} (ok : respects l keys = true) (h : Equivalent env l s t) :
    observe keys s = observe keys t := by
  obtain ⟨n,path⟩ := h
  cases n with
  | zero => change s = t at path; rw [path]
  | succ n =>
    change Relation.EqvGen (EquationClosure.Edge .schematic env l
      (EquationClosure.level .schematic env l n)) s t at path
    induction path with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first second => exact first.trans second
    | rel _ _ gen =>
      rcases law_heads ok gen with same | ⟨e,mem,pair⟩
      · simp only [observe,same]
      have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 e mem
      simp only [compatible,Bool.and_eq_true,beq_iff_eq] at test
      rcases pair with ⟨a,b⟩|⟨a,b⟩
      · simpa only [observe,a,b] using test.2
      · simpa only [observe,a,b] using test.2.symm

end Mettapedia.GSLT.Compilation.Correctness.ConstructorInvariants

namespace Mettapedia.GSLT.Compilation.Correctness.ConstructorBehavior

open Hosting.Soup (SourceBisimulation)
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open BehavioralSearch.Compiled

theorem arity_finished (frame : Frame) (bs : Bindings) (path : List Nat) (d i : Nat)
    {xs ys : List Pattern} (built : frame.finished bs path d i xs = some ys) :
    ys.length = xs.length := by
  induction xs generalizing i ys with
  | nil => simp [Frame.finished] at built; rw [← built]
  | cons x xs ih =>
    rw [Frame.finished] at built
    obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_,done,eq⟩ := Option.bind_eq_some_iff.mp later
    cases Option.some.inj eq
    exact congrArg Nat.succ (ih _ done)

/-- All three result builders preserve a declared constructor and
its arity. The arguments may use computed higher-order instances. -/
theorem reduct_head {r : RewriteRule} {bs : Bindings} {t : Pattern}
    (built : ruleReduct? r bs .schematic = some t)
    {b : Key} (rh : head r.right = some b) : head t = some b := by
  cases spec : r.bindings with
  | none => exact ConstructorInvariants.output spec built rh
  | some decl =>
    obtain ⟨op,xs,shape,rfl⟩ := head_eq rh
    simp only [ruleReduct?,spec] at built
    split at built
    · rw [shape, Frame.finish] at built
      obtain ⟨ys,ok,rfl⟩ := Option.map_eq_some_iff.mp built
      rw [head,arity_finished _ _ _ _ _ ok]
    · rw [DeclaredInstantiation.declaredReduct?, ScopedRuleMatching.reduct?,
        ScopedRuleMatching.instantiateAt?,shape,ScopedRuleMatching.instantiateWith?] at built
      obtain ⟨ys,ok,eq⟩ := Option.bind_eq_some_iff.mp built
      cases Option.some.inj eq
      rw [head,Complete.Inversion.instantiateArgs_length ok]

theorem plain_result {r : RewriteRule} (raw : r.bindings = none)
    (noneNeeded : r.premises = []) (keeps : readsByCapture r) (bs : Bindings) :
    ruleReduct? r bs .schematic = some (applyBindingsScoped (captureSites r) bs 0 r.right) := by
  rw [← ruleReduct?_of_readsByCapture keeps]
  simp [ruleReduct?,raw,noneNeeded,Inputs.sites,Inputs.sitesOf,captureSites,captureSitesOf,dependencySites]

variable (lang : LanguageDef.Source)

/-- The graph is extracted from possible results. A separate test below
checks that the graph has no spurious edges on the chosen region. -/
def successors (a : Key) : List Key :=
  lang.rewrites.filterMap fun r => if head r.left = some a then head r.right else none

def graph := equalityGSLT Key fun a b => b ∈ successors lang a

def covers (a b : Key) : Bool :=
  lang.rewrites.any fun r => head r.left == some a && head r.right == some b &&
    uniform r

/-- Check only the part seen from the specified family. If the head
cannot be determined, another interpretation will be needed. -/
def certified (keys : List Key) : Bool :=
  lang.rewrites.all fun r =>
    match head r.left with
    | none => false
    | some a =>
      if a ∈ keys then
        match head r.right with
        | some b => decide (b ∈ keys) && covers lang a b
        | none => false
      else true

variable {keys : List Key}

theorem sourceHead (ok : certified lang keys = true) {r : RewriteRule} (mem : r ∈ lang.rewrites) :
    ∃ a, head r.left = some a := by
  have check := List.all_eq_true.mp ok r mem
  cases key : head r.left with
  | none => simp [key] at check
  | some a => exact ⟨a,rfl⟩

theorem targetHead (ok : certified lang keys = true) {r : RewriteRule} (mem : r ∈ lang.rewrites)
    {a : Key} (lh : head r.left = some a) (active : a ∈ keys) :
    ∃ b, head r.right = some b ∧ b ∈ keys ∧ covers lang a b = true := by
  have check := List.all_eq_true.mp ok r mem
  cases key : head r.right with
  | none => simp [lh,active,key] at check
  | some b =>
    simp [lh,active,key] at check
    exact ⟨b,rfl,check.1,check.2⟩

theorem successor {a b : Key} :
    (graph lang).Step a b ↔
      ∃ r ∈ lang.rewrites, head r.left = some a ∧ head r.right = some b := by
  change b ∈ successors lang a ↔ _
  simp [successors,List.mem_filterMap,ite_eq_iff]

variable (env : Engine.RelationEnv) (policy : InternalBoundaryPolicy)

theorem realize {a b : Key} (possible : covers lang a b = true)
    {s : Pattern} (input : head s = some a) :
    ∃ t, StepWith policy env lang s t ∧ head t = some b := by
  simp only [covers,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at possible
  obtain ⟨r,mem,⟨lhs,rhs⟩,yes⟩ := possible
  obtain ⟨empty,raw,read,bs,matched⟩ := uniform_match yes lhs input
  obtain ⟨i,found⟩ := List.getElem?_of_mem mem
  have result := plain_result raw empty read bs
  refine ⟨_,⟨.rule i bs [],?_⟩,reduct_head result rhs⟩
  cases policy with
  | presentation => exact .rule found matched (by rw [empty]; exact .nil _) result
  | equational eq => exact .equationalRule found matched (by rw [empty]; exact .equationalNil _) result
  | presented listing => exact .presentedRule found matched (by rw [empty]; exact .presentedNil _) result

theorem project (ok : certified lang keys = true) {s t : Pattern} {a : Key}
    (active : a ∈ keys) (input : head s = some a) (step : StepWith policy env lang s t) :
    ∃ b, (graph lang).Step a b ∧ b ∈ keys ∧ head t = some b := by
  obtain ⟨w,valid⟩ := step
  have form {r : RewriteRule} {initial final : Bindings} {i : Nat}
      (found : lang.rewrites[i]? = some r)
      (hit : initial ∈ Inputs.schematic.matchLeft r s) (built : ruleReduct? r final .schematic = some t) :
      ∃ b, (graph lang).Step a b ∧ b ∈ keys ∧ head t = some b := by
    have mem := List.mem_of_getElem? found
    obtain ⟨k,lh⟩ := sourceHead lang ok mem
    have eq := Option.some.inj ((match_head_at .schematic lh hit).symm.trans input)
    subst k
    obtain ⟨b,rh,inside,_⟩ := targetHead lang ok mem lh active
    exact ⟨b,(successor lang).mpr ⟨r,mem,lh,rh⟩,inside,reduct_head built rh⟩
  cases valid with
  | rule found hit _ built => exact form found hit built
  | equationalRule found hit _ built => exact form found hit built
  | presentedRule found hit _ built => exact form found hit built

#print axioms realize
#print axioms project

/-- Equations inside a payload are harmless if they cannot change
a selected head or move a term out of the selected family. -/
def Stable (region : List Key) : Prop :=
  ∀ s t, Equivalent env lang s t → ∀ a ∈ region, head s = some a → head t = some a

theorem stable_of_free (free : lang.isEquationFree = true) : Stable lang env keys := by
  intro s t same
  obtain rfl := (ConditionalExecution.Agreement.equality_of_free (i := .schematic) (E := env) free).mp same
  exact fun _ _ h => h

theorem closed (ok : certified lang keys = true) {a b : Key}
    (inside : a ∈ keys) (move : (graph lang).Step a b) : b ∈ keys ∧ covers lang a b = true := by
  obtain ⟨r,mem,lh,rh⟩ := (successor lang).mp move
  obtain ⟨k,atK,active,total⟩ := targetHead lang ok mem lh inside
  obtain rfl := Option.some.inj (atK.symm.trans rh)
  exact ⟨active,total⟩

variable (select : Nat → Bool)

abbrev executed := BehavioralSearch.Compiled.graph select policy (ScopedContexts.compile env lang)

/-- The finite observation is a functional bisimulation of the actual
compiled system on the whole indicated region. -/
def projection (ok : certified lang keys = true) (stable : Stable lang env keys) :
    SourceBisimulation (graph lang) (executed lang env policy select) where
  rel a s := a ∈ keys ∧ head s = some a
  functional := fun h k => Option.some.inj (h.2.symm.trans k.2)
  forth := by
    rintro a s t ⟨inside,input⟩ step
    obtain ⟨p,q,before,fire,after⟩ := (outgoing_iff select policy env lang s t).mp step
    obtain ⟨b,move,active,output⟩ :=
      project lang env policy ok inside (stable s p before _ inside input) fire
    exact ⟨b,move,active,stable q t after b active output⟩
  back := by
    rintro a b s ⟨inside,input⟩ move
    obtain ⟨active,total⟩ := closed lang ok inside move
    obtain ⟨t,fire,output⟩ := realize lang env policy total input
    exact ⟨t,(outgoing_iff select policy env lang _ _).mpr ⟨s,t,(equivalentSetoid env lang).iseqv.refl _,fire,(equivalentSetoid env lang).iseqv.refl _⟩,active,output⟩

theorem exact_classes (ok : certified lang keys = true) (stable : Stable lang env keys)
    {s t : Pattern} {a b : Key} (i : a ∈ keys) (j : b ∈ keys)
    (left : head s = some a) (right : head t = some b) :
    (written policy env lang).Bisimilar s t ↔ (graph lang).Bisimilar a b :=
  (bisimilar_iff (fun _ => true) policy env lang s t).symm.trans
    (transport (projection lang env policy (fun _ => true) ok stable) ⟨i,left⟩ ⟨j,right⟩)

open BehavioralSearch.Finite (Moves Region related refinePairs decision product)

def adjacency : Moves (graph lang) where
  read a := some (successors lang a)
  correct a xs h b := by cases h; rfl

theorem region (ok : certified lang keys = true) : Region (adjacency lang) keys :=
  fun _ inside => ⟨rfl,fun _ e => (closed lang ok inside e).1⟩

local instance : DecidableEq (graph lang).Term := (inferInstance : DecidableEq Key)

def compare (selected : List Key) (a b : Key) :=
  related (S := graph lang) (refinePairs (adjacency lang) (selected.product selected)) a b

theorem compare_iff (ok : certified lang keys = true) (stable : Stable lang env keys)
    {s t : Pattern} {a b : Key} (i : a ∈ keys) (j : b ∈ keys)
    (left : head s = some a) (right : head t = some b) :
    compare lang keys a b = true ↔ (written policy env lang).Bisimilar s t :=
  (decision (adjacency lang) (product _ (region lang ok) (region lang ok))
    (.inr (List.mem_product.mpr ⟨i,j⟩))).trans
      (exact_classes lang env policy ok stable i j left right).symm

#print axioms projection
#print axioms compare_iff

/-- Instantiating a headed operation may copy, discard and bind
payloads. Only its result constructor and arity are needed here. -/
structure Action where
  key : Key → Key
  arguments : ∀ a : Key, {xs : List Pattern // xs.length = a.2} →
    {ys : List Pattern // ys.length = (key a).2}

def Action.apply (f : Action) : Pattern → Pattern
  | .apply op args =>
    let k := (op,args.length)
    .apply (f.key k).1 (f.arguments k ⟨args,rfl⟩).val
  | other => other

theorem Action.head_apply (f : Action) {s : Pattern} {a : Key} (src : head s = some a) :
    head (f.apply s) = some (f.key a) := by
  obtain ⟨op,xs,rfl,rfl⟩ := head_eq src
  simp [Action.apply,head,(f.arguments (op,xs.length) ⟨xs,rfl⟩).property]

def preserves (dest : LanguageDef.Source) (fromKeys toKeys : List Key) (f : Key → Key) :=
  fromKeys.all fun a => fromKeys.all fun b =>
    !(compare lang fromKeys a b) || compare dest toKeys (f a) (f b)

def sample (a : Key) : Pattern :=
  .apply a.1 (List.replicate a.2 (.apply "unit" []))

theorem sample_head (a : Key) : head (sample a) = some a := by
  simp [sample,head]

/-- The finite check is equivalent to carrying every related pair of
terms in the selected region. Both internal readings may vary. -/
theorem preserves_iff {dest : LanguageDef.Source} {values : List Key} (targetEnv : Engine.RelationEnv)
    (targetPolicy : InternalBoundaryPolicy)
    (ok : certified lang keys = true) (stable : Stable lang env keys)
    (valid : certified dest values = true) (fixed : Stable dest targetEnv values)
    (f : Action) (lands : ∀ a ∈ keys, f.key a ∈ values) :
    preserves lang dest keys values f.key = true ↔
      ∀ a ∈ keys, ∀ b ∈ keys, ∀ s t, head s = some a → head t = some b →
        (written policy env lang).Bisimilar s t →
        (written targetPolicy targetEnv dest).Bisimilar (f.apply s) (f.apply t) := by
  simp only [preserves,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · intro test a l b r s t hs ht same
    have src := (compare_iff lang env policy ok stable l r hs ht).mpr same
    have dst := (test a l b r).resolve_left (fun bad => bad src)
    exact (compare_iff dest targetEnv targetPolicy valid fixed (lands a l) (lands b r)
      (f.head_apply hs) (f.head_apply ht)).mp dst
  · intro carry a l b r
    by_cases h : compare lang keys a b = true
    · have src := (compare_iff lang env policy ok stable l r (sample_head a) (sample_head b)).mp h
      have dst := carry a l b r _ _ (sample_head a) (sample_head b) src
      exact .inr ((compare_iff dest targetEnv targetPolicy valid fixed (lands a l) (lands b r)
        (f.head_apply (sample_head a)) (f.head_apply (sample_head b))).mpr dst)
    · exact .inl h

#print axioms preserves_iff

namespace Examples

def unary (f : String) (x : Pattern) := Pattern.apply f [x]
def seed := Pattern.apply "Seed" []
def box (x : Pattern) := unary "Box" (.lambda (some "v") x)
def clause (name a : String) (target : Pattern) : RewriteRule :=
  ⟨name,[("x",.base "Term")],[],unary a (.fvar "x"),target,none⟩

def first := clause "Once" "Start" (unary "Start" (box (.fvar "x")))
def growing : LanguageDef.Source := LanguageDef.Source.ofRows "Growing" [] [] []
  [first,clause "First" "Begin" (unary "Middle" (box (.bvar 0))),
   clause "Second" "Middle" (unary "Begin" (box (box (.fvar "x")))),
   clause "Halt" "Ready" seed,clause "Resume" "Ready" (unary "Start" (.fvar "x"))]

def nodes : List Key := [("Start",1),("Begin",1),("Middle",1),("Ready",1),("Seed",0)]

theorem verified : certified growing nodes = true := by decide +kernel

theorem infinite_family (env : Engine.RelationEnv) (policy : InternalBoundaryPolicy) (x y : Pattern) :
    (written policy env growing).Bisimilar (unary "Start" x) (unary "Begin" y) := by
  apply (compare_iff growing env policy verified (stable_of_free _ _ (by decide +kernel))
    (a := ("Start",1)) (b := ("Begin",1)) (by decide +kernel) (by decide +kernel) rfl rfl).mp
  decide +kernel

theorem extra_exit (env : Engine.RelationEnv) (policy : InternalBoundaryPolicy) (x y : Pattern) :
    ¬ (written policy env growing).Bisimilar (unary "Start" x) (unary "Ready" y) := by
  rw [← compare_iff growing env policy verified (stable_of_free _ _ (by decide +kernel))
    (a := ("Start",1)) (b := ("Ready",1)) (by decide +kernel) (by decide +kernel) rfl rfl]
  decide +kernel

def additional (rhs : Pattern) : LanguageDef.Source :=
  { growing with rewrites := ⟨"Special",[],[],unary "Start" seed,rhs,none⟩ :: growing.rewrites }

theorem inspect : certified (additional seed) nodes = false := by decide +kernel
theorem duplicate : certified (additional (unary "Start" seed)) nodes = true := by decide +kernel

/-- This extra rule moves a body out from under a binder. It can
fire on a closed body but must reject a private variable. In either
case it adds no new edge to the head graph. -/
def extract : RewriteRule :=
  { first with
    name := "Extract"
    left := unary "Start" (box (.fvar "x"))
    right := unary "Start" (.fvar "x") }

def extracting := { growing with rewrites := extract :: growing.rewrites }

theorem selective :
    readsByCapture extract = false ∧ certified extracting nodes = true := by
  decide +kernel

theorem closed_body :
    checkStep .empty extracting (unary "Start" (box seed)) (.rule 0 [("x",seed)] []) =
      some (unary "Start" seed) := by decide +kernel

theorem escaping_body :
    checkStep .empty extracting (unary "Start" (box (.bvar 0))) (.rule 0 [("x",.bvar 0)] []) =
      none := by decide +kernel

theorem selective_family (env : Engine.RelationEnv) (policy : InternalBoundaryPolicy)
    (x y : Pattern) :
    (written policy env extracting).Bisimilar (unary "Start" x) (unary "Begin" y) := by
  apply (compare_iff extracting env policy selective.2 (stable_of_free _ _ (by decide +kernel))
    (a := ("Start",1)) (b := ("Begin",1)) (by decide +kernel) (by decide +kernel) rfl rfl).mp
  decide +kernel

#print axioms closed_body
#print axioms escaping_body
#print axioms selective_family

def payload : Nat → Pattern
  | 0 => seed
  | n+1 => box (payload n)

theorem payload_injective : Function.Injective payload := by
  intro i
  induction i with
  | zero =>
    intro j h
    cases j <;> simp [payload,seed,box,unary] at h ⊢
  | succ i ih =>
    intro j h
    cases j with
    | zero => simp [payload,seed,box,unary] at h
    | succ j =>
      simp [payload,box,unary] at h
      exact congrArg Nat.succ (ih h)

open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVarsList)

theorem payload_closed (i k : Nat) : liftBVars k 1 (payload i) = payload i := by
  induction i generalizing k with
  | zero => rfl
  | succ i ih => simp [payload,box,unary,liftBVars,liftBVarsList,ih]

def state (i : Nat) := unary "Start" (payload i)

theorem grows (env : Engine.RelationEnv) (policy : InternalBoundaryPolicy)
    (select : Nat → Bool) (n : Nat) :
    (executed growing env policy select).Step (state n) (state (n+1)) := by
  have hit : [("x",payload n)] ∈ Inputs.schematic.matchLeft first (state n) := by
    apply (Fixed.included (r := first) (by decide +kernel) _).subset
    rw [matchRule_eq_matchPattern (by decide +kernel)]
    simp [first,clause,unary,state,matchPattern,matchArgs,mergeBindings]
  have built : ruleReduct? first [("x",payload n)] .schematic = some (state (n+1)) := by
    rw [plain_result (r := first) rfl rfl (by decide +kernel)]
    change some (unary "Start" (box (liftBVars 0 1 (payload n)))) = _
    rw [payload_closed]
    rfl
  apply (outgoing_iff select policy env growing _ _).mpr
  have same := (equivalentSetoid env growing).iseqv.refl
  refine ⟨_,_,same _,⟨.rule 0 [("x",payload n)] [],?_⟩,same _⟩
  have atZero : growing.rewrites[0]? = some first := rfl
  cases policy with
  | presentation => exact .rule atZero hit (.nil _) built
  | equational eq => exact .equationalRule atZero hit (.equationalNil _) built
  | presented listing => exact .presentedRule atZero hit (.presentedNil _) built

theorem unbounded (env : Engine.RelationEnv) (policy : InternalBoundaryPolicy)
    (select : Nat → Bool) :
    Function.Injective state ∧ ∀ n,
      (executed growing env policy select).MultiStep (state 0) (state n) := by
  constructor
  · intro i j h
    simp [state,unary] at h
    exact payload_injective h
  · intro n
    induction n with
    | zero => exact .refl _
    | succ n ih => exact PathsModulo.snoc ih (grows env policy select n)

#print axioms unbounded

#print axioms infinite_family
#print axioms extra_exit

end Examples

theorem respects_stable (ok : respects lang keys = true) : Stable lang env keys := by
  intro s t same a inside key
  have eq := ConstructorInvariants.law_transfer ok same
  have hit : observe keys t = some a := by rw [← eq]; simp [observe,key,inside]
  exact (Option.filter_eq_some_iff.mp hit).1

#print axioms respects_stable

end Mettapedia.GSLT.Compilation.Correctness.ConstructorBehavior
