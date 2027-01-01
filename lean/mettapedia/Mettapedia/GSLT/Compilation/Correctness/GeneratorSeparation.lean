module

public import Mettapedia.GSLT.Compilation.Correctness.SeparatingRegions

/-!
# Separating routes by checked observations of constructors

Project a term to its stage and its outer constructor with arity.
A rewrite contributes a possible destination, and an equation contributes
both orientations. A nontrivial context keeps its own outer constructor.
Payloads, including terms under binders, remain in the concrete computation.

Each generator acts on constructor keys. The resulting finite certificate
can cover infinitely many routes and arbitrarily large terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.GeneratorSeparation

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open ConstructorBehavior (Key head match_head successors respects Action)
open SeparatingRegions (Graph Observation May)
open _root_.Relation (ReflTransGen)

def usesKey (a : Key) (r : RewriteRule) :=
  match head r.left with
  | none => false
  | some k => if k = a then (head r.right).isSome else true

def exits (a : Key) (e : Equation) : List Key :=
  match head e.left,head e.right with
  | some l,some r => (if l = a then [r] else []) ++ (if r = a then [l] else [])
  | _,_ => []

def steps (l : LanguageDef.Source) (a : Key) : Option (List Key) :=
  if respects l [] && l.rewrites.all (usesKey a)
    then some (successors l a ++ l.equations.flatMap (exits a))
    else none

variable {l : LanguageDef.Source} {env : Engine.RelationEnv} {policy : InternalBoundaryPolicy}
    {a : Key} {out : List Key} {s t : Pattern}

theorem rewrite (known : steps l a = some out) (src : head s = some a)
    (step : StepWith policy env l s t) : ∃ b ∈ out, head t = some b := by
  unfold steps at known
  split at known
  · rename_i ready
    cases known
    obtain ⟨_,valid⟩ := step
    have fire {r : RewriteRule} {initial final : Match.Bindings} {i : Nat}
        (found : l.rewrites[i]? = some r)
        (hit : initial ∈ Inputs.schematic.matchLeft r s) (built : ruleReduct? r final .schematic = some t) :
        ∃ b ∈ successors l a, head t = some b := by
      have mem := List.mem_of_getElem? found
      have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ready).2 r mem
      cases key : head r.left with
      | none => simp [usesKey,key] at ok
      | some k =>
        obtain rfl := Option.some.inj ((ConstructorBehavior.match_head_at .schematic key hit).symm.trans src)
        simp only [usesKey,key,ite_true] at ok
        obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp ok
        exact ⟨b,(ConstructorBehavior.successor l).mpr ⟨r,mem,key,hb⟩,
          ConstructorBehavior.reduct_head built hb⟩
    have result : ∃ b ∈ successors l a, head t = some b := by
      cases valid with
      | rule found hit _ built => exact fire found hit built
      | equationalRule found hit _ built => exact fire found hit built
      | presentedRule found hit _ built => exact fire found hit built
    obtain ⟨b,h,e⟩ := result
    exact ⟨b,List.mem_append_left _ h,e⟩
  · contradiction

/-- Both directions are required even if just one orientation of an
equation is usable by the matcher. -/
theorem law {e : Equation} (known : steps l a = some out) (mem : e ∈ l.equations)
    (pair : (head s = head e.left ∧ head t = head e.right) ∨
            (head s = head e.right ∧ head t = head e.left))
    (src : head s = some a) : ∃ b ∈ out, head t = some b := by
  unfold steps at known
  split at known
  · rename_i ready
    cases known
    have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).1).2 e mem
    simp only [ConstructorBehavior.compatible,Bool.and_eq_true] at ok
    obtain ⟨i,left⟩ := Option.isSome_iff_exists.mp ok.1.1.2
    obtain ⟨j,right⟩ := Option.isSome_iff_exists.mp ok.1.2
    rcases pair with ⟨hs,ht⟩|⟨hs,ht⟩
    · obtain rfl := Option.some.inj (left.symm.trans (hs.symm.trans src))
      exact ⟨j,List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,mem,by simp [exits,left,right]⟩),ht.trans right⟩
    · obtain rfl := Option.some.inj (right.symm.trans (hs.symm.trans src))
      exact ⟨i,List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,mem,by simp [exits,left,right]⟩),ht.trans left⟩
  · contradiction

variable {I : Type} [DecidableEq I]

structure Arrow (I : Type) where
  src : I
  dst : I
  action : Action

abbrev Cell (I : Type) := I × Key

def view (i : I) (p : Pattern) := (head p).map (i,·)

def graph (langs : I → LanguageDef.Source) (edges : List (Arrow I)) : Graph (Cell I) where
  moves p := (steps (langs p.1) p.2).map fun out => (out.map (p.1,·)).toFinset
  arrows p := some ((edges.filterMap fun f =>
    if f.src = p.1 then some (f.dst,f.action.key p.2) else none).toFinset)

variable (langs : I → LanguageDef.Source) (edges : List (Arrow I)) (i : I)

theorem one (h : StepWith policy env (langs i) s t) :
    May (graph langs edges).moves (view i s) (view i t) := by
  intro k moves src read
  obtain ⟨a,hs,rfl⟩ := Option.map_eq_some_iff.mp src
  obtain ⟨out,ready,rfl⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨b,mem,ht⟩ := rewrite ready hs h
  exact ⟨(i,b),List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,mem,rfl⟩),by simp [view,ht]⟩

theorem equation_trace {T : Setoid Pattern}
    (h : EquationClosure.Edge .schematic env (langs i) T s t ∨
      EquationClosure.Edge .schematic env (langs i) T t s) :
    ReflTransGen (May (graph langs edges).moves) (view i s) (view i t) := by
  by_cases same : head s = head t
  · rw [view,view,same]
  apply ReflTransGen.single
  intro k moves src read
  obtain ⟨a,hs,rfl⟩ := Option.map_eq_some_iff.mp src
  obtain ⟨out,ready,rfl⟩ := Option.map_eq_some_iff.mp read
  change steps (langs i) a = some out at ready
  have ok : respects (langs i) [] = true := by
    unfold steps at ready
    split at ready
    · exact (Bool.and_eq_true_iff.mp ‹(_ && _) = true›).1
    · contradiction
  have result : ∃ b ∈ out, head t = some b := by
    rcases h with fwd|bwd
    · obtain ⟨e,mem,pair⟩ := (ConstructorInvariants.law_heads ok fwd).resolve_left same
      exact law ready mem pair hs
    · obtain ⟨e,mem,pair⟩ := (ConstructorInvariants.law_heads ok bwd).resolve_left (Ne.symm same)
      exact law ready mem (pair.symm.imp And.symm And.symm) hs
  obtain ⟨b,mem,ht⟩ := result
  exact ⟨(i,b),List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,mem,rfl⟩),by simp [view,ht]⟩

theorem equivalent_trace (h : Equivalent env (langs i) s t) :
    ReflTransGen (May (graph langs edges).moves) (view i s) (view i t) := by
  suffices bothWays : ReflTransGen (May (graph langs edges).moves) (view i s) (view i t) ∧
      ReflTransGen (May (graph langs edges).moves) (view i t) (view i s) from bothWays.1
  obtain ⟨n,h⟩ := h
  cases n with
  | zero => change s = t at h; rw [h]; exact ⟨.refl,.refl⟩
  | succ n =>
    change Relation.EqvGen (EquationClosure.Edge .schematic env (langs i)
      (EquationClosure.level .schematic env (langs i) n)) s t at h
    induction h with
    | refl => exact ⟨.refl,.refl⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ x y => exact ⟨x.1.trans y.1,y.2.trans x.2⟩
    | rel _ _ gen => exact ⟨equation_trace langs edges i (.inl gen),equation_trace langs edges i (.inr gen)⟩

theorem path {reading : ScopedContexts.Reading} (h : (ScopedContexts.source env (langs i) reading).closure.Step s t) :
    ReflTransGen (May (graph langs edges).moves) (view i s) (view i t) := by
  obtain ⟨p,stepsTo,finish⟩ := h
  refine ReflTransGen.trans ?_ (equivalent_trace langs edges i finish)
  refine GSLT.MultiStep.rec (S := ScopedContexts.source env (langs i) reading)
    (motive := fun a b _ => ReflTransGen (May (graph langs edges).moves) (view i a) (view i b))
    (fun _ => .refl) ?_ stepsTo
  rintro a b c ⟨x,y,before,step,after⟩ _ ih
  exact ((equivalent_trace langs edges i before).tail (one langs edges i step)).trans
    ((equivalent_trace langs edges i after).trans ih)

theorem carry {f : Arrow I} (given : f ∈ edges) (p : Pattern) :
    May (graph langs edges).arrows (view f.src p) (view f.dst (f.action.apply p)) := by
  intro key out atP read
  obtain ⟨a,headP,rfl⟩ := Option.map_eq_some_iff.mp atP
  cases read
  refine ⟨(f.dst,f.action.key a),List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨f,given,?_⟩),?_⟩
  · simp
  · simp [view,f.action.head_apply headP]

#print axioms path
#print axioms carry

open _root_.CategoryTheory IndexedOperational.OperationalColimits

variable {J : Type} [SmallCategory J] (D : FilteredExecution.Diagram J) (tag : J → I)

/-- A finite family of presentations can describe many objects of
the index category. A generator has to realize its action on terms. -/
def presented : MorphismProperty J :=
  fun i j f => ∃ op ∈ edges, op.src = tag i ∧ op.dst = tag j ∧
    ∀ x : Pattern, (D.arrow f).mapTerm x = op.action.apply x

def reading (same : ∀ j, (D.stage j).language = langs (tag j)) :
    Observation D.system (presented edges D tag) (graph langs edges) where
  view j p := view (tag j) p
  moves := by
    intro k s t h
    change (ScopedContexts.source (D.stage k).provider (D.stage k).language
      (D.stage k).reading).closure.Step s t at h
    rw [same k] at h
    exact path langs edges (tag k) h
  arrows := by
    rintro a b f ⟨op,given,src,dst,act⟩ p
    change ReflTransGen _ (view (tag a) p) (view (tag b) ((D.arrow f).mapTerm p))
    have mapped := carry langs edges given p
    rw [src,dst] at mapped
    exact .single ((congrArg (fun y : Pattern =>
      May (graph langs edges).arrows (view (tag a) p) (view (tag b) y)) (act p)).mpr mapped)

theorem excludes [IsFilteredOrEmpty J] (same : ∀ j, (D.stage j).language = langs (tag j))
    (generates : ∀ {i j : J} (f : i ⟶ j), (presented edges D tag).multiplicativeClosure f)
    {i j : J} {x y : Cell I} {p q : Finset (Cell I)}
    (left : view (tag i) s = some x) (right : view (tag j) t = some y)
    (ok : (graph langs edges).check x y p q = true) :
    ¬ (theory D.system).MultiStep (D.atStage i s) (D.atStage j t) :=
  (reading langs edges D tag same).excludes generates (i := i) (j := j) (a := s) (b := t) left right ok

#print axioms excludes

namespace Examples

open ScopedPremiseCorrespondence.Controls (atom)
open FilteredExecution.Examples (early late growing later_answer)

def language : Bool → LanguageDef.Source
  | false => early.language
  | true => late.language

def index : Nat → Bool
  | 0 => false
  | _+1 => true

def unchanged : Action where
  key := id
  arguments _ args := args

theorem unchanged_apply (x : Pattern) : unchanged.apply x = x := by cases x <;> rfl

def links : List (Arrow Bool) :=
  [⟨false,false,unchanged⟩,⟨false,true,unchanged⟩,⟨true,true,unchanged⟩]

theorem grows {i j : ℕ} (f : i ⟶ j) :
    (presented links growing index).multiplicativeClosure f := by
  refine .of _ ⟨⟨index i,index j,unchanged⟩,?_,rfl,rfl,fun x => (unchanged_apply x).symm⟩
  have bound := leOfHom f
  cases i <;> cases j <;> first | omega | simp [index,links]

def source : Cell Bool := (true,"Done",0)
def goal : Cell Bool := (false,"Ask",0)

theorem finds : ((graph language links).propose source goal 2).isSome = true := by decide +kernel

theorem no_return :
    ¬ (theory growing.system).MultiStep (growing.atStage 1 (atom "Done")) (growing.atStage 0 (atom "Ask")) := by
  obtain ⟨⟨p,q⟩,found⟩ := Option.isSome_iff_exists.mp finds
  exact excludes language links growing index (fun i => by cases i <;> rfl)
    grows (i := 1) (j := 0) (s := atom "Done") (t := atom "Ask")
    (x := source) (y := goal) rfl rfl ((graph language links).replay found)

#print axioms finds
#print axioms no_return

/-- The first stage alone admits the exclusion. At the second stage
the transported source can step to the transported target. No checked
pair over the generators can hide that witness. -/
theorem cannot_hide (p q : Finset (Cell Bool)) :
    (graph language links).check (false,"Ask",0) (false,"Done",0) p q = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact excludes language links growing index (fun i => by cases i <;> rfl)
    grows (i := 0) (j := 0) (s := atom "Ask") (t := atom "Done")
    (x := (false,"Ask",0)) (y := (false,"Done",0)) rfl rfl ok
    (later_answer (fun _ _ => true)).2

theorem refuses (n : Nat) :
    (graph language links).propose (false,"Ask",0) (false,"Done",0) n = none := by
  simp [Graph.propose,cannot_hide]

#print axioms refuses

end Examples

section Routes

open SeparatingRegions (Contains stays)

/-- A route transports one concrete term. Accumulated payloads may
contain binders of unbounded depth. -/
inductive Route (edges : List (Arrow I)) : I → Pattern → I → Pattern → Prop
  | start {j p} : Route edges j p j p
  | append {j p q} {op : Arrow I} : Route edges j p op.src q → op ∈ edges →
      Route edges j p op.dst (op.action.apply q)

theorem carried {zone : Finset (Cell I)} (ok : SeparatingRegions.closed (graph langs edges).arrows zone = true)
    {j k : I} (r : Route edges j s k t) (start : Contains zone (view j s)) :
    Contains zone (view k t) := by
  induction r with
  | start => exact start
  | append _ link ih => exact stays ok (.single (carry langs edges link _)) ih

/-- This conclusion does not need a colimit or even filteredness.
The receiver fixes the generators, then any two paths through them
can be used, in any stage reachable on both sides. -/
theorem excludes_compiled {j k : I} {x y : Cell I} {p q : Finset (Cell I)}
    {u v : Pattern} (left : view i s = some x) (right : view j t = some y)
    (ok : (graph langs edges).check x y p q = true)
    (first : Route edges i s k u) (second : Route edges j t k v)
    (provider : Engine.RelationEnv) (read : ScopedContexts.Reading) (select : Nat → Bool) :
    let lib := ScopedContexts.compile provider (langs k)
    ¬ ReflTransGen (ScopedContexts.move read select lib) u v := by
  intro lib run
  obtain ⟨start,goal,apart,localMoves,forward,images⟩ := Graph.split ok
  have inside := carried langs edges forward first ⟨x,start,left⟩
  have target := carried langs edges images second ⟨y,goal,right⟩
  have concrete := (ScopedContexts.run_iff provider (langs k) read select u v).mp run
  obtain ⟨a,inP,ha⟩ := stays localMoves (path langs edges k (reading := read) (env := provider) concrete) inside
  obtain ⟨b,inQ,hb⟩ := target
  obtain rfl := Option.some.inj (ha.symm.trans hb)
  exact Finset.disjoint_left.mp apart inP inQ

#print axioms excludes_compiled

end Routes

namespace Examples

open ConstructorBehavior.Examples (growing seed state unary box)
open ConstructorInvariants.Examples (crossing)

/-- One change of language inserts a binder on the Start payload.
It can be used again on its own result. -/
def wrap : Action where
  key := id
  arguments a xs :=
    ⟨xs.val.map (if a.1 = "Start" then box else id),by rw [List.length_map,xs.property]; rfl⟩

def loop : List (Arrow Unit) := [⟨(),(),wrap⟩]

theorem arbitrarily_long (n : Nat) : Route loop () (state 0) () (state n) := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    exact .append (op := ⟨(),(),wrap⟩) ih (by simp [loop])

def loopGraph := graph (fun _ => growing) loop
def firstKey : Cell Unit := ((),"Start",1)
def otherKey : Cell Unit := ((),"Ready",1)

theorem certificate : loopGraph.check firstKey otherKey {firstKey} {otherKey} = true := by
  decide +kernel

theorem no_exit (n : Nat) (provider : Engine.RelationEnv)
    (read : ScopedContexts.Reading) (select : Nat → Bool) :
    let lib := ScopedContexts.compile provider growing
    ¬ ReflTransGen (ScopedContexts.move read select lib) (state n) (unary "Ready" seed) :=
  excludes_compiled (fun _ => growing) loop () (j := ()) (t := unary "Ready" seed)
    (x := firstKey) (y := otherKey) rfl rfl certificate (arbitrarily_long n) .start provider read select

theorem blocked_by_alias :
    (graph (fun _ => crossing) loop).check firstKey otherKey {firstKey} {otherKey} = false := by
  decide +kernel

#print axioms arbitrarily_long
#print axioms no_exit
#print axioms blocked_by_alias

end Examples

end Mettapedia.GSLT.Compilation.Correctness.GeneratorSeparation
