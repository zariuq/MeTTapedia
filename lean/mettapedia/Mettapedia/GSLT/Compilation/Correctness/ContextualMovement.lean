module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualServices
public import Mettapedia.GSLT.Compilation.Correctness.IndCompiler
public import Mettapedia.GSLT.Control.DeclaredFrames

/-!
# Context permissions in the dependent movement compiler

A pure congruence licenses a position. It is not a root contraction.
The position determines one additional inference with one premise.
When the hole crosses a binder that premise is in the extended context,
including the weakened hypotheses. The two surrounding applications
must agree away from the licensed field.

A step-backed judgment requires the step obtained by projecting its
arguments. A membership test requires a particular occurrence. Ordinary
rules, paths and these permissions use the same local rule reader.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.Control
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RewriteRule)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource.MovementTelescopes
open DependentJudgments
open Motion (Theory Query Endpoint)
open Motion.Consequences (Fact)
open RuleExecution (Presents)

def contractions (s : Selection) : Selection where
  parts := s.parts
  sites := s.sites.filter fun r => (position r).isNone
  target := s.target
  distinct := s.distinct.sublist ((List.filter_sublist ..).map _)

def positions (s : Selection) :=
  s.sites.filterMap fun r => (position r).map (r.origin,·)

theorem split_source (s : Selection) (r : Site) (h : r ∈ s.sites) :
    (r ∈ (contractions s).sites ∧ position r = none) ∨
      ∃ p, (r.origin,p) ∈ positions s ∧ position r = some p := by
  cases e : position r with
  | none => exact .inl ⟨List.mem_filter.mpr ⟨h,by simp [e]⟩,rfl⟩
  | some p => exact .inr ⟨p,List.mem_filterMap.mpr ⟨r,h,by simp [e]⟩,rfl⟩

theorem origin (s : Selection) {o : Origin} {p : Port}
    (used : (o,p) ∈ positions s) :
    ∃ r ∈ s.sites, r.origin = o ∧ position r = some p := by
  obtain ⟨r,mem,hit⟩ := List.mem_filterMap.mp used
  obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨same,rfl⟩ := Prod.mk.inj eq
  exact ⟨r,mem,same,hv⟩

variable {n : Nat}

def arguments : Term n → List (Term n) → List (Term n)
  | .app f x, xs => arguments f (x :: xs)
  | _, xs => xs

/-- Recover source-order operands, including after a field permutation.
Reapplication to the actual constructor checks its identity and arity. -/
def unpack (i : ConstructorNames.Interpretation) (t : Term n) :
    Option (Assignment i.before.arity n) := do
  let ys ← vector i.after.arity (arguments t [])
  let xs : Assignment i.before.arity n := fun j => ys (i.change.slots j)
  guard (ConstructorNames.apply i xs = t)
  return xs

theorem unpack_head (i : ConstructorNames.Interpretation) (t : Term n)
    (xs : Assignment i.before.arity n) (ok : unpack i t = some xs) :
    ConstructorNames.apply i xs = t := by
  unfold unpack at ok
  obtain ⟨ys,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,checked,val⟩ := Option.bind_eq_some_iff.mp eq
  cases val
  simpa [guard] using checked

/-- Open a group only as far as the declaration directs, in left-to-right
telescope order. A disagreement of binder domains invalidates the lift. -/
def under {ds : Signature} : Nat → {n : Nat} → Context n → List (Call ds n) →
    Endpoint n → Endpoint n → Option (Motion.Sequent ds)
  | 0,n,Γ,hs,x,y => some ⟨n,Γ,hs,.step x y⟩
  | k+1,_,Γ,hs,x,y =>
    match x.type, x.value, y.type, y.value with
    | .pi a b,.lam u,.pi a' b',.lam v =>
      if a = a' then
        under k (Γ.snoc a) (hs.map (Call.atSub (fun i => .var (wk i)))) ⟨b,u⟩ ⟨b',v⟩
      else none
    | _,_,_,_ => none

theorem under_depth {ds : Signature} (k : Nat) (Γ : Context n) (hs : List (Call ds n))
    (x y : Endpoint n) {q : Motion.Sequent ds} (ok : under k Γ hs x y = some q) :
    q.depth = n + k ∧ q.assumptions.length = hs.length := by
  induction k generalizing n with
  | zero => simp [under] at ok; subst q; simp
  | succ k ih =>
    rw [under] at ok
    split at ok
    · split at ok
      · obtain ⟨depth,count⟩ := ih _ _ _ _ ok
        exact ⟨by omega,by simpa using count⟩
      · contradiction
    · contradiction

/-- The source declaration fixes the width of the field. The spelling
and slot are read at that site, before any subsequent reordering. -/
def Port.field (p : Port) (e : Entry) (site : Site) :
    Option (Σ i : ConstructorNames.Interpretation, Fin i.before.arity) := do
  let visible ← e.atPosition (some site.afterObjects)
  let i ← ConstructorNames.lookup visible.view .operation p.head
  guard (i.before.arity = p.arity)
  let state ← e.positions.states[site.afterObjects]?
  let row ← state.find? fun v => v.label == p.head && v.kind == .operation
  let arg ← row.active.operation.arguments[p.slot]?
  guard (arg.locals.length = p.width)
  if h : p.slot < i.before.arity then
    return ⟨i,Fin.rev ⟨p.slot,h⟩⟩
  else none

/-- In the receiving representation the slot can have moved. -/
def Port.address (p : Port) (e : Entry) (site : Site) : Option Nat := do
  let ⟨i,j⟩ ← p.field e site
  return (i.change.slots j).rev.val

/-- Both endpoint types are obtained by substituting the actual tuple
into the declaration. Later fields may mention earlier ones. -/
def Port.child (p : Port) (T : Theory) (site : Site) (q : Query T) : Option (Query T) := do
  let (x,y,law) ← match q.goal with
    | .step x y => some (x,y,false)
    | .equation t u v => some (⟨t,u⟩,⟨t,v⟩,true)
    | _ => none
  let ⟨i,j⟩ ← p.field T.entry site
  let left ← unpack i x.value
  let right ← unpack i y.value
  guard ((forward left).eraseIdx p.slot = (forward right).eraseIdx p.slot)
  let t := i.before.arguments.lookup j
  let sub ← under p.width q.context q.assumptions
    ⟨subst left t,left j⟩ ⟨subst right t,right j⟩
  if !law then return sub
  let .step u v := sub.goal | none
  guard (u.type = v.type)
  return { sub with goal := .equation u.type u.value v.value }

/-- Raw collections and declared bare carriers expose their members at
the same level. Wrapped carriers first expose the collection as a field. -/
def collectionFields (T : Theory) (x : Term n) :
    Option (Option String × Mettapedia.OSLF.MeTTaIL.Syntax.CollType × Term n × List (Term n)) := do
  if let some (k,t,xs) := ConstructorNames.unfoldCollLit x then
    return (none,k,t,xs)
  let .app _ members := x | none
  let (k,t,xs) ← ConstructorNames.unfoldCollLit members
  let f ← (Motion.Display.declared T).findSome? fun r => do
    let [.simple _ (.collection kind _)] := r.bareParams | none
    guard (k = kind ∧ readHead T.entry r.label [members] = some x)
    return r.label
  return (some f,k,t,xs)

/-- Replacing a vector member fixes its position. A bag keeps each
other occurrence and a set may identify two members. -/
def collectionReplacement {α : Type} [DecidableEq α] (k : Mettapedia.OSLF.MeTTaIL.Syntax.CollType)
    (i j : Nat) (xs ys : List α) (y : α) : Bool :=
  let changed := xs.set i y
  match k with
  | .vec => decide (j = i ∧ changed = ys)
  | .hashBag => decide (changed.Perm ys)
  | .hashSet => decide (changed.eraseDups.Perm ys.eraseDups)

/-- The two occurrences are independent choices. After a map identifies
members of a set there can be a new earlier match. A derivation using the
original right-hand member must still be available. The program enumerates
all pairs, retaining the right position with its subequation. -/
def collectionArgument (T : Theory) (atField : Nat) (q : Query T) :
    Option (Nat × Query T) := do
  let .equation _ u v := q.goal | none
  let (f,k,a,xs) ← collectionFields T u
  let (g,l,b,ys) ← collectionFields T v
  guard (f = g ∧ k = l ∧ a = b)
  let x ← xs[atField.unpair.1]?
  let y ← ys[atField.unpair.2]?
  guard (collectionReplacement k atField.unpair.1 atField.unpair.2 xs ys y)
  return (atField.unpair.2,{q with goal := .equation a x y})

/-- Constructor congruence is a permission for equations. Its field
comes from the constructor declaration even when that position has no
rule allowing a directed reduction. Resolve the actual field permutation
before opening the binders over its two arguments. -/
def equationColumn (T : Theory) (atField : Nat) (q : Query T) : Option (Nat × Query T) := do
  let .equation ty u v := q.goal | none
  if let .pi a b := ty then
    if let .lam x := u then
      if let .lam y := v then
        guard (atField == 0)
        return (0,⟨_,q.context.snoc a,q.assumptions.map Call.weaken,.equation b x y⟩)
  T.entry.view.findSome? fun i => do
    guard (i.source.available)
    let left ← unpack i u
    let right ← unpack i v
    let j ← (List.finRange i.before.arity).find? fun pos => (i.change.slots pos).rev.val == atField
    let active ← T.entry.symbols.find? fun s => s.label == i.source.label && s.kind == i.source.kind
    let field ← active.active.operation.arguments[j.rev.val]?
    let width := field.locals.length
    guard ((forward left).eraseIdx j.rev.val = (forward right).eraseIdx j.rev.val)
    let t := i.before.arguments.lookup j
    let sub ← under width q.context q.assumptions
      ⟨subst left t,left j⟩ ⟨subst right t,right j⟩
    let .step a b := sub.goal | none
    guard (a.type = b.type)
    return (width,{sub with goal := .equation a.type a.value b.value})

/-- Constructor arguments and collection members give distinct
equational contexts. A typed argument is still an argument of the
constructor when a change of vocabulary exposes its members. Only
constructor declarations supply argument types. Neither kind of
equality licenses a directed reduction. -/
def equationContext (T : Theory) (k : Nat) (q : Query T) : Option (Nat × Query T) :=
  match q.goal with
  | .equation .. =>
      if k % 2 = 0 then equationColumn T (k / 2) q
      else (collectionArgument T (k / 2) q).map fun z => (0,z.2)
  | _ => none

/-- The arithmetic used by the search gives all and only the
two kinds of congruence, including every pair of occurrences. -/
theorem equationContext_iff {T : Theory} {q r : Query T} {w : Nat} :
    (∃ i, equationContext T i q = some (w,r)) ↔
      (∃ i, equationColumn T i q = some (w,r)) ∨
      (∃ i j, collectionArgument T i q = some (j,r) ∧ w = 0) := by
  obtain ⟨n,Γ,hs,g⟩ := q
  cases g <;> try solve | simp [equationContext,equationColumn,collectionArgument]
  constructor
  · rintro ⟨i,hit⟩
    simp only [equationContext] at hit
    split at hit
    · exact .inl ⟨_,hit⟩
    · obtain ⟨⟨j,s⟩,ok,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      exact .inr ⟨_,_,ok,rfl⟩
  · rintro (⟨i,h⟩ | ⟨i,j,h,rfl⟩)
    · exact ⟨2*i,by simp [equationContext,h]⟩
    · have half : (2*i+1) / 2 = i := by omega
      exact ⟨2*i+1,by simp [equationContext,half,h]⟩

open Mettapedia.Computability (Rules)

/-- Source positions stay in the original site list, including positions
taken by ordinary contractions. The service table belongs to the stage. -/
structure Program where
  source : Selection
  root : Theory
  selected : root.source = contractions source
  services : List Service

def compile (s : Selection) (services : List Service) (advice : Motion.Advice) :
    ModuleSource.LbnfDecode.Decode Program := do
  match checked : Motion.compile (contractions s) advice with
  | .error msg => throw msg
  | .ok T => return ⟨s,T,by
      unfold Motion.compile at checked
      split at checked
      · contradiction
      repeat' first | contradiction | split at checked
      cases checked
      rfl,services⟩

namespace Program

variable (P : Program)

abbrev Claim := Fact P.root
abbrev Key := Nat ⊕ Nat

def child (k : Key) (x : Query P.root) : Option (Query P.root) :=
  match k with
  | .inl j => do
    let site ← P.source.sites[j]?
    let port ← position site
    port.child P.root site x
  | .inr j => do
    let service ← P.services[j]?
    service.child P.root x

theorem at_position {i : Nat} {x y : Query P.root} (ok : P.child (.inl i) x = some y) :
    ∃ r p, P.source.sites[i]? = some r ∧ position r = some p ∧
      (r.origin,p) ∈ positions P.source ∧ r ∉ P.root.source.sites ∧
      p.child P.root r x = some y := by
  obtain ⟨r,site,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p,perm,step⟩ := Option.bind_eq_some_iff.mp rest
  refine ⟨r,p,site,perm,List.mem_filterMap.mpr ⟨r,List.mem_of_getElem? site,by simp [perm]⟩,?_,step⟩
  rw [P.selected]
  simp [contractions,perm]

/-- A permission at a typed sequent can be used between two chains
of equations. The middle always needs the indicated child proof.
The two chains may live at different endpoint sorts. -/
abbrev Lift := Key × P.Claim × List P.Claim × P.Claim × List P.Claim

/-- Literal paths join firings at the same written endpoints. In the
native language a conversion also witnesses a path with no firing. -/
inductive Paths where
  | literal
  | modulo
  deriving DecidableEq

/-- A structural computation changes the presentation of a typed
instance. It cannot provide an action on its own. Its sole premise
is a proof in the same context at the same observation. -/
abbrev Use := P.Lift ⊕ (P.Claim ⊕ (Nat × Nat × List P.Claim)) ⊕ ((Nat ⊕ Nat) × P.Claim)

def premises : P.Use → List P.Claim
  | .inl (_,_,before,inner,after) => before ++ inner :: after
  | .inr (.inl (.inl law)) => [law]
  | .inr (.inl (.inr (_,_,proofs))) => proofs
  | .inr (.inr (_,original)) => [original]

def permits (x : P.Claim) (use : P.Lift) : Bool :=
  let (k,center,before,inner,after) := use
  let cite := fun xs : List P.Claim => xs.map fun z => (z.val,false)
  decide (P.child k center.val = some inner.val) &&
    if before.isEmpty && after.isEmpty then decide (x = center)
    else PathConversion.aligned Motion.observe x.val ⟨cite before,center.val,cite after⟩

def allows (mode : Paths) (x : P.Claim) : P.Use → Bool
  | .inl use => P.permits x use
  | .inr (.inr (.inl fuel,original)) =>
    mode == .modulo && Motion.Display.agrees P.root fuel original.val x.val
  | .inr (.inr (.inr i,inner)) =>
    mode == .modulo && (equationContext P.root i x.val).any (fun child => decide (child.2 = inner.val))
  | .inr (.inl (.inr (provider,i,proofs))) =>
    P.services[provider]?.any fun s => s.supports P.root x.val i (proofs.map Subtype.val)
  | .inr (.inl (.inl law)) =>
    match Motion.observe x.val, Motion.observe law.val with
    | .path s t, .equation a b => decide (mode = .modulo ∧ s = a ∧ t = b)
    | _,_ => false

abbrev grants := P.allows .modulo

/-- The two positions name the service and its occurrence. A member
needs no extra proof. A presented tuple needs each field conversion. -/
theorem provider_iff (mode : Paths) (x : P.Claim) (provider i : Nat) (ps : List P.Claim) :
    P.allows mode x (.inr (.inl (.inr (provider,i,ps)))) ↔
      ∃ s, P.services[provider]? = some s ∧ s.supports P.root x.val i (ps.map Subtype.val) := by
  simp [allows,Option.any_eq_true]

theorem conversion_iff (mode : Paths) (x law : P.Claim) :
    P.allows mode x (.inr (.inl (.inl law))) ↔ mode = .modulo ∧ ∃ a b,
      Motion.observe x.val = .path a b ∧ Motion.observe law.val = .equation a b := by
  constructor
  · intro ok
    rw [allows] at ok
    split at ok
    · obtain ⟨m,rfl,rfl⟩ := of_decide_eq_true ok
      exact ⟨m,_,_,by assumption,by assumption⟩
    · contradiction
  · rintro ⟨rfl,a,b,seen,proof⟩
    rw [allows,seen,proof]
    exact decide_eq_true ⟨rfl,rfl,rfl⟩

theorem congruence_iff (mode : Paths) (x y : P.Claim) (i : Nat) :
    P.allows mode x (.inr (.inr (.inr i,y))) ↔
      mode = .modulo ∧ ∃ width, equationContext P.root i x.val = some (width,y.val) := by
  simp only [allows,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true,decide_eq_true_eq]
  exact and_congr_right (fun _ =>
    ⟨fun ⟨⟨w,z⟩,seen,eq⟩ => ⟨w,by simpa only [← show z = y.val from eq] using seen⟩,
     fun ⟨w,seen⟩ => ⟨_,seen,rfl⟩⟩)

theorem central {x y z : P.Claim} {k : Key} {before after : List P.Claim}
    (allowed : P.permits x (k,z,before,y,after)) : P.child k z.val = some y.val := by
  simp only [permits,Bool.and_eq_true,decide_eq_true_eq] at allowed
  exact allowed.1

abbrev withPaths (mode : Paths) : InferenceTheory where
  Judgment := P.Claim
  rule x ps := (Motion.Consequences.system P.root).rule x ps ∨
    ∃ use, P.allows mode x use ∧ ps = P.premises use

abbrev system := P.withPaths .modulo
abbrev Label := Movement.Label P.root ⊕ P.Use

def read : Rules P.Claim P.Label
  | x, .inl l => Movement.read P.root x l
  | x, .inr use => if P.grants x use then some (P.premises use) else none

theorem presents : Presents P.system P.read := by
  intro x ps
  constructor
  · rintro (ordinary | ⟨use,ok,rfl⟩)
    · obtain ⟨l,h⟩ := (Movement.presents P.root x ps).mp ordinary
      exact ⟨.inl l,h⟩
    · exact ⟨.inr use,by simp [read,ok]⟩
  · rintro ⟨l,ok⟩
    rcases l with l | use
    · exact .inl ((Movement.presents P.root x ps).mpr ⟨l,ok⟩)
    · rw [read] at ok
      split at ok
      · exact .inr ⟨use,by assumption,(Option.some.inj ok).symm⟩
      · contradiction

/-- Enumerate every finite pair of equation chains as well as the
central permission and its child, using the existing typed claims. -/
def code : Code P.system where
  Label := P.Label
  claims := Movement.claims P.root
  labels :=
    let c := Movement.claims P.root
    let num := Mettapedia.Computability.PrefixEnumeration.Enumeration.encodable Nat
    (Movement.code P.root).labels.sum
      ((Mettapedia.Computability.PrefixEnumeration.Enumeration.encodable Key).product
        (c.product (c.lists.product (c.product c.lists))) |>.sum
          ((c.sum (num.product (num.product c.lists))).sum ((num.sum num).product c)))
  read := P.read
  presents := P.presents

/-- An interpretation extends precisely when every added rule has
a derivation under the images of its premises. -/
theorem extends_iff (mode : Paths) (S : InferenceTheory.{0}) (f : P.Claim → S.Judgment) :
    (∃ h : (P.withPaths mode) ⟶ S, h.map = f) ↔
      (∃ h : Motion.Consequences.system P.root ⟶ S, h.map = f) ∧
        ∀ x use, P.allows mode x use → S.Derives (· ∈ (P.premises use).map f) (f x) := by
  rw [RuleExecution.generators (P.withPaths mode) S,
    RuleExecution.generators (Motion.Consequences.system P.root) S]
  constructor
  · intro test
    exact ⟨fun x ps old => test x ps (.inl old),
      fun x use licensed => test x _ (.inr ⟨use,licensed,rfl⟩)⟩
  · rintro ⟨base,extra⟩ x ps (old | ⟨use,h,rfl⟩)
    · exact base x ps old
    · exact extra x use h

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
universe u

theorem executes {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G) (hs : List P.Claim) (x : P.Claim) :
    (∃ lines, RuleExecution.accepts P.system P.read hs x lines) ↔
      RuleExecution.proves P.system X a prior hs x :=
  RuleExecution.certificate _ X a prior _ P.presents hs x

end Program

#print axioms split_source
#print axioms unpack_head
#print axioms under_depth
#print axioms Program.provider_iff
#print axioms Program.at_position
#print axioms Program.central
#print axioms Program.conversion_iff
#print axioms Program.presents
#print axioms Program.code
#print axioms Program.extends_iff
#print axioms Program.executes

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
