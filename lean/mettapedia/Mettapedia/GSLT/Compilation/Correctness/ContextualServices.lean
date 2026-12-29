module

public import Mettapedia.GSLT.Compilation.Correctness.Binding.FormationDepth
public import Mettapedia.GSLT.Compilation.Correctness.CollectionComputation
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementRules
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.PartialSubstitution

/-!
# Typed relations supplied to contextual rules

A step provider assembles two endpoints from disjoint groups of ports.
A membership provider cites a particular occurrence of a value. Both
check their full sort vector after substitution into the declaration.
Computed judgments instead obtain their observation from the declaration.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open DependentJudgments
open Motion (Theory Query Endpoint)

variable {n : Nat}

/-- A direct endpoint projects one field. An operation endpoint builds
a term from its ports in declaration order. -/
structure PortProjection where
  type : Term 0
  head : Option String
  slots : List Nat
  deriving DecidableEq

def PortProjection.valid (p : PortProjection) (e : Entry) (types : List (Term 0)) : Bool :=
  match p.head with
  | none => decide (p.slots.mapM (types[·]?) = some [p.type])
  | some label => Id.run do
    let some i := ConstructorNames.lookup e.view .operation label | return false
    unless i.source.available do return false
    let some args := p.slots.mapM (types[·]?) | return false
    return decide (i.before.result = liftClosed p.type ∧
      forward i.before.arguments.lookup = args.map liftClosed)

def PortProjection.apply (p : PortProjection) (e : Entry) (xs : List (Term n)) :
    Option (Endpoint n) := do
  let fields ← p.slots.mapM (xs[·]?)
  let body ← match p.head with
    | none => match fields with
      | [x] => some x
      | _ => none
    | some label => readHead e label fields
  return ⟨liftClosed p.type,body⟩

inductive ServiceTypes where
  | projected (types : List (Term 0)) (source target : PortProjection)
  | members (kind : CollType) (element : Term 0)
  | table (types : List (Term 0)) (rows : List (List (Term 0)))
  | declared
  deriving DecidableEq

structure Service where
  name : String
  types : ServiceTypes
  deriving DecidableEq

namespace Service

def ofDeclaration (d : Declaration) : Option Service :=
  if d.header.observation = .ordinary then none else some ⟨d.header.name,.declared⟩

def key (s : Service) : String × Option (List (Term 0)) :=
  (s.name,match s.types with
  | .declared => none
  | .projected ts .. | .table ts _ => some ts
  | .members k a => some [ConstructorNames.collTy k a,a])

/-- An open index may specialize in several ways. Check all closed
positions now and compare the entire instantiated telescope at use. -/
def compatible (d : Declaration) (ts : List (Term 0)) : Bool :=
  d.header.observation == .ordinary && ts.length == d.count &&
    ((forward d.telescope.lookup).zip ts).all fun (v,t) =>
      decide (v.support ≠ ∅ ∨ v = liftClosed t)

def fields (ts xs : List (Term 0)) : List Check :=
  (ts.zip xs).map fun (t,x) => .field .nil x t

def wellTyped (e : Entry) (ts xs : List (Term 0)) : Bool :=
  let qs := fields ts xs
  xs.length == ts.length && (propose e (Motion.allowanceFor e qs) qs).isSome

theorem row_formed {e : Entry} {ts xs : List (Term 0)} (ok : wellTyped e ts xs) :
    xs.length = ts.length ∧ Valid e (fields ts xs) := by
  obtain ⟨len,cert⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨h,seen⟩ := Option.isSome_iff_exists.mp cert
  exact ⟨eq_of_beq len,proposed e _ _ seen⟩

def valid (s : Service) (e : Entry) (d : Declaration) : Bool :=
  match s.types with
  | .declared => d.header.observation != .ordinary &&
      !d.header.inputs.isEmpty && d.header.outputs.length == 1
  | .members k a => compatible d [ConstructorNames.collTy k a,a]
  | .table ts rows => compatible d ts && rows.all (wellTyped e ts)
  | .projected ts x y =>
    compatible d ts && decide ((x.slots ++ y.slots).Perm (List.range ts.length)) &&
      x.valid e ts && y.valid e ts

theorem ports {name : String} {e : Entry} {d : Declaration} {ts : List (Term 0)}
    {x y : PortProjection} (ok : valid ⟨name,.projected ts x y⟩ e d) :
    (x.slots ++ y.slots).Nodup ∧ (∀ j, j ∈ x.slots ++ y.slots ↔ j < ts.length) ∧
      x.valid e ts ∧ y.valid e ts := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have perm := ok.1.1.2
  exact ⟨perm.nodup_iff.mpr List.nodup_range,fun _ => perm.mem_iff.trans List.mem_range,ok.1.2,ok.2⟩

def actualTypes {ds : Signature} (c : Call ds n) : List (Term n) :=
  forward fun i => subst c.values ((ds.get c.index).telescope.lookup i)

def matchesCall {ds : Signature} (c : Call ds n) (ts : List (Term 0)) : Bool :=
  (ds.get c.index).header.observation == .ordinary && decide (actualTypes c = ts.map liftClosed)

/-- Test an occurrence after opening any applied collection slots.
Sets identify repeated values. Bags and vectors preserve multiplicity. -/
def memberAt (k : CollType) (a : Term n) (xs : List (Term n)) (pos : Nat) : Bool :=
  match xs with
  | [whole,y] =>
    (ConstructorNames.unfoldCollLit (Motion.applySlots whole)).any fun v =>
      decide (v.1 = k ∧ v.2.1 = a ∧
        (PremiseValues.Classes.equality.visits k v.2.2)[pos]? = some y)
  | _ => false

theorem memberAt_iff (k : CollType) (a : Term n) (xs : List (Term n)) (pos : Nat) :
    memberAt k a xs pos ↔ ∃ whole y items, xs = [whole,y] ∧
      ConstructorNames.unfoldCollLit (Motion.applySlots whole) = some (k,a,items) ∧
      (PremiseValues.Classes.equality.visits k items)[pos]? = some y := by
  match xs with
  | [] | [_] | _::_::_::_ => simp [memberAt]
  | [whole,y] =>
    simp only [memberAt,Option.any_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨k',a',items⟩,seen,rfl,rfl,selected⟩
      exact ⟨_,_,_,rfl,seen,selected⟩
    · rintro ⟨w,z,items,e,seen,selected⟩
      cases e
      exact ⟨_,seen,rfl,rfl,selected⟩

def picks (s : Service) (T : Theory) (q : Query T) (pos : Nat) : Bool :=
  match s.types,q.goal with
  | .members k a,.judgment c =>
    (T.judgments.get c.index).header.name == s.name &&
      matchesCall c [ConstructorNames.collTy k a,a] &&
      memberAt k (liftClosed a) (forward c.values) pos
  | _,_ => false

/-- An external row has a fixed signature. Each argument must be
converted at its own sort. The resulting dependent judgment, which
may become well formed only after conversion, is checked separately. -/
def conversions (T : Theory) (q : Query T) (types row : List (Term 0))
    (result : List (Term q.depth)) : List (Query T) :=
  (types.zip (row.zip result)).map fun (ty,x,y) =>
    ⟨_,q.context,q.assumptions,.equation (liftClosed ty) (liftClosed x) y⟩

def supports (s : Service) (T : Theory) (q : Query T) (pos : Nat)
    (ps : List (Query T)) : Bool :=
  match s.types,q.goal with
  | .table types rows,.judgment c =>
    (T.judgments.get c.index).header.name == s.name && matchesCall c types &&
      rows[pos]?.any fun row =>
        decide (row.length = types.length ∧ ps = conversions T q types row (forward c.values))
  | _,_ => ps.isEmpty && s.picks T q pos

theorem supports_table {T : Theory} (name : String) (ts : List (Term 0))
    (rows : List (List (Term 0))) (Γ : Context n) (hs : List (Call T.judgments n))
    (c : Call T.judgments n) (i : Nat) (ps : List (Query T)) :
    let q : Query T := ⟨n,Γ,hs,.judgment c⟩
    supports ⟨name,.table ts rows⟩ T q i ps ↔
      (T.judgments.get c.index).header.name = name ∧ matchesCall c ts ∧
        ∃ row, rows[i]? = some row ∧ row.length = ts.length ∧
          ps = conversions T q ts row (forward c.values) := by
  simp [supports,Option.any_eq_true,and_assoc]

theorem supported_row {T : Theory} {name : String} {ts : List (Term 0)}
    {rows : List (List (Term 0))} {Γ : Context n} {hs : List (Call T.judgments n)}
    {c : Call T.judgments n} {i : Nat} {ps : List (Query T)} {d : Declaration}
    (registered : valid ⟨name,.table ts rows⟩ T.entry d)
    (used : supports ⟨name,.table ts rows⟩ T ⟨n,Γ,hs,.judgment c⟩ i ps) :
    ∃ row, rows[i]? = some row ∧ Valid T.entry (fields ts row) ∧
      ps = conversions T ⟨n,Γ,hs,.judgment c⟩ ts row (forward c.values) ∧ ps.length = ts.length := by
  obtain ⟨_,portsOk,tuple,atRow,len,rfl⟩ := (supports_table ..).mp used
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp registered).2 tuple (List.mem_of_getElem? atRow)
  have size := congrArg List.length (of_decide_eq_true (Bool.and_eq_true_iff.mp portsOk).2)
  simp only [actualTypes,forward,List.length_ofFn,List.length_map] at size
  exact ⟨tuple,atRow,(row_formed good).2,rfl,by simp [conversions,len,forward,size,-List.get_eq_getElem]⟩

/-- The slot number is in source order. The dependent telescope uses
de Bruijn order, so lookup has to reverse this index once. -/
def endpoint {ds : Signature} (c : Call ds n) (k : Nat) : Option (Endpoint n) :=
  if h : k < (ds.get c.index).count then
    let i := Fin.rev ⟨k,h⟩
    some ⟨subst c.values ((ds.get c.index).telescope.lookup i), c.values i⟩
  else none

def observation {ds : Signature} (c : Call ds n) : Option (Motion.Goal ds n) := do
  let count := (ds.get c.index).header.inputs.length
  let l ← endpoint c (count-1)
  let r ← endpoint c count
  match (ds.get c.index).header.observation with
  | .ordinary => none
  | .step => return .step l r
  | .path => return .path l r
  | .equation =>
    guard (l.type = r.type)
    return .equation l.type l.value r.value

theorem observation_iff {ds : Signature} (c : Call ds n) (goal : Motion.Goal ds n) :
    observation c = some goal ↔ ∃ l r, endpoint c ((ds.get c.index).header.inputs.length-1) = some l ∧
      endpoint c (ds.get c.index).header.inputs.length = some r ∧
      (((ds.get c.index).header.observation = .step ∧ goal = .step l r) ∨
       ((ds.get c.index).header.observation = .path ∧ goal = .path l r) ∨
       ((ds.get c.index).header.observation = .equation ∧ l.type = r.type ∧
        goal = .equation l.type l.value r.value)) := by
  cases l : endpoint c ((ds.get c.index).header.inputs.length-1) <;>
    cases r : endpoint c (ds.get c.index).header.inputs.length <;>
    cases op : (ds.get c.index).header.observation <;>
    simp [observation,l,r,op,guard,eq_comm,-List.get_eq_getElem]
  split <;> simp_all [eq_comm]

def child (s : Service) (T : Theory) (q : Query T) : Option (Query T) := do
  let .judgment c := q.goal | none
  let h := (T.judgments.get c.index).header
  guard (h.name = s.name)
  let goal ← match s.types with
    | .projected ts x y => do
      guard (matchesCall c ts)
      pure (Motion.Goal.step (← x.apply T.entry (forward c.values)) (← y.apply T.entry (forward c.values)))
    | .members .. | .table .. => none
    | .declared => do
      guard (!h.inputs.isEmpty ∧ h.outputs.length = 1)
      observation c
  return ⟨_,q.context,q.assumptions,goal⟩

#print axioms supports_table
#print axioms supported_row
#print axioms ports
#print axioms observation_iff
#print axioms memberAt_iff

end Service
end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
