module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedEventImages
public import Mettapedia.GSLT.Compilation.Correctness.DerivedOpenAsk

/-!
# Ordered interpretation of open collection patterns

Each field of the parent is instantiated by an arbitrary term. The
first and second terms can be equal, open and nested under further
binders. A plan chooses a rule for every occurrence, including the
proof of the step premise, directly from the original tree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings.Images

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open AuthoredStages AuthoredStages.Derived
open AuthoredStages.Derived.Ordered (Call Plan Linked accepts accepts_iff schematic children ordered)
open Substitution (liftBVars liftBVars_zero)

def plan (k : CollType) (v : View) := Plan.templates (v.images k) id

def ret (t : Pattern) := Pattern.apply "Return" [t]
def returns (t : Pattern) := Witness.rule 3 [("x",t)] []
def give : RewriteRule := ⟨"Give",[("x",.base "T")],[],ret (.fvar "x"),.fvar "x",none⟩
def body : BindingField.Schema := ⟨"Body","Box",[("S",.base "T"),("U",.base "T")],6⟩

theorem sites (k : CollType) :
    (language k).rewrites[body.index]? = some body.written ∧
    (language k).rewrites[3]? = some give := by
  cases k <;> decide +kernel

def leaf (t : Pattern) : Call := ⟨0,ret t,returns t,t⟩
def pack (k : CollType) (x y : Pattern) := Pattern.collection k [x,y] none
def select (x y : Pattern) : Bindings := [("y",y),("x",x)]
def receive (x y t : Pattern) : Bindings := [("x",x),("y",y),("t",t)]
def child (x y t : Pattern) :=
  Witness.premiseStep (returns t) t (select x y) (receive x y t)
def ask (k : CollType) (x y : Pattern) : Call :=
  ⟨1,.apply "Call" [pack k x y],.rule 4 [("t",pack k x y)] [child x y (pack k x y)],done⟩
def nested (nm : Option String) (a : Call) : Call :=
  ⟨0,body.wrap a.start nm,body.proof a.start a.finish a.proof,body.wrap a.finish⟩

private theorem read_rule {L : LanguageDef.Source} {s t : Pattern} {i d : Nat} {r : RewriteRule}
    {bs z : Bindings} {ws : List Witness} {cs : List Call}
    (found : L.rewrites[i]? = some r)
    (start : bs ∈ schematic.matchLeft r s)
    (calls : ordered (schematic.start r) bs r.premises ws = some (cs,z))
    (endAt : ruleReduct? r z .schematic = some t) :
    (Call.mk d s (.rule i bs ws) t).read L = some cs := by
  simp [Call.read,children,found,start,calls,endAt,guard]

private theorem read_step {fr : Frame} {bs z ms : Bindings} {p : Premise}
    {s t u v : Pattern} {w : Witness} {d : Nat}
    (ends : stepEndpoints p = some (s,t))
    (depth : schematic.level fr p = d)
    (request : schematic.request? fr bs d s z = some u)
    (matched : ms ∈ schematic.outputs fr d t v (schematic.enter? bs s z))
    (resolved : schematic.resolve? bs s ms z = some z) :
    Ordered.extract fr bs p (.premiseStep w v ms z) = some (⟨d,u,w,v⟩,z) := by
  simp only [Ordered.extract,ends,depth,request,matched,resolved,guard,Option.bind_eq_bind,
    Option.bind_some,ite_true,Option.pure_def]

theorem leaf_read (k : CollType) (t : Pattern) : (leaf t).read (language k) = some [] := by
  refine read_rule (z := [("x",t)]) (sites k).2 ?_ rfl ?_
  · change [("x",t)] ∈ [[("x",liftBVars 0 0 t)]]
    rw [liftBVars_zero]
    exact List.mem_singleton_self _
  · change some (liftBVars 0 0 t) = some t
    rw [liftBVars_zero]

theorem request (k : CollType) (x y : Pattern) :
    Ordered.extract (frame k) [("t",pack k x y)] (condition k) (child x y (pack k x y)) =
      some (leaf (pack k x y),receive x y (pack k x y)) := by
  refine read_step (s := requestPattern) (t := output k) rfl rfl ?_ ?_ ?_
  · change some (ret (liftBVars 0 0 (pack k x y))) = _
    rw [liftBVars_zero]
  · have one : select x y = select (liftBVars 0 0 x) (liftBVars 0 0 y) := by
      rw [liftBVars_zero,liftBVars_zero]
    rw [one]
    cases k <;> exact List.mem_cons_self
  · rfl

theorem ask_read (k : CollType) (x y : Pattern) :
    (ask k x y).read (language k) = some [leaf (pack k x y)] := by
  refine read_rule (z := receive x y (pack k x y)) (declared k) ?_ ?_ rfl
  · change [("t",pack k x y)] ∈ [[("t",liftBVars 0 0 (pack k x y))]]
    rw [liftBVars_zero]
    exact List.mem_singleton_self _
  · change ordered (frame k) [("t",pack k x y)] [condition k] [child x y (pack k x y)] = _
    rw [ordered,request]
    rfl

theorem nested_read (k : CollType) (nm : Option String) (a : Call) (depth : a.depth = 1) :
    (nested nm a).read (language k) = some [a] := by
  have head : BindingField.initial a.start ∈ schematic.matchLeft body.written
      (body.wrap a.start nm) := by rw [body.head]; exact List.mem_singleton_self _
  refine read_rule (sites k).1 head ?_ (body.reduct a.start a.finish)
  have read : Ordered.extract body.frame (BindingField.initial a.start) BindingField.condition
      (BindingField.answer a.start a.finish a.proof) =
      some (a,BindingField.final a.start a.finish) := by
    obtain ⟨d,x,w,y⟩ := a
    change d = 1 at depth
    subst d
    exact read_step (s := .fvar "S") (t := .fvar "U") rfl body.depth (body.request _ _)
      (by rw [body.matched];exact List.mem_singleton_self _) (BindingField.Schema.resolved _ _)
  change ordered body.frame (BindingField.initial a.start) [BindingField.condition]
    [BindingField.answer a.start a.finish a.proof] = _
  rw [ordered,read]
  rfl

theorem sent (k : CollType) (v : View) (x y : Pattern) :
    let f := plan k v
    f.send (ask k x y) = ask k (f.term x) (f.term y) ∧
    f.send (leaf (pack k x y)) = leaf (pack k (f.term x) (f.term y)) := by
  cases v <;> exact ⟨rfl,rfl⟩

theorem send_nested (k : CollType) (v : View) (nm : Option String) (a : Call) :
    (plan k v).send (nested nm a) = nested nm ((plan k v).send a) := by
  cases v <;> rfl

theorem inner (k : CollType) (v : View) (t : Pattern) :
    Linked (plan k v) (language k) (language k) (leaf t) := by
  refine .rule (leaf_read k t) ?_ (fun _ h => nomatch h)
  have same : (plan k v).send (leaf t) = leaf ((plan k v).term t) := by cases v <;> rfl
  rw [same,leaf_read]
  rfl

theorem parent (k : CollType) (v : View) (x y : Pattern) :
    Linked (plan k v) (language k) (language k) (ask k x y) ∧
      ((plan k v).send (ask k x y)).claim.Holds .empty (language k) := by
  let slot := fun t : Pattern × Pattern => leaf (pack k t.1 t.2)
  let rootAt := fun t : Pattern × Pattern => ask k t.1 t.2
  have seen (t : Pattern × Pattern) :
      ((plan k v).send (rootAt t)).read (language k) =
        some (([slot].map (· t)).map (plan k v).send) := by
    simp only [rootAt,slot,List.map_cons,List.map_nil,(sent k v t.1 t.2).1,
      (sent k v t.1 t.2).2,ask_read]
  obtain ⟨_,yes,holds⟩ := Ordered.specialize .empty .empty (plan k v) rootAt [slot] seen (x,y)
    (ask_read k x y) (by intro i; match i with | ⟨0,_⟩ => exact inner k v _)
  exact ⟨accepts_iff.mp yes,holds⟩

theorem all_terms (k : CollType) (v : View) (nm : Option String) (x y : Pattern) :
    accepts (plan k v) (language k) (language k) (nested nm (ask k x y)) := by
  apply accepts_iff.mpr
  refine .rule (nested_read k nm _ rfl) ?_ ?_
  · rw [send_nested,nested_read _ _ _ rfl,List.map_singleton]
  · intro c mem
    rw [List.mem_singleton.mp mem]
    exact (parent k v x y).1

#print axioms parent
#print axioms all_terms

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings.Images
