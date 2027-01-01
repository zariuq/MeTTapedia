module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPortMatching

/-!
# Exact impact of local reconstruction

Only the extension returned by a query matcher may change. The
proof, the requested, actual and shown tuples, all candidate terms,
all final assignments and the selected formation sites survive.
Consequently later maps recompute exactly the same extension in
either a direct or a two-stage application.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Fields

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open TypedConversion (Query Passage Columns Conversion)
open TypedConversion renaming Tree → Receipt
open TypedOccurrences (Sites)
open Receipts (index)
open ConversionReads (Ports)

open Converting (Request Ready)

variable {I J R : Type} {L K : LanguageDef.Source} {idx : I → Nat}

mutual
theorem retains : ∀ (w : Receipt I) {t : Receipt I},
    rematch L idx w = some t → forget t = forget w
  | .rule ..,_,ok => by
    simp only [rematch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨r,_,ts,hit,rfl⟩ := ok
    rw [forget,forget,retainsList _ hit]
  | .fresh ..,_,ok | .query ..,_,ok | .call ..,_,ok | .each ..,_,ok => by cases ok

theorem retainsOne : ∀ (w : Receipt I) {s : Frame} {bs : Bindings} {p : Premise} {t : Receipt I},
    guardAt L idx s bs p w = some t → forget t = forget w
  | .rule ..,_,_,_,_,ok => by cases ok
  | .fresh ..,_,_,_,_,ok => by cases ok;rfl
  | .query ..,_,_,p,_,ok => by
    cases p <;> try cases ok
    simp only [guardAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,_,_,_,rfl⟩ := ok
    rfl
  | .call ..,_,_,_,_,ok => by
    simp only [guardAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,hit,rfl⟩ := ok
    rw [forget,forget,retains _ hit]
  | .each ws,s,bs,p,_,ok => by
    cases p <;> try cases ok
    case forAll col x body =>
      cases h : bs.lookup col with
      | none => simp [guardAt,h] at ok
      | some a =>
        cases a <;> simp only [guardAt,h,Option.bind_eq_bind,Option.bind_some] at ok
        case collection k xs tail =>
          cases tail <;> simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
          · obtain ⟨_,hit,rfl⟩ := ok
            rw [forget,forget,retainsGroup ws hit]
          · contradiction
        all_goals contradiction

theorem retainsGroup : ∀ (ws : List (Receipt I)) {s : Frame} {bs : Bindings} {x : String}
    {p : Premise} {ts : List Pattern} {us : List (Receipt I)},
    grouped L idx s bs x p ts ws = some us → forgetList us = forgetList ws
  | [],_,_,_,_,ts,_,ok => by cases ts <;> cases ok;rfl
  | _ :: _,_,_,_,_,[],_,ok => by cases ok
  | _ :: _,_,_,_,_,_ :: _,_,ok => by
    simp only [grouped,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,head,_,tail,rfl⟩ := ok
    rw [forgetList,forgetList,retainsOne _ head,retainsGroup _ tail]

theorem retainsList : ∀ (ws : List (Receipt I)) {s : Frame} {bs : Bindings}
    {ps : List Premise} {us : List (Receipt I)},
    align L idx s bs ps ws = some us → forgetList us = forgetList ws
  | [],_,_,ps,_,ok => by cases ps <;> cases ok;rfl
  | _ :: _,_,_,[],_,ok => by cases ok
  | _ :: _,_,_,_ :: _,_,ok => by
    simp only [align,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,head,_,tail,rfl⟩ := ok
    rw [forgetList,forgetList,retainsOne _ head,retainsList _ tail]
end

variable (f : Action)
mutual
theorem fixed : ∀ (w : Receipt I),
    (forget w).witness idx = w.witness idx ∧ (forget w).ports = w.ports ∧
    f.approved (forget w) = f.approved w
  | .rule _ _ ws => by
    simp only [forget,Receipt.witness,Receipt.ports,Action.approved,Action.queries]
    obtain ⟨x,y,z⟩ := fixedList ws
    rw [x,y,z]
    simp
  | .fresh .. | .query .. => ⟨rfl,rfl,rfl⟩
  | .call _ w .. => by
    obtain ⟨a,b,c⟩ := fixed w
    simp only [forget,Receipt.witness,Receipt.ports,a,b]
    simp only [true_and]
    exact c
  | .each ws => by
    obtain ⟨a,b,c⟩ := fixedList ws
    simp only [forget,Receipt.witness,Receipt.ports,Action.approved,Action.queries,a,b,c]
    simp

theorem fixedList : ∀ (ws : List (Receipt I)),
    Receipt.witnesses idx (forgetList ws) = Receipt.witnesses idx ws ∧
    Receipt.obligations (forgetList ws) = Receipt.obligations ws ∧
    (Action.queryList (forgetList ws)).all f.checks = (Action.queryList ws).all f.checks
  | [] => ⟨rfl,rfl,rfl⟩
  | w :: ws => by
    obtain ⟨a,b,c⟩ := fixed w
    obtain ⟨x,y,z⟩ := fixedList ws
    unfold Action.approved at c
    simp [forgetList,Receipt.witnesses,Receipt.obligations,Action.queryList,a,b,c,x,y,z]
end

theorem reuse {w t : Receipt I} (hit : rematch L idx w = some t)
    (position : J → Nat) (site : I → J) :
    rematch K position (f.tree site t) = rematch K position (f.tree site w) := by
  rw [← unchanged K position (f.tree site t),natural,retains _ hit,← natural,unchanged]

#print axioms retains
#print axioms fixed
#print axioms reuse

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Fields
