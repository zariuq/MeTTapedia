module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecordProjection

/-!
# Constructor domains from a prepared source row

The source constructors and the already specialized constructors of
the copies live in one ordered sequence. Reading a constructor by its
two ordinals recovers the complete written domain telescope. Comparing
that telescope before peeling detects a changed annotation even when
the application of the container still has the same erased type.

This observation covers written products. A binder available only
after reduction requires an additional argument about that reduction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record

def unpack : Nat → Term → Option (List Term × Term)
  | 0,t => some ([],t)
  | n+1,.forallE _ A t => do
    let (xs,b) ← unpack n t
    return (A :: xs,b)
  | _+1,_ => none

theorem unpacked {n : Nat} {t b : Term} {xs : List Term}
    (seen : unpack n t = some (xs,b)) :
    Expr.peelForall n t.erase = some (xs.map Term.erase,b.erase) ∧
    Term.openBody n t = some b := by
  induction n generalizing t xs with
  | zero => cases seen; exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases t <;> try contradiction
    case forallE binder A t =>
      obtain ⟨⟨ys,u⟩,taken,answer⟩ := Option.bind_eq_some_iff.mp seen
      cases answer
      obtain ⟨peeled,body⟩ := ih taken
      exact ⟨by rw [Term.erase,Expr.peelForall,peeled]; rfl,body⟩

def rowAt (b : Batch) (j i n : Nat) : Option (List Term × Term) := do
  let row ← b.scripts[j]?
  let t ← row.row.ctors[i]?
  if t.nfields = n then unpack n (← row.bodies[i]?) else none

variable {input : Input} {E : Env} {src : InductDecl} {fuel : Nat} {b : Batch}
    {j i n : Nat} {xs : List Term} {r : Term}

theorem from_input (prepared : Prepared input E src fuel b)
    (read : rowAt b j i n = some (xs,r)) :
    ∃ row t x, b.scripts[j]? = some row ∧ row.row.ctors[i]? = some t ∧
      row.bodies[i]? = some x ∧ t.nfields = n ∧ x.erase = t.body ∧
      Expr.peelForall n t.body = some (xs.map Term.erase,r.erase) ∧
      Term.openBody n x = some r := by
  obtain ⟨row,present,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨t,slot,answer⟩ := Option.bind_eq_some_iff.mp rest
  split at answer
  · rename_i count
    obtain ⟨x,term,shown⟩ := Option.bind_eq_some_iff.mp answer
    obtain ⟨body,opened⟩ := unpacked shown
    have same := congrArg (fun ys => ys[i]?) (prepared.bodies (List.mem_of_getElem? present))
    simp only [List.getElem?_map,term,slot,Option.map_some,Option.some.injEq] at same
    exact ⟨row,t,x,present,slot,term,count,same,by rw [← same,body],opened⟩
  · contradiction

/-- Position in a constructor list belongs to the family. Temporary
constructor names of the private expansion need not be public names. -/
def fromRows (b : Batch) (d : InductDecl) (a : Sites) :=
  d.types.zipIdx.all fun (t,j) =>
    t.ctors.zipIdx.all fun (c,i) =>
      (rowAt b j i c.fields.length).any fun pair =>
        decide (pair.1.map Term.alpha = (a.fields j c.name).map Term.alpha)

theorem fromRows_sound {d : InductDecl} {a : Sites} (ok : fromRows b d a)
    {t : InductiveType} {c : Constructor} (family : d.types[j]? = some t)
    (member : t.ctors[i]? = some c) :
    ∃ xs body, rowAt b j i c.fields.length = some (xs,body) ∧
      xs.map Term.alpha = (a.fields j c.name).map Term.alpha := by
  have found := List.all_eq_true.mp ok (t,j) (List.mk_mem_zipIdx_iff_getElem?.mpr family)
  have read := List.all_eq_true.mp found (c,i) (List.mk_mem_zipIdx_iff_getElem?.mpr member)
  simp only [Option.any_eq_true,decide_eq_true_eq] at read
  obtain ⟨⟨xs,body⟩,available,same⟩ := read
  exact ⟨xs,body,available,same⟩

end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record
