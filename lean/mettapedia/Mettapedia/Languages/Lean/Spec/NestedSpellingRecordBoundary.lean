module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecordOrigin
public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecordBinders
public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecordControls
import all Init.Meta.Defs
import all Init.Data.Repr

/-!
# Local edits to a public signature or equation

Consider replacing just the signature or one right side of the
written recursor. Here every constructor domain used by the examples
also comes from the prepared source, including the specialized rows.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record

theorem Plan.stale_at {p q : Plan} (same : p.block = q.block)
    (left : p.policy.computes) (right : q.policy.computes)
    (changed : ∀ m j c, (p.rhs m j c).alpha ≠ (q.rhs m j c).alpha)
    (risk : Bool) (j i : Nat) (inside : i < (p.publicAt risk j).rules.length) :
    ∃ clause, (q.publicAt risk j).rules[i]? = some clause ∧
      check (p.publicAt risk j) (edit (p.publicAt risk j) i inside clause.rhs) = false := by
  let items := p.block.ctors.zipIdx.filter fun x => decide (x.1.1 = j)
  let emit (r : Plan) (row : (Nat × Constructor) × Nat) : Clause Term :=
    ⟨row.1.2.name,row.1.2.fields.length,r.rhs row.2 row.1.1 row.1.2⟩
  have xs : (p.publicAt risk j).rules = items.map (emit p) := by
    change p.rules j = _
    rw [Plan.rules,ite_eq_left left]
  have ys : (q.publicAt risk j).rules = items.map (emit q) := by
    change q.rules j = _
    rw [Plan.rules,ite_eq_left right,← same]
  have fits : i < items.length := by simpa [xs] using inside
  have here : (p.publicAt risk j).rules[i] = emit p items[i] := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem inside,xs,List.getElem?_map,List.getElem?_eq_getElem fits]
    rfl
  refine ⟨emit q items[i],?_,Bool.eq_false_iff.mpr ?_⟩
  · rw [ys,List.getElem?_map,List.getElem?_eq_getElem fits]
    rfl
  · intro yes
    have equality := (edit_rhs _ _ _ _).mp yes
    rw [here] at equality
    exact changed _ _ _ equality

namespace Series

theorem source_fields (v : Revision) (f : Form) :
    fromRows (exampleAt v f).2.1 (model v f).block (model v f).sites := by
  cases v <;> cases f <;> decide +kernel

theorem extracted (v : Revision) (f : Form) {j i : Nat} {t : InductiveType} {c : Constructor}
    (which : (model v f).block.types[j]? = some t) (slot : t.ctors[i]? = some c) :
    let b := (exampleAt v f).2.1
    ∃ (row : Script) (ct : Telescope) (raw : Term) (ds : List Term) (result : Term),
      b.scripts[j]? = some row ∧ row.row.ctors[i]? = some ct ∧ row.bodies[i]? = some raw ∧
      ct.nfields = c.fields.length ∧ raw.erase = ct.body ∧
      Expr.peelForall c.fields.length ct.body = some (ds.map Term.erase,result.erase) ∧
      Term.openBody c.fields.length raw = some result ∧
      ds.map Term.alpha = ((model v f).sites.fields j c.name).map Term.alpha := by
  obtain ⟨ds,result,observed,agree⟩ := fromRows_sound (source_fields v f) which slot
  have details' := details_ok (show details v f =
      some ((exampleAt v f).1,(exampleAt v f).2.1,(exampleAt v f).2.2)
      from (Option.some_get (present v f)).symm)
  obtain ⟨row,ct,raw,atRow,atSlot,found,count,erase,peeled,opened⟩ :=
    from_input (prepared details'.2.1) observed
  exact ⟨row,ct,raw,ds,result,atRow,atSlot,found,count,erase,peeled,opened,agree⟩

theorem current_features (f : Form) :
    Features.Declared (model .v438 f).block [flags,flags] :=
  Features.decideBlock_iff.mp (by cases f <;> decide +kernel)

theorem enabled (v : Revision) (f : Form) : (model v f).policy.computes := by
  cases v <;> rfl

theorem one_right_side (v : Revision) (risk : Bool) (j i : Nat)
    (inside : i < ((model v .plain).publicAt risk j).rules.length) :
    ∃ clause, ((model v .metadata).publicAt risk j).rules[i]? = some clause ∧
      check ((model v .plain).publicAt risk j)
        (edit ((model v .plain).publicAt risk j) i inside clause.rhs) = false :=
  Plan.stale_at (same_block v .metadata) (enabled v .plain) (enabled v .metadata)
    (stale v).2 risk j i inside

theorem one_signature (v : Revision) (risk : Bool) (j : Nat) :
    check ((model v .plain).publicAt risk j)
      { (model v .plain).publicAt risk j with signature := (model v .metadata).signature j } =
        false := by
  apply Bool.eq_false_iff.mpr
  intro granted
  have yes := (edit_signature ((model v .plain).publicAt risk j)
    ((model v .metadata).signature j)).mp granted
  exact marked v (Plan.saved_of_front (admitted v .plain).2 (admitted v .metadata).2
    (same_block v .metadata) (copy v) (Plan.signature_front (i := j) (k := j)
      (admitted v .plain).2 (admitted v .metadata).2 (same_block v .metadata) yes))

end Series
end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record
