module

public import Mettapedia.Languages.Lean.Spec.FamilyBasis

/-!
# Typing the actual records of a recursor

A stored rule has a position within its own family. Its right side uses
a method position in the whole group. The prefix of earlier families
supplies the difference. Empty families contribute no positions.

The record comparison is exact, including the terms in binder domains
and supplied arguments. The typing derivations use the earlier equations
only. A rule being well typed does not authorize its registration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RecursorReadback

open Revision Block
open Recursors (Policy)
open Revision.Layout (Request Formation data)
open ConstructorStage (Data)
open RecursorApplication (Installed)

variable {d : InductDecl} {j k : Nat} {ty : InductiveType} {c : Constructor}
    {q : Policy} {a : RecRule} {r : Request} {t : Theory} {v : Revision}
    {old : InductDecl → Prop}

def rows (start : Nat) (ts : List InductiveType) : List (Nat × Constructor) :=
  (ts.zipIdx start).flatMap fun (f,i) => f.ctors.map (i,·)

/-- Number of minor premises belonging to earlier families. -/
def offset (d : InductDecl) (j : Nat) := (rows 0 (d.types.take j)).length

theorem offset_first (d : InductDecl) : offset d 0 = 0 := rfl

private theorem bounds {start : Nat} {ts : List InductiveType}
    (mem : (j,c) ∈ rows start ts) : start ≤ j ∧ j < start + ts.length := by
  obtain ⟨⟨f,i⟩,atType,ctor⟩ := List.mem_flatMap.mp mem
  obtain ⟨a,_,eq⟩ := List.mem_map.mp ctor
  cases eq
  obtain ⟨n,here⟩ := List.mem_iff_getElem?.mp atType
  rw [List.getElem?_zipIdx] at here
  obtain ⟨_,hit,same⟩ := Option.map_eq_some_iff.mp here
  obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp hit
  cases same
  omega

private theorem segment (seen : d.types[j]? = some ty) :
    ∃ left right : List (Nat × Constructor),
      d.ctors = left ++ (ty.ctors.map (j,·) ++ right) ∧ left.length = offset d j ∧
      (∀ a ∈ left, a.1 ≠ j) ∧ (∀ a ∈ right, a.1 ≠ j) := by
  obtain ⟨inside,atType⟩ := List.getElem?_eq_some_iff.mp seen
  have size := List.length_take_of_le (Nat.le_of_lt inside)
  have cut := (List.take_append_drop j d.types).symm
  rw [List.drop_eq_getElem_cons inside,atType] at cut
  refine ⟨rows 0 (d.types.take j),rows (j+1) (d.types.drop (j+1)),?_,rfl,?_,?_⟩
  · unfold InductDecl.ctors
    conv => lhs; rw [cut]
    simp only [rows,List.zipIdx_append,List.flatMap_append,List.zipIdx_cons,
      List.flatMap_cons,size,Nat.zero_add]
  · rintro ⟨i,x⟩ m
    have := (bounds m).2
    rw [size,Nat.zero_add] at this
    exact Nat.ne_of_lt this
  · rintro ⟨i,x⟩ m
    exact (Nat.ne_of_lt (bounds m).1).symm

theorem global (seen : d.types[j]? = some ty) (localRow : ty.ctors[k]? = some c) :
    d.ctors[offset d j + k]? = some (j,c) := by
  obtain ⟨left,right,cut,size,_⟩ := segment seen
  have hit := (List.getElem?_eq_some_iff.mp localRow).choose
  rw [cut,← size,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using hit),List.getElem?_map,localRow]
  rfl

private theorem skip {xs : List (Nat × Constructor)} (away : ∀ a ∈ xs, a.1 ≠ j) (n : Nat) :
    ((xs.zipIdx n).filter fun a => decide (a.1.1 = j)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro a m yes
  have hit : a.1 ∈ xs := by
    rw [← List.zipIdx_map_fst n xs]
    exact List.mem_map_of_mem m
  exact away _ hit (of_decide_eq_true yes)

private theorem all (j n : Nat) (cs : List Constructor) :
    (((cs.map (j,·)).zipIdx n).filter fun a => decide (a.1.1 = j)) =
      (cs.map (j,·)).zipIdx n := by
  apply List.filter_eq_self.mpr
  intro a m
  have hit : a.1 ∈ cs.map (j,·) := by
    rw [← List.zipIdx_map_fst n (cs.map (j,·))]
    exact List.mem_map_of_mem m
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hit
  rw [← eq]
  simp

/-- The selected recursor's rule list retains the *global* minor number. -/
theorem ordered (seen : d.types[j]? = some ty) (on : q.computes = true) :
    q.rules d j = (ty.ctors.zipIdx (offset d j)).map fun (x,m) =>
      ⟨x.name,x.fields.length,q.rhs d m x⟩ := by
  obtain ⟨left,right,cut,size,before,after⟩ := segment seen
  rw [Policy.rules,ite_eq_left on,cut,List.zipIdx_append,List.zipIdx_append,
    List.filter_append,List.filter_append,skip before,all,skip after,
    List.nil_append,List.append_nil,Nat.zero_add,size,List.zipIdx_map,List.map_map]
  rfl

theorem local_iff (seen : d.types[j]? = some ty) :
    (q.rules d j)[k]? = some a ↔
      q.computes = true ∧ ∃ c, ty.ctors[k]? = some c ∧
        a = ⟨c.name,c.fields.length,q.rhs d (offset d j + k) c⟩ := by
  cases on : q.computes with
  | false => simp [Policy.rules,on]
  | true =>
    rw [ordered seen on,List.getElem?_map,List.getElem?_zipIdx,Option.map_map,
      Option.map_eq_some_iff]
    simp only [Function.comp_apply,true_and]
    constructor <;> rintro ⟨x,hit,eq⟩ <;> exact ⟨x,hit,eq.symm⟩

/-- Read the supplied computation descriptors, including their terms. -/
def stored : ConstInfo → List RecRule
  | .recInfo _ _ _ _ _ _ _ _ rules _ _ => rules
  | _ => []

/-- The expected type is built from the family's motive applied to
the result indices and the constructor, under the entire field telescope. -/
def expected (q : Policy) (d : InductDecl) (j k : Nat) (c : Constructor) :=
  q.equation d (offset d j + k) j c

/-- Typing a submitted record uses two contexts. Its signature is
formed before the recursors, and its equations may then mention the
recursors. No new computation equation is in either context. -/
structure Typed (before after : Theory) (r : Request) (q : Policy) : Prop where
  header : ∀ ci ∈ r.recs, ci.type.LevelWF ci.uvars ∧
    ∃ level, Derives before ci.uvars r.safety [] ci.type ci.type (.sort level)
  entry : ∀ {j k ci a}, r.recs[j]? = some ci → (stored ci)[k]? = some a →
    ∃ ty c, r.d.types[j]? = some ty ∧ ty.ctors[k]? = some c ∧
      a.ctor = c.name ∧ a.nfields = c.fields.length ∧
      let eq := expected q r.d j k c
      a.rhs = eq.rhs ∧ ci.uvars = eq.uvars ∧
      a.rhs.LevelWF ci.uvars ∧ eq.type.LevelWF ci.uvars ∧
      Derives after ci.uvars r.safety [] eq.lhs eq.lhs eq.type ∧
      Derives after ci.uvars r.safety [] a.rhs a.rhs eq.type

/-- Read the stored rules in the direction opposite to
`Recursors.backed_by_rule`. Selection uses the supplied ordinal. -/
theorem read {before after : Theory}
    (shape : Request.Matches v r)
    (records : r.recs = (List.range r.d.ntypes).map (q.record r.d r.isUnsafe))
    (stage : Data before r) (installed : Installed after r q) : Typed before after r q := by
  refine ⟨RecursorFormation.checked stage shape,?_⟩
  intro j k ci a atRec atRule
  rw [records,List.getElem?_map] at atRec
  obtain ⟨i,atIndex,rfl⟩ := Option.map_eq_some_iff.mp atRec
  have inside := (List.getElem?_eq_some_iff.mp atIndex).choose
  rw [List.length_range] at inside
  obtain rfl := Option.some.inj ((List.getElem?_range inside).symm.trans atIndex)
  have seen := List.getElem?_eq_getElem (show j < r.d.types.length from inside)
  change (q.rules r.d j)[k]? = some a at atRule
  obtain ⟨_,c,here,rfl⟩ := (local_iff seen).mp atRule
  have typed := RecursorEquations.row installed (global seen here)
  exact ⟨_,c,seen,here,rfl,rfl,rfl,rfl,typed.levels.2.1,typed.levels.2.2,typed.left,typed.right⟩

/-- Extend the data-only stage with the submitted signatures alone.
The permissions and safety-policy checks for *admission* are separate. -/
theorem install (closed : EnvClosed t.visible t.equations)
    (active : ∀ ⦃o df⦄, t.registered o df → t.enabled df o)
    (shape : Request.Matches v r)
    (records : r.recs = (List.range r.d.ntypes).map (q.record r.d r.isUnsafe))
    (fresh : ∀ ci ∈ r.records, t.env.lookup ci.name = none)
    (distinct : (r.records.map ConstInfo.name).Nodup)
    (stage : Data (t.append r.base) r) :
    Installed (t.append r.records) r q := by
  have exposed : ∀ ci ∈ r.records, ci.hideProof = ci := by
    intro ci mem
    rcases List.mem_append.mp mem with base|rec
    · exact ConstructorStage.exposed r.isUnsafe ci (d := r.d) (shape.1 ▸ base)
    · rw [records] at rec
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp rec
      rfl
  have bounded : ∀ ci ∈ r.records, ci.type.ClosedN 0 := by
    intro ci mem
    rcases List.mem_append.mp mem with base|rec
    · have h : ci ∈ data r.d r.isUnsafe := shape.1 ▸ base
      exact stage.scope.blockInfos_closed _ _ (ConstructorStage.included h)
    · obtain ⟨_,_,typed⟩ := RecursorFormation.checked stage shape ci rec
      exact (typedJ_closed stage.closed (Γ := []) trivial (typed.forget (fun _ => stage.closed))).1
  have fixed : ∀ ci ∈ r.records, ci.deltaValue? = none := by
    intro ci mem
    rcases List.mem_append.mp mem with base|rec
    · have h : ci ∈ data r.d r.isUnsafe := shape.1 ▸ base
      exact blockInfos_noDelta _ _ ci (ConstructorStage.included h)
    · rw [records] at rec
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp rec
      rfl
  have growth := ConstructorStage.subtheory (cs := r.base)
    (List.sublist_append_left _ _) fresh distinct
  have ready := ConstructorStage.append_closed closed active fresh distinct exposed bounded fixed
  refine ⟨stage.grow growth ready,?_⟩
  intro i hit
  rw [FamilyAssignment.same_view t r.records exposed]
  have present : q.record r.d r.isUnsafe i ∈ r.records :=
    List.mem_append_right _ (by rw [records]; exact List.mem_map_of_mem (List.mem_range.mpr hit))
  exact Env.lookup_foldl_extend_of_mem distinct present

/-- Both policies use the same ordinal calculation and the same two
typing stages. No typing premise refers to a generated recursor or
its right sides. -/
theorem reconstruct (closed : EnvClosed t.visible t.equations)
    (active : ∀ ⦃o df⦄, t.registered o df → t.enabled df o)
    (compared : Request.agrees v r = true)
    (fresh : ∀ ci ∈ r.records, t.env.lookup ci.name = none)
    (distinct : (r.records.map ConstInfo.name).Nodup)
    (formed : Formation v (familyJ t r.safety) old
      (familyJ (t.append (typeInfos r.d r.isUnsafe)) r.safety) r.d r.isUnsafe) :
    ∃ q : Policy, r.recs = (List.range r.d.ntypes).map (q.record r.d r.isUnsafe) ∧
      Typed (t.append r.base) (t.append r.records) r q := by
  have shape := Request.agrees_iff.mp compared
  obtain ⟨q,records⟩ := RecursorFormation.policy shape
  have stage := RecursorFormation.stage closed active shape fresh distinct formed
  exact ⟨q,records,read shape records stage (install closed active shape records fresh distinct stage)⟩

theorem ordinary (closed : EnvClosed t.visible t.equations)
    (active : ∀ ⦃o df⦄, t.registered o df → t.enabled df o)
    (compared : Request.agrees v r = true)
    (fresh : ∀ ci ∈ r.records, t.env.lookup ci.name = none)
    (distinct : (r.records.map ConstInfo.name).Nodup)
    (flat : r.d.norig = r.d.ntypes)
    (formed : Block.WF (familyJ t r.safety) old
      (familyJ (t.append (typeInfos r.d r.isUnsafe)) r.safety) r.d r.isUnsafe) :
    ∃ q : Policy, r.recs = (List.range r.d.ntypes).map (q.record r.d r.isUnsafe) ∧
      Typed (t.append r.base) (t.append r.records) r q :=
  reconstruct closed active compared fresh distinct ((Formation.ordinary v flat).mpr formed)

end Mettapedia.Languages.Lean.Spec.RecursorReadback
