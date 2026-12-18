module

public import Mettapedia.Languages.Lean.Spec.NestedAdmission
public import Mettapedia.Languages.Lean.Spec.NestedSource
public import Mettapedia.TypeTheory.IndexedPolynomialBekic
public import Mettapedia.TypeTheory.IndexedPolynomialEquivalence

/-!
# Recursive positions in computed nested declarations

Record each type's index count, the result index count of every constructor,
and the recursive target, binder count and index count at every field.
A data field retains its place. Restoring a nested declaration preserves
this information even when it changes the expressions and names.

The polynomial reading below handles direct recursive fields in ordinary
unindexed datatypes with fixed parameters. Other telescopes require a
meaning for the data, binders and indices. The reader declines them.
A successful reading records all constructor and field positions in order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Polynomial

open Lean4Lean
open Mettapedia.TypeTheory
open IndexedPolynomial

abbrev Port := Option (Nat × Nat × Nat)
abbrev Branch := Nat × List Port
abbrev FamilyShape := Nat × List Branch

def port (f : Field) : Port :=
  match f.kind with
  | .nonrecursive => none
  | .recursive xs j targets => some (xs.length,j,targets.length)

def branch (c : Constructor) : Branch := (c.ret.length,c.fields.map port)

def familyShape (t : InductiveType) : FamilyShape := (t.indices.length,t.ctors.map branch)

def profile (d : InductDecl) : List FamilyShape := d.types.map familyShape

theorem port_restore (p : Expansion) (i : Nat) (f : Field) :
    port (restoreField p i f) = port f := by
  simp only [port,restoreField]
  cases f.kind <;> simp

theorem branch_restore (p : Expansion) (i : Nat) (c : Constructor) :
    branch (restoreCtor p i c) = branch c := by
  simp only [branch,restoreCtor,List.length_map,Prod.mk.injEq,true_and]
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [port_restore]

theorem family_restore (p : Expansion) (i : Nat) (t : InductiveType) :
    familyShape (restoreType p i t) = familyShape t := by
  simp [familyShape,restoreType,List.map_map,Function.comp_def,branch_restore]

theorem profile_restore (p : Expansion) :
    profile (restore p) = profile p.auxiliary := by
  apply List.ext_getElem
  · simp [profile]
  · intro j hj hj'
    simp [profile,restore,family_restore]

/-- Constructor order, then field order, at each family. -/
abbrev Diagram (K : Type) := K → List (List K)

variable {K : Type} {n : Nat}

def signature (g : Diagram K) : IndexedPolynomial Unit (fun _ => K) where
  Shape _ k := Fin (g k).length
  Position {_ k} shape := Fin ((g k).get shape).length
  next {_ k} shape pos := ((g k).get shape).get pos

/- The order on the rows may differ from the semantic index order.
The same numbering is used for every incoming and outgoing reference. -/
variable (e : K ≃ Fin n)

def wire (k : K) : Port := some (0,(e k).val,0)

def unwire : Port → Option K
  | some (0,j,0) => if h : j < n then some (e.symm ⟨j,h⟩) else none
  | _ => none

def encodeBranch (xs : List K) : Branch := (0,xs.map (wire e))
def encodeRow (r : List (List K)) : FamilyShape := (0,r.map (encodeBranch e))
def encode (g : Diagram K) : List FamilyShape :=
  List.ofFn fun i => encodeRow e (g (e.symm i))

def decodeBranch : Branch → Option (List K)
  | (0,fs) => fs.mapM (unwire e)
  | _ => none

def decodeRow : FamilyShape → Option (List (List K))
  | (0,cs) => cs.mapM (decodeBranch e)
  | _ => none

def decode (data : List FamilyShape) : Option (Diagram K) := do
  let rs ← data.mapM (decodeRow e)
  if h : rs.length = n then return fun k => rs.get (Fin.cast h.symm (e k))
  else none

def read (d : InductDecl) := decode e (profile d)

private theorem list_iff {X Y : Type} (f : X → Option Y) (g : Y → X)
    (inv : ∀ x y, f x = some y ↔ x = g y) (xs : List X) (ys : List Y) :
    xs.mapM f = some ys ↔ xs = ys.map g := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys <;>
      simp [List.mapM_cons, Option.bind_eq_some_iff, inv, ih]

theorem unwire_iff (x : Port) (k : K) :
    unwire e x = some k ↔ x = wire e k := by
  constructor
  · intro h
    match x with
    | some (0,j,0) =>
      rw [unwire] at h
      split at h
      · cases h
        simp [wire]
      · contradiction
    | none | some (_+1,_,_) | some (0,_,_+1) => cases h
  · rintro rfl
    simp [wire,unwire]

theorem decodeBranch_iff (b : Branch) (xs : List K) :
    decodeBranch e b = some xs ↔ b = encodeBranch e xs := by
  obtain ⟨_ | n,fs⟩ := b
  · exact (list_iff _ _ (unwire_iff e) _ _).trans (by simp [encodeBranch])
  · simp [decodeBranch,encodeBranch]

theorem decodeRow_iff (r : FamilyShape) (cs : List (List K)) :
    decodeRow e r = some cs ↔ r = encodeRow e cs := by
  obtain ⟨_ | n,bs⟩ := r
  · exact (list_iff _ _ (decodeBranch_iff e) _ _).trans (by simp [encodeRow])
  · simp [decodeRow,encodeRow]

theorem decode_iff (data : List FamilyShape) (g : Diagram K) :
    decode e data = some g ↔ data = encode e g := by
  let rows := List.ofFn (g ∘ e.symm)
  have readRows := list_iff _ _ (decodeRow_iff e) data
  constructor
  · intro h
    obtain ⟨rs,got,success⟩ := Option.bind_eq_some_iff.mp h
    rw [readRows rs] at got
    split at success
    · next length =>
      have same : (fun k => rs.get (Fin.cast length.symm (e k))) = g := Option.some.inj success
      subst g
      rw [got,encode]
      apply List.ext_getElem
      · simp [length]
      · intro j hj hj'
        simp
    · contradiction
  · intro h
    have readRows' : data.mapM (decodeRow e) = some rows :=
      (readRows _).mpr (by simpa only [encode,rows,List.map_ofFn,Function.comp_def] using h)
    unfold decode
    rw [readRows']
    simp [rows]

theorem read_iff (d : InductDecl) (g : Diagram K) :
    read e d = some g ↔ profile d = encode e g :=
  decode_iff e _ _

theorem read_restore (p : Expansion) : read e (restore p) = read e p.auxiliary := by
  simp only [read,profile_restore]

/-- Every recursive call in the emitted constructor equation, with its
actual argument position and target family. -/
def calls (d : InductDecl) (xs : List K) : List Expr :=
  xs.zipIdx.map fun (k,p) =>
    .app (d.recHead xs.length 0 (e k).val) (.bvar (xs.length - 1 - p))

/-- The expected minor application assembled from polynomial positions.
The minor first receives the fields, then the recursive results. -/
def rhs (d : InductDecl) (m : Nat) (c : Constructor) (xs : List K) : Expr :=
  Expr.lamTel (d.ruleBinders c)
    (Expr.appN (.bvar (xs.length + (d.nminors - 1 - m)))
      (Expr.bvarsFrom 0 xs.length ++ calls e d xs))

private theorem fields_zip (fs : List Field) (xs : List K)
    (ports : fs.map port = xs.map (wire e)) (start : Nat) :
    (fs.zipIdx start).filterMap (fun (f, p) => match f.kind with
      | .nonrecursive => none
      | .recursive ys j is => some (p, ys, j, is)) =
    (xs.zipIdx start).map (fun (k,p) => (p,[],(e k).val,[])) := by
  induction fs generalizing xs start with
  | nil => cases xs <;> simp_all
  | cons f fs ih =>
    cases xs with
    | nil => simp at ports
    | cons k ks =>
      obtain ⟨hit,rest⟩ := List.cons.inj ports
      simp only [port,wire] at hit
      cases h : f.kind with
      | nonrecursive => rw [h] at hit; contradiction
      | recursive ys j is =>
        rw [h] at hit
        simp only [Option.some.injEq,Prod.mk.injEq,List.length_eq_zero_iff] at hit
        obtain ⟨rfl,rfl,rfl⟩ := hit
        simp only [List.zipIdx_cons,List.filterMap_cons,h,List.map_cons]
        exact congrArg (List.cons _) (ih _ rest _)

theorem constructor_equation {c : Constructor} {xs : List K}
    (matchBranch : branch c = encodeBranch e xs) (d : InductDecl) (m j : Nat) :
    c.ret = [] ∧ c.fields.length = xs.length ∧
    (InductDecl.recFields c.fields).map (d.ihValue c.fields.length) = calls e d xs ∧
    (d.iotaRule m j c).rhs = rhs e d m c xs := by
  obtain ⟨ret,fs⟩ := Prod.mk.inj matchBranch
  have count : c.fields.length = xs.length := by simpa using congrArg List.length fs
  have recs : (InductDecl.recFields c.fields).map (d.ihValue c.fields.length) = calls e d xs := by
    have fields : InductDecl.recFields c.fields =
        xs.zipIdx.map (fun (k,p) => (p,[],(e k).val,[])) := fields_zip e c.fields xs fs 0
    rw [fields,count,List.map_map]
    unfold calls
    apply List.map_congr_left
    rintro ⟨k,p⟩ _
    simp [InductDecl.ihValue]
  refine ⟨List.length_eq_zero_iff.mp ret,count,recs,?_⟩
  rw [count] at recs
  simp only [InductDecl.iotaRule,rhs,count,recs]

/-- Every constructor and its ordered fields are recovered from the
declaration. No arity or assignment is supplied by the caller. -/
theorem at_constructor {d : InductDecl} {g : Diagram K}
    (decoded : read e d = some g) (k : K) (s : Fin (g k).length) :
    ∃ t c, d.types[(e k).val]? = some t ∧ t.ctors[s.val]? = some c ∧
      branch c = encodeBranch e ((g k).get s) := by
  have atRow := congrArg (fun rs => rs[(e k).val]?) ((read_iff e d g).mp decoded)
  simp only [profile,encode,List.getElem?_map,List.getElem?_ofFn,dite_eq_left (e k).isLt,
    Fin.eta,Equiv.symm_apply_apply] at atRow
  obtain ⟨t,here,eq⟩ := Option.map_eq_some_iff.mp atRow
  have rows := congrArg Prod.snd eq
  change t.ctors.map branch = (g k).map (encodeBranch e) at rows
  have elem := congrArg (fun xs => xs[s.val]?) rows
  simp only [List.getElem?_map,List.getElem?_eq_getElem s.isLt,Option.map_some] at elem
  obtain ⟨c,found,hc⟩ := Option.map_eq_some_iff.mp elem
  exact ⟨t,c,here,found,hc⟩

/-- Every shape of the recovered polynomial has a computation rule in
the actual declaration, with its specific ordered recursive calls. -/
theorem at_shape {d : InductDecl} {g : Diagram K} (decoded : read e d = some g)
    (k : K) (s : Fin (g k).length) :
    ∃ t c m, d.types[(e k).val]? = some t ∧ t.ctors[s.val]? = some c ∧
      d.ctors[m]? = some ((e k).val,c) ∧ c.fields.length = ((g k).get s).length ∧
      d.iotaRules[m]? = some (d.iotaRule m (e k).val c) ∧
      (d.iotaRule m (e k).val c).rhs = rhs e d m c ((g k).get s) := by
  obtain ⟨t,c,here,found,hc⟩ := at_constructor e decoded k s
  have mem : ((e k).val,c) ∈ d.ctors := List.mem_flatMap.mpr
    ⟨(t,(e k).val),List.mk_mem_zipIdx_iff_getElem?.mpr here,
      List.mem_map.mpr ⟨c,List.mem_of_getElem? found,rfl⟩⟩
  obtain ⟨m,slot⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,count,_,eq⟩ := constructor_equation e hc d m (e k).val
  exact ⟨t,c,m,here,found,slot,count,by simp [InductDecl.iotaRules,slot],eq⟩

/-- Admission also checks the actual equation over the restored public
environment. The computation can be used at every legal level instance. -/
theorem admitted {E : Env} {eqs : Equation → Prop} {ext : Bool} {pg : ProjGuardPolicy}
    {fuel : Nat} {src : InductDecl} {p : Expansion} {g : Diagram K}
    (accepted : Checked ext pg E eqs fuel src p)
    (decoded : read e p.auxiliary = some g) (k : K) (s : Fin (g k).length) :
    let d := restore p
    ∃ t c m, d.types[(e k).val]? = some t ∧ t.ctors[s.val]? = some c ∧
      d.ctors[m]? = some ((e k).val,c) ∧ c.fields.length = ((g k).get s).length ∧
      let rule := d.iotaRule m (e k).val c
      (Block.blockEqns d false)[m]? = some rule ∧
      rule.rhs = rhs e d m c ((g k).get s) ∧
      ∀ {U : Nat} {ls : List VLevel}, (∀ l ∈ ls, l.WF U) → ls.length = rule.uvars →
        ∀ Γ, TypedDefEq ext pg (published E d) (equations eqs d) U .safe Γ
          (rule.lhs.instL ls) ((rhs e d m c ((g k).get s)).instL ls) (rule.type.instL ls) := by
  intro d
  have same : Block.blockEqns d false = d.iotaRules :=
    accepted.correspondence.2.trans (accepted.layout.iotaRules accepted.mutualWF)
  obtain ⟨t,c,m,here,found,hc,count,atRule,eq⟩ :=
    at_shape e ((read_restore e p).trans decoded) k s
  have slot := (congrArg (fun rs => rs[m]?) same).trans atRule
  refine ⟨t,c,m,here,found,hc,count,slot,eq,?_⟩
  intro U ls levels size Γ
  rw [← eq]
  exact accepted.equation levels Γ (List.mem_of_getElem? slot) size

section Origins

variable {E : Env} {eqs : Equation → Prop} {ext : Bool} {pg : ProjGuardPolicy}
    {fuel : Nat} {src : InductDecl} {p : Expansion}

open Expr

private theorem fieldsWF_at {J : Block.Judgment} {d : InductDecl} :
    ∀ {Γ : List Expr} {fs : List Field} {pos : Nat} {f : Field},
      Block.FieldsWF J d Γ fs → fs[pos]? = some f →
      Block.FieldWF J d (((fs.take pos).map Field.type).reverse ++ Γ) f
  | _, [], _, _, _, h => by simp at h
  | _, _ :: _, 0, _, hwf, h => by cases Option.some.inj h; simpa using hwf.1
  | _, _ :: _, _ + 1, _, hwf, h => by
    simpa [List.take_succ_cons, List.map_cons, List.reverse_cons, List.append_assoc]
      using fieldsWF_at hwf.2 h

private theorem direct_recursive_field {J : Block.Judgment} {d : InductDecl}
    {r pos j : Nat} {t : InductiveType} {c : Constructor} {f : Field}
    (hctor : Block.CtorWF J d r c)
    (_row : d.types[r]? = some t) (_ctor : c ∈ t.ctors)
    (field : c.fields[pos]? = some f) (kind : f.kind = .recursive [] j []) :
    let Γ := ((c.fields.take pos).map Field.type).reverse ++ d.params.reverse
    j < d.ntypes ∧
      J d.uvars Γ f.type (d.typeApp j pos []) (.sort f.level) ∧
      J d.uvars Γ f.type f.dom (.sort f.level) := by
  intro Γ
  have hfwf := fieldsWF_at hctor.1 field
  have hlt : pos < c.fields.length := (List.getElem?_eq_some_iff.mp field).choose
  have hlen : Γ.length - d.nparams + ([] : List Expr).length = pos := by
    simp only [Γ, List.length_append, List.length_reverse, List.length_map,
      List.length_take_of_le (Nat.le_of_lt hlt), InductDecl.nparams, List.length_nil]
    omega
  unfold Block.FieldWF at hfwf
  rw [kind] at hfwf
  obtain ⟨_, hdom, _, hj, _, _, _, _, hty⟩ := hfwf
  rw [hlen, forallTel] at hty
  exact ⟨hj, hty, hdom⟩

/-- In the actual checked expansion, a direct recursive field is definitionally equal to the
declared family applied to the parameters in this position, and its stripped `Field.type`
is definitionally equal to its declared domain `Field.dom`. -/
theorem auxiliary_target (accepted : Checked ext pg E eqs fuel src p)
    {r pos j : Nat} {t : InductiveType} {c : Constructor} {f : Field}
    (row : p.auxiliary.types[r]? = some t) (ctor : c ∈ t.ctors)
    (field : c.fields[pos]? = some f) (kind : f.kind = .recursive [] j []) :
    let d := p.auxiliary
    let Γ := ((c.fields.take pos).map Field.type).reverse ++ d.params.reverse
    let JT := typedJ ext pg (headers E d) eqs .safe
    j < d.ntypes ∧
      JT d.uvars Γ f.type (d.typeApp j pos []) (.sort f.level) ∧
      JT d.uvars Γ f.type f.dom (.sort f.level) :=
  direct_recursive_field (accepted.mutualWF.2.2.2.2 (r, c) (InductDecl.mem_ctors.mpr ⟨t, row, ctor⟩))
    row ctor field kind

/-- Restoration preserves the typed definitional equality at that same position against the
original container application, with all earlier fields still in scope. -/
theorem restored_target (accepted : Checked ext pg E eqs fuel src p)
    {t : InductiveType} {c : Constructor} {r pos : Nat} {f : Field} {j : Nat}
    (row : (restore p).types[r]? = some t) (ctor : c ∈ t.ctors)
    (field : c.fields[pos]? = some f) (kind : f.kind = .recursive [] j []) :
    let d := restore p
    let Γ := ((c.fields.take pos).map Field.type).reverse ++ d.params.reverse
    let JT := typedJ ext pg (headers E d) eqs .safe
    j < d.ntypes ∧
      JT d.uvars Γ f.type (d.typeApp j pos []) (.sort f.level) ∧
      JT d.uvars Γ f.type f.dom (.sort f.level) :=
  direct_recursive_field (accepted.staged.constructors (r, c) (InductDecl.mem_ctors.mpr ⟨t, row, ctor⟩))
    row ctor field kind

/-- Each polynomial direction names precisely the family to which the field's type and
declared domain are definitionally equal in the restored block's judgment. -/
theorem position (accepted : Checked ext pg E eqs fuel src p) {g : Diagram K}
    (decoded : read e p.auxiliary = some g) (k : K) (s : Fin (g k).length)
    (i : Fin ((g k).get s).length) :
    let d := restore p
    let j := (e ((signature g).next (base := ()) (index := k) s i)).val
    let JT := typedJ ext pg (headers E d) eqs .safe
    ∃ t c f, d.types[(e k).val]? = some t ∧ t.ctors[s.val]? = some c ∧
      c.fields[i.val]? = some f ∧
      let Γ := ((c.fields.take i.val).map Field.type).reverse ++ d.params.reverse
      JT d.uvars Γ f.type (d.typeApp j i.val []) (.sort f.level) ∧
      JT d.uvars Γ f.type f.dom (.sort f.level) := by
  intro d j JT
  obtain ⟨t,c,row,ctor,hc⟩ := at_constructor e ((read_restore e p).trans decoded) k s
  have fields := Prod.mk.inj hc |>.2
  have entry := congrArg (fun fs => fs[i.val]?) fields
  simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some] at entry
  obtain ⟨f,field,atPort⟩ := Option.map_eq_some_iff.mp entry
  have kind : f.kind = .recursive [] j [] := by
    unfold port at atPort
    cases eq : f.kind with
    | nonrecursive => rw [eq] at atPort; contradiction
    | recursive xs n is =>
      rw [eq] at atPort
      simp only [wire,Option.some.injEq,Prod.mk.injEq,List.length_eq_zero_iff] at atPort
      rw [atPort.1,atPort.2.1,atPort.2.2]
      rfl
  exact ⟨t,c,f,row,ctor,field,
    (restored_target accepted row (List.mem_of_getElem? ctor) field kind).2⟩

end Origins

end Mettapedia.Languages.Lean.Spec.Nested.Polynomial
