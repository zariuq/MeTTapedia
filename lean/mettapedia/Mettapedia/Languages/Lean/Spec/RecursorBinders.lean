module

public import Mettapedia.Languages.Lean.Spec.InductDecl

/-!
# Closing a recursor given local binder names

A family name lives in the context in which a block is formed. Once
the family has its own constant it is no longer an argument to the
recursor. Motives, methods and fields still are. Closing a local in
the wrong one of these contexts can silently select a different local.

Here the local names are arbitrary and have decidable equality. We
number references by looking up names from the innermost binder. The
result agrees with the index arithmetic of an inductive declaration,
including under the extra binders of a higher-order recursive field.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RecursorBinders

open Expr

universe u
variable {α : Type u}

/-- The length of the context is the out-of-scope index on a miss. -/
def index [DecidableEq α] (context : List α) (x : α) : Nat := context.reverse.idxOf x

def refs [DecidableEq α] (depth : Nat) (context names : List α) : List Expr :=
  names.map fun x => .bvar (depth + index context x)

section
variable [DecidableEq α] {xs ys zs : List α} {i : Nat} {x : α}

theorem resolves (distinct : (xs ++ ys ++ zs).Nodup) (whereAt : ys[i]? = some x) :
    index (xs ++ ys ++ zs) x = zs.length + (ys.length - 1 - i) := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp whereAt
  have inside : zs.length + (ys.length - 1 - i) < (xs ++ ys ++ zs).length := by
    simp only [List.length_append]
    omega
  have atSlot : (xs ++ ys ++ zs).reverse[zs.length + (ys.length - 1 - i)]? = some x := by
    rw [List.getElem?_reverse inside]
    have offset : (xs ++ ys ++ zs).length - 1 - (zs.length + (ys.length - 1 - i)) =
        xs.length + i := by simp only [List.length_append]; omega
    rw [offset, List.getElem?_append_left (by simp [lt]),
      List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    exact whereAt
  obtain ⟨enough,rfl⟩ := List.getElem?_eq_some_iff.mp atSlot
  exact ((List.reverse_perm _).nodup_iff.mpr distinct).idxOf_getElem _ enough

/-- An entire interval of names becomes the decreasing list of
indices with the offset given by the binders following it. -/
theorem segment (depth : Nat) (distinct : (xs ++ ys ++ zs).Nodup) :
    refs depth (xs ++ ys ++ zs) ys = bvarsFrom (depth + zs.length) ys.length := by
  induction ys generalizing xs with
  | nil => rfl
  | cons y ys ih =>
    have pos := resolves (ys := y :: ys) (i := 0) (x := y) distinct rfl
    simp only [List.length_cons,Nat.add_sub_cancel,Nat.sub_zero] at pos
    have same : xs ++ (y :: ys) ++ zs = (xs ++ [y]) ++ ys ++ zs := by simp
    rw [refs,List.map_cons,List.length_cons,bvarsFrom_succ,pos,Nat.add_assoc]
    exact congrArg (List.cons _) (by
      change refs depth _ _ = _
      rw [same]
      exact ih (same ▸ distinct))
end

/-- All the local names, in declaration order. The range for the
fields may be reused at another constructor. -/
structure Names (α : Type u) where
  params : List α
  families : List α
  motives : List α
  methods : List α
  fields : List α

namespace Names
variable (s : Names α)

def live : List α := s.params ++ s.families ++ s.motives ++ s.methods ++ s.fields
def kept : List α := s.params ++ s.motives ++ s.methods ++ s.fields

structure Fits (d : InductDecl) (nf : Nat) : Prop where
  distinct : s.live.Nodup
  params : s.params.length = d.nparams
  families : s.families.length = d.ntypes
  motives : s.motives.length = d.ntypes
  methods : s.methods.length = d.nminors
  fields : s.fields.length = nf

variable {s : Names α} {d : InductDecl} {nf : Nat}

theorem Fits.kept_distinct (ok : s.Fits d nf) : s.kept.Nodup := by
  apply List.Nodup.sublist _ ok.distinct
  exact (((List.sublist_append_left s.params s.families).append_right
    s.motives).append_right s.methods).append_right s.fields

theorem Fits.width (ok : s.Fits d nf) :
    s.kept.length = d.nparams + d.ntypes + d.nminors + nf := by
  simp only [kept,List.length_append,ok.params,ok.motives,ok.methods,ok.fields]

/-- A consecutive supply leaves a gap for the local family names.
The number of method names counts constructors, not families. -/
def consecutive (d : InductDecl) (nf : Nat) : Names Nat :=
  let motive := d.nparams + d.ntypes
  let method := motive + d.ntypes
  let field := method + d.nminors
  ⟨List.range' 0 d.nparams,List.range' d.nparams d.ntypes,List.range' motive d.ntypes,
   List.range' method d.nminors,List.range' field nf⟩

theorem consecutive_fits (d : InductDecl) (nf : Nat) : (consecutive d nf).Fits d nf := by
  constructor
  · have join (a b : Nat) : List.range' 0 a ++ List.range' a b = List.range' 0 (a+b) :=
      by simpa using List.range'_append_1 (s := 0) (m := a) (n := b)
    simp only [live,consecutive,join]
    exact List.nodup_range'
  all_goals simp [consecutive]

end Names


namespace Names

variable [DecidableEq α] {s : Names α} {d : InductDecl} {nf i : Nat} {x : α}

omit [DecidableEq α] in
/-- The temporary names and output names really are disjoint. -/
theorem Fits.outside (ok : s.Fits d nf) (mem : x ∈ s.families) : x ∉ s.kept := by
  have split : (s.params ++ (s.families ++ (s.motives ++ s.methods ++ s.fields))).Nodup := by
    simpa only [live,List.append_assoc] using ok.distinct
  have first := (List.nodup_append.mp split).2
  have second := (List.nodup_append.mp first.1).2.2
  intro kept
  have h : x ∈ s.params ++ (s.motives ++ s.methods ++ s.fields) := by
    simpa only [Names.kept, List.append_assoc] using kept
  rcases List.mem_append.mp h with param | rest
  · exact first.2 x param x (List.mem_append_left _ mem) rfl
  · exact second x mem x rest rfl

theorem Fits.erase (ok : s.Fits d nf) :
    s.live.filter (fun x => decide (x ∉ s.families)) = s.kept := by
  have none : s.families.filter (fun x => decide (x ∉ s.families)) = [] :=
    List.filter_eq_nil_iff.mpr fun x mem => by simp [mem]
  have same : s.kept.filter (fun x => decide (x ∉ s.families)) = s.kept :=
    List.filter_eq_self.mpr fun x mem => decide_eq_true fun other => ok.outside other mem
  rw [← same]
  simp only [live,kept,List.filter_append,none,List.append_nil]

theorem Fits.motive (ok : s.Fits d nf) (found : s.motives[i]? = some x) :
    index s.kept x = nf + d.nminors + (d.ntypes - 1 - i) := by
  have unique : (s.params ++ s.motives ++ (s.methods ++ s.fields)).Nodup := by
    simpa only [kept,List.append_assoc] using ok.kept_distinct
  have position := resolves unique found
  rw [List.length_append,ok.methods,ok.fields,ok.motives,Nat.add_comm d.nminors nf] at position
  rwa [kept,List.append_assoc (s.params ++ s.motives)]

theorem Fits.method (ok : s.Fits d nf) (found : s.methods[i]? = some x) :
    index s.kept x = nf + (d.nminors - 1 - i) := by
  simpa only [kept,ok.methods,ok.fields] using
    (resolves (xs := s.params ++ s.motives) (zs := s.fields) ok.kept_distinct found)

theorem Fits.field_args (ok : s.Fits d nf) :
    refs 0 s.kept s.fields = bvarsFrom 0 nf := by
  have t := segment 0 (xs := s.params ++ s.motives ++ s.methods) (ys := s.fields) (zs := [])
    (by simpa only [kept,List.append_nil] using ok.kept_distinct)
  simpa only [kept,List.append_nil,List.length_nil,Nat.add_zero,ok.fields] using t

theorem Fits.rec_args (ok : s.Fits d nf) (n : Nat) :
    refs n s.kept (s.params ++ s.motives ++ s.methods) =
    bvarsFrom (n + nf + d.nminors + d.ntypes) d.nparams ++
      bvarsFrom (n + nf + d.nminors) d.ntypes ++ bvarsFrom (n + nf) d.nminors := by
  have keep := ok.kept_distinct
  have a := segment n (xs := []) (ys := s.params) (zs := s.motives ++ s.methods ++ s.fields)
    (by simpa only [kept,List.append_assoc,List.nil_append] using keep)
  have b := segment n (xs := s.params) (ys := s.motives) (zs := s.methods ++ s.fields)
    (by simpa only [kept,List.append_assoc] using keep)
  have c := segment n (xs := s.params ++ s.motives) (ys := s.methods) (zs := s.fields) keep
  have ofA : n + (d.ntypes + (d.nminors + nf)) = n + nf + d.nminors + d.ntypes := by omega
  have ofB : n + (d.nminors + nf) = n + nf + d.nminors := by omega
  simp only [refs,List.append_assoc,List.length_append,ok.fields,ok.motives,ok.params,ok.methods,
    ofA,ofB,List.nil_append] at a b c
  simp only [refs,kept,List.map_append,List.append_assoc,a,b,c]

def call (s : Names α) (d : InductDecl) (n j : Nat) :=
  appN (d.recConst j) (refs n s.kept (s.params ++ s.motives ++ s.methods))

theorem Fits.call (ok : s.Fits d nf) (n j : Nat) :
    s.call d n j = d.recHead nf n j := congrArg (appN _) (ok.rec_args n)

end Names


namespace Names

open InductDecl

variable {α : Type} [DecidableEq α] {s : Names α} {d : InductDecl} {nf j m : Nat}
  {c : Constructor} {x y : α}

/-- Open a recursive field by its name. Under additional binders for its
arguments the same head is used at the correspondingly greater depth. -/
def recurse (s : Names α) (d : InductDecl) (p : Nat × List Expr × Nat × List Expr) : Option Expr := do
  let f ← s.fields[p.1]?
  let args := p.2.1.map d.toRec
  let n := args.length
  let ds := liftTel (s.fields.length - p.1) 0 (liftTel (s.motives.length + s.methods.length) p.1 args)
  let is := p.2.2.2.map fun t =>
    ((d.toRec t).liftN (s.motives.length + s.methods.length) (n + p.1)).liftN (s.fields.length - p.1) n
  return lamTel ds (.app (appN (s.call d n p.2.2.1) is)
    (appN (.bvar (n + index s.kept f)) (bvarsFrom 0 n)))

theorem Fits.recurse (ok : s.Fits d nf)
    (r : Nat × List Expr × Nat × List Expr) (valid : r.1 < nf) :
    s.recurse d r = some (d.ihValue nf r) := by
  obtain ⟨p,args,j,is⟩ := r
  change p < nf at valid
  have within : p < s.fields.length := by rwa [ok.fields]
  have atField := List.getElem?_eq_getElem within
  have right := resolves (xs := s.params ++ s.motives ++ s.methods) (ys := s.fields)
    (zs := []) (by simpa only [kept,List.append_nil] using ok.kept_distinct) atField
  simp only [List.append_nil,List.length_nil,Nat.zero_add,ok.fields] at right
  change index s.kept s.fields[p] = nf - 1 - p at right
  unfold Names.recurse ihValue
  simp only [atField,Option.bind_eq_bind,Option.bind_some,ok.fields,ok.motives,ok.methods,ok.call,
    right,List.map_map,Function.comp_def]
  rfl

theorem Fits.recursive_fields (ok : s.Fits d c.fields.length) :
    (recFields c.fields).mapM (s.recurse d) =
      some ((recFields c.fields).map (d.ihValue c.fields.length)) := by
  suffices ∀ rs : List (Nat × List Expr × Nat × List Expr), rs ⊆ recFields c.fields →
      rs.mapM (s.recurse d) = some (rs.map (d.ihValue c.fields.length)) from this _ (fun _ m => m)
  intro rs
  induction rs with
  | nil => exact fun _ => rfl
  | cons r rs ih =>
    intro sub
    have place := (mem_recFields (sub List.mem_cons_self)).1
    have tail : rs ⊆ recFields c.fields := fun _ h => sub (List.mem_cons_of_mem _ h)
    simp [ok.recurse r place,ih tail]

/-- A recursor equation specified by binder names and the position in
the constructor table. The user of a method need not provide its family
number. A missing method, motive or recursive field leaves no equation. -/
def close (s : Names α) (d : InductDecl) (m : Nat) : Option Equation := do
  let (j,c) ← d.ctors[m]?
  let method ← s.methods[m]?
  let motive ← s.motives[j]?
  let ih ← (recFields c.fields).mapM (s.recurse d)
  let bs := d.ruleBinders c
  let major := d.ruleCtorApp j c
  let is := d.ruleRet c
  return {
    uvars := d.recUvars
    lhs := lamTel bs (.app (appN (s.call d 0 j) is) major)
    rhs := lamTel bs (appN (.bvar (index s.kept method)) (refs 0 s.kept s.fields ++ ih))
    type := forallTel bs (.app (appN (.bvar (index s.kept motive)) is) major)
  }

theorem Fits.equation (ok : s.Fits d c.fields.length) (slot : d.ctors[m]? = some (j,c)) :
    s.close d m = some (d.iotaRule m j c) := by
  have constructor : m < s.methods.length := by
    rw [ok.methods]
    exact (List.getElem?_eq_some_iff.mp slot).choose
  have family : j < s.motives.length := by
    rw [ok.motives]
    exact lt_ntypes_of_mem_ctors (List.mem_of_getElem? slot)
  have method := List.getElem?_eq_getElem constructor
  have motive := List.getElem?_eq_getElem family
  unfold close iotaRule
  simp only [slot,method,motive,ok.recursive_fields,Option.bind_eq_bind,Option.bind_some,
    ok.call,ok.field_args,ok.method method,ok.motive motive]
  rfl

end Names


/-- The declarations control both row selection and the number of fields
in each row. This construction may fail at a missing name. -/
def equations (d : InductDecl) : List (Option Equation) :=
  d.ctors.mapIdx fun m entry => (Names.consecutive d entry.2.fields.length).close d m

theorem table (d : InductDecl) : equations d = d.iotaRules.map some := by
  apply List.ext_getElem?
  intro i
  simp only [equations,InductDecl.iotaRules,List.getElem?_mapIdx,List.getElem?_map]
  cases slot : d.ctors[i]? with
  | none => rfl
  | some entry =>
    rcases entry with ⟨j,c⟩
    exact congrArg some ((Names.consecutive_fits d c.fields.length).equation slot)

theorem relates {d : InductDecl} {m j : Nat} {c : Constructor}
    (slot : d.ctors[m]? = some (j,c)) :
    (equations d)[m]? = some (some (d.iotaRule m j c)) := by
  rw [table,List.getElem?_map,InductDecl.iotaRules,List.getElem?_mapIdx,slot]
  rfl

theorem missing {d : InductDecl} {m : Nat} (past : d.nminors ≤ m) :
    (equations d)[m]? = none := by
  exact List.getElem?_eq_none (by simpa only [equations,List.length_mapIdx,InductDecl.nminors] using past)

/-- Opening the equation again reveals the method used, even if the
fields of two constructors have exactly the same types. -/
def selected (n : Nat) (body : Expr) : Option Nat := do
  let (_,rhs) ← peelLam n body
  let .bvar target := (unApp rhs).1 | none
  return target

theorem selected_rule (d : InductDecl) (m j : Nat) (c : Constructor) :
    selected (d.ruleBinders c).length (d.iotaRule m j c).rhs =
      some (c.fields.length + (d.nminors - 1 - m)) := by
  simp only [selected,InductDecl.iotaRule,peelLam_lamTel,Option.bind_eq_bind,Option.bind_some,
    unApp_appN]
  rfl

theorem different_method {d : InductDecl} {m n : Nat} (i : m < d.nminors) (j : n < d.nminors)
    (different : m ≠ n) (k : Nat) (c : Constructor) :
    (d.iotaRule m k c).rhs ≠ (d.iotaRule n k c).rhs := by
  intro same
  have observed := congrArg (selected (d.ruleBinders c).length) same
  rw [selected_rule,selected_rule,Option.some.injEq] at observed
  omega

theorem closed {d : InductDecl} {m : Nat} {q : Equation} (scope : d.Scoped)
    (found : (equations d)[m]? = some (some q)) :
    q.lhs.ClosedN 0 ∧ q.rhs.ClosedN 0 ∧ q.type.ClosedN 0 := by
  rw [table,List.getElem?_map,InductDecl.iotaRules,List.getElem?_mapIdx] at found
  cases slot : d.ctors[m]? with
  | none => rw [slot] at found; contradiction
  | some entry =>
    obtain ⟨j,c⟩ := entry
    rw [slot] at found
    cases found
    exact scope.iotaRule (List.mem_of_getElem? slot) (List.getElem?_eq_some_iff.mp slot).choose

/-- Two family locals between the parameters and motives have to
disappear before closing a reference to a parameter. -/
theorem kept_index :
    index (([4,5] : List Nat) ++ [9,10,11,12]) 4 = 5 ∧
    index (([4,5] : List Nat) ++ [7,8] ++ [9,10,11,12]) 4 = 7 := by decide

theorem alias_changes_method :
    index [3,5,8,7] 5 = 2 ∧ index [3,5,8,5] 5 = 0 := by decide


/-- Erasure agrees on all blocks, including blocks with non-core data in
the arguments of recursive applications. -/
theorem erasure (d : InductDecl) :
    (equations d).map (Option.map Equation.eraseV) = d.eraseV.iotaRules.map some := by
  rw [table,d.iotaRules_eraseV]
  simp only [List.map_map]
  rfl

theorem embedded (d : Lean4Lean.VInductDecl) :
    equations (InductDecl.ofV d) = d.iotaRules.map (some ∘ Equation.ofV) := by
  rw [table,InductDecl.iotaRules_ofV,List.map_map]

end Mettapedia.Languages.Lean.Spec.RecursorBinders
