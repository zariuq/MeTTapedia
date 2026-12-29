module

import all Init.Prelude
public import Mettapedia.Languages.MeTTa.Relay.ConstructorDispatch

/-!
# Rebinding prepared eliminations

A declaration determines a family of operations with method slots.
A choice of parameters, motive and methods instantiates those slots.
A receiving signature interprets the result; neither table records the
answer of running any particular call.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ConstructorFiring.Revision

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily
open InductionArticle (Term Valid Article Entry)
open InductionClient (Request)

variable {n m k : Nat} {q : Request}

def fill (σ : Sub Nat n m) (table : Table n) : Table m :=
  table.map fun row => (row.1, row.2.change σ)

theorem fill_compile (rows : List (Fin q.family.constructors.length))
    (xs : List (Term n)) (σ : Sub Nat n m) :
    fill σ (compile q rows xs) = compile q rows (xs.map (subst σ)) := by
  induction rows with
  | nil => rfl
  | cons i is ih =>
    unfold fill compile at *
    cases h : prepare q i xs <;> simp only [List.filterMap_cons,prepare_natural,h,
      Option.map_none,Option.map_some,List.map_cons] <;> simp only [prepare_natural] at ih <;>
      simp only [ih]

def formalSlots (k : Nat) : List (Term k) := List.ofFn fun i => .var i

/-- All slots, including method slots, are formal arguments in this
table. No concrete behavior is used to compile it. -/
def schema (q : Request) (rows : List (Fin q.family.constructors.length)) (k : Nat) :=
  compile q rows (formalSlots k)

theorem at_header (rows : List (Fin q.family.constructors.length))
    (xs : List (Term m)) :
    fill xs.get (schema q rows xs.length) = compile q rows xs := by
  rw [schema,fill_compile,formalSlots,List.map_ofFn]
  have same : (fun i : Fin xs.length => subst xs.get (.var i)) = xs.get := rfl
  change compile q rows (List.ofFn (fun i => subst xs.get (.var i))) = _
  rw [same, List.ofFn_get]

theorem fill_twice (σ : Sub Nat n m) (τ : Sub Nat m k) (table : Table n) :
    fill τ (fill σ table) = fill (fun i => subst τ (σ i)) table := by
  simp only [fill,List.map_map]
  apply List.map_congr_left
  rintro ⟨_,_⟩ _
  simp [Await.change, subst_comp]

theorem fill_identity (t : Table n) : fill ids t = t := by
  induction t with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨name,indices,code⟩ := row
    unfold fill at *
    simp [Await.change]

/-- A recipe may take an entire header in any ambient context. -/
abbrev Recipe (k : Nat) := {m : Nat} → Sub Nat k m → Table m

def Natural (r : Recipe k) : Prop :=
  ∀ {i j : Nat} (args : Sub Nat k i) (σ : Sub Nat i j),
    fill σ (r args) = r (fun x => subst σ (args x))

theorem generic_iff (r : Recipe k) :
    Natural r ↔ ∃! t : Table k, ∀ {m : Nat} (args : Sub Nat k m), fill args t = r args := by
  constructor
  · intro natural
    exact ⟨r ids, fun args => natural ids args,
      fun t h => (fill_identity t).symm.trans (h ids)⟩
  rintro ⟨t,h,_⟩ i j args σ
  exact (congrArg (fill σ) (h args).symm).trans ((fill_twice args σ t).trans (h _))

def compileRecipe (q : Request) (rows : List (Fin q.family.constructors.length)) (k : Nat) :
    Recipe k := fun args => compile q rows (List.ofFn args)

theorem compile_natural (rows : List (Fin q.family.constructors.length)) :
    Natural (compileRecipe q rows k) := by
  intro i j args σ
  simp only [compileRecipe,fill_compile,List.map_ofFn,Function.comp_def]

/-- A genuine row can carry any term as the method for red. -/
def redCase (x : Term k) : Table k :=
  compile Signal.request [⟨0,by decide⟩] [.const `motive,x,.const `go]

theorem fill_red (σ : Sub Nat k n) (x : Term k) :
    fill σ (redCase x) = redCase (subst σ x) := by
  rw [redCase,fill_compile]
  rfl

def payload : Table k → Option (Term k)
  | (_,⟨_,.pair _ x⟩)::_ => some x
  | _ => none

theorem red_payload (x : Term k) : payload (redCase x) = some x := by
  have special := fill_red (fun _ : Fin 1 => x) (.var 0)
  change fill _ _ = redCase x at special
  rw [← special]
  rfl

/-- Can a past instantiation alone decide the table at a new one?
Compare callers of the same valid operation and the same selected
rows. Equality is of the next computation, not its final value. -/
def Enough (old : Sub Nat k n) (next : Sub Nat k m) :=
  ∀ (req : Request), Valid req.family → ∀ rows (a b : List (Term k)),
    fill old (compile req rows a) = fill old (compile req rows b) →
    fill next (compile req rows a) = fill next (compile req rows b)

theorem table_kernel {old : Sub Nat k n} {next : Sub Nat k m}
    (separates : ∀ x y, subst old x = subst old y → subst next x = subst next y)
    (a b : Table k) (lost : fill old a = fill old b) : fill next a = fill next b := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | contradiction
  | cons row rest ih =>
    cases b with
    | nil => contradiction
    | cons other tail =>
      obtain ⟨x,i,r⟩ := row
      obtain ⟨y,j,s⟩ := other
      obtain ⟨head,remain⟩ := List.cons.inj lost
      obtain ⟨rfl,same⟩ := Prod.mk.inj head
      obtain ⟨rfl,term⟩ := Await.mk.inj same
      exact congrArg₂ List.cons
        (congrArg (fun t => (x,Await.mk i t)) (separates r s term)) (ih tail remain)

theorem enough_iff (old : Sub Nat k n) (next : Sub Nat k m) :
    Enough old next ↔ ∀ x y, subst old x = subst old y → subst next x = subst next y := by
  refine ⟨?_,fun h _ _ _ a b => table_kernel h _ _⟩
  intro enough x y indistinct
  have same : fill old (redCase x) = fill old (redCase y) := by
    rw [fill_red,fill_red,indistinct]
  have new : fill next (redCase x) = fill next (redCase y) :=
    enough Signal.request Signal.valid _ _ _ same
  rw [fill_red,fill_red] at new
  exact Option.some.inj (by simpa only [red_payload] using congrArg payload new)

theorem every_edit_iff (old : Sub Nat k n) :
    (∀ m : Nat, ∀ next : Sub Nat k m, Enough old next) ↔ Function.Injective (subst old) := by
  constructor
  · intro all x y lost
    simpa only [subst_ids] using (enough_iff old ids).mp (all k ids) x y lost
  · intro inject m next
    exact (enough_iff old next).mpr fun _ _ h => congrArg (subst next) (inject h)

theorem subsequent (old : Sub Nat k n) (more : Sub Nat n m) :
    Enough old (fun i => subst more (old i)) := by
  intro req _ rows a b same
  rw [← fill_twice,← fill_twice,same]

theorem merged_parameters :
    let both : Sub Nat 2 0 := fun _ => .const `stop
    let separate : Sub Nat 2 0 := Fin.cases (.const `stop) (fun _ => .const `go)
    ¬ Enough both separate := by
  intro both separate enough
  have wrong := (enough_iff both separate).mp enough (.var 0) (.var 1) rfl
  exact (by decide +kernel : (`stop : DeclName) ≠ `go) (Tm.const.inj wrong)

open InductionPrinciple (arrange arrange_perm coverage)

private theorem ordered_injective {α : Type} {labels : List DeclName}
    {a b : List α} (distinct : labels.Nodup)
    (an : labels.length = a.length) (bn : labels.length = b.length)
    (same : (labels.zip a).Perm (labels.zip b)) : a = b := by
  induction labels generalizing a b with
  | nil => cases a <;> cases b <;> first | rfl | contradiction
  | cons label labels ih =>
    cases a with
    | nil => contradiction
    | cons x xs =>
      cases b with
      | nil => contradiction
      | cons y ys =>
        rw [List.zip_cons_cons,List.zip_cons_cons] at same
        have equal : (label,x) = (label,y) := by
          rcases List.mem_cons.mp (same.mem_iff.mp List.mem_cons_self) with here | later
          · exact here
          exact False.elim ((List.nodup_cons.mp distinct).1 (List.of_mem_zip later).1)
        obtain rfl := (Prod.mk.inj equal).2
        exact congrArg (List.cons x) (ih (List.nodup_cons.mp distinct).2
          (Nat.succ.inj an) (Nat.succ.inj bn) same.cons_inv)

/-- Reordering declarations does not move methods between positions.
The labels of the written method vector, including their order, stay
fixed. Invalid coverage is invariant too. -/
theorem arrange_same {α : Type} {labels : List DeclName}
    {a b : List (DeclName × α)} (distinct : labels.Nodup) (same : a.Perm b) :
    arrange labels a = arrange labels b := by
  have move : (arrange labels a).isSome = (arrange labels b).isSome := by
    have perm := same.map Prod.fst
    exact Bool.eq_iff_iff.mpr (by rw [coverage,coverage]; exact
      ⟨fun h => h.trans perm, fun h => h.trans perm.symm⟩)
  cases first : arrange labels a <;> cases second : arrange labels b <;>
    rw [first,second] at move
  · contradiction
  · contradiction
  obtain ⟨n,one⟩ := arrange_perm first
  obtain ⟨m,two⟩ := arrange_perm second
  exact congrArg some (ordered_injective distinct n m ((one.trans same).trans two.symm))

def oriented (d : Article) (labels : List DeclName) : Option Article :=
  (arrange labels (d.constructors.map (fun e => (e.label,e)))).map fun cs =>
    { d with constructors := cs }

theorem oriented_same {d e : Article} (name : d.name = e.name) (params : d.params = e.params)
    (kind : d.kind = e.kind) (rows : d.constructors.Perm e.constructors)
    {labels : List DeclName} (distinct : labels.Nodup) :
    oriented d labels = oriented e labels := by
  unfold oriented
  rw [arrange_same distinct (rows.map (fun x => (x.label,x)))]
  simp only [name,params,kind]

theorem oriented_valid {d e : Article} {labels : List DeclName}
    (valid : Valid d) (made : oriented d labels = some e) : Valid e := by
  obtain ⟨es,ok,rfl⟩ := Option.map_eq_some_iff.mp made
  obtain ⟨lens,perm⟩ := arrange_perm ok
  have actual : es.Perm d.constructors := by
    have order := perm.map Prod.snd
    have restore {xs : List DeclName} {ys : List Entry} (h : xs.length = ys.length) :
        (xs.zip ys).map Prod.snd = ys := by
      induction xs generalizing ys with
      | nil => cases ys <;> first | rfl | contradiction
      | cons x xs ih =>
        cases ys with
        | nil => contradiction
        | cons y ys =>
          exact congrArg (List.cons y) (ih (Nat.succ.inj h))
    rw [restore lens,List.map_map] at order
    change es.Perm (d.constructors.map id) at order
    rwa [List.map_id] at order
  obtain ⟨w,count,le,free,unique,each⟩ := valid
  refine ⟨w,count,le,free,?_,fun a h => each _ (actual.mem_iff.mp h)⟩
  exact ((actual.map Entry.label).cons d.name).nodup_iff.mpr unique

/-- A local compiler can retain its generic equations and its most
recent instance. No caller-supplied plan is assumed to be valid. -/
structure Plan (k m : Nat) where
  generic : Table k
  operands : List (Term m)
  current : Table m

def beginPlan (q : Request) (rows : List (Fin q.family.constructors.length))
    (args : Sub Nat k m) : Plan k m :=
  let generic := schema q rows k
  ⟨generic,List.ofFn args,fill args generic⟩

def revise (p : Plan k m) (args : Sub Nat k m) : Plan k m :=
  if p.operands = List.ofFn args then p else
    ⟨p.generic,List.ofFn args,fill args p.generic⟩

/-- All edits are instantiations of the original generic table. Even
after a hit on the concrete instance, the generic part is retained. -/
theorem history (rows : List (Fin q.family.constructors.length)) (first : Sub Nat k m)
    (edits : List (Sub Nat k m)) :
    let p := edits.foldl revise (beginPlan q rows first)
    p.generic = schema q rows k ∧ p.operands = List.ofFn (edits.foldl (fun _ x => x) first) ∧
      p.current = compile q rows p.operands := by
  have filled (args : Sub Nat k m) :
      fill args (schema q rows k) = compile q rows (List.ofFn args) := by
    rw [schema,fill_compile,formalSlots,List.map_ofFn]
    rfl
  induction edits using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl,filled first⟩
  | append_singleton before a ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    dsimp only at ih
    unfold revise
    split
    · exact ⟨ih.1,by assumption,ih.2.2⟩
    · exact ⟨ih.1,rfl,(congrArg (fill a) ih.1).trans (filled a)⟩

/-- Re-run at today's subject and join policy, even when reusing the
last table. In particular no restriction on the earlier policy is needed. -/
theorem after_edits (valid : Valid q.family)
    (rows : List (Fin q.family.constructors.length)) (first : Sub Nat k m)
    (edits : List (Sub Nat k m)) (next : Sub Nat k m)
    (join : Term n → Term n → Bool) (σ : Sub Nat m n) (subject : Term m) (value : Term n) :
    let p := revise (edits.foldl revise (beginPlan q rows first)) next
    let f := applyArgs (.const q.key) (List.ofFn next)
    dispatch join σ f subject p.current = some value ↔
      ∃ i ∈ rows, Layer (fun x y => join x y = true) q i (subst σ (.app f subject)) value := by
  have final := history rows first (edits ++ [next])
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at final
  intro p f
  have exactTable : p.current = compile q rows (List.ofFn next) := by
    exact final.2.2.trans (congrArg (compile q rows) final.2.1)
  rw [exactTable]
  exact dispatch_iff join valid rows

end Mettapedia.Languages.MeTTa.Relay.ConstructorFiring.Revision
