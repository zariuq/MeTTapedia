module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingScan
public import Mettapedia.Languages.Lean.Spec.NestedManifest

/-!
# Realizing the written constructor rows

Discovery and realization read the same source. The installed-row
reader performs the old semantic specialization and the spelling
specialization on the same queued entry. Neither reader may skip a
remaining constructor or invent a missing spelling.

Only selection of temporary names uses the spelling. The shared
constructor reader checks all field and return obligations under the
headers of the full auxiliary declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

structure Script where
  row : Row
  bodies : List Term

def original (input : Input) (src : InductDecl) (ty : InductiveType) :
    Except Error Script := do
  let row := sourceRow src ty
  return ⟨row,← input.first src row.ctors⟩

def imported (input : Input) (E : Env) (src : InductDecl) (e : Entry) :
    Except Error (Loaded × List Term) := do
  let loaded ← load E src e.request
  return (loaded,← input.later E e loaded)

structure Batch where
  book : Book
  first : List Script
  later : List (Loaded × List Term)

def Batch.loaded (b : Batch) := b.later.map Prod.fst

def Batch.scripts (b : Batch) :=
  b.first ++ b.later.map (fun p => Script.mk p.1.row p.2)

def prepare (input : Input) (E : Env) (src : InductDecl) (fuel : Nat) :
    Except Error Batch := do
  let q ← discover input E src fuel
  let first ← src.types.mapM (original input src)
  let later ← q.entries.mapM (imported input E src)
  return ⟨q,first,later⟩

structure Reader where
  env : Env
  src : InductDecl
  book : Book
  names : List Name
  sorts : Block.SortOracle
  whnf : List Expr → Expr → Check.Res Expr
  marked : Bool
  depth : Nat

def Batch.reader (b : Batch) (E : Env) (src : InductDecl) (fuel : Nat) (ext : Bool)
    (safety : DefinitionSafety) (eqL : List Equation) (pg : ProjGuardPolicy) : Reader :=
  ⟨E,src,b.book,(inputs src b.loaded).map Row.name,fieldSorts E fuel src ext safety eqL pg b.loaded,
    fieldWhnf E fuel src ext safety eqL pg b.loaded,decide (safety = .unsafe),fuel⟩

namespace Reader

def constructors (s : Reader) (row : Row) :
    List Telescope → List Term → Except Error (List Constructor)
  | [],[] => .ok []
  | t :: ts,x :: xs => do
    let body ← visit s.env s.src (lookupKey s.env s.book) 0 x
    let c ← readBody s.src s.names s.sorts s.whnf s.marked s.depth row t body
    let cs ← constructors s row ts xs
    return c :: cs
  | _,_ => .error .inference

def realize (s : Reader) (script : Script) : Except Error InductiveType := do
  let row := script.row
  let cs ← s.constructors row row.ctors script.bodies
  return ⟨row.name,row.type,row.indices,row.level,cs,none⟩

variable {s : Reader} {χ : Decoder} {row : Row} {ts : List Telescope} {xs : List Term}
    {script : Script} {ty : InductiveType} {cs : List Constructor}

theorem constructors_agree (past : s.book.supported χ)
    (covered : Readable χ s.env s.src xs)
    (aligned : xs.map Term.erase = ts.map Telescope.body) :
    s.constructors row ts xs =
      ts.mapM (readCtor s.env s.src s.book.erase.requests s.names s.sorts s.whnf
        s.marked s.depth row) := by
  induction ts generalizing xs with
  | nil => cases xs <;> first | rfl | contradiction
  | cons t ts ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp covered
      simp only [List.map_cons,List.cons.injEq] at aligned
      rw [constructors,List.mapM_cons,visit_resolve head.1 past head.2,aligned.1,ih tail aligned.2]
      simp only [readCtor,bind_assoc]

theorem realize_agrees (past : s.book.supported χ)
    (covered : Readable χ s.env s.src script.bodies)
    (aligned : script.bodies.map Term.erase = script.row.ctors.map Telescope.body) :
    s.realize script = readRow s.env s.src s.book.erase.requests s.names s.sorts s.whnf
      s.marked s.depth script.row := by
  simp only [realize,constructors_agree past covered aligned,readRow]

/-- Every checked row retains its name, number of fields and its
entire substituted body, including residual indices. -/
theorem body_ok {t : Telescope} {body : Expr} {c : Constructor}
    (ok : readBody s.src s.names s.sorts s.whnf s.marked s.depth row t body = .ok c) :
    c.name = t.name ∧ c.params = t.params ∧ c.fields.length = t.nfields ∧
    body = ctorBody s.src row.name c ∧ (∀ i ∈ c.ret, i.mentions s.names = false) ∧
    ∀ f ∈ c.fields, f.kind = .nonrecursive →
      f.dom.mentions (s.names.drop s.src.ntypes) = false := by
  unfold readBody at ok
  split at ok
  · rename_i ds result peeled
    simp only at ok
    split at ok
    · rename_i valid
      obtain ⟨fs,fields,out⟩ := bind_ok.mp ok
      cases pure_ok.mp out
      obtain ⟨length,rfl⟩ := peelForall_sound peeled
      obtain ⟨doms,atPos⟩ := readFields_sound fields
      have count : fs.length = ds.length := by simpa using congrArg List.length doms
      refine ⟨rfl,rfl,count.trans length,?_,valid.2.1,?_⟩
      · simp only [ctorBody,doms,count]
        exact congrArg (Expr.forallTel ds) valid.2.2
      · intro f member flat
        obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp member
        have tested := (atPos i f pos).2.1
        rw [flat] at tested
        exact no_temporary_occurrence tested
    · contradiction
  · contradiction

/-- The selected application is the exact body consumed in the
constructor check. This statement remains meaningful when two
spellings have the same erasure. -/
structure Printed (s : Reader) (row : Row) (t : Telescope) (x : Term) (c : Constructor) : Prop where
  name : c.name = t.name
  params : c.params = t.params
  count : c.fields.length = t.nfields
  selected : visit s.env s.src (lookupKey s.env s.book) 0 x = .ok (ctorBody s.src row.name c)
  indices : ∀ i ∈ c.ret, i.mentions s.names = false
  ordinary : ∀ f ∈ c.fields, f.kind = .nonrecursive →
    f.dom.mentions (s.names.drop s.src.ntypes) = false

theorem constructors_sound (ok : s.constructors row ts xs = .ok cs) :
    cs.map Constructor.name = ts.map Telescope.name ∧
    ∀ x ∈ xs, ∃ t ∈ ts, ∃ c ∈ cs, Printed s row t x c := by
  induction ts generalizing xs cs with
  | nil =>
    cases xs <;> cases ok
    exact ⟨rfl,fun _ m => nomatch m⟩
  | cons t ts ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [constructors] at ok
      obtain ⟨body,seen,ok⟩ := bind_ok.mp ok
      obtain ⟨c,formed,ok⟩ := bind_ok.mp ok
      obtain ⟨tail,more,out⟩ := bind_ok.mp ok
      cases pure_ok.mp out
      obtain ⟨name,params,count,rfl,indices,ordinary⟩ := body_ok (s := s) formed
      obtain ⟨names,rest⟩ := ih more
      refine ⟨by rw [List.map_cons,List.map_cons,name,names],?_⟩
      intro y found
      rcases List.mem_cons.mp found with rfl | behind
      · exact ⟨t,List.mem_cons_self,c,List.mem_cons_self,⟨name,params,count,seen,indices,ordinary⟩⟩
      · obtain ⟨u,site,b,atCtor,h⟩ := rest y behind
        exact ⟨u,.tail _ site,b,.tail _ atCtor,h⟩

structure RowRead (s : Reader) (script : Script) (ty : InductiveType) : Prop where
  name : ty.name = script.row.name
  type : ty.type = script.row.type
  indices : ty.indices = script.row.indices
  level : ty.level = script.row.level
  ordinary : ty.container = none
  names : ty.ctors.map Constructor.name = script.row.ctors.map Telescope.name
  selected : ∀ x ∈ script.bodies, ∃ t ∈ script.row.ctors, ∃ c ∈ ty.ctors, Printed s script.row t x c

theorem rowRead (ok : s.realize script = .ok ty) : RowRead s script ty := by
  obtain ⟨cs,ctors,out⟩ := bind_ok.mp ok
  cases pure_ok.mp out
  have details := constructors_sound ctors
  exact ⟨rfl,rfl,rfl,rfl,rfl,details.1,details.2⟩

end Reader

def build (b : Batch) (E : Env) (src : InductDecl) (fuel : Nat) (ext : Bool)
    (safety : DefinitionSafety) (eqL : List Equation) (pg : ProjGuardPolicy) :
    Except Error Expansion := do
  let ts ← b.scripts.mapM (b.reader E src fuel ext safety eqL pg).realize
  return ⟨⟨src.uvars,src.params,ts⟩,b.loaded.map Loaded.copy⟩

def expand (input : Input) (E : Env) (fuel : Nat) (src : InductDecl)
    (ext : Bool := false) (safety : DefinitionSafety := .safe)
    (eqL : List Equation := []) (pg : ProjGuardPolicy := .strictNeverZero) :
    Except Error Expansion :=
  if SourceOK src then do
    let b ← prepare input E src fuel
    build b E src fuel ext safety eqL pg
  else .error .source

end Mettapedia.Languages.Lean.Spec.Nested.Spelling
