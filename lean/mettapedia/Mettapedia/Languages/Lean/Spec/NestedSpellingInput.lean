module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRows

/-!
# Constructor spellings from the two signatures

A declared constructor is opened at the source parameters. An installed
one is specialized at the actual written prefix of a queued request.
Neither operation reconstructs an annotation from the erased type.
Missing material leaves the reading unresolved.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling

open _root_.Lean (Name)

structure Input where
  profile : Profile
  levels : List Name
  declared : Name → Option _root_.Lean.Expr
  installed : Name → Option (List Name × _root_.Lean.Expr)

/-- The level parameter order belongs to the declaration that supplied
the type. A mismatch of the ordinary type cannot be excused by labels. -/
def fetch (p : Profile) (width : Nat) (type : Expr) :
    Option (List Name × _root_.Lean.Expr) → Except Error Term
  | none => .error .inference
  | some (us,raw) =>
    if us.length = width ∧ us.Nodup then
      match read p us 0 raw with
      | some a => if a.erase = type then .ok a else .error .source
      | none => .error .source
    else .error .source

variable {p : Profile} {width : Nat} {T : Expr} {s : Option (List Name × _root_.Lean.Expr)}
    {t : Term} {input : Input} {E : Env} {src : InductDecl} {q : Book} {e : Entry}
    {loaded : Loaded} {xs : List Term}

theorem fetch_sound (ok : fetch p width T s = .ok t) :
    t.erase = T ∧ ∃ us raw, s = some (us,raw) ∧ us.length = width ∧ us.Nodup ∧
      read p us 0 raw = some t ∧ Source.read us 0 raw = some T := by
  cases s with
  | none => contradiction
  | some pair =>
    obtain ⟨us,raw⟩ := pair
    rw [fetch] at ok
    split at ok
    · rename_i names
      split at ok
      · rename_i a text
        split at ok
        · rename_i ty
          cases ok
          exact ⟨ty,us,raw,rfl,names.1,names.2,text,by rw [← read_erase p,text,Option.map_some,ty]⟩
        · contradiction
      · contradiction
    · contradiction

def Input.source (input : Input) (src : InductDecl) (c : Telescope) : Except Error Term := do
  let a ← fetch input.profile src.uvars (Expr.forallTel c.params c.body)
    ((input.declared c.name).map (fun raw => (input.levels,raw)))
  match a.openBody c.params.length with
  | some b => return b
  | none => throw .inference

theorem source_body {c : Telescope} (ok : input.source src c = .ok t) :
    t.erase = c.body := by
  unfold Input.source at ok
  obtain ⟨a,obtained,rest⟩ := bind_ok.mp ok
  split at rest
  · rename_i b opened
    cases pure_ok.mp rest
    obtain ⟨ps,body⟩ := Term.opened opened
    rw [(fetch_sound obtained).1,Expr.peelForall_forallTel] at body
    exact (Prod.mk.inj (Option.some.inj body)).2.symm
  · contradiction

def Input.specialized (input : Input) (E : Env) (e : Entry) (atCtor : Name × Nat) :
    Except Error Term := do
  match E.lookup atCtor.1 with
  | some (.ctorInfo _ U type ..) =>
    let a ← fetch input.profile U type (input.installed atCtor.1)
    match a.specialize e.request.container.levels e.written with
    | some b => return b
    | none => throw .inference
  | _ => throw .constructor

/-- The selected installed name, levels, parameters and constructor
ordinal all come from the same semantic row. -/
theorem specialized_body {atCtor : Name × Nat} {c : Telescope} {temp : Name}
    (paired : e.request.container.args = e.written.map Term.erase)
    (entry : InstalledCtor E src e.request.container temp atCtor c)
    (ok : input.specialized E e atCtor = .ok t) : t.erase = c.body := by
  obtain ⟨type,risk,lookup,_,specialized,_⟩ := entry
  rw [Input.specialized,lookup] at ok
  obtain ⟨a,obtained,rest⟩ := bind_ok.mp ok
  split at rest
  · rename_i b applied
    cases pure_ok.mp rest
    have result := Term.specialize_sound applied e.request.container.name
    rw [(fetch_sound obtained).1,← paired] at result
    exact Option.some.inj (result.symm.trans specialized)
  · contradiction

def Input.first (input : Input) (src : InductDecl) (ts : List Telescope) :=
  ts.mapM (input.source src)

def Input.later (input : Input) (E : Env) (e : Entry) (loaded : Loaded) :=
  loaded.copy.ctors.zipIdx.mapM (input.specialized E e)

theorem first_body {ts : List Telescope} (ok : input.first src ts = .ok xs) :
    xs.map Term.erase = ts.map Telescope.body :=
  (aligned_maps (mapM_ok.mp ok) fun _ _ h => (source_body h).symm).symm

theorem later_body (valid : Valid E src q) (whereAt : e ∈ q.entries)
    (issued : load E src e.request = .ok loaded)
    (ok : input.later E e loaded = .ok xs) :
    xs.map Term.erase = loaded.row.ctors.map Telescope.body := by
  obtain ⟨key,_,installed⟩ := load_sound issued
  have indexed := installed.constructors
  rw [key] at indexed
  have bodies := mapM_ok.mp ok
  suffices paired : ∀ {ps : List (Name × Nat)} {ys : List Term} {ts : List Telescope},
      List.Forall₂ (InstalledCtor E src e.request.container loaded.row.name) ps ts →
      List.Forall₂ (fun p y => input.specialized E e p = .ok y) ps ys →
      ys.map Term.erase = ts.map Telescope.body from paired indexed bodies
  intro ps ys ts left right
  induction left generalizing ys with
  | nil => cases right; rfl
  | cons a _ ih =>
    cases right with
    | cons h tail =>
      rw [List.map_cons,List.map_cons,specialized_body (valid.paired _ whereAt) a h,ih tail]

end Mettapedia.Languages.Lean.Spec.Nested.Spelling
