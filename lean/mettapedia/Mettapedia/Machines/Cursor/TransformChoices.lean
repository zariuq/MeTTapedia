module

public import Mettapedia.Machines.Cursor.OrderedAlternatives
public import Mettapedia.Machines.Step.FiringLibrary

/-!
# Ordered choices for a library transform

A pattern asks the store for one occurrence at a time. A question about
an entire region yields one reply after observing the region. Bindings
and the read and take footprint are carried forward together. Selection
is nested, first over proposals at entry and then over the guided kernel
of each branch. The current store for a branch can differ from the store
at entry.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.TransformChoices

open Mettapedia.Languages.MeTTa.PeTTa.LibTransform
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK
open OrderedAlternatives

abbrev Row := Subst × Footprint

inductive Input where
  | occurrence (a : Atom)
  | question

abbrev Step := Port Row Input

/-- Scalar questions can refuse a row or extend its current environment. -/
def scalar (ask : Row → Option Row) : Step where
  entries _ := [.question]
  bind r _ := (ask r).toList

def port (s : Store) (firing : Bool) : Conj → Step
  | .pat mode p =>
    { entries := fun _ => s.map Input.occurrence
      bind := fun r input =>
        match input with
        | .question => []
        | .occurrence a =>
          ((matchAtom r.1 p a).map fun τ => (τ,r.2 ++ [(mode,a)])).toList }
  | .as p a => scalar fun r => (matchAtom r.1 p a).map fun τ => (τ,r.2)
  | .absent q => scalar fun r => if jointIn s r.1 q.parts = [] then some r else none
  | .unique m q => scalar fun r =>
    match jointIn s r.1 q.parts with
    | [t] => some (t.1,r.2 ++ t.2.map fun a => (m,a))
    | _ => none
  | .collect m q c => scalar fun r =>
    let rows := (collected s r.1 m q).map Prod.snd
    (matchAtom r.1 c (q.collection rows)).map fun τ =>
       (τ,r.2 ++ collectTakes s firing m q rows)

def ports (s : Store) (firing : Bool) (cs : List Conj) : List Step :=
  cs.map (port s firing)

def extend (before : Footprint) (r : Row) : Row := (r.1,before ++ r.2)

private theorem ask_one (f : Row → Option Row) (ps : List Step) (x : Row) :
    run (scalar f :: ps) x =
      match f x with
      | none => []
      | some y => run ps y := by
  cases h : f x <;> simp [run,scalar,h]

private theorem stored (s : Store) (σ : Subst) (m : Mode) (p : Atom)
    (fp : Footprint) (ps : List Step) (f : Bool) :
    run (port s f (.pat m p) :: ps) (σ,fp) =
      (matchesIn s σ p).flatMap fun t => run ps (t.1,fp ++ [(m,t.2)]) := by
  simp only [run,port,matchesIn,List.flatMap_map]
  induction s with
  | nil => rfl
  | cons a rest ih =>
    cases h : matchAtom σ p a <;> simp [h,ih]

/-- Every prefix, every incoming substitution and every store, at proposal
time and at commit time. The equality retains order and duplicate matches. -/
theorem rows (s : Store) (f : Bool) (cs : List Conj) (σ : Subst) (fp : Footprint) :
    run (ports s f cs) (σ,fp) = (walk s f σ cs).map (extend fp) := by
  induction cs generalizing σ fp with
  | nil => simp [ports,run,walk,extend]
  | cons c cs ih =>
    change run (port s f c :: ports s f cs) (σ,fp) = _
    cases c with
    | pat m p =>
      rw [stored,walk,List.map_flatMap]
      congr 1
      funext t
      simp [ih,extend,Function.comp_def]
    | «as» p a =>
      simp only [port,ask_one,walk]
      cases h : matchAtom σ p a <;> simp [ih]
    | absent q =>
      simp only [port,ask_one,walk]
      by_cases h : jointIn s σ q.parts = [] <;> simp [h,ih]
    | unique m q =>
      simp only [port,ask_one,walk]
      cases jointIn s σ q.parts with
      | nil => rfl
      | cons t ts =>
        cases ts with
        | nil => simp [ih,extend,Function.comp_def]
        | cons => rfl
    | collect m q c =>
      simp only [port,ask_one,walk]
      cases matchAtom σ c (q.collection ((collected s σ m q).map Prod.snd)) <;>
        simp [ih,extend,Function.comp_def]

theorem rows_start (s : Store) (f : Bool) (cs : List Conj) (σ : Subst) :
    run (ports s f cs) (σ,[]) = walk s f σ cs := by
  have h : extend [] = id := by funext r; simp [extend]
  simp [rows,h]

/-- A storage key is a necessary test only. The matcher still sees every
row the key lets through. It uses bindings obtained at earlier ports. -/
structure Index where
  may : Subst → Atom → Atom → Bool
  hit : ∀ σ p a τ, matchAtom σ p a = some τ → may σ p a = true

def Index.selected (index : Index) : Conj → Row → Input → Bool
  | .pat _ p, r, .occurrence a => index.may r.1 p a
  | _, _, _ => true

theorem Index.covers (index : Index) (s : Store) (f : Bool) (c : Conj) :
    (port s f c).Covers (index.selected c) := by
  intro r input _stored active
  cases c <;> cases input <;> try rfl
  rename_i mode p a
  cases e : matchAtom r.1 p a with
  | some τ => exact index.hit _ _ _ _ e
  | none => simp [port,e] at active

def Index.compile (index : Index) (s : Store) (f : Bool) (cs : List Conj) : List Step :=
  cs.map fun c => (port s f c).narrow (index.selected c)

theorem Index.exact (index : Index) (s : Store) (f : Bool) (cs : List Conj) (r : Row) :
    run (index.compile s f cs) r = run (ports s f cs) r := by
  induction cs generalizing r with
  | nil => rfl
  | cons c cs ih =>
    change run ((port s f c).narrow (index.selected c) :: index.compile s f cs) r =
      run (port s f c :: ports s f cs) r
    rw [run,funext ih,run]
    simp only [Port.narrow]
    apply filter_flatMap
    intro i h nonempty
    apply index.covers s f c r i h
    intro empty
    exact nonempty (by rw [empty]; rfl)

theorem index_run (i : Index) (s : Store) (f : Bool) (cs : List Conj) (σ : Subst) :
    run (i.compile s f cs) (σ,[]) = walk s f σ cs :=
  (i.exact s f cs _).trans (rows_start s f cs σ)

variable {A : Type}

/-- An `all` extension contributes all its rows to the same candidate.
An empty extension changes the emitted list, never the kernel's takes. -/
def expand (i : Index) (s : Store) (ext : Option (List Conj)) (r : Row) : Candidate :=
  ⟨r.2, match ext with
        | none => [(r.1,[])]
        | some cs => run (i.compile s true cs) (r.1,[])⟩

theorem expansion (i : Index) (s : Store) (g : Footprint) (src : Sources) :
    (run (i.compile s true (guided src.kernel g ++ src.choice)) ([],[])).map
      (expand i s src.every) = candidates s g src := by
  rw [index_run,candidates]
  congr 1
  funext r
  simp only [expand,index_run]
  cases src.every <;> rfl

def accept (s : Store) (emit : Subst → List A) (c : Candidate) :
    Option (Store × List A) :=
  if valid s c.footprint then some (commit c.footprint s, c.instances emit)
  else none

def branch (i : Index) (s : Store) (g : Footprint) (src : Sources)
    (emit : Subst → List A) : Option (Store × List A) :=
  first? (fun r => accept s emit (expand i s src.every r))
    (i.compile s true (guided src.kernel g ++ src.choice)) ([],[])

private theorem validate_rows (i : Index) (s : Store) (emit : Subst → List A)
    (ext : Option (List Conj)) (rs : List Row) :
    rs.findSome? (fun r => accept s emit (expand i s ext r)) =
      ((rs.map (expand i s ext)).find? (fun c => valid s c.footprint)).map
        (fun c => (commit c.footprint s,c.instances emit)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.findSome?, List.map_cons,List.find?_cons]
    unfold accept
    cases valid s (expand i s ext r).footprint
    · exact ih
    · rfl

theorem branch_eq (i : Index) (s : Store) (g : Footprint) (src : Sources)
    (emit : Subst → List A) :
    branch i s g src emit = fire s g src emit := by
  rw [branch,first_correct,validate_rows,expansion]
  rfl

/-- Proposals are made against the entry view. Each is retried against the store
of the attempt. A first admitted candidate stops the search before output. -/
def select (i : Index) (entry now : Store) (src : Sources) (emit : Subst → List A) :
    Option (Store × List A) :=
  first? (fun r => branch i now r.2 src emit) (i.compile entry false src.kernel) ([],[])

theorem selection (i : Index) (entry now : Store) (src : Sources)
    (emit : Subst → List A) :
    select i entry now src emit =
      (proposals entry src).findSome? (fun g => fire now g src emit) := by
  rw [select,first_correct,index_run,proposals]
  induction walk entry false [] src.kernel with
  | nil => rfl
  | cons r rs ih =>
    rw [List.findSome?,List.map_cons,List.findSome?,branch_eq,ih]

theorem first_firing (i : Index) (s : Store) (src : Sources)
    (emit : Subst → List A) :
    select i s s src emit = fireFirst s src emit := selection i s s src emit

/-- The selected kernel and all its extensions taken together remove
exactly their accepted takes. This also applies when the output is empty. -/
theorem conservation {i : Index} {entry s finalState : Store} {src : Sources}
    {emit : Subst → List A} {out : List A}
    (h : select i entry s src emit = some (finalState,out)) :
    ∃ g ∈ proposals entry src, ∃ c ∈ candidates s g src,
      valid s c.footprint = true ∧ out = c.instances emit ∧
      (s : Multiset Atom) = (finalState : Multiset Atom) + (takes c.footprint : Multiset Atom) := by
  rw [selection,List.findSome?_eq_some_iff] at h
  obtain ⟨before,g,after,props,ok,_⟩ := h
  obtain ⟨prefixRows,c,suffixRows,rowsEq,_,allowed,same,outputs⟩ := fire_eq_some_iff.mp ok
  exact ⟨g,by simp [props],c,by simp [rowsEq],allowed,outputs,by rw [same]; exact commit_add_takes allowed⟩

private theorem referenced {s : Store} {src : Sources} {g : Footprint} {c : Candidate}
    (mem : c ∈ candidates s g src) : ∀ a ∈ reads c.footprint, a ∈ s := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
  intro a ha
  rcases List.mem_append.mp (mem_reads.mp ha) with here | more
  · exact (walk_sound hk).2 _ here
  · obtain ⟨r,hr,inRow⟩ := List.mem_flatMap.mp more
    cases h : src.every with
    | none =>
      simp only [h,List.mem_singleton] at hr
      subst r
      cases inRow
    | some cs =>
      simp only [h] at hr
      exact (walk_sound hr).2 _ inRow

open Mettapedia.Machines.Step.FiringLibrary in
/-- Each selection is enabled in the state of the attempt and has the
effect of a firing of the multiset algebra. No groundness or disjointness
of the entry and current stores is required. -/
theorem enabled {i : Index} {entry s finalState : Store} {src : Sources}
    {emit : Subst → List A} {out : List A}
    (h : select i entry s src emit = some (finalState,out)) :
    ∃ c : Candidate, (ofFootprint c.footprint).Enabled (s : Multiset Atom) ∧
      (ofFootprint c.footprint).fire (s : Multiset Atom) = (finalState : Multiset Atom) ∧
      out = c.instances emit := by
  obtain ⟨_,_,c,mem,accepted,outputs,removed⟩ := conservation h
  refine ⟨c,(enabled_iff ..).mpr ⟨accepted,referenced mem⟩,?_,outputs⟩
  rw [fire_eq_commit,commit_coe,removed,add_tsub_cancel_right]

/-- A concrete key that incorporates variables already bound at this
prefix. Free variables put no restriction on the selection. -/
def key (σ : Subst) (p a : Atom) : Bool :=
  match p with
  | .var v => match σ.lookup v with
    | some b => decide (a = b)
    | none => true
  | .symbol _ | .grounded _ => decide (p = a)
  | .expression [] => decide (a = .expression [])
  | .expression (_ :: _) =>
    match a with
    | .expression (_ :: _) => true
    | _ => false

def rigid : Index where
  may := key
  hit σ p a τ h := by
    cases matchAtom_sound h with
    | var_fresh v | var_bound v => simp [key,v]
    | symbol | grounded | expr_nil | expr_cons => simp [key]

section Controls

private def p : Atom := .symbol "p"
private def q : Atom := .symbol "q"
private def dup : Sources := ⟨[.pat .take p,.pat .take p],[],none⟩
private def quiet : Sources := ⟨[.pat .take p],[],some [.pat .read q]⟩

example : key [("x",p)] (.var "x") q = false := by decide
example : key [] (.var "x") q = true := by decide

example : select rigid [p,p] [p,p] dup (fun _ => [1]) = some ([],[1]) := by
  rw [first_firing]
  decide

example : select rigid [p,p] [p] dup (fun _ => [1]) = none := by
  rw [selection]
  decide

example : select rigid [p] [p] quiet (fun _ => [1]) = some ([],[]) := by
  rw [first_firing]
  decide

end Controls

end Mettapedia.Machines.Cursor.TransformChoices
