module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentTelescopes

/-!
# Shared syntax of movements with dependent premises

Read declarations from the selected application before separating
their uses. Ordinary object declarations keep the original theory
expressions, arguments and joins. The dependent inference vocabulary
contains the issuing applications and their actual predecessors.
Both observations retain shared argument identity through aliases.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.JointDeclarations

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node)
open JudgmentTelescopes (Section Library)
open ParametricAssembly (Source Layer Link)

inductive Role
  | movement
  | inference
  | object
  deriving DecidableEq

def role (raw : Atom) : Decode Role := do
  match ← node raw with
  | ("BJudgments",_) | ("BInferences",_)
  | ("BInductives",_) | ("BOperations",_) => return .inference
  | ("BRewrites",_) | ("BEquations",_) => return .movement
  | _ => return .object

/-- A shared object is visible on both sides. A declaration specific
to one side has its exports interpreted there. Positions count only
the exports and replacements in one theory, in their original order. -/
def retain {A} (roles : List Role) (xs : List A) : List A :=
  xs.zipIdx.filterMap fun (x,i) =>
    if roles[i]? = some .inference then none else some x

theorem retained {A} (roles : List Role) (xs : List A) {i : Nat} {x : A}
    (here : xs[i]? = some x) (shared : roles[i]? ≠ some .inference) :
    x ∈ retain roles xs :=
  List.mem_filterMap.mpr ⟨(x,i),List.mk_mem_zipIdx_iff_getElem?.mpr here,by simp [shared]⟩

def actions : List Role → List Block → List Block
  | _,[] => []
  | rs,.exports es :: bs => .exports (retain rs es) :: actions (rs.drop es.length) bs
  | rs,.replacements ds :: bs => .replacements (retain rs ds) :: actions (rs.drop ds.length) bs
  | rs,b :: bs => b :: actions rs bs

abbrev Projection := String → List Role

/-- All ordinary object blocks remain in their own theories. In
particular, constructing a copy of the object theory separately on
each side of a join cannot make those applications identical. -/
def hostTheory (roles : Projection) (src : Source Atom) (t : Theory) : Decode Theory := do
  let some all := src.blocks.lookup t.name | throw s!"missing declarations for {t.name}"
  let blocks ← all.filterM fun b => do return (← role b) != .inference
  if blocks.isEmpty then return t
  let terms ← (blocks.mapM LbnfDecode.block).run' (t.name,0)
  let parent := match t.body with
    | .extend none [] => none
    | e => some e
  return {t with body := .extend parent (actions (roles t.name) terms)}

def host (roles : Projection) (src : Source Atom) : Decode Document := do
  let ts ← src.spine.theories.mapM (hostTheory roles src)
  return ⟨{src.spine with theories := ts},[]⟩

def Preserves (t u : Theory) :=
  t.name = u.name ∧ t.params = u.params ∧
    (u.body = t.body ∨ ∃ bs, u.body = .extend (some t.body) bs ∨
      (t.body = .extend none [] ∧ u.body = .extend none bs))

theorem theory_kept {roles : Projection} {src : Source Atom} {t u : Theory}
    (yes : hostTheory roles src t = .ok u) : Preserves t u := by
  unfold hostTheory at yes
  split at yes
  · obtain ⟨bs,_,yes⟩ := SortReadback.bind_ok yes
    split at yes
    · obtain rfl := Except.ok.inj yes
      exact ⟨rfl,rfl,.inl rfl⟩
    obtain ⟨ts,_,eq⟩ := SortReadback.bind_ok yes
    obtain rfl := Except.ok.inj eq
    refine ⟨rfl,rfl,.inr ⟨actions (roles t.name) ts,?_⟩⟩
    dsimp only
    split
    · exact .inr ⟨by assumption,rfl⟩
    · exact .inl rfl
  · contradiction

/-- The selected source, argument list and every enclosing expression
are kept, including any sharing and names of formal parameters. -/
theorem host_kept {roles : Projection} {src : Source Atom} {doc : Document} (h : host roles src = .ok doc) :
    src.spine.entry = doc.presentation.entry ∧ src.spine.imports = doc.presentation.imports ∧
      List.Forall₂ Preserves src.spine.theories doc.presentation.theories := by
  unfold host at h
  obtain ⟨ts,hs,eq⟩ := SortReadback.bind_ok h
  obtain rfl := Except.ok.inj eq
  clear h eq
  refine ⟨rfl,rfl,?_⟩
  generalize src.spine.theories = items at hs ⊢
  induction items generalizing ts with
  | nil => cases hs; exact .nil
  | cons t others ih =>
    rw [List.mapM_cons] at hs
    obtain ⟨u,first,more⟩ := SortReadback.bind_ok hs
    obtain ⟨rest,tail,endOfList⟩ := SortReadback.bind_ok more
    obtain rfl := Except.ok.inj endOfList
    exact .cons (theory_kept first) (ih rest tail)

structure Part where
  link : Link
  body : List Section

def Part.issues (p : Part) : Bool :=
  p.body.any fun
    | .judgments _ | .inferences _ | .objects (.inductives _) | .objects (.operations _) => true
    | _ => false

/-- The input order is topological. A demand for an application
propagates to its parents, including shared or reordered arguments. -/
def needed : List Part → List Nat
  | [] => []
  | p :: ps =>
    let rest := needed ps
    if p.issues || p.link.id ∈ rest then p.link.id :: p.link.parents ++ rest else rest


/-- Start with a declaration, follow its typed predecessors, and
allow intervening independent declarations. The resulting evidence
is a finite path of support for the requested application. -/
inductive Demand : List Part → Nat → Prop
  | issues {p : Part} {ps : List Part} (h : p.issues) : Demand (p :: ps) p.link.id
  | earlier {p : Part} {ps : List Part} {i} (h : Demand ps i) : Demand (p :: ps) i
  | parent {p : Part} {ps : List Part} {i}
      (h : Demand (p :: ps) p.link.id) (m : i ∈ p.link.parents) : Demand (p :: ps) i

theorem needed_iff {ps : List Part} {i : Nat} : i ∈ needed ps ↔ Demand ps i := by
  constructor
  · intro h
    induction ps generalizing i with
    | nil => cases h
    | cons p ps ih =>
      rw [needed] at h
      split at h
      · rename_i keep
        have atSite : Demand (p :: ps) p.link.id := by
          simp only [Bool.or_eq_true,decide_eq_true_eq] at keep
          exact keep.elim Demand.issues (fun h => Demand.earlier (ih h))
        rcases List.mem_append.mp h with here | later
        · rcases List.mem_cons.mp here with rfl | m
          · exact atSite
          · exact .parent atSite m
        · exact .earlier (ih later)
      · exact .earlier (ih h)
  · intro h
    induction h with
    | issues h => simp [needed,h]
    | earlier _ ih =>
      rw [needed]
      split
      · exact List.mem_append_right _ ih
      · exact ih
    | @parent p ps i _ m ih =>
      rw [needed] at ih ⊢
      split
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ m)
      · rename_i no
        have absent : p.link.id ∉ needed ps := fun here => no (by simp [here])
        exact (absent (by simpa [no] using ih)).elim

theorem inherited {ps : List Part} {p : Part} (here : p ∈ ps) (used : p.issues) :
    p.link.id ∈ needed ps ∧ p.link.parents ⊆ needed ps := by
  induction ps with
  | nil => contradiction
  | cons q qs ih =>
    rcases List.mem_cons.mp here with rfl | later
    · simp [needed,used]
    · have h := ih later
      rw [needed]
      split
      · exact ⟨List.mem_append_right _ h.1,fun x mem => List.mem_append_right _ (h.2 mem)⟩
      · exact h

def selected (ps : List Part) :=
  let ids := needed ps
  if ids.isEmpty then ps else ps.filter fun p => ids.contains p.link.id

theorem selected_issuer {ps : List Part} {p : Part} (here : p ∈ ps) (used : p.issues) :
    p ∈ selected ps := by
  have issued := (inherited here used).1
  dsimp only [selected]
  split <;> simp [here,issued]


private theorem noClaims {p : Part} (skip : p.issues ≠ true) :
    JudgmentTelescopes.headers p.body = [] ∧ JudgmentTelescopes.inferences p.body = [] := by
  obtain ⟨site,xs⟩ := p
  simp only [Part.issues] at skip
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [ne_eq,List.any_cons,Bool.or_eq_true,not_or] at skip
    cases x with
    | objects => exact ih skip.2
    | _ => exact (skip.1 rfl).elim

/-- Selection keeps every inference and judgment in source order,
including repeated declarations with different positions. -/
theorem declarations (ps : List Part) :
    JudgmentTelescopes.headers ((selected ps).flatMap Part.body) =
      JudgmentTelescopes.headers (ps.flatMap Part.body) ∧
    JudgmentTelescopes.inferences ((selected ps).flatMap Part.body) =
      JudgmentTelescopes.inferences (ps.flatMap Part.body) := by
  dsimp only [selected]
  split
  · exact ⟨rfl,rfl⟩
  rename_i nonempty
  clear nonempty
  let test (p : Part) := (needed ps).contains p.link.id
  have covers (p : Part) (mem : p ∈ ps) (used : p.issues) : test p :=
    List.contains_iff_mem.mpr (inherited mem used).1
  change JudgmentTelescopes.headers ((ps.filter test).flatMap Part.body) = _ ∧
    JudgmentTelescopes.inferences ((ps.filter test).flatMap Part.body) = _
  generalize test = keep at covers ⊢
  clear test
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨forms,rules⟩ := ih (fun q m => covers _ (List.mem_cons_of_mem _ m))
    by_cases valid : keep p
    · simp [valid,JudgmentTelescopes.headers_append,JudgmentTelescopes.inferences_append,forms,rules]
    · obtain ⟨a,b⟩ := noClaims (p := p) (fun u => valid (covers p List.mem_cons_self u))
      simp [valid,JudgmentTelescopes.headers_append,JudgmentTelescopes.inferences_append,forms,rules,a,b]

def localParts (xs : List Atom) : Decode (List Section) := do
  let active ← xs.filterM fun b => do return (← role b) != .movement
  active.mapM JudgmentTelescopes.sectionOf

#print axioms needed_iff
#print axioms declarations
#print axioms host_kept
#print axioms selected_issuer

end Mettapedia.GSLT.LanguageDef.ModuleSource.JointDeclarations
