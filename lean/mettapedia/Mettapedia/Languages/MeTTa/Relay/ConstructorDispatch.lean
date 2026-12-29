module

import all Init.Prelude
public import Mettapedia.Languages.MeTTa.Relay.ConstructorFrontier
public import Mettapedia.Languages.MeTTa.Relay.FamilyRelocation

/-!
# Dispatch by the actual head of a delayed constructor

The relational rule can stop reading at any subterm of a subject.
For a generated row it suffices to read all operands down to the
declared constructor, exactly once. Index comparison is an input to
this computation; using its answer in conversion has further premises.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ConstructorFiring

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths
open InductionArticle (Term Valid)
open InductionClient (Request)
open EquationTemplate

variable {n m k : Nat} {q : Request} {i : Fin q.family.constructors.length}
    {xs : List (Term n)} {a : Await n} {f v u : Term n}

def compareAt (join : Term n → Term n → Bool) : Nat → Term n → Term n → Bool
  | 0, f, g => decide (f = g)
  | j+1, .app f x, .app g y => compareAt join j f g && join x y
  | _+1, _, _ => false

variable (join : Term n → Term n → Bool)

theorem compare_iff {g : Term n} :
    compareAt join k f g = true ↔ Same (fun x y => join x y = true) k f g := by
  constructor
  · induction k generalizing f g with
    | zero =>
      simp only [compareAt,decide_eq_true_eq]
      rintro rfl
      exact .fixed _
    | succ k ih =>
      unfold compareAt
      split <;> simp_all only [Nat.succ.injEq, Bool.and_eq_true, Bool.false_eq_true,
        false_implies, Nat.succ_ne_zero]
      rintro ⟨prior,last⟩
      exact .compare (ih prior) last
  intro same
  induction same with
  | fixed => simp [compareAt]
  | compare _ yes ih => simp only [compareAt,ih,yes,Bool.and_self]

def applyRow (key : DeclName) (a : Await n) (f v : Term n) : Option (Term n) := do
  let ys ← spine key v []
  let .pair (.app g seen) out ← feed a.tail ys | none
  if seen = v ∧ compareAt join a.indices f g = true then some out else none

theorem applyRow_iff {key : DeclName} :
    applyRow join key a f v = some u ↔
      ∃ ys g, spine key v [] = some ys ∧
        feed a.tail ys = some (.pair (.app g v) u) ∧
        Same (fun x y => join x y = true) a.indices f g := by
  constructor
  · intro step
    unfold applyRow at step
    obtain ⟨ys,here,tail⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨answer,sent,ending⟩ := Option.bind_eq_some_iff.mp tail
    split at ending <;> try contradiction
    split at ending <;> try contradiction
    rename_i ok
    cases ending
    obtain ⟨rfl,same⟩ := ok
    exact ⟨ys,_,here,sent,(compare_iff join).mp same⟩
  rintro ⟨ys,g,found,sent,same⟩
  simp [applyRow,found,sent,(compare_iff join).mpr same]

def execute (q : Request) (i : Fin q.family.constructors.length)
    (xs : List (Term m)) (σ : Sub Nat m n) (v : Term m) : Option (Term n) := do
  let a ← prepare q i xs
  applyRow join q.family.constructors[i].label (a.change σ)
    (subst σ (applyArgs (.const q.key) xs)) (subst σ v)

private theorem full_operands {key : DeclName} {ys : List (Term n)}
    (found : spine key v [] = some ys) : Operands v [] ys := by
  have same := spine_sound key found
  rw [applyArgs_nil] at same
  rw [← same]
  simpa only [List.append_nil] using operands key ys []

/-- The row's generated left side forces the particular full spine.
A proof of the reference relation may search at all prefixes; the
algorithm uses only the one reaching the declared constructor. -/
theorem exact_at (ok : Valid q.family) (made : prepare q i xs = some a) :
    applyRow join q.family.constructors[i].label a (applyArgs (.const q.key) xs) v = some u ↔
      Layer (fun x y => join x y = true) q i (.app (applyArgs (.const q.key) xs) v) u := by
  rw [applyRow_iff]
  constructor
  · rintro ⟨ys,g,found,sent,same⟩
    exact no_invention ok (split_at_subject.mpr
      ⟨a,made,ys,g,full_operands found,sent,same⟩)
  intro step
  obtain ⟨w,e,code,f,z,args,ys,mid,g,width,built,packed,shape,read,found,first,second,indices⟩ :=
    realizes_with (read := fun z ys => spine q.family.constructors[i].label z [] = some ys)
      (fun ys => by simp [spine_apply,spine]) ok step
  obtain ⟨rfl,rfl⟩ := Tm.app.inj shape.symm
  simp [spine_apply,spine] at read
  subst args
  have earlier : prepare q i xs = some ⟨w - q.family.params,mid⟩ := by
    simp only [prepare,width,built,Option.bind_eq_bind,Option.bind_some,packed,first]
    rfl
  cases Option.some.inj (earlier.symm.trans made)
  exact ⟨ys,g,found,second,indices⟩

variable {ys : List (Term m)} {σ : Sub Nat m n} {subject : Term m}

theorem execute_iff (ok : Valid q.family) :
    execute join q i ys σ subject = some u ↔ Layer (fun x y => join x y = true) q i
      (subst σ (.app (applyArgs (.const q.key) ys) subject)) u := by
  cases h : prepare q i ys with
  | none =>
    rw [refine_iff ok]
    simp [execute,h]
  | some a =>
    have made := prepare_natural i ys σ
    rw [h,Option.map_some] at made
    simp only [execute,h,Option.bind_eq_bind,Option.bind_some,subst,subst_applyArgs]
    exact exact_at join ok made

abbrev Table (k : Nat) := List (DeclName × Await k)

def compile (q : Request) (rows : List (Fin q.family.constructors.length))
    (xs : List (Term m)) : Table m :=
  rows.filterMap fun i => (prepare q i xs).map fun entry =>
    (q.family.constructors[i].label, entry)

def dispatch (σ : Sub Nat m n) (f v : Term m) (table : Table m) : Option (Term n) :=
  table.findSome? fun row => applyRow join row.1 (row.2.change σ) (subst σ f) (subst σ v)

private theorem dispatch_cons {is : List (Fin q.family.constructors.length)} :
    dispatch join σ (applyArgs (.const q.key) ys) subject (compile q (i :: is) ys) =
      (execute join q i ys σ subject).or
        (dispatch join σ (applyArgs (.const q.key) ys) subject (compile q is ys)) := by
  cases h : prepare q i ys <;> simp [execute,h,compile,dispatch,List.findSome?]
  split <;> simp_all

/-- Selection returns one constructor step, independent of the order
of the admitted rows. This is not a deduplication rule for search. -/
theorem dispatch_iff (ok : Valid q.family) (rows : List (Fin q.family.constructors.length)) :
    dispatch join σ (applyArgs (.const q.key) ys) subject (compile q rows ys) = some u ↔
    ∃ i ∈ rows, Layer (fun x y => join x y = true) q i
      (subst σ (.app (applyArgs (.const q.key) ys) subject)) u := by
  induction rows with
  | nil => simp [compile,dispatch]
  | cons i is ih =>
    rw [dispatch_cons]
    cases h : execute join q i ys σ subject with
    | none =>
      change dispatch join σ _ _ _ = some u ↔ _
      rw [ih]
      constructor
      · rintro ⟨j,hj,step⟩
        exact ⟨j,List.mem_cons_of_mem _ hj,step⟩
      rintro ⟨j,hj,step⟩
      rcases List.mem_cons.mp hj with rfl | inTail
      · have someResult := (execute_iff join ok).mpr step
        rw [h] at someResult
        contradiction
      exact ⟨j,inTail,step⟩
    | some y =>
      have here := (execute_iff join ok).mp h
      change some y = some u ↔ _
      constructor
      · rintro eq
        cases eq
        exact ⟨i,List.mem_cons_self,here⟩
      rintro ⟨j,_,other⟩
      exact congrArg some (deterministic ok (realizes ok here) (realizes ok other)).2

namespace Signal

def plan (rows : List (Fin request.family.constructors.length)) :=
  compile request rows (header (n := 1))

def atLight (rows : List (Fin request.family.constructors.length)) (name : DeclName) :=
  dispatch (n := 0) (fun x y => decide (x = y)) (subst0 (.const name))
    (applyArgs (.const request.key) header) (.var 0) (plan rows)

theorem dispatch_lights :
    let redRow : Fin request.family.constructors.length := ⟨0, by decide⟩
    let greenRow : Fin request.family.constructors.length := ⟨1, by decide⟩
    atLight [greenRow,redRow] `red = some (.const `stop) ∧
    atLight [redRow,greenRow] `green = some (.const `go) ∧
    atLight [redRow] `green = none ∧
    atLight [redRow,greenRow] `absent = none := by
  decide +kernel

end Signal

open InterfaceRelocation SignatureFormation TransparentComparison
open TypedEquality TypedEquality.Normalization
open ProductRecursion (send)
open ConstructorLayer (meaning)
open InductionEquations (Arguments law)

variable {S : Setting Tower.Head Nat} {Γ : Ctx Tower.Head k}
    {s t : Frame} {p : Reading s} {r : Reading t} {θ : Sub Tower.Head r.size k}

/-- Only the retained constructor equations are needed. The comparison
procedure proposes joins; typing at their dependent domains is a
separate obligation. The receiving interpretation supplies the names
of both sides. No evidence is requested about an erased alternative. -/
theorem dispatch_at (valid : Valid q.family) (rows : List (Fin q.family.constructors.length))
    (h : Link S.R p r) (env : SubstMor S.R r.target Γ θ)
    (locals : Sub Tower.Head n k) (formed : CtxFormed S.R Γ) (facts : FormFacts S.R S.roles)
    (laws : ∀ i ∈ rows, ∃ eq, law q i.val = some eq ∧ Agrees S.R s p eq.compare)
    (known : Knows s (subst σ (.app (applyArgs (.const q.key) ys) subject)))
    (hit : dispatch join σ (applyArgs (.const q.key) ys) subject (compile q rows ys) = some u) :
    let read := send sortAt (meaning p (subComp θ h.values)) locals
    let dest := send sortAt (meaning r θ) locals
    let x := subst σ (.app (applyArgs (.const q.key) ys) subject)
    Knows s u ∧ read u = dest u ∧
    ∃ i ∈ rows, ∃ eq header fields indices supplied major,
      law q i.val = some eq ∧ Agrees S.R t r eq.compare ∧
      List.Forall₂ (fun x y => join x y = true) supplied indices ∧
      x = .app (applyArgs (applyArgs (.const q.key) header) supplied) major ∧
      ∀ A D (B : Tm Tower.Head (k+1)),
        let args := (header ++ fields).map read
        Typed S.R Γ (read (applyArgs (.const q.key) header)) A →
        Arguments S.R Γ A (indices.map read) (supplied.map read) (.pi D B) →
        Typed S.R Γ (read major) D →
        Arguments S.R Γ (read (eq.change Fin.elim0).type) args args (inst0 (read major) B) →
        Equal S.R Γ (dest x) (dest u) (inst0 (read major) B) := by
  intro read dest x
  obtain ⟨i,present,layer⟩ := (dispatch_iff join valid rows).mp hit
  have firing := realizes valid layer
  obtain ⟨eq,built,agrees⟩ := laws i present
  have names := knows_residual firing known built agrees
  obtain ⟨e,header,fields,indices,supplied,v,used,joins,shape,derive⟩ :=
    relocated_step (S := S) h env locals formed facts valid firing known
  cases Option.some.inj (built.symm.trans used)
  refine ⟨names,h.open_term θ locals names,i,present,eq,header,fields,indices,supplied,v,
    built,h.comparison agrees,joins,shape,?_⟩
  exact fun A D B => derive A D B agrees

private theorem supplied_part (ρ : Sub Nat n m) (t : Term n) (skip : List (Term m))
    (p : Nat) :
    feed (subst ρ (ignoreSlots (p + skip.length) t)) skip =
      some (subst ρ (ignoreSlots p t)) := by
  induction skip with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, Nat.add_succ, ignoreSlots, subst, subst_liftSub_wk,
      feed, inst0_rename_wk, ih]

private theorem prefix_independent {e : InductionEquations.Equation n} {t : Term n}
    (ρ : Sub Nat n m) (header first second : List (Term m)) (p : Nat)
    (len : first.length = second.length)
    (made : pack (p + first.length) k header.length e = some t) :
    feed (subst ρ t) (header ++ first) = feed (subst ρ t) (header ++ second) := by
  induction header generalizing n with
  | nil =>
    rw [List.length_nil, pack] at made
    obtain ⟨body,_,rfl⟩ := Option.map_eq_some_iff.mp made
    rw [List.nil_append,List.nil_append,supplied_part, len, supplied_part]
  | cons x xs ih =>
    obtain ⟨T,l,r⟩ := e
    cases T <;> try contradiction
    cases l <;> try contradiction
    cases r <;> try contradiction
    rw [List.length_cons,pack] at made
    obtain ⟨u,built,rfl⟩ := Option.map_eq_some_iff.mp made
    rw [List.cons_append,List.cons_append, subst,feed, feed,
      TypedEquality.Normalization.inst0_subst_liftSub]
    exact ih _ built

theorem prepare_indices (valid : Valid q.family)
    {w : Nat} (width : InductionArticle.arity q.family.kind = some w)
    (header first second : List (Term m)) (size : header.length = headerSize q)
    (nf : first.length = w - q.family.params) (ns : second.length = first.length) :
    prepare q i (header ++ first) = prepare q i (header ++ second) := by
  obtain ⟨_,measured,le,_⟩ := valid
  cases Option.some.inj (width.symm.trans measured)
  cases built : law q i.val with
  | none => simp [prepare,width,built]
  | some e =>
    obtain ⟨code,produced,_⟩ := pack_for (law_binds i built) w
    have same := prefix_independent (e := e) (t := code)
      (k := q.family.constructors[i].printed.length) Fin.elim0 header first second
      q.family.params ns.symm (by
        rw [size, show q.family.params + first.length = w by omega]
        exact produced)
    simp only [prepare,width,built,Option.bind_eq_bind,Option.bind_some,produced,same]

/-- Share the entire table across legal index positions. The *current*
indices still enter the reconstructed call, not the indices used when
the table was prepared. -/
theorem dispatch_indices (valid : Valid q.family)
    {w : Nat} (width : InductionArticle.arity q.family.kind = some w)
    (header first second : List (Term m)) (size : header.length = headerSize q)
    (nf : first.length = w - q.family.params) (ns : second.length = first.length)
    (rows : List (Fin q.family.constructors.length)) :
    dispatch join σ (applyArgs (.const q.key) (header ++ second)) subject
      (compile q rows (header ++ first)) = some u ↔
    ∃ i ∈ rows, Layer (fun x y => join x y = true) q i
      (subst σ (.app (applyArgs (.const q.key) (header ++ second)) subject)) u := by
  have same : compile q rows (header ++ first) = compile q rows (header ++ second) := by
    unfold compile
    congr 1
    funext j
    rw [prepare_indices (i := j) valid width header first second size nf ns]
  rw [same,dispatch_iff join valid]

namespace Indexed

open ConstructorLayer.Horizon

def indices (d : Term 2) := header ++ [d]
def tableAt (d : Term 2) :=
  compile request [⟨0,by decide⟩,⟨1,by decide⟩] (indices d)

def runAt (fromIndex toIndex : Term 2) :=
  dispatch (fun x y => decide (x = y)) ids
    (applyArgs (.const request.key) (indices toIndex))
    (applyArgs (.const `fork) (nat :: arguments)) (tableAt fromIndex)

theorem index_is_not_a_licence :
    let depth : Term 2 := .app (.const `succ) (.var 1)
    let other : Term 2 := .const `zero
    runAt other depth = some (applyArgs (.const `step) (arguments ++ [pending])) ∧
    runAt depth other = none := by
  decide +kernel

end Indexed

end Mettapedia.Languages.MeTTa.Relay.ConstructorFiring
