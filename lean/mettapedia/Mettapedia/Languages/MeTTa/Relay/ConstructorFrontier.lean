module

import all Init.Prelude
public import Mettapedia.Languages.MeTTa.Relay.ConstructorSupport

/-!
# A constructor call waiting for its subject

The first spine (operation arguments, including the method vector and
indices) is already present. Open the corresponding part of each law
once. A later substitution can reveal the constructor, its fields and
new index joins. Never need to guess those before the second spine.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ConstructorFiring

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths
open InductionArticle (Term Valid arity)
open InductionClient (Request)
open InductionEquations (law)
open EquationTemplate

variable {n m k : Nat} {q : Request} {i : Fin q.family.constructors.length}

structure Await (n : Nat) where
  indices : Nat
  tail : Term n

def Await.change (σ : Sub Nat n m) (a : Await n) : Await m :=
  ⟨a.indices, subst σ a.tail⟩

def prepare (q : Request) (i : Fin q.family.constructors.length)
    (xs : List (Term n)) : Option (Await n) := do
  let w ← arity q.family.kind
  let e ← law q i.val
  let code ← pack w q.family.constructors[i].printed.length (headerSize q) e
  let tail ← feed (subst Fin.elim0 code) xs
  return ⟨w - q.family.params,tail⟩

/-- A function arriving as a field must not add another argument
position to a template. At the delimiter the continuation is data. -/
theorem feed_natural {t : Term n} (cut : Delimited k t) (σ : Sub Nat n m)
    (xs : List (Term n)) :
    feed (subst σ t) (xs.map (subst σ)) = (feed t xs).map (subst σ) := by
  induction xs generalizing k t with
  | nil => rfl
  | cons x xs ih =>
    cases cut with
    | result => rfl
    | accept ok =>
      simp only [subst,List.map_cons,feed,← subst_inst0]
      exact ih (ok.change (subst0 x))

theorem prepare_natural (i : Fin q.family.constructors.length)
    (xs : List (Term n)) (σ : Sub Nat n m) :
    prepare q i (xs.map (subst σ)) = (prepare q i xs).map (Await.change σ) := by
  cases width : arity q.family.kind with
  | none => simp [prepare,width]
  | some w =>
    cases built : law q i.val with
    | none => simp [prepare,width,built]
    | some e =>
      obtain ⟨code,produced,bound⟩ := pack_for (law_binds i built) w
      have step := feed_natural (bound.change (Fin.elim0 : Sub Nat 0 n)) σ xs
      have closed : (fun i : Fin 0 => subst σ (Fin.elim0 i)) = Fin.elim0 :=
        funext fun j => j.elim0
      rw [subst_comp, closed] at step
      cases sent : feed (subst Fin.elim0 code) xs <;>
        simp only [prepare,width,built,Option.bind_eq_bind,Option.bind_some,produced,step,sent] <;> rfl

/-- Supply the second spine. Simply finding enough operands does
not suffice: the very same subject must be reconstructed, and the
index judgments are tested after the new input has arrived. -/
def Resumes (J : Term n → Term n → Prop) (a : Await n) (f v u : Term n) : Prop :=
  ∃ ys g, Operands v [] ys ∧ feed a.tail ys = some (.pair (.app g v) u) ∧
    Same J a.indices f g

variable {J : Term n → Term n → Prop} {xs : List (Term n)} {v u : Term n}

/-- The two passes through a generated template are separated by a
genuine observation point, not by an additional reduction rule. -/
theorem split_at_subject :
    Fires J q i (.app (applyArgs (.const q.key) xs) v) u ↔
      ∃ a, prepare q i xs = some a ∧ Resumes J a (applyArgs (.const q.key) xs) v u := by
  constructor
  · rintro ⟨w,e,code,f,z,args,ys,mid,g,width,built,made,shape,read,ops,first,second,join⟩
    obtain ⟨rfl,rfl⟩ := Tm.app.inj shape.symm
    simp [spine_apply, spine] at read
    subst args
    refine ⟨⟨w - q.family.params,mid⟩,?_,ys,g,ops,second,join⟩
    simp only [prepare,width,built,Option.bind_eq_bind,Option.bind_some,made,first]
    rfl
  · rintro ⟨a,ready,ys,g,ops,second,join⟩
    unfold prepare at ready
    obtain ⟨w,width,rest⟩ := Option.bind_eq_some_iff.mp ready
    obtain ⟨e,built,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨code,made,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨mid,first,ident⟩ := Option.bind_eq_some_iff.mp rest
    cases ident
    exact ⟨w,e,code,_,v,xs,ys,mid,g,width,built,made,rfl,
      by simp [spine_apply,spine],ops,first,second,join⟩

/-- The later assignment acts on the waiting program too. Index
comparisons can be newly enabled: no prior join is required. -/
theorem refine_iff (ok : Valid q.family) (σ : Sub Nat n m)
    (K : Term m → Term m → Prop) (result : Term m) :
    Layer K q i (subst σ (.app (applyArgs (.const q.key) xs) v)) result ↔
      ∃ a, prepare q i xs = some a ∧
        Resumes K (a.change σ) (subst σ (applyArgs (.const q.key) xs)) (subst σ v) result := by
  rw [← fires_iff ok]
  simp only [subst,subst_applyArgs,split_at_subject,prepare_natural]
  constructor
  · rintro ⟨b,eq,ready⟩
    obtain ⟨a,found,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨a,found,ready⟩
  · rintro ⟨a,found,ready⟩
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨a,found,rfl⟩,ready⟩

/-- Keep zero or more rows in their original positions. Only the
prepared suffix is used after a substitution; the equation and its
leading operands need not be inspected again. -/
def ResumeBook (K : Term m → Term m → Prop) (q : Request) (keep : DeclName → Prop)
    (xs : List (Term n)) (v : Term n) (σ : Sub Nat n m) (result : Term m) :=
  ∃ i : Fin q.family.constructors.length, ∃ a, keep q.family.constructors[i].label ∧
    prepare q i xs = some a ∧
    Resumes K (a.change σ) (subst σ (applyArgs (.const q.key) xs)) (subst σ v) result

/-- A legal input family may constrain the possible subjects. For each
reachable constructor, even a client asking only for the existence of
a step forces that row to be retained. No other rows are necessary for
recovering the exact result. -/
theorem frontier_iff (ok : Valid q.family) (keep : DeclName → Prop)
    (allowed : Sub Nat n m → Prop) (K : Term m → Term m → Prop) :
    (∀ σ, allowed σ → ∀ result,
      (ResumeBook K q keep xs v σ result ↔
       ∃ i, Layer K q i (subst σ (.app (applyArgs (.const q.key) xs) v)) result)) ↔
    ∀ σ, allowed σ → ∀ i result,
      Layer K q i (subst σ (.app (applyArgs (.const q.key) xs) v)) result →
      keep q.family.constructors[i].label := by
  constructor
  · intro sufficient σ adm i result step
    obtain ⟨j,a,kept,done,go⟩ := (sufficient σ adm result).mpr ⟨i,step⟩
    apply (necessary_and_sufficient ok keep step).mp
    exact ⟨_,j,kept,realizes ok ((refine_iff ok σ K result).mpr ⟨a,done,go⟩)⟩
  intro covered σ adm result
  constructor
  · rintro ⟨i,a,_,done,go⟩
    exact ⟨i,(refine_iff ok σ K result).mpr ⟨a,done,go⟩⟩
  rintro ⟨i,step⟩
  obtain ⟨a,done,go⟩ := (refine_iff ok σ K result).mp step
  exact ⟨i,a,covered σ adm i result step,done,go⟩

/-- For an unindexed family and arbitrary syntactic subjects, guessing
a smaller table from a yet unknown subject cannot work. This is about
dispatch, not the existence of typed inhabitants of each constructor. -/
theorem all_rows_needed (ok : Valid q.family)
    (plain : arity q.family.kind = some q.family.params)
    (header : List (Term n)) (size : header.length = headerSize q)
    (K : Term n → Term n → Prop) (keep : DeclName → Prop)
    (adequate : ∀ subject result,
      Layer K q i (.app (applyArgs (.const q.key) header) subject) result →
      ∃ y, ResumeBook K q keep (header.map (rename wk)) (.var 0) (subst0 subject) y) :
    keep q.family.constructors[i].label := by
  let row := q.family.constructors[i]
  let fields : List (Term n) := List.replicate row.printed.length (.const row.label)
  have length : fields.length = row.printed.length := List.length_replicate
  obtain ⟨_,tail,_,arm,indices,jobs,_,opened,_,chosen,used,_⟩ :=
    ConstructorLayer.at_constructor ok i header fields size length
  have axes := declared_count ok plain (List.getElem_mem i.isLt) size opened used
  have empty : indices = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst indices
  let subject := applyArgs (.const row.label) (header.take q.family.params ++ fields)
  have step : Layer K q i (.app (applyArgs (.const q.key) header) subject)
      (applyArgs arm (fields ++ jobs)) :=
    ⟨header,fields,tail,arm,[],[],jobs,size,length,opened,chosen,used,.nil,rfl,rfl⟩
  obtain ⟨y,j,a,kept,done,go⟩ := adequate subject _ step
  have old := (refine_iff (i := j) (xs := header.map (rename wk)) (v := .var 0)
    ok (subst0 subject) K y).mpr ⟨a,done,go⟩
  have fixed : (header.map (rename wk)).map (subst (subst0 subject)) = header := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) fun x _ => inst0_rename_wk subject x).trans
      (List.map_id _)
  rw [subst,subst_applyArgs,fixed] at old
  exact (necessary_and_sufficient ok keep step).mp ⟨y,j,kept,realizes ok old⟩

namespace Signal

/-- Two possible replies wake different methods of the same
unfinished call. Removing green loses the latter even though the
initial term did not mention green. -/
theorem later_choices :
    let c := (.var 0 : Term 1)
    let wake (keep : DeclName → Prop) (colour : DeclName) :=
      ResumeBook literal.joins request keep header c (subst0 (.const colour : Term 0))
    wake keepRed `red (.const `stop) ∧
    wake (fun _ => True) `green (.const `go) ∧
    ¬ ∃ y, wake keepRed `green y := by
  intro c wake
  have green : Layer literal.joins request ⟨1,by decide⟩
      (ask (.const `green) : Term 0) (.const `go) := by
    refine ⟨header,[],.const `Signal,.const `go,[],[],[],rfl,rfl,rfl,rfl,?_,.nil,rfl,rfl⟩
    simp [ConstructorLayer.children, request, spine]
  have build (k : DeclName → Prop) (x : DeclName) {j : Fin request.family.constructors.length}
      {y : Term 0} (keep : k request.family.constructors[j].label)
      (step : Layer literal.joins request j (ask (.const x)) y) : wake k x y := by
    obtain ⟨a,yes,result⟩ := (refine_iff (xs := header) (v := c) (i := j) valid
      (subst0 (.const x)) literal.joins y).mp step
    exact ⟨j,a,keep,yes,result⟩
  refine ⟨build keepRed _ (by change (`red : DeclName) ≠ `green; decide) red,
    build _ _ trivial green,?_⟩
  rintro ⟨u,i,a,h,done,go⟩
  have layer := (refine_iff (xs := header) (v := c) (i := i) valid
    (subst0 (.const `green)) literal.joins u).mpr ⟨a,done,go⟩
  exact (necessary_and_sufficient valid keepRed green).mp ⟨u,i,h,realizes valid layer⟩ rfl

end Signal

end Mettapedia.Languages.MeTTa.Relay.ConstructorFiring
