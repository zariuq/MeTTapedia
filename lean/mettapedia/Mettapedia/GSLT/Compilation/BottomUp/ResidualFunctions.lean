module

public import Mettapedia.GSLT.Compilation.AnswerSearch.AnswerEncoding
public import Mettapedia.GSLT.Compilation.AnswerSearch.Regions
public import Mettapedia.GSLT.Compilation.AnswerSearch.CompiledPrograms
public import Mettapedia.GSLT.Compilation.BottomUp.Discovery

/-!
# Residual functions for questions whose answers are known only at run time

A question separates into a static form and held operands. A function
is named for the form, never for a particular choice of the operands.
Its open body may still use all the observations of the source language,
including a higher-order continuation at every possible opening.

The call relation compares different question spaces. Lookup is by the
new name, with the original host program left intact outside the emitted
functions. A conflicting host equation, missing dependency or ambiguous
name is a separate obligation from faithful representation of the values.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Residual

open AnswerSearch

universe u v w z b c
variable {Q : Type u} {K : Type v} {A : Type w} {F : Type z} {V : Type b} {W : Type c}

/-- A static key and a possibly heterogeneous tuple of operands. -/
structure Split (Q : Type u) (K : Type v) (A : Type w) where
  key : Q → K
  hold : Q → A
  fill : K → A → Option Q
  recover : ∀ q, fill (key q) (hold q) = some q

namespace Split

variable (s : Split Q K A) (name : K → F)

def call (q : Q) : F × A := (name (s.key q), s.hold q)

theorem faithful {x y : Q} (shape : s.key x = s.key y) (data : s.hold x = s.hold y) : x = y := by
  apply Option.some.inj
  rw [← s.recover x, shape, data, s.recover]

theorem separated {S : Set K} (distinct : Set.InjOn name S)
    {x y : Q} (hx : s.key x ∈ S) (hy : s.key y ∈ S)
    (same : s.call name x = s.call name y) : x = y :=
  s.faithful (distinct hx hy (congrArg Prod.fst same)) (congrArg Prod.snd same)

end Split

/-- A matching host clause adds another alternative. No matching
clause leaves the existing set of alternatives unchanged. -/
def alongside (program : Code Q V) : Option (Code Q V) → Code Q V
  | none => program
  | some e => .superpose program e

variable [DecidableEq F]

/-- An equation family is indexed first by the form decided when
specializing and then by the operands supplied by its caller. -/
def install (s : Split Q K A) (name : K → F) (table : List K)
    (body : K → A → Code Q V) (host : F × A → Option (Code (F × A) V)) :
    Equations (F × A) V := fun request =>
  match table.find? (fun k => name k == request.1) with
  | none => (host request).getD .empty
  | some k =>
    alongside ((body k request.2).subst (fun q => .call (s.call name q))) (host request)

variable {s : Split Q K A} {name : K → F} {table : List K}
  {body : K → A → Code Q V} {host : F × A → Option (Code (F × A) V)}
  {P : Equations Q V} {ok : Q → Prop}

/-- Only the keys in the installed table need distinct names. -/
theorem selected (distinct : Set.InjOn name {k | k ∈ table}) {k : K} (known : k ∈ table) :
    table.find? (fun i => name i == name k) = some k := by
  cases h : table.find? (fun i => name i == name k) with
  | none => exact (by simpa using List.find?_eq_none.mp h k known : False).elim
  | some i =>
    have label := List.find?_some h
    have same := distinct (List.mem_of_find?_eq_some h) known (eq_of_beq label)
    exact congrArg some same

/-- Local tests at the separation between definition and host.
The body condition is a statement about one expansion with its calls
still opaque. -/
structure Installation (s : Split Q K A) (name : K → F) (table : List K)
    (body : K → A → Code Q V) (host : F × A → Option (Code (F × A) V))
    (P : Equations Q V) (ok : Q → Prop) : Prop where
  names : Set.InjOn name {k | k ∈ table}
  present : ∀ q, ok q → s.key q ∈ table
  fresh : ∀ q, ok q → host (s.call name q) = none
  expand : ∀ q, ok q → body (s.key q) (s.hold q) = P q
  closed : ∀ q, ok q → (P q).Within ok

namespace Installation

variable (good : Installation s name table body host P ok)

include good in
theorem lookup {q} (hq : ok q) :
    install s name table body host (s.call name q) =
      (P q).subst (fun t => .call (s.call name t)) := by
  unfold install
  rw [good.fresh q hq]
  simp only [Split.call, selected good.names (good.present q hq), good.expand q hq, alongside]

include good in
/-- Induction goes both ways through *finite* reports. An empty bag
therefore cannot be obtained by stopping a recursive call. -/
theorem reports (o : Order) {q} (hq : ok q) :
    P.runs o q = (install s name table body host).runs o (s.call name q) := by
  refine Equations.related (rel := fun x y => ok x ∧ s.call name x = y) ?_ ?_ ⟨hq, rfl⟩
  · rintro ρ σ step x _ ⟨hx, rfl⟩
    rw [good.lookup hx, Code.rename_eval]
    exact (good.closed _ hx).mono o (fun t ht => step t _ ⟨ht, rfl⟩)
  · rintro ρ σ step _ y ⟨hy, rfl⟩
    rw [good.lookup hy, Code.rename_eval]
    exact (good.closed _ hy).mono o (fun t ht => step _ t ⟨ht, rfl⟩)

include good in
theorem encoded (E : Encoding V W) (o : Order) {q} (hq : ok q) :
    (E.program (install s name table body host)).runs o (s.call name q) =
      E.image (P.runs o q) := by
  rw [E.runs, good.reports o hq]

end Installation

open Discovery

omit [DecidableEq F] in
/-- A successful discovery supplies closure for every operand tuple.
Each residual call has to be in the expansion list of its own parent,
even in the branches of a binder. No upper bound on the number of
actual operand tuples or on recursion at run time is assumed. -/
theorem discovered {stop : K → K → Prop} {calls : K → List K}
    {roots : List K} {n : ℕ} (finished : Run stop calls [] roots (.made table) n)
    (names : Set.InjOn name {k | k ∈ table})
    (fresh : ∀ q, s.key q ∈ table → host (s.call name q) = none)
    (expand : ∀ q, s.key q ∈ table → body (s.key q) (s.hold q) = P q)
    (target : ∀ q, s.key q ∈ table → (P q).Within fun t => s.key t ∈ calls (s.key q)) :
    Installation s name table body host P (fun q => s.key q ∈ table) := by
  refine ⟨names, fun _ h => h, fresh, expand, ?_⟩
  intro q hq
  have keep (t : Q) (h : s.key t ∈ calls (s.key q)) : s.key t ∈ table :=
    (finished.exactly _).mpr (.next ((finished.exactly _).mp hq) h)
  have uses := target q hq
  generalize P q = e at uses ⊢
  induction e with
  | empty | quote => exact uses
  | call t => exact keep _ uses
  | superpose _ _ left right => exact ⟨left uses.1, right uses.2⟩
  | letE _ _ first k | collapse _ _ first k =>
    exact ⟨first uses.1, fun x => k x (uses.2 x)⟩
  | once _ first => exact first uses

end Mettapedia.GSLT.Compilation.BottomUp.Residual
