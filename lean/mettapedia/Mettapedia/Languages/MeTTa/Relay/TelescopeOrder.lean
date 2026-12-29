module

import all Init.Prelude
public import Mettapedia.Languages.MeTTa.Relay.InterfaceRelocation

/-!
# Exactly which orders can be read?

Every name in a selected type or implementation must be available
before its use. A permutation preserves the stock of available names
and the obligations, but not their order. A bound variable is never
a declaration dependency, even under a written lambda annotation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.TelescopeOrder

open SignatureFormation TransparentComparison DependentInterface
open InterfaceProjection (names)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization

variable {n m : Nat}

def Known (env : Names n) (x : DeclName) := (resolve env x).isSome = true

theorem under (env : Names n) : Known (up env) = Known env := by
  funext x
  cases h : builtin x <;> simp [Known, resolve, up, h]

theorem reads_iff (env : Names n) (ρ : Ren m n) (x : ATm Nat m) :
    (∃ z, annotateNames env ρ x = some z) ↔ ∀ c ∈ names x, Known env c := by
  induction x generalizing n <;>
    simp [annotateNames, names, Option.bind_eq_some_iff, *, under, or_imp, forall_and]
  simp [Known,Option.isSome_iff_exists]

def deps (e : Entry) : List DeclName :=
  names e.type ++ e.body.toList.flatMap names

def insertName (env : DeclName → Prop) (x y : DeclName) := y = x ∨ env y

theorem pushed (env : Names n) (x : DeclName) :
    Known (push env x) = insertName (Known env) x := by
  funext y
  by_cases same : y = x
  · subst y
    cases h : builtin x <;> simp [insertName, Known, resolve, push, h]
  simp [Known, older env same, insertName, same]

def Ready (env : DeclName → Prop) (e : Entry) :=
  ¬ env e.name ∧ ∀ x ∈ deps e, env x

def Ordered : (DeclName → Prop) → List Entry → Prop
  | _, [] => True
  | env, e :: es => Ready env e ∧ Ordered (insertName env e.name) es

theorem enters (s : Frame) (p : Reading s) (e : Entry) :
    (enter s p e).isSome = true ↔ Ready (Known s.names) e := by
  obtain ⟨x,A,body⟩ := e
  have free : ¬ Known s.names x ↔ resolve s.names x = none := by simp [Known]
  cases body <;>
    simp [Option.isSome_iff_exists,enter,Ready,deps,readSource,Option.bind_eq_some_iff,
      reads_iff,free,guard,or_imp,forall_and]

theorem entered {s t : Frame} {p : Reading s} {r : Reading t}
    {e : Entry} (yes : enter s p e = some ⟨t,r⟩) :
    Known t.names = insertName (Known s.names) e.name := by
  obtain ⟨x,A,body⟩ := e
  cases body <;> simp [enter, Option.bind_eq_some_iff] at yes
  · obtain ⟨_,_,_,rfl,_⟩ := yes
    exact pushed _ _
  obtain ⟨_,_,_,_,_,rfl,_⟩ := yes
  exact pushed _ _

theorem readable (s : Frame) (p : Reading s) (es : List Entry) :
    (scan ⟨s,p⟩ es).isSome = true ↔ Ordered (Known s.names) es := by
  induction es generalizing s with
  | nil => exact iff_of_true rfl trivial
  | cons e es ih =>
    rw [Ordered, ← enters s p, scan, List.foldlM_cons]
    cases h : enter s p e with
    | none => simp
    | some next =>
      obtain ⟨t,r⟩ := next
      have tail := ih t r
      rw [entered h] at tail
      change (scan ⟨t,r⟩ es).isSome = true ↔ (true = true) ∧ _
      simpa using tail

/-- Order-insensitive requirements: fresh distinct names and coverage
of every reference somewhere in the signature or the initial frame. -/
structure Stock (env : DeclName → Prop) (es : List Entry) : Prop where
  unique : (es.map Entry.name).Nodup
  fresh : ∀ e ∈ es, ¬ env e.name
  complete : ∀ e ∈ es, ∀ x ∈ deps e, env x ∨ x ∈ es.map Entry.name

def Causal : List Entry → Prop
  | [] => True
  | e :: es => (∀ x ∈ deps e, x ∉ (e::es).map Entry.name) ∧ Causal es

variable {env : DeclName → Prop} {es ds : List Entry}

theorem Stock.exchange (s : Stock env es) (perm : es.Perm ds) : Stock env ds where
  unique := (perm.map Entry.name).nodup_iff.mp s.unique
  fresh e h := s.fresh e (perm.mem_iff.mpr h)
  complete e h x hx :=
    (s.complete e (perm.mem_iff.mpr h) x hx).imp_right (perm.map Entry.name).mem_iff.mp

theorem Ordered.resources (ok : Ordered env es) : Stock env es ∧ Causal es := by
  induction es generalizing env with
  | nil => exact ⟨⟨by simp, by simp, by simp⟩, trivial⟩
  | cons e es ih =>
    obtain ⟨⟨fresh, needs⟩, tail⟩ := ok
    obtain ⟨stock, well⟩ := ih tail
    have old : e.name ∉ es.map Entry.name := by
      intro h
      obtain ⟨d,hd,key⟩ := List.mem_map.mp h
      exact stock.fresh d hd (.inl key)
    refine ⟨⟨List.nodup_cons.mpr ⟨old,stock.unique⟩,?_,?_⟩, ?_,well⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | later
      · exact fresh
      exact fun known => stock.fresh d later (.inr known)
    · intro d hd x hx
      rcases List.mem_cons.mp hd with rfl | later
      · exact .inl (needs x hx)
      rcases stock.complete d later x hx with (atHead | known) | other
      · exact .inr (List.mem_cons.mpr (.inl atHead))
      · exact .inl known
      exact .inr (List.mem_cons_of_mem _ other)
    · intro x hx used
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp used
      rcases List.mem_cons.mp hd with rfl | later
      · exact fresh (needs _ hx)
      exact stock.fresh d later (.inr (needs _ hx))

theorem Stock.order (stock : Stock env es) (causal : Causal es) : Ordered env es := by
  induction es generalizing env with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨avoid,tail⟩ := causal
    obtain ⟨unused,unique⟩ := List.nodup_cons.mp stock.unique
    refine ⟨⟨stock.fresh e List.mem_cons_self,?_⟩, ih ⟨unique,?_,?_⟩ tail⟩
    · intro x hx
      exact (stock.complete _ List.mem_cons_self x hx).resolve_right (avoid x hx)
    · intro d hd h
      rcases h with earlier | known
      · exact unused (List.mem_map.mpr ⟨d,hd,earlier⟩)
      exact stock.fresh d (List.mem_cons_of_mem _ hd) known
    · intro d hd x hx
      rcases stock.complete d (List.mem_cons_of_mem _ hd) x hx with known | declared
      · exact .inl (.inr known)
      exact (List.mem_cons.mp declared).imp_left Or.inl

/-- After multiset agreement with a readable order, the exact remaining
obstruction to reading is a forward or self reference. This is a
scope check, not a proof of typing or conversion. -/
theorem permutation_iff {s : Frame} {p : Reading s}
    (read : (scan ⟨s,p⟩ es).isSome = true) (perm : es.Perm ds) :
    (scan ⟨s,p⟩ ds).isSome = true ↔ Causal ds := by
  have source := ((readable s p es).mp read).resources.1
  rw [readable]
  exact ⟨fun h => h.resources.2, (source.exchange perm).order⟩

/-- Keep the references already encountered, including the current
domain before the current name enters scope. -/
def respects : List DeclName → List Entry → Bool
  | _, [] => true
  | earlier, e :: tail =>
    let used := deps e ++ earlier
    decide (e.name ∉ used) && respects used tail

theorem respects_iff (prior : List DeclName) (rows : List Entry) :
    respects prior rows = true ↔ Causal rows ∧ ∀ x ∈ prior, x ∉ rows.map Entry.name := by
  induction rows generalizing prior with
  | nil => simp [Causal,respects]
  | cons e es ih =>
    rw [respects, Bool.and_eq_true, decide_eq_true_eq, ih, Causal]
    simp only [List.map_cons, List.mem_cons, List.mem_append, not_or]
    constructor
    · rintro ⟨⟨own,old⟩,causal,other⟩
      exact ⟨⟨fun x hx => ⟨fun eq => own (eq ▸ hx), other x (.inl hx)⟩,causal⟩,
        fun x hx => ⟨fun eq => old (eq ▸ hx),other x (.inr hx)⟩⟩
    rintro ⟨⟨self,causal⟩,old⟩
    refine ⟨⟨fun hx => (self _ hx).1 rfl,fun hx => (old _ hx).1 rfl⟩,causal,?_⟩
    intro x h
    exact h.elim (fun a => (self x a).2) (fun b => (old x b).2)

theorem check_order {s : Frame} {p : Reading s}
    (read : (scan ⟨s,p⟩ es).isSome = true) (perm : es.Perm ds) :
    respects [] ds = true ↔ (scan ⟨s,p⟩ ds).isSome = true := by
  rw [respects_iff, permutation_iff read perm]
  simp

namespace Controls

def scalar : Entry := ⟨`T,.head 0,some (.const `Nat)⟩
def annotated : Entry := ⟨`f, .pi (.const `Nat) (.const `Nat),
  some (.lamTyped (.const `T) (.var 0))⟩
def plain : Entry := {annotated with body := some (.lamBare (.var 0))}

theorem domain_only :
    respects [] [scalar,annotated] = true ∧ respects [] [annotated,scalar] = false ∧
    respects [] [plain,scalar] = true ∧ respects [] [scalar,plain] = true := by
  decide +kernel

end Controls

end Mettapedia.Languages.MeTTa.Relay.TelescopeOrder
