module

public import Mettapedia.Languages.Lean.Spec.ProjectionFormation
import Mettapedia.Languages.Lean.Spec.SubstitutionObservations

/-!
# Comparing domains along a dependent telescope

The type of a later argument is a function of its predecessors.
Abstract that domain over the earlier binders once. A pair of
argument sequences supplies a comparison of the two applications.
Contracting both applications recovers the domains that the two
walks actually found. No inversion of typed equality is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.FieldTransport

open _root_.Lean (DefinitionSafety)
open Lean4Lean (VLevel)
open Expr FieldGuard ProjectionWalk ProjectionFormation
open ProjectionBeta (arguments Agrees)

variable {E : Env} {eqs : Equation → Prop} {safety : DefinitionSafety}
    {Γ Δ Ξ : List LocalDecl} {k i n : Nat} {s t a b x y v z w A B f g T : Expr}
    {xs ys : List Expr} {levels : List VLevel} {u : VLevel}

/-- A domain of sort u, abstracted over the first n arguments.
T is the type of the abstraction. -/
inductive DomainFn (E : Env) (eqs : Equation → Prop) (safety : DefinitionSafety) :
    List LocalDecl → Expr → Nat → VLevel → Expr → Expr → Prop where
  | here {Γ a b u : _} : Instances E eqs safety Γ a a (.sort u) →
      DomainFn E eqs safety Γ (.forallE a b) 0 u a (.sort u)
  | next {Γ a b n l u f T : _} : Instances E eqs safety Γ a a (.sort l) →
      DomainFn E eqs safety (.cdecl a :: Γ) b n u f T →
      DomainFn E eqs safety Γ (.forallE a b) (n+1) u (.lam a f) (.forallE a T)

theorem abstract_domain (formed : ProjectionFormation.Domains E eqs safety Γ s levels) (within : n < levels.length) :
    ∃ u f T, levels[n]? = some u ∧ DomainFn E eqs safety Γ s n u f T := by
  induction formed generalizing n with
  | stop => cases within
  | next sorted _ ih =>
    cases n with
    | zero => exact ⟨_,_,_,rfl,.here sorted⟩
    | succ n =>
      obtain ⟨_,_,_,hit,fn⟩ := ih (Nat.lt_of_succ_lt_succ within)
      exact ⟨_,_,_,hit,.next sorted fn⟩

theorem DomainFn.typed (fn : DomainFn E eqs safety Γ s n u f T) :
    Instances E eqs safety Γ f f T := by
  induction fn with
  | here sorted => exact sorted
  | next sorted _ ih =>
    intro U ls ok
    exact .lamDF (sorted U ls ok) (ih U ls ok)

theorem DomainFn.plug (closed : EnvClosed E eqs) (arg : Instances E eqs safety Γ v v a)
    (fn : DomainFn E eqs safety Δ s n u f T) (I : InstCtx Γ (.cdecl a) v k Δ Ξ) :
    DomainFn E eqs safety Ξ (s.inst v k) n u (f.inst v k) (T.inst v k) := by
  induction fn generalizing Ξ k with
  | here sorted => exact .here (substitute closed arg I sorted)
  | next sorted _ ih =>
    exact .next (substitute closed arg I sorted) (ih (InstCtx.succ I))

/-- The two arguments at each position are compared in the domain
opened with the earlier left arguments. No intermediate conversion
can change the shape of the product that was read. -/
inductive Compared (E : Env) (eqs : Equation → Prop) (safety : DefinitionSafety)
    (Γ : List LocalDecl) : Expr → List Expr → List Expr → Expr → Prop where
  | stop {t : Expr} : Compared E eqs safety Γ t [] [] t
  | enter {a b x y xs ys t : _} : Instances E eqs safety Γ x y a →
      Compared E eqs safety Γ (b.inst x) xs ys t →
      Compared E eqs safety Γ (.forallE a b) (x :: xs) (y :: ys) t

theorem Compared.length (paired : Compared E eqs safety Γ s xs ys t) :
    xs.length = ys.length := by
  induction paired with
  | stop => rfl
  | enter _ _ ih => exact congrArg Nat.succ ih

theorem Compared.left (paired : Compared E eqs safety Γ s xs ys t) :
    Through (arguments E eqs safety Γ) k s xs t := by
  induction paired generalizing k with
  | stop => exact .stop
  | enter eq _ ih =>
    exact .enter (fun U ls good => .trans (eq U ls good) (.symm (eq U ls good))) ih

theorem Compared.add (paired : Compared E eqs safety Γ s xs ys (.forallE a b))
    (eq : Instances E eqs safety Γ v w a) :
    Compared E eqs safety Γ s (xs ++ [v]) (ys ++ [w]) (b.inst v) := by
  generalize same : Expr.forallE a b = z at paired
  induction paired with
  | stop => cases same; exact .enter eq .stop
  | enter h _ ih => exact .enter h (ih same)

theorem diagonal (path : Through (arguments E eqs safety Γ) k s xs t) :
    Compared E eqs safety Γ s xs xs t := by
  induction path with
  | stop => exact .stop
  | enter h _ ih => exact .enter h ih


theorem DomainFn.congr (closed : EnvClosed E eqs)
    (fn : DomainFn E eqs safety Γ s n u f T) (paired : Compared E eqs safety Γ s xs ys t)
    (width : xs.length = n) (head : Instances E eqs safety Γ g w T) :
    Instances E eqs safety Γ (g.appN xs) (w.appN ys) (.sort u) := by
  induction paired generalizing f g w n T with
  | stop =>
    subst n
    cases fn
    exact head
  | enter h _ ih =>
    subst n
    cases fn with
    | next _ rest =>
      have here := rest.plug closed (fun U ls good => .trans (h U ls good) (.symm (h U ls good)))
        .zero
      rw [appN_cons,appN_cons]
      apply ih here rfl
      intro U ls good
      rw [instL_inst]
      exact .appDF (head U ls good) (h U ls good)

theorem DomainFn.beta (closed : EnvClosed E eqs) (fn : DomainFn E eqs safety Γ s n u f T)
    (path : Through (arguments E eqs safety Γ) k s xs (.forallE a b))
    (width : xs.length = n) : Instances E eqs safety Γ (f.appN xs) a (.sort u) := by
  induction xs generalizing s f T k n with
  | nil =>
    cases path
    subst n
    cases fn with
    | here h => exact h
  | cons v xs ih =>
    subst n
    cases path with
    | @enter _ A B _ _ _ typed tail =>
      cases fn with
      | @next _ _ _ _ _ _ body C _ next =>
        have here := next.plug closed typed .zero
        have beta : Instances E eqs safety Γ (.app (.lam A body) v) (body.inst v) (C.inst v) := by
          intro U ls good
          rw [instL_inst,instL_inst]
          exact .beta (next.typed U ls good) (typed U ls good)
        have middle := here.congr closed (diagonal tail) rfl beta
        have finish := ih here tail rfl
        rw [appN_cons]
        exact fun U ls good => .trans (middle U ls good) (finish U ls good)

/-- Compare the two instantiations of a later domain. Both argument
lists must be checked, each in its own successively opened telescope. -/
theorem domains (closed : EnvClosed E eqs) (formed : ProjectionFormation.Domains E eqs safety Γ s levels)
    (paired : Compared E eqs safety Γ s xs ys (.forallE a b))
    (right : Through (arguments E eqs safety Γ) k s ys (.forallE A B))
    (within : xs.length < levels.length) :
    ∃ l, levels[xs.length]? = some l ∧ Instances E eqs safety Γ a A (.sort l) := by
  obtain ⟨l,f,T,hit,fn⟩ := abstract_domain formed within
  have left := fn.beta closed (paired.left (k := 0)) rfl
  have middle := fn.congr closed paired rfl fn.typed
  have finish := fn.beta closed right paired.length.symm
  exact ⟨l,hit,fun U ls good => .trans (.symm (left U ls good))
    (.trans (middle U ls good) (finish U ls good))⟩


/-- The suffix after i fields can be reached with ordinary arguments
or with the permitted observations of those arguments. In particular,
an unused field need not have an admissible projection. -/
def Reached (E : Env) (eqs : Equation → Prop) (safety : DefinitionSafety) (Γ : List LocalDecl)
    (s : Expr) (xs : List Expr) (i : Nat) (z : Expr) :=
  ∃ ys w, Compared E eqs safety Γ s (xs.take i) ys w ∧
    Through (arguments E eqs safety Γ) 0 s ys z

theorem Reached.start : Reached E eqs safety Γ s xs 0 s := by
  rw [Reached,List.take_zero]
  exact ⟨[],s,.stop,.stop⟩

theorem Reached.agrees (closed : EnvClosed E eqs) (formed : ProjectionFormation.Domains E eqs safety Γ s levels)
    (reach : Reached E eqs safety Γ s xs i (.forallE a b))
    (within : i < levels.length) (steps : Parameters s (xs.take i) (.forallE A B)) :
    ∃ l, Instances E eqs safety Γ A a (.sort l) := by
  obtain ⟨ys,w,paired,right⟩ := reach
  obtain rfl := (parameters (paired.left (k := 0))).unique steps
  obtain ⟨l,_,eq⟩ := domains closed formed paired right (by rw [List.length_take]; omega)
  exact ⟨l,eq⟩

theorem Reached.advance (reach : Reached E eqs safety Γ s xs i (.forallE a b))
    (hit : xs[i]? = some v) (steps : Parameters s (xs.take i) (.forallE A B))
    (left : Instances E eqs safety Γ v w A) (right : Instances E eqs safety Γ w w a) :
    Reached E eqs safety Γ s xs (i+1) (b.inst w) := by
  obtain ⟨ys,z,p,q⟩ := reach
  obtain rfl := (parameters (p.left (k := 0))).unique steps
  have next : xs.take (i+1) = xs.take i ++ [v] := by
    obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    exact List.take_succ_eq_append_getElem h
  rw [Reached,next]
  refine ⟨ys ++ [w],_,p.add left,ProjectionWalk.split.mpr ?_⟩
  exact ⟨_,q,.enter right .stop⟩

variable {owner : _root_.Lean.Name} {test : Expr → Prop}

/-- At a dependent position use the already computed projection.
At a position whose binder is absent from the rest, keep the actual
value. Both choices respect the types of the remaining obligations. -/
theorem Reached.further (closed : EnvClosed E eqs)
    (formed : ProjectionFormation.Domains E eqs safety Γ s levels)
    (reach : Reached E eqs safety Γ s xs i (.forallE a b))
    (inside : i < levels.length)
    (path : Through (arguments E eqs safety Γ) k s xs z)
    (hit : xs[i]? = some v)
    (read : b.hasLooseBVar 0 = true →
      (∀ A B, Parameters s (xs.take i) (.forallE A B) → Agrees E eqs safety Γ A a) →
      Instances E eqs safety Γ (.proj owner i x) v a) :
    Reached E eqs safety Γ s xs (i+1) (b.inst (.proj owner i x)) := by
  obtain ⟨A,B,steps,typed⟩ := ProjectionBeta.argument path hit
  obtain ⟨l,e⟩ := reach.agrees closed formed inside steps
  cases used : b.hasLooseBVar 0 with
  | false =>
    have same : b.inst (.proj owner i x) = b.inst v := by
      by_cases eq : Expr.proj owner i x = v
      · rw [eq]
      · exact (inst_eq_iff_unused eq b 0).mpr used
    rw [same]
    exact reach.advance hit steps typed (fun U ls good => .defeqDF (e U ls good) (typed U ls good))
  | true =>
    have projected := read used (by
      intro A B p
      obtain ⟨l,eq⟩ := reach.agrees closed formed inside p
      exact .inr ⟨l,eq⟩)
    exact reach.advance hit steps
      (fun U ls good => .defeqDF (.symm (e U ls good)) (.symm (projected U ls good)))
      (fun U ls good => .trans (projected U ls good) (.symm (projected U ls good)))


theorem drop_parameters {ps : List Expr} (head : Parameters s ps t)
    (all : Parameters s (ps ++ xs) z) : Parameters t xs z := by
  induction head with
  | start => exact all
  | apply _ ih =>
    cases all with
    | apply next => exact ih next

variable {params values indices : List Expr} {r : Check.StructRec} {ls : List VLevel}

/-- Computing any field of an admitted constructor. The only required
field tests are those of the actual selection. No conversion between
the instantiated and projected domains is assumed. -/
theorem compute (closed : EnvClosed E eqs)
    (record : Check.structRec? E owner = some r)
    (permitted : ∀ ci, E.lookup r.ctorNm = some ci → constAllowed safety ci)
    (np : params.length = r.nP) (nf : values.length = r.nF) (ni : indices.length = r.nI)
    (ti : ls.length = r.indU) (ci : ls.length = r.ctorU)
    (ctorScope : r.ctorTy.LevelWF r.ctorU)
    (typed : Instances E eqs safety Γ
      ((Expr.const owner ls).appN (params ++ indices))
      ((Expr.const owner ls).appN (params ++ indices)) (.sort (r.lT.inst ls)))
    (args : Through (arguments E eqs safety Γ) 0 (r.ctorTy.instL ls) params s)
    (formed : ProjectionFormation.Domains E eqs safety Γ s levels)
    (size : levels.length = r.nF)
    (steps : Through (arguments E eqs safety Γ) 0 (r.ctorTy.instL ls) (params ++ values)
      ((Expr.const owner ls).appN (params ++ indices)))
    (hit : values[n]? = some v)
    (sel : Reads (Allowed E eqs safety Γ (r.lT.inst ls)) owner
      ((Expr.const r.ctorNm ls).appN (params ++ values)) params n (r.ctorTy.instL ls) t) :
    Instances E eqs safety Γ (.proj owner n ((Expr.const r.ctorNm ls).appN (params ++ values))) v t := by
  let P := Allowed E eqs safety Γ (r.lT.inst ls)
  let obj := (Expr.const r.ctorNm ls).appN (params ++ values)
  have supplied := parameters args
  obtain ⟨mid,before,after⟩ := ProjectionWalk.split.mp steps
  rw [before.unique args] at after
  obtain ⟨_,opening,selected⟩ := sel
  rw [opening.unique supplied] at selected
  have within := (List.getElem?_eq_some_iff.mp hit).1
  have one : ∀ i value type, values[i]? = some value →
      Select P owner obj 0 i s type →
      (∀ a b, Parameters s (values.take i) (.forallE a b) → Agrees E eqs safety Γ a type) →
      Instances E eqs safety Γ (.proj owner i obj) value type := by
    intro i value type pos read agree
    exact ProjectionBeta.compute record permitted np nf ni ti ci ctorScope typed steps pos
      ⟨_,supplied,read⟩ (fun a b atSlot => agree a b (drop_parameters supplied atSlot))
  have go : ∀ i z, Select P owner obj i n z t →
      Reached E eqs safety Γ s values i z →
      (∀ j a, Select P owner obj i j z a → Select P owner obj 0 j s a) →
      Instances E eqs safety Γ (.proj owner n obj) v t := by
    clear selected
    intro i z read
    induction read with
    | here h =>
      intro reach extend
      refine one _ _ _ hit (extend _ _ (.here h)) ?_
      intro A B slot
      obtain ⟨l,e⟩ := reach.agrees closed formed (by omega) slot
      exact .inr ⟨l,e⟩
    | @later j m a b type need tail ih =>
      intro reach extend
      have past := tail.le
      have inside : j < values.length := by omega
      have pos : values[j]? = some values[j] := List.getElem?_eq_getElem inside
      have next := reach.further (owner := owner) (x := obj) closed formed (by omega) after pos
        (fun used => one _ _ _ pos (extend _ _ (.here (need used))))
      exact ih hit within next (fun _ _ more => extend _ _ (.later need more))
  exact go 0 _ selected .start (fun _ _ p => p)

end Mettapedia.Languages.Lean.Spec.FieldTransport
