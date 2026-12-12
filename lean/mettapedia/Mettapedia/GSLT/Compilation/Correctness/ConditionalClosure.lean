module

public import Mettapedia.GSLT.Compilation.Correctness.ConditionalCalls

/-!
# Finite derivations of conditional equations

An equation's conditions can use conversions proved earlier. The
strata below count nested uses of that permission. They impose no
ordering on declarations, matching choices or recursive calls.

A finite witness depends on only finitely many pairs in the relation
used at internal calls. This property includes the presentations of
provider tuples, matching a reply, and each element of a collection.
It permits taking the union of the finite strata, including when a
conversion class or the set of available terms is infinite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ConditionalClosure

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open DerivedContexts (OneHoleContext)
open ScopedEquationExecution (Orientation orientedRule)
open ScopedRuleMatching (Assignment matchRuleAt reduct?)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (closedRoot extendClosed DerivedInstance)

abbrev Theory := Setoid Pattern

/-- Only positive uses of the indicated equations are needed. -/
def Supported (T : Theory) (P : Theory → Prop) : Prop :=
  ∃ pairs : List (Pattern × Pattern), (∀ p ∈ pairs, T.r p.1 p.2) ∧
    ∀ U : Theory, (∀ p ∈ pairs, U.r p.1 p.2) → P U

variable {T U : Theory} {P Q : Theory → Prop}

theorem Supported.always (h : ∀ U, P U) : Supported T P :=
  ⟨[], by simp, fun U _ => h U⟩

theorem Supported.map (h : Supported T P) (k : ∀ U, P U → Q U) : Supported T Q := by
  obtain ⟨pairs,actual,stable⟩ := h
  exact ⟨pairs,actual,fun U seen => k U (stable U seen)⟩

theorem Supported.both (p : Supported T P) (q : Supported T Q) :
    Supported T fun U => P U ∧ Q U := by
  obtain ⟨a,ma,ha⟩ := p
  obtain ⟨b,mb,hb⟩ := q
  exact ⟨a ++ b, fun x m => (List.mem_append.mp m).elim (ma x) (mb x),
    fun U seen => ⟨ha U fun x m => seen x (List.mem_append_left b m),
      hb U fun x m => seen x (List.mem_append_right a m)⟩⟩

theorem Supported.weaken (h : Supported T P) (le : ∀ a b, T.r a b → U.r a b) : P U := by
  obtain ⟨xs,given,holds⟩ := h
  exact holds U fun p m => le _ _ (given p m)

theorem one {x y : Pattern} (same : T.r x y) : Supported T (fun U => U.r x y) := by
  refine ⟨[(x,y)], ?_, fun _ h => h _ (List.mem_singleton_self _)⟩
  simpa using same

theorem tuple {xs ys : List Pattern} (h : List.Forall₂ T.r xs ys) :
    Supported T (fun U => List.Forall₂ U.r xs ys) := by
  induction h with
  | nil => exact .always fun _ => .nil
  | cons head _ tail => exact ((one head).both tail).map fun _ h => .cons h.1 h.2

variable {env : Engine.RelationEnv} {lang : LanguageDef}

mutual
theorem step_reads {s t : Pattern} (w : Witness)
    (ok : StepValid env lang s w t (.equational T)) :
    Supported T fun U => StepValid env lang s w t (.equational U) := by
  cases ok with
  | equationalRule present seen check write =>
    exact (conditions _ check).map fun _ hs => .equationalRule present seen hs write
termination_by sizeOf w

theorem premise_reads {sites : Pattern} {initial final : Bindings} {p : Premise}
    (w : Witness) (ok : PremiseValid env lang sites initial p w final (.equational T)) :
    Supported T fun U => PremiseValid env lang sites initial p w final (.equational U) := by
  cases ok with
  | equationalFreshness fresh => exact .always fun _ => .equationalFreshness fresh
  | equationalQuery query =>
    obtain ⟨orig,returned,shown,same,extra,matched,merged⟩ := query
    exact (tuple same).map fun _ eq => .equationalQuery ⟨orig,returned,shown,eq,extra,matched,merged⟩
  | equationalStep ends moved before step after matched merged =>
    obtain ⟨shown,same,found⟩ := matched
    exact (((one before).both (step_reads _ step)).both ((one after).both (one same))).map
      fun _ h => .equationalStep ends moved h.1.1 h.1.2 h.2.1 ⟨shown,h.2.2,found⟩ merged
  | equationalForAll captured checks =>
    exact (members _ checks).map fun _ hs => .equationalForAll captured hs
termination_by sizeOf w

theorem conditions {sites : Pattern} {initial final : Bindings} {ps : List Premise}
    (ws : List Witness) (ok : PremisesValid env lang sites initial ps ws final (.equational T)) :
    Supported T fun U => PremisesValid env lang sites initial ps ws final (.equational U) := by
  cases ok with
  | equationalNil => exact .always fun _ => .equationalNil _
  | equationalCons head tail =>
    exact ((premise_reads _ head).both (conditions _ tail)).map fun _ h => .equationalCons h.1 h.2
termination_by sizeOf ws

theorem members {sites : Pattern} {bs : Bindings} {x : String} {p : Premise} {xs : List Pattern}
    (ws : List Witness) (ok : ForAllValid env lang sites bs x p xs ws (.equational T)) :
    Supported T fun U => ForAllValid env lang sites bs x p xs ws (.equational U) := by
  cases ok with
  | equationalNil => exact .always fun _ => .equationalNil
  | equationalCons head tail =>
    exact ((premise_reads _ head).both (members _ tail)).map fun _ h => .equationalCons h.1 h.2
termination_by sizeOf ws
end

#print axioms conditions

variable (env : Engine.RelationEnv) (lang : LanguageDef)

/-- At the source, the matcher supplies the initial assignment. An open
capture is kept at its original scope while the conditions operate on the
closed part. The other end must still be well scoped after substitution. -/
def Instance (T : Theory) (e : Equation) (dir : Orientation) (depth : Nat)
    (s t : Pattern) : Prop :=
  let r := orientedRule e dir
  if readsRaw e then
    readsOriented e dir = true ∧
    ∃ initial ∈ matchPattern r.left s, ∃ ws final,
      PremisesValid env lang (captureSitesOf r.left r.premises) initial r.premises ws final
        (.equational T) ∧
      applyBindingsScoped (captureSitesOf r.left r.premises) final 0 r.right = t
  else
    ∃ spec, r.bindings = some spec ∧ RuleBinding.admittedFor r spec = true ∧
      s.isWellScopedAt depth = true ∧ t.isWellScopedAt depth = true ∧
      ∃ captured ∈ matchRuleAt r spec depth s, ∃ actual,
        (if r.premises.isEmpty then actual = captured else
          ∃ ws final, PremisesValid env lang (closedSites r.premises) (closedRoot captured)
            r.premises ws final (.equational T) ∧ actual = extendClosed depth captured final) ∧
        reduct? r spec depth actual = some t

theorem instance_reads {e dir depth s t} (ok : Instance env lang T e dir depth s t) :
    Supported T fun U => Instance env lang U e dir depth s t := by
  unfold Instance at *
  dsimp only at *
  split at ok
  next raw =>
    obtain ⟨read,initial,hit,ws,final,valid,out⟩ := ok
    apply (conditions ws valid).map
    intro U h
    rw [ite_eq_left raw]
    exact ⟨read,initial,hit,ws,final,h,out⟩
  next nonraw =>
    obtain ⟨spec,decl,allowed,src,dst,captured,hit,actual,guard,out⟩ := ok
    split at guard
    next empty =>
      apply Supported.always
      intro U
      rw [ite_eq_right nonraw]
      exact ⟨spec,decl,allowed,src,dst,captured,hit,actual,by rw [ite_eq_left empty]; exact guard,out⟩
    next nonempty =>
      obtain ⟨ws,final,valid,write⟩ := guard
      apply (conditions ws valid).map
      intro U h
      rw [ite_eq_right nonraw]
      exact ⟨spec,decl,allowed,src,dst,captured,hit,actual,
        by rw [ite_eq_right nonempty]; exact ⟨ws,final,h,write⟩,out⟩

/-- Context closure includes the collection laws at every level. -/
inductive Edge (T : Theory) : Pattern → Pattern → Prop where
  | apply (c : OneHoleContext) {s t : Pattern} :
    (DerivedInstance lang s t ∨
      ∃ e ∈ lang.equations, ∃ dir d, Instance env lang T e dir d s t) →
    Edge T (c.fill s) (c.fill t)

@[instance_reducible] def close (R : Pattern → Pattern → Prop) : Theory where
  r := Relation.EqvGen R
  iseqv := ⟨.refl, fun h => .symm _ _ h, fun h g => .trans _ _ _ h g⟩

abbrev generate (T : Theory) := close (Edge env lang T)

theorem edge_reads {x y} (e : Edge env lang T x y) :
    Supported T fun U => Edge env lang U x y := by
  cases e with
  | apply c arg =>
    obtain h | ⟨law,decl,dir,d,instanceOf⟩ := arg
    · exact .always fun _ => .apply c (.inl h)
    · exact (instance_reads env lang instanceOf).map fun _ h =>
        .apply c (.inr ⟨law,decl,dir,d,h⟩)

theorem generated_reads {x y} (eq : (generate env lang T).r x y) :
    Supported T fun U => (generate env lang U).r x y := by
  change Relation.EqvGen _ x y at eq
  induction eq with
  | rel a b h => exact (edge_reads env lang h).map fun _ e => .rel a b e
  | refl a => exact .always fun _ => .refl a
  | symm _ _ _ ih => exact ih.map fun _ h => .symm _ _ h
  | trans _ _ _ _ _ ih₁ ih₂ => exact (ih₁.both ih₂).map fun _ h => .trans _ _ _ h.1 h.2

def Below (A B : Theory) : Prop := ∀ a b, A.r a b → B.r a b

theorem mono (sub : Below T U) :
    Below (generate env lang T) (generate env lang U) :=
  fun _ _ h => (generated_reads env lang h).weaken sub

@[instance_reducible] def level : Nat → Theory
  | 0 => ⟨Eq, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩
  | n+1 => generate env lang (level n)

theorem increase (n : Nat) : Below (level env lang n) (level env lang (n+1)) := by
  induction n with
  | zero =>
    intro x y h
    change x = y at h
    subst y
    exact .refl _
  | succ n ih => exact mono env lang ih

theorem later {n m : Nat} (nm : n ≤ m) : Below (level env lang n) (level env lang m) := by
  induction nm with
  | refl => exact fun _ _ h => h
  | step _ ih => exact fun x y h => increase env lang _ x y (ih x y h)

@[instance_reducible] def equality : Theory where
  r x y := ∃ n, (level env lang n).r x y
  iseqv := by
    refine ⟨fun _ => ⟨0,rfl⟩,?_,?_⟩
    · rintro a b ⟨n,h⟩
      exact ⟨n,(level env lang n).iseqv.symm h⟩
    · rintro a b c ⟨m,h⟩ ⟨n,k⟩
      exact ⟨max m n, (level env lang (max m n)).iseqv.trans
        (later env lang (Nat.le_max_left m n) _ _ h)
        (later env lang (Nat.le_max_right m n) _ _ k)⟩

theorem bounded (pairs : List (Pattern × Pattern))
    (ok : ∀ p ∈ pairs, (equality env lang).r p.1 p.2) :
    ∃ n, ∀ p ∈ pairs, (level env lang n).r p.1 p.2 := by
  induction pairs with
  | nil => exact ⟨0, by simp⟩
  | cons p ps ih =>
    obtain ⟨m,h⟩ := ok p (List.mem_cons_self ..)
    obtain ⟨n,k⟩ := ih (fun q h => ok q (List.mem_cons_of_mem _ h))
    refine ⟨max m n,fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | mem
    · exact later env lang (Nat.le_max_left m n) _ _ h
    · exact later env lang (Nat.le_max_right m n) _ _ (k q mem)

theorem fixed : generate env lang (equality env lang) = equality env lang := by
  apply Setoid.ext
  intro x y
  constructor
  · intro h
    obtain ⟨pairs,seen,use⟩ := generated_reads env lang h
    obtain ⟨n,here⟩ := bounded env lang pairs seen
    exact ⟨n+1,use _ here⟩
  · rintro ⟨n,h⟩
    cases n with
    | zero =>
      change x = y at h
      subst y
      exact .refl _
    | succ n =>
      exact mono env lang (T := level env lang n) (U := equality env lang)
        (fun _ _ g => ⟨n,g⟩) _ _ h

theorem least (closed : Below (generate env lang T) T) : Below (equality env lang) T := by
  rintro a b ⟨n,h⟩
  suffices Below (level env lang n) T from this a b h
  clear h
  induction n with
  | zero =>
    intro x y h
    change x = y at h
    subst y
    exact T.iseqv.refl _
  | succ n ih => exact fun x y h => closed x y (mono env lang ih x y h)

#print axioms fixed
#print axioms least

end Mettapedia.GSLT.Compilation.Correctness.ConditionalClosure
