module

public import Mettapedia.GSLT.Compilation.Correctness.DeclaredConstructorSupport
public import Mettapedia.GSLT.LanguageDef.EquationSemantics
public import Mettapedia.GSLT.Compilation.Correctness.ScopedContexts
public import Mettapedia.OSLF.MeTTaIL.MatchProjection
public import Mettapedia.OSLF.MeTTaIL.OccurringLabels

/-!
# Excluding a step by the constructors needed at a redex

A finite set of constructor names can cover an infinite class of terms.
Include a collection operation and its unit even when normalization
erases them. Direct premises can require answers from an empty relation.
A quantified premise can hold on the empty collection without an answer.

The same check applies to the authored equation semantics and to
schematic Transform firings. It covers both orientations of unconditional
equations read by the capture convention or admitted binding declarations.
It allows changes in binder depth, including a partial lowering when
moving out of a binder. A dependency argument can contribute constructors
even when the two endpoint patterns alone would omit them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RedexSupport

open Mettapedia.GSLT.LanguageDef EquationSemantics
open Mettapedia.OSLF.MeTTaIL Syntax Match MatchSpec ContextualStep DerivedContexts

variable {allowed : String → Prop} {l : LanguageDef.Source} {s t : Pattern}

/-! ## Structural conversion and direct premises -/

theorem within_fill (c : OneHoleContext) (same : ConstructorsWithin allowed s ↔ ConstructorsWithin allowed t) :
    ConstructorsWithin allowed (c.fill s) ↔ ConstructorsWithin allowed (c.fill t) := by
  induction c <;> simp_all only [OneHoleContext.fill, ConstructorsWithin, append_iff,
    constructorListWithin_cons]

/-- An operation can disappear at a singleton and its neutral element
can disappear in a nonempty collection. Keep both names available. -/
def includesCarriers (allowed : String → Prop) (l : LanguageDef.Source) : Prop :=
  ∀ r ∈ l.terms, ∀ a, r.algebra? = some a →
    allowed r.label ∧ ∀ u, a.unit = some u → allowed u

theorem carrier (ok : includesCarriers allowed l) (edge : DerivedInstance l s t) :
    ConstructorsWithin allowed s ↔ ConstructorsWithin allowed t := by
  have coll {r : GrammarRule} {k : CollType} {a : CollectionAlgebra} (h : AlgebraRule l r k a)
      (xs : List Pattern) :
      ConstructorsWithin allowed (collectionValue r k xs) ↔ ConstructorListWithin allowed xs := by
    have name := (ok r h.authored _ h.declared).1
    cases rep : r.collectionRepresentation <;>
      simp [collectionValue,rep,ConstructorsWithin,name]
  cases edge with
  | bagPerm _ _ p | setPerm _ _ p => exact ConstructorListWithin.perm p
  | setDedup => simp [ConstructorsWithin]
  | flatten h _ _ =>
    simp only [coll h,append_iff,constructorListWithin_cons,and_assoc]
  | singleton h _ _ => simp [coll h]
  | unitElim h eq _ | emptyUnit h eq _ =>
    have name := (ok _ h.authored _ h.declared).2 _ eq
    simp [coll h,append_iff,ConstructorsWithin,name]

variable {base : BasePremiseEvaluator}

/-- The obligation for an authored equation concerns just its root
instances. Its inputs can be in arbitrary free and bound contexts. -/
def Preserves (base : BasePremiseEvaluator) (l : LanguageDef.Source) (allowed : String → Prop) : Prop :=
  ∀ ⦃x y⦄, EquationInstance base l x y → (ConstructorsWithin allowed x ↔ ConstructorsWithin allowed y)

theorem conversion (ops : includesCarriers allowed l) (stable : Preserves base l allowed)
    (eq : EquationEquiv base l s t) : ConstructorsWithin allowed s ↔ ConstructorsWithin allowed t := by
  induction eq with
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ left right => exact left.trans right
  | rel _ _ one =>
    cases one with
    | inContext ctx gen =>
      exact within_fill ctx (gen.elim (fun h => stable h) (carrier ops))

def EmptyAt (base : BasePremiseEvaluator) (l : LanguageDef.Source) (r : String) : Prop :=
  ∀ bs args, base l bs (.relationQuery r args) = []

private theorem unavailable {n : ℕ} {a b : Bindings} {ps : List Premise}
    (valid : PremisesAt base l n a ps b) {r : String} {args : List Pattern}
    (missing : EmptyAt base l r) (mem : Premise.relationQuery r args ∈ ps) : False := by
  induction ps generalizing a with
  | nil => cases mem
  | cons p ps ih =>
    cases valid with
    | cons first rest =>
      rcases List.mem_cons.mp mem with rfl | tail
      · cases first with
        | relationQuery hit => rw [missing] at hit; cases hit
      · exact ih rest tail

/-- A direct demand for an empty relation blocks a rule. A leading
step premise on a supported argument instead descends strictly in the
finite derivation. This includes contextual congruence rules. -/
def Excluded (base : BasePremiseEvaluator) (l : LanguageDef.Source) (allowed : String → Prop)
    (r : RewriteRule) : Prop :=
  (¬ ConstructorsWithin allowed r.left) ∨
    (∃ name args, Premise.relationQuery name args ∈ r.premises ∧ EmptyAt base l name) ∨
    (∃ x y ps, r.premises = .congruence x y :: ps ∧ ConstructorsWithin allowed x)

/-! ## Constructor support under substitution and change of scope -/

def Carries (allowed : String → Prop) (bs : Bindings) (keys : List Slot) : Prop :=
  ∀ ⦃n k⦄, (n,k) ∈ keys → ∀ ⦃v⦄, bs.find? (·.1 == n) = some (n,v) →
    (∀ i, k = some i → ∃ xs, v = .collection i xs none) → ConstructorsWithin allowed v

variable {a b bs : Bindings} {keys more : List Slot}

private theorem Carries.left (ok : Carries allowed bs (keys ++ more)) : Carries allowed bs keys :=
  fun _ _ h => ok (List.mem_append_left _ h)

private theorem Carries.right (ok : Carries allowed bs (keys ++ more)) : Carries allowed bs more :=
  fun _ _ h => ok (List.mem_append_right _ h)

private theorem Carries.first (ok : Carries allowed bs keys) (merged : mergeBindings a b = some bs) :
    Carries allowed a keys :=
  fun _ _ h _ found => ok h (mergeBindings_subsumed_left merged found)

private theorem Carries.second (ok : Carries allowed bs keys) (merged : mergeBindings a b = some bs) :
    Carries allowed b keys :=
  fun _ _ h _ found => ok h (mergeBindings_subsumed_right merged found)

open Mettapedia.OSLF.MeTTaIL.Substitution
open ReferenceStep (moveBVars applyBindingsMoved? applyBindingsMovedList? restSpliceMoved?)

theorem move_iff {fromDepth atDepth : ℕ} (h : moveBVars fromDepth atDepth s = some t) :
    ConstructorsWithin allowed s ↔ ConstructorsWithin allowed t := by
  unfold moveBVars at h
  split at h
  · cases h
    exact (lift_iff ..).symm
  · exact (Substitution.liftBVars_of_lowerBVars? h) ▸ (lift_iff (allowed := allowed) t 0 _)

private theorem list_move {xs ys : List Pattern} {i j : ℕ}
    (moved : xs.mapM (moveBVars i j) = some ys) :
    ConstructorListWithin allowed xs ↔ ConstructorListWithin allowed ys := by
  induction xs generalizing ys with
  | nil => simp at moved; subst ys; rfl
  | cons x xs ih =>
    rw [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at moved
    obtain ⟨y,h,rest⟩ := moved
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at rest
    obtain ⟨zs,ok,rfl⟩ := rest
    exact and_congr (move_iff h) (ih ok)

private structure Writes (allowed : String → Prop) (bs : Bindings)
    (keys : List Slot) (schema value : Prop) : Prop where
  forward : schema → BindingsWithin allowed bs → value
  recover : value → Carries allowed bs keys

private theorem Writes.pair {P Q X Y : Prop}
    (h : Writes allowed bs keys P X) (k : Writes allowed bs more Q Y) :
    Writes allowed bs (keys ++ more) (P ∧ Q) (X ∧ Y) := by
  refine ⟨fun p b => ⟨h.forward p.1 b,k.forward p.2 b⟩,?_⟩
  intro xy n kind member
  rcases List.mem_append.mp member with i | j
  · exact h.recover xy.1 i
  · exact k.recover xy.2 j

private theorem write_rest {sites : Pattern} {d : ℕ} {k : CollType} {r : Option String}
    {out : List Pattern × Option String} (ok : restSpliceMoved? sites bs d k r = some out) :
    Writes allowed bs (r.toList.map (·,some k)) (ConstructorListWithin allowed [])
      (ConstructorListWithin allowed out.1) := by
  have empty (nothing : out.1 = []) (absent : ∀ n, r = some n →
      ∀ xs, bs.find? (·.1 == n) ≠ some (n,Pattern.collection k xs none)) :
      Writes allowed bs (r.toList.map (·,some k)) (ConstructorListWithin allowed [])
        (ConstructorListWithin allowed out.1) := by
    refine ⟨by simp [nothing],?_⟩
    intro _ n j mem v found shape
    simp at mem
    obtain ⟨tail,rfl⟩ := mem
    obtain ⟨xs,rfl⟩ := shape k rfl
    exact (absent n tail xs found).elim
  cases r with
  | none => simp [restSpliceMoved?] at ok; exact empty (by simp [← ok]) (by simp)
  | some x =>
    have actual (xs : List Pattern) (nm : String)
        (found : bs.find? (·.1 == x) = some (nm,.collection k xs none))
        (same : ConstructorListWithin allowed xs ↔ ConstructorListWithin allowed out.1) :
        Writes allowed bs ((some x).toList.map (·,some k)) (ConstructorListWithin allowed [])
          (ConstructorListWithin allowed out.1) := by
      refine ⟨fun _ h => same.mp (h _ (List.mem_of_find?_eq_some found)),?_⟩
      intro h n j mem v lookup _
      simp at mem
      obtain ⟨rfl,rfl⟩ := mem
      rw [found] at lookup
      cases lookup
      exact same.mpr h
    by_cases hit : ∃ nm xs, bs.find? (·.1 == x) = some (nm,.collection k xs none)
    · obtain ⟨nm,xs,lookup⟩ := hit
      simp only [restSpliceMoved?,lookup,beq_self_eq_true,↓reduceIte] at ok
      apply actual xs nm lookup
      split at ok
      · obtain ⟨ys,moved,rfl⟩ := Option.map_eq_some_iff.mp ok
        exact list_move moved
      · cases ok; rfl
    · refine empty ?_ ?_
      · simp only [restSpliceMoved?] at ok
        split at ok
        · next nm kind xs lookup =>
          split at ok
          · next same =>
            obtain rfl := beq_iff_eq.mp same
            exact (hit ⟨_,_,lookup⟩).elim
          · cases ok; rfl
        · cases ok; rfl
      · rintro n eq xs lookup
        cases eq
        exact hit ⟨_,_,lookup⟩

mutual
private theorem write {sites : Pattern} {d : ℕ} {p x : Pattern}
    (ok : applyBindingsMoved? sites bs d p = some x) :
    Writes allowed bs (slots false p) (ConstructorsWithin allowed p) (ConstructorsWithin allowed x) := by
  cases p with
  | bvar =>
    simp only [applyBindingsMoved?,Option.some.injEq] at ok
    cases ok
    exact ⟨fun h _ => h, by simp [slots,Carries]⟩
  | fvar n =>
    simp only [applyBindingsMoved?] at ok
    cases found : bs.find? (·.1 == n) with
    | none =>
      rw [found] at ok
      cases ok
      exact ⟨fun h _ => h,by simp [slots,Carries,found]⟩
    | some e =>
      obtain ⟨name,v⟩ := e
      have same : ConstructorsWithin allowed v ↔ ConstructorsWithin allowed x := by
        simp only [found] at ok
        split at ok
        · exact move_iff ok
        · cases ok; rfl
      refine ⟨fun _ h => same.mp (h _ (List.mem_of_find?_eq_some found)),?_⟩
      intro hx m k egg u eq _
      simp [slots] at egg
      obtain ⟨rfl,rfl⟩ := egg
      rw [found] at eq
      cases eq
      exact same.mpr hx
  | apply c ps =>
    rw [ReferenceStep.applyBindingsMoved?_apply] at ok
    obtain ⟨xs,read,rfl⟩ := Option.map_eq_some_iff.mp ok
    have parts := writeList read
    exact ⟨fun h b => ⟨h.1,parts.forward h.2 b⟩, fun h => parts.recover h.2⟩
  | lambda hint p | multiLambda arity hints p =>
    simp only [applyBindingsMoved?] at ok
    obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [slots,ConstructorsWithin]
    exact write read
  | subst body arg =>
    simp only [applyBindingsMoved?,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok
    obtain ⟨a,ma,b,mb,rfl⟩ := ok
    refine ⟨?_,by simp [slots,Carries]⟩
    intro h values
    exact constructorsWithin_instantiateBVar ((write mb).forward h.1 values)
      ((write ma).forward h.2 values)
  | collection k ps tail =>
    simp only [ReferenceStep.applyBindingsMoved?_collection,Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at ok
    obtain ⟨xs,m,more,rest,rfl⟩ := ok
    have both := (writeList m).pair (write_rest rest)
    rw [slots,ConstructorsWithin,ConstructorsWithin,append_iff]
    exact ⟨fun h => both.forward ⟨h,by simp⟩,both.recover⟩
termination_by structural p

private theorem writeList {sites : Pattern} {d : ℕ} {ps xs : List Pattern}
    (ok : applyBindingsMovedList? sites bs d ps = some xs) :
    Writes allowed bs (spine false ps) (ConstructorListWithin allowed ps)
      (ConstructorListWithin allowed xs) := by
  cases ps with
  | nil =>
    simp only [applyBindingsMovedList?,Option.some.injEq] at ok
    cases ok
    exact ⟨fun h _ => h,by simp [spine,Carries]⟩
  | cons p ps =>
    simp only [applyBindingsMovedList?,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok
    obtain ⟨x,one,ys,rest,rfl⟩ := ok
    exact (write one).pair (writeList rest)
termination_by structural ps
end

open ReferenceStep (readsOriented_parts captureSitesOf applyBindingsMoved?_of_keepsCaptures
  applyBindingsScoped_eq_applyBindings_of_notDeeper)
open ScopedEquationExecution (Orientation orientedRule)

/-! ## Matching under binders and modulo binder metadata -/

open ReferenceStep (Frame Inputs)
open ReferenceStep.MatchProjection (project entry)

private theorem as_rest {x : Pattern} {k : CollType} {vs : List Pattern}
    (eq : x.eraseBinderMetadata = .collection k vs none) :
    ∃ ys, x = .collection k ys none := by
  cases x <;> simp [Pattern.eraseBinderMetadata] at eq
  obtain ⟨rfl,_,rfl⟩ := eq
  exact ⟨_,rfl⟩

private theorem project_keeps (h : Carries allowed bs keys) :
    Carries allowed (project bs) keys := by
  intro n k mem v found shape
  rw [ReferenceStep.MatchProjection.find] at found
  obtain ⟨⟨m,y⟩,atName,same⟩ := Option.map_eq_some_iff.mp found
  cases same
  apply (erase_iff y).mpr
  exact h mem atName (fun kind eq => as_rest (shape kind eq).choose_spec)

private theorem projected (h : BindingsWithin allowed (project bs)) : BindingsWithin allowed bs :=
  fun p hp => (erase_iff p.2).mp (h (entry p) (List.mem_map.mpr ⟨_,hp,rfl⟩))

private def Aligned (allowed : String → Prop) (read : OccurrenceReading) : Prop :=
  ∀ ⦃x path d u v⦄, read x path d u = some v →
    (ConstructorsWithin allowed u ↔ ConstructorsWithin allowed v.eraseBinderMetadata) ∧
    ∀ k xs, u = .collection k xs none → ∃ ys, v.eraseBinderMetadata = .collection k ys none

private theorem at_binding (sites : Pattern) : Aligned allowed (Inputs.atBinding sites) := by
  intro x path d u v read
  refine ⟨(move_iff read).trans (erase_iff v).symm,?_⟩
  intro k xs eq
  subst u
  unfold Inputs.atBinding moveBVars at read
  split at read
  · cases read
    simp [liftBVars,Pattern.eraseBinderMetadata]
  · have eq := liftBVars_of_lowerBVars? read
    cases v <;> simp [liftBVars] at eq
    obtain ⟨rfl,_,rfl⟩ := eq
    simp [Pattern.eraseBinderMetadata]

/-- Every successful match requires its concrete constructors. When
the reading only transports captures, the captured values together with
the pattern also account for the entire subject. -/
private structure Selection (allowed : String → Prop) (read : OccurrenceReading)
    (bs : Bindings) (keys : List Slot) (pattern subject : Prop) : Prop where
  required : subject → pattern
  bound : ∀ key ∈ keys, ∃ v, (project bs).find? (·.1 == key.1) = some (key.1,v)
  values : Aligned allowed read → subject → BindingsWithin allowed (project bs)
  restore : Aligned allowed read → pattern → Carries allowed (project bs) keys → subject

variable {read : OccurrenceReading} {P Q X Y : Prop}

private theorem Selection.pair
    (h : Selection allowed read a keys P X) (k : Selection allowed read b more Q Y)
    (ok : mergeBindingsWith Frame.agrees a b = some bs) :
    Selection allowed read bs (keys ++ more) (P ∧ Q) (X ∧ Y) := by
  have join : mergeBindings (project a) (project b) = some (project bs) := by
    rw [← ReferenceStep.MatchProjection.merge,ok]
    rfl
  refine ⟨fun x => ⟨h.required x.1,k.required x.2⟩,?_,
    fun align x => bindingsWithin_merge (h.values align x.1) (k.values align x.2) join,
    fun align p ok => ⟨h.restore align p.1 (ok.left.first join),k.restore align p.2 (ok.right.second join)⟩⟩
  intro key hit
  rcases List.mem_append.mp hit with hl | hr
  · obtain ⟨v,hv⟩ := h.bound _ hl
    exact ⟨v,mergeBindings_subsumed_left join hv⟩
  · obtain ⟨v,hv⟩ := k.bound _ hr
    exact ⟨v,mergeBindings_subsumed_right join hv⟩

private theorem Selection.transfer {X' Y' : Prop} (h : Selection allowed read bs keys P X)
    (i : P ↔ X') (j : X ↔ Y') : Selection allowed read bs keys X' Y' :=
  ⟨fun y => i.mp (h.required (j.mpr y)),h.bound,fun align y => h.values align (j.mpr y),
    fun align p ok => j.mp (h.restore align (i.mpr p) ok)⟩

private theorem Selection.empty (h : P) (k : X) : Selection allowed read [] [] P X :=
  ⟨fun _ => h,by simp, by simp [BindingsWithin,project],fun _ _ _ => k⟩

private theorem Selection.single {x path d value k} (empty : P)
    (form : ∀ i, k = some i → ∃ xs, value = .collection i xs none)
    (hit : bs ∈ readBinding read x path d value) :
    Selection allowed read bs [(x,k)] P (ConstructorsWithin allowed value) := by
  obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hit)
  refine ⟨fun _ => empty,by simp [project,entry],?_,?_⟩
  · intro agree has e mem
    change e ∈ [entry (x,v)] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact (agree h).1.mp has
  · intro agree _ all
    apply (agree h).1.mpr
    refine all (n := x) (k := k) List.mem_cons_self (by simp [project,entry]) ?_
    intro i eq
    obtain ⟨ys,same⟩ := form i eq
    exact (agree h).2 i ys same

private theorem Selection.named {c : String}
    (h : Selection allowed read bs keys P X) :
    Selection allowed read bs keys (allowed c ∧ P) (allowed c ∧ X) :=
  ⟨fun x => ⟨x.1,h.required x.2⟩,h.bound,fun align x => h.values align x.2,
    fun align p ok => ⟨p.1,h.restore align p.2 ok⟩⟩

mutual
private theorem select_term (path : List ℕ) (d : ℕ) (p x : Pattern) {b : Bindings}
    (hit : b ∈ matchPatternReading Frame.agrees read path d p x) :
    Selection allowed read b (slots true p) (ConstructorsWithin allowed p)
      (ConstructorsWithin allowed x) := by
  cases p with
  | fvar n =>
    rw [matchPatternReading] at hit
    exact Selection.single (k := none) (by trivial) (by simp) hit
  | bvar i =>
    cases x <;> simp only [matchPatternReading,List.not_mem_nil] at hit
    split at hit
    · obtain rfl := List.mem_singleton.mp hit
      exact Selection.empty (by trivial) (by trivial)
    · contradiction
  | apply c ps =>
    cases x <;> simp only [matchPatternReading,List.not_mem_nil] at hit
    split at hit
    · next eq =>
      obtain rfl := beq_iff_eq.mp (Bool.and_eq_true_iff.mp eq).1
      exact (select_args path d 0 ps _ hit).named
    · contradiction
  | lambda hint p =>
    cases x <;> simp only [matchPatternReading,List.not_mem_nil] at hit
    simp only [slots,ConstructorsWithin]
    exact select_term _ _ p _ hit
  | multiLambda n hints p =>
    cases x <;> simp only [matchPatternReading,List.not_mem_nil] at hit
    split at hit
    · simp only [slots,ConstructorsWithin]
      exact select_term _ _ p _ hit
    · contradiction
  | subst body arg =>
    cases x <;> simp only [matchPatternReading,List.not_mem_nil] at hit
    obtain ⟨a,m,other⟩ := List.mem_flatMap.mp hit
    obtain ⟨b,n,merged⟩ := List.mem_filterMap.mp other
    exact (select_term _ _ body _ m).pair (select_term _ _ arg _ n) merged
  | collection k ps tail =>
    cases x <;> simp only [matchPatternReading,List.not_mem_nil] at hit
    rename_i kind xs rest
    split at hit
    · next eq =>
      obtain rfl := beq_iff_eq.mp eq
      split at hit
      · next vec =>
        obtain rfl := beq_iff_eq.mp vec
        cases tail with
        | none =>
          simp only [slots,Option.toList_none,List.map_nil,List.append_nil,ConstructorsWithin]
          exact select_args path d 0 ps xs hit
        | some n =>
          obtain ⟨front,m,h⟩ := List.mem_filterMap.mp hit
          obtain ⟨v,readTail,merged⟩ := Option.bind_eq_some_iff.mp h
          have selected : [(n,v)] ∈ readBinding read n (path ++ [ps.length]) d
              (.collection .vec (xs.drop ps.length) none) := by simp [readBinding,readTail]
          have suffix := Selection.single (allowed := allowed) (k := some .vec)
            (P := ConstructorListWithin allowed []) (by simp)
            (fun i eq => by cases eq; exact ⟨_,rfl⟩) selected
          have combined := (select_args _ _ _ ps _ m).pair suffix merged
          apply combined.transfer
          · simp [ConstructorsWithin]
          · simp only [ConstructorsWithin,← append_iff,List.take_append_drop]
      · exact select_bag path d 0 ps tail _ xs hit
    · contradiction
termination_by structural p

private theorem select_args (path : List ℕ) (d i : ℕ) (ps xs : List Pattern) {b : Bindings}
    (hit : b ∈ matchArgsReading Frame.agrees read path d i ps xs) :
    Selection allowed read b (spine true ps) (ConstructorListWithin allowed ps)
      (ConstructorListWithin allowed xs) := by
  cases ps with
  | nil =>
    cases xs <;> simp only [matchArgsReading,List.not_mem_nil,List.mem_singleton] at hit
    subst b
    exact Selection.empty (by simp) (by simp)
  | cons p ps =>
    cases xs <;> simp only [matchArgsReading,List.not_mem_nil] at hit
    obtain ⟨a,m,other⟩ := List.mem_flatMap.mp hit
    obtain ⟨b,n,merged⟩ := List.mem_filterMap.mp other
    exact (select_term _ _ p _ m).pair (select_args _ _ _ ps _ n) merged
termination_by structural ps

private theorem select_bag (path : List ℕ) (d i : ℕ) (ps : List Pattern) (tail : Option String)
    (k : CollType) (xs : List Pattern) {b : Bindings}
    (hit : b ∈ matchBagReading Frame.agrees read path d i ps tail k xs) :
    Selection allowed read b (spine true ps ++ tail.toList.map (·,some k))
      (ConstructorListWithin allowed ps) (ConstructorListWithin allowed xs) := by
  cases ps with
  | nil =>
    cases tail with
    | none =>
      simp only [matchBagReading] at hit
      split at hit
      · next em =>
        obtain rfl := List.isEmpty_iff.mp em
        obtain rfl := List.mem_singleton.mp hit
        exact Selection.empty (by simp) (by simp)
      · contradiction
    | some n =>
      simp only [matchBagReading] at hit
      exact Selection.single (k := some k) (by simp)
        (fun i eq => by cases eq; exact ⟨_,rfl⟩) hit
  | cons p ps =>
    rw [matchBagReading] at hit
    obtain ⟨⟨v,j⟩,member,hit⟩ := List.mem_flatMap.mp hit
    obtain ⟨a,m,other⟩ := List.mem_flatMap.mp hit
    obtain ⟨b,n,merged⟩ := List.mem_filterMap.mp other
    obtain ⟨pos,hi,eq⟩ := List.exists_mem_zipIdx'.mp
      (show ∃ x ∈ xs.zipIdx, x = (v,j) from ⟨_,member,rfl⟩)
    have same : pos = j := (Prod.ext_iff.mp eq).2
    subst j
    have val : xs[pos] = v := (Prod.ext_iff.mp eq).1
    subst v
    rw [spine,List.append_assoc]
    exact ((select_term _ _ p _ m).pair (select_bag _ _ _ ps tail k _ n) merged).transfer
      Iff.rfl (ConstructorListWithin.perm (List.getElem_cons_eraseIdx_perm hi))
termination_by structural ps
end

private theorem identity_selection {p x : Pattern} (matched : MatchRel p x bs) :
    Selection allowed identityReading bs (slots true p) (ConstructorsWithin allowed p)
      (ConstructorsWithin allowed x) := by
  apply select_term [] 0
  apply (Match.Extends.term identityReading Match.alphaExtends [] 0 p x).subset
  rw [matchPatternReading_identity]
  exact matchRel_complete matched

private theorem identity_aligned : Aligned allowed identityReading := by
  intro x path d u v read
  cases read
  refine ⟨(erase_iff _).symm,?_⟩
  rintro k xs rfl
  simp [Pattern.eraseBinderMetadata]

theorem required {p x : Pattern} {bs : Bindings}
    (m : MatchRel p x bs) (has : ConstructorsWithin allowed x) :
    ConstructorsWithin allowed p := (identity_selection m).required has

theorem requiredArgs {ps xs : List Pattern} {bs : Bindings}
    (m : MatchArgsRel ps xs bs) (has : ConstructorListWithin allowed xs) :
    ConstructorListWithin allowed ps := by
  apply (select_args (read := identityReading) [] 0 0 ps xs (b := bs) ?_).required has
  apply (Match.Extends.ordered identityReading Match.alphaExtends [] 0 0 ps xs).subset
  rw [matchArgsReading_identity]
  exact matchArgsRel_complete m

theorem requiredBag {ps xs : List Pattern} {bs : Bindings} {rest : Option String} {k : CollType}
    (m : MatchBagRel ps rest k xs bs) (has : ConstructorListWithin allowed xs) :
    ConstructorListWithin allowed ps := by
  apply (select_bag (read := identityReading) [] 0 0 ps rest k xs (b := bs) ?_).required has
  apply (Match.Extends.unordered identityReading Match.alphaExtends [] 0 0 ps rest k xs).subset
  rw [matchBagReading_identity]
  exact matchBagRel_complete m

/-! ## Rule and equation instances -/

theorem no_step (rules : ∀ r ∈ l.rewrites, Excluded base l allowed r)
    (start : ConstructorsWithin allowed s) (step : Step base l s t) : False := by
  obtain ⟨depth,step⟩ := step
  induction depth generalizing s t with
  | zero => cases step
  | succ depth ih =>
    cases step with
    | @rule _ _ _ r a b used matched premises _ =>
      have hit : MatchRel r.left s a := matchPattern_sound (by
        simpa [ReflectiveCanonical.matchPatternForRule,ReflectiveCanonical.matchPatternForRuleUsing,
          ReflectiveSubstitution.matchingPresentationForRule?,
          ReflectiveSubstitution.reflectiveRuleForRule?] using matched)
      rcases rules r used with bad | ⟨_,_,mem,missing⟩ | ⟨x,y,ps,first,within⟩
      · exact bad (required hit start)
      · exact unavailable premises missing mem
      · rw [first] at premises
        cases premises with
        | cons h _ =>
          cases h with
          | congruence child _ _ =>
            exact ih (constructorsWithin_applyBindings within (matchRel_bindingsWithin hit start)) child

/-- The witness may choose any representative before its one rewrite. -/
theorem no_step_modulo (ops : includesCarriers allowed l) (stable : Preserves base l allowed)
    (rules : ∀ r ∈ l.rewrites, Excluded base l allowed r)
    (start : ConstructorsWithin allowed s) : ¬ StepModuloEquations base l s t := by
  rintro ⟨_,_,before,step,_⟩
  exact no_step rules ((conversion ops stable before).mp start) step

private theorem ordinary_instance {p q sites : Pattern} {d : ℕ}
    (left : ConstructorsWithin allowed p) (right : ConstructorsWithin allowed q)
    (used : slots true p ⊆ slots false q) (hit : bs ∈ matchPattern p s)
    (out : applyBindingsMoved? sites bs d q = some t) :
    ConstructorsWithin allowed s ↔ ConstructorsWithin allowed t := by
  have matched := matchPattern_sound hit
  constructor
  · intro hs
    exact (write out).forward right (matchRel_bindingsWithin matched hs)
  · intro ht
    have readback := project_keeps ((write out).recover ht)
    exact (identity_selection matched).restore identity_aligned left (fun _ _ h => readback (used h))

/-- An equation may move a capture. Require its value to survive in
an ordinary position or a rest of the same kind on the opposite side.
Both orientations must pass because conversion is symmetric. -/
def balanced (alphabet : List String) (e : Equation) : Bool :=
  e.premises.isEmpty &&
  (readsRaw e || (Declared.accepts alphabet (orientedRule e .forward) &&
    Declared.accepts alphabet (orientedRule e .reverse))) &&
  checkConstructorsIn alphabet e.left && checkConstructorsIn alphabet e.right &&
  (slots true e.left).all (· ∈ slots false e.right) &&
  (slots true e.right).all (· ∈ slots false e.left)

theorem sides {alphabet : List String} {e : Equation}
    (ok : balanced alphabet e) (dir : Orientation) :
    let r := orientedRule e dir
    e.premises = [] ∧ (readsRaw e ∨ Declared.accepts alphabet r) ∧
    ConstructorsWithin (· ∈ alphabet) r.left ∧ ConstructorsWithin (· ∈ alphabet) r.right ∧
    slots true r.left ⊆ slots false r.right := by
  simp only [balanced,Bool.and_eq_true,List.isEmpty_iff,checkConstructorsIn_eq_true_iff,
    List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨nil,raw⟩,left⟩,right⟩,forward⟩,back⟩ := ok
  rw [Bool.or_eq_true,Bool.and_eq_true] at raw
  cases dir
  · exact ⟨nil,raw.imp_right And.left,left,right,fun _ h => forward _ h⟩
  · exact ⟨nil,raw.imp_right And.right,right,left,fun _ h => back _ h⟩

private theorem oriented {alphabet : List String} {e : Equation} {d : Orientation}
    (ok : balanced alphabet e) (read : ReferenceStep.readsOriented e d)
    (hit : bs ∈ matchPattern (orientedRule e d).left s)
    (out : applyBindingsScoped (captureSitesOf (orientedRule e d).left e.premises) bs 0
      (orientedRule e d).right = t) :
    ConstructorsWithin (· ∈ alphabet) s ↔ ConstructorsWithin (· ∈ alphabet) t := by
  obtain ⟨nil,_,left,right,used⟩ := sides ok d
  rw [nil] at out
  apply ordinary_instance left right used hit (d := 0)
    (sites := ReferenceStep.Inputs.schematic.sitesOf (orientedRule e d).left [])
  exact (ReferenceStep.EquationClosure.plain_output .schematic read bs).trans (congrArg some out)

theorem preserves {alphabet : List String} (ok : l.equations.all (balanced alphabet) = true) :
    Preserves base l (· ∈ alphabet) := by
  rintro x y ⟨n,edge⟩
  have law (e) (mem : e ∈ l.equations) := List.all_eq_true.mp ok e mem
  cases edge with
  | forward mem _ hit conditions eq plain =>
    have h := law _ mem
    rw [(sides h .forward).1] at conditions
    cases conditions
    have parts := keepsPlace_parts plain
    rw [← applyBindingsScoped_eq_applyBindings_of_notDeeper _ _ _ _ parts.2.1] at eq
    exact oriented h parts.1.1 hit eq
  | reverse mem _ hit conditions eq plain =>
    have h := law _ mem
    rw [(sides h .reverse).1] at conditions
    cases conditions
    have parts := keepsPlace_parts plain
    rw [← applyBindingsScoped_eq_applyBindings_of_notDeeper _ _ _ _ parts.2.2] at eq
    exact oriented h parts.1.2 hit eq
  | moving mem _ read hit conditions eq =>
    have h := law _ mem
    rw [(sides h .forward).1] at conditions
    cases conditions
    exact oriented h read hit eq
  | @declared e d _ _ _ mem dep atSite =>
    obtain ⟨nil,ok,left,right,used⟩ := sides (law e mem) d
    obtain ⟨spec,given,_,covers⟩ := Declared.accepts_iff.mp (ok.resolve_left (by simp [dep]))
    have applied := (declaredInstanceAt_iff_applyEquationAt nil).mp atSite
    obtain ⟨_,_,_,b,values,bound,_,hit,out⟩ :=
      (ScopedEquationExecution.mem_applyEquationAt_iff ..).mp applied
    cases given.symm.trans bound
    exact Declared.instance_iff covers left right used
      ((ReferenceStep.EquationClosure.captured_inclusion ..).subset hit) out

open ReferenceStep (equivalentSetoid)
open ReferenceStep.EquationClosure (Instance)

section Scoped

variable {env : Engine.RelationEnv} {alphabet names : List String}

theorem scoped_instance {e : Equation} {d : Orientation} {depth : ℕ} {T : Setoid Pattern}
    (ok : balanced alphabet e) (instanceAt : Instance .schematic env l T e d depth s t) :
    ConstructorsWithin (· ∈ alphabet) s ↔ ConstructorsWithin (· ∈ alphabet) t := by
  obtain ⟨nil,reading,left,right,used⟩ := sides ok d
  by_cases raw : readsRaw e
  case neg =>
    obtain ⟨spec,given,admitted,covers⟩ := Declared.accepts_iff.mp (reading.resolve_left raw)
    have fixed := ReferenceStep.EquationClosure.needsAssignment_static given admitted
    simp only [Instance,raw,fixed,↓reduceIte,ScopedEquationExecution.orientedRule_premises,
      nil,List.isEmpty_nil] at instanceAt
    obtain ⟨b,bound,_,_,_,values,hit,actual,rfl,out⟩ := instanceAt
    cases given.symm.trans bound
    exact Declared.instance_iff covers left right used hit out
  simp only [Instance,raw,↓reduceIte,ScopedEquationExecution.orientedRule_premises,nil] at instanceAt
  obtain ⟨_,bs,hit,ws,final,conditions,out⟩ := instanceAt
  cases conditions
  have found := select_term (allowed := (· ∈ alphabet))
    (read := Inputs.atBinding (orientedRule e d).left) [] 0 (orientedRule e d).left s hit
  have emitted := write (allowed := (· ∈ alphabet)) (sites := Inputs.schematic.sitesOf
    (orientedRule e d).left []) (d := 0) (p := (orientedRule e d).right) (bs := bs) (x := t) out
  constructor
  · exact fun h => emitted.forward right (projected (found.values (at_binding _) h))
  · intro ht
    have readback := project_keeps (emitted.recover ht)
    exact found.restore (at_binding _) left (fun _ _ h => readback (used h))

theorem scoped_conversion (ops : includesCarriers (· ∈ alphabet) l)
    (laws : l.equations.all (balanced alphabet) = true) (h : (equivalentSetoid env l).r s t) :
    ConstructorsWithin (· ∈ alphabet) s ↔ ConstructorsWithin (· ∈ alphabet) t := by
  rw [← ReferenceStep.equivalent_fixed] at h
  change Relation.EqvGen _ s t at h
  induction h with
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ one two => exact one.trans two
  | rel _ _ e =>
    cases e with
    | apply c arg =>
      apply within_fill
      rcases arg with h | ⟨eq,mem,dir,d,inst⟩
      · exact carrier ops h
      · exact scoped_instance (List.all_eq_true.mp laws eq mem) inst

#print axioms scoped_conversion

end Scoped

def blocked (names : List String) : Premise → Bool
  | .relationQuery r _ => names.contains r
  | _ => false

def impossible (alphabet names : List String) (r : RewriteRule) : Bool :=
  !checkConstructorsIn alphabet r.left || r.premises.any (blocked names) ||
    match r.premises with
    | .congruence x _ :: _ =>
      r.bindings.isNone && checkConstructorsIn alphabet x &&
        x.freeFvarNames.all (fun n => (slots true r.left).any (·.1 == n))
    | _ => false

def covers (alphabet : List String) (r : GrammarRule) : Bool :=
  r.algebra?.all fun a => alphabet.contains r.label && a.unit.all (alphabet.contains ·)

/-- A positive answer certifies absence of a proper step. Failure
leaves the search open. The provider must justify the empty relations. -/
def check (l : LanguageDef.Source) (s : Pattern) (alphabet names : List String) : Bool :=
  checkConstructorsIn alphabet s && l.terms.all (covers alphabet) &&
    l.equations.all (balanced alphabet) && l.rewrites.all (impossible alphabet names)

private theorem carriers {alphabet : List String} (ok : l.terms.all (covers alphabet)) :
    includesCarriers (· ∈ alphabet) l := by
  intro r hr alg eq
  have h := List.all_eq_true.mp ok r hr
  simpa [covers,eq,Option.all_eq_true] using h

/-- Once a language and its known empty relations have passed,
the remaining check for another subject only inspects that subject. -/
theorem included {alphabet names : List String} (ok : check l s alphabet names)
    (has : ConstructorsWithin (· ∈ alphabet) t) : check l t alphabet names := by
  simp only [check,Bool.and_eq_true,checkConstructorsIn_eq_true_iff] at ok ⊢
  exact ⟨⟨⟨has,ok.1.1.2⟩,ok.1.2⟩,ok.2⟩

theorem covers_input {alphabet names : List String} (ok : check l s alphabet names) :
    ConstructorsWithin (· ∈ alphabet) s ∧ includesCarriers (· ∈ alphabet) l ∧
    l.equations.all (balanced alphabet) := by
  simp only [check,Bool.and_eq_true,checkConstructorsIn_eq_true_iff] at ok
  exact ⟨ok.1.1.1,carriers ok.1.1.2,ok.1.2⟩

/-- A schematic child can propose bindings, but it cannot replace an
input already captured by the parent. Rely only on captured inputs. -/
private theorem reasons {alphabet names : List String} {r : RewriteRule}
    (ok : impossible alphabet names r) :
    (¬ ConstructorsWithin (· ∈ alphabet) r.left) ∨
    (∃ n args, Premise.relationQuery n args ∈ r.premises ∧ n ∈ names) ∨
    (∃ x y ps, r.premises = .congruence x y :: ps ∧
      ConstructorsWithin (· ∈ alphabet) x ∧ r.bindings = none ∧
      ∀ n ∈ x.freeFvarNames, ∃ key ∈ slots true r.left, key.1 = n) := by
  simp only [impossible,Bool.or_eq_true,List.any_eq_true] at ok
  rcases ok with (left | ⟨p,mem,hit⟩) | first
  · left
    intro inBounds
    rw [(checkConstructorsIn_eq_true_iff ..).mpr inBounds] at left
    contradiction
  · cases p <;> simp [blocked] at hit
    exact .inr (.inl ⟨_,_,mem,hit⟩)
  · right; right
    split at first
    · next x y ps eq =>
      simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,checkConstructorsIn_eq_true_iff,
        List.all_eq_true,List.any_eq_true,beq_iff_eq] at first
      exact ⟨x,y,ps,eq,first.1.2,first.1.1,first.2⟩
    · contradiction

theorem check_sound {alphabet names : List String}
    (empty : ∀ name ∈ names, EmptyAt base l name) (ok : check l s alphabet names) :
    ¬ StepModuloEquations base l s t := by
  simp only [check,Bool.and_eq_true,checkConstructorsIn_eq_true_iff] at ok
  obtain ⟨⟨⟨start,ops⟩,stable⟩,rules⟩ := ok
  refine no_step_modulo (carriers ops) (preserves stable) ?_ start
  intro r hr
  rcases reasons (List.all_eq_true.mp rules r hr) with h | ⟨_,_,mem,bad⟩ | ⟨x,y,ps,first,h,_⟩
  · exact .inl h
  · exact .inr (.inl ⟨_,_,mem,empty _ bad⟩)
  · exact .inr (.inr ⟨x,y,ps,first,h⟩)

/-- One successful check settles every representative of the class. -/
theorem normal_forms {alphabet names : List String}
    (empty : ∀ name ∈ names, EmptyAt base l name) (ok : check l s alphabet names)
    (same : EquationEquiv base l s t) :
    (gsltModuloEquations base l).IsNormalForm t := by
  rintro ⟨u,move⟩
  exact check_sound (t := u) empty ok (stepModuloEquations_change_source
    ((equationSetoid base l).iseqv.symm same) move)

#print axioms normal_forms

/-! ## Inferring the least constructor alphabet

The subject, equations and carrier declarations supply the initial
names. Each rule whose left side fits may ask for a step on another
pattern. Add the names of that pattern and reconsider the remaining
rules. Each rule contributes at most once.

For a fixed list of empty providers this procedure finds a certificate
whenever any constructor alphabet would pass the check. Failure leaves
the operational question open.
-/

open OccurringLabels (labels labelsList)

namespace Alphabet

variable {a b names : List String} {l : LanguageDef.Source} {s : Pattern} {r : RewriteRule}

mutual
theorem term (a : List String) : ∀ p : Pattern, ConstructorsWithin (· ∈ a) p ↔ labels p ⊆ a
  | .bvar _ | .fvar _ => by simp
  | .apply op ps => by simp [row a ps]
  | .lambda _ body | .multiLambda _ _ body => term a body
  | .subst p q => by simp [term a p,term a q]
  | .collection _ ps _ => row a ps

theorem row (a : List String) : ∀ ps, ConstructorListWithin (· ∈ a) ps ↔ labelsList ps ⊆ a
  | [] => by simp
  | p :: ps => by simp [term a p,row a ps]
end

private theorem tested (a : List String) (p : Pattern) :
    checkConstructorsIn a p ↔ labels p ⊆ a :=
  (checkConstructorsIn_eq_true_iff ..).trans (term ..)

private theorem flat {α} (xs : List α) (f : α → List String) :
    xs.flatMap f ⊆ a ↔ ∀ x ∈ xs, f x ⊆ a := by
  constructor
  · exact fun inc x hx _ hy => inc (List.mem_flatMap.mpr ⟨x,hx,hy⟩)
  · intro inc y hy
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hy
    exact inc x hx h

def carrierNames (g : GrammarRule) : List String :=
  g.algebra?.toList.flatMap fun op => g.label :: op.unit.toList

def arguments (r : RewriteRule) : List String :=
  r.bindings.toList.flatMap fun spec =>
    spec.occurrences.flatMap fun o => labelsList o.arguments

def law (e : Equation) : List String :=
  labels e.left ++ labels e.right ++
    if readsRaw e then [] else arguments (orientedRule e .forward) ++ arguments (orientedRule e .reverse)

def seed (l : LanguageDef.Source) (x : Pattern) :=
  labels x ++ l.terms.flatMap carrierNames ++ l.equations.flatMap law

private theorem carriers (g : GrammarRule) : covers a g ↔ carrierNames g ⊆ a := by
  unfold covers carrierNames
  cases g.algebra? with
  | none => simp
  | some op => cases h : op.unit <;> simp [h]

private theorem declaration (r : RewriteRule) :
    Declared.accepts a r ↔ (∃ sp, r.bindings = some sp ∧ RuleBinding.admittedFor r sp) ∧
      arguments r ⊆ a := by
  rw [Declared.accepts_iff]
  cases h : r.bindings <;> simp [arguments,h,Declared.Uses,flat,row]

private theorem laws {e : Equation} (good : balanced b e) :
    balanced a e ↔ law e ⊆ a := by
  simp only [balanced,Bool.and_eq_true,Bool.or_eq_true,tested,declaration] at good ⊢
  obtain ⟨⟨⟨⟨⟨nil,reading⟩,_⟩,_⟩,left⟩,right⟩ := good
  unfold law
  by_cases direct : readsRaw e
  · simp [direct,nil,left,right]
  · obtain ⟨⟨fwd,_⟩,rev,_⟩ := reading.resolve_left direct
    simp [direct,nil,left,right,fwd,rev,and_comm,and_left_comm]

def enabled (names a : List String) (r : RewriteRule) : Bool :=
  checkConstructorsIn a r.left && !r.premises.any (blocked names)

def demand (r : RewriteRule) : List String :=
  match r.premises with
  | .congruence x _ :: _ => labels x
  | _ => []

private theorem active {a b : List String} (sub : a ⊆ b) (starts : enabled names a r) :
    enabled names b r := by
  simp only [enabled,Bool.and_eq_true,tested] at starts ⊢
  exact ⟨fun _ m => sub (starts.1 m),starts.2⟩

private theorem asked (h : enabled names a r) (pass : impossible a names r) : demand r ⊆ a := by
  simp only [enabled,Bool.and_eq_true,Bool.not_eq_true'] at h
  simp only [impossible,h.1,h.2,Bool.not_true,Bool.false_or] at pass
  unfold demand
  split
  · next x y ps heads =>
    rw [heads] at pass
    exact (tested a x).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1).2
  · exact List.nil_subset _

private theorem enough (sub : a ⊆ b) (pass : impossible b names r)
    (has : enabled names a r → demand r ⊆ a) : impossible a names r := by
  by_cases onA : enabled names a r
  · have onB := active sub onA
    have includes := has onA
    simp only [enabled,Bool.and_eq_true,Bool.not_eq_true'] at onA onB
    simp only [impossible,onA.1,onA.2,onB.1,Bool.not_true,Bool.false_or] at pass ⊢
    unfold demand at includes
    split at includes
    · next x y ps heads =>
      rw [heads] at pass
      simp only [Bool.and_eq_true,tested] at pass ⊢
      exact ⟨⟨pass.1.1,includes⟩,pass.2⟩
    · next h =>
      split at pass
      · next x y ps eq => exact (h _ _ _ eq).elim
      · contradiction
  · unfold enabled at onA
    cases h : checkConstructorsIn a r.left <;> simp [h] at onA
    all_goals simp [impossible,h,onA]

/-- At each step a rule leaves the work list permanently. Newly
available heads can activate rules skipped earlier. -/
def close (names a : List String) (rs : List RewriteRule) : List String :=
  match _h : rs.find? (enabled names a) with
  | none => a
  | some r => close names (demand r ++ a) (rs.erase r)
termination_by rs.length
decreasing_by
  have m := List.mem_of_find?_eq_some _h
  rw [List.length_erase_of_mem m]
  have pos := List.length_pos_of_mem m
  omega

variable {rs : List RewriteRule}

theorem closed (names a : List String) (rs : List RewriteRule) :
    a ⊆ close names a rs ∧
    ∀ r ∈ rs, enabled names (close names a rs) r → demand r ⊆ close names a rs := by
  rw [close]
  split
  · next h => exact ⟨List.Subset.refl _,fun r m onR => (List.find?_eq_none.mp h _ m onR).elim⟩
  · next r h =>
    have m := List.mem_of_find?_eq_some h
    obtain ⟨sup,others⟩ := closed names (demand r ++ a) (rs.erase r)
    refine ⟨fun _ mem => sup (List.mem_append_right _ mem),?_⟩
    intro q found
    rcases List.mem_cons.mp ((List.perm_cons_erase m).mem_iff.mp found) with rfl | rest
    · exact fun _ _ mem => sup (List.mem_append_left _ mem)
    · exact others q rest
termination_by rs.length
decreasing_by
  rw [List.length_erase_of_mem m]
  have pos := List.length_pos_of_mem m
  omega

theorem least {a : List String} {rs : List RewriteRule} (base : a ⊆ b)
    (pass : ∀ r ∈ rs, impossible b names r) : close names a rs ⊆ b := by
  rw [close]
  split
  · exact base
  · next r h =>
    have m := List.mem_of_find?_eq_some h
    have req := asked (active base (List.find?_some h)) (pass r m)
    exact least (List.append_subset.mpr ⟨req,base⟩) (fun _ mem => pass _ (List.mem_of_mem_erase mem))
termination_by rs.length
decreasing_by
  rw [List.length_erase_of_mem m]
  have pos := List.length_pos_of_mem m
  omega

/-- Constructor names needed by the rule and equation checks.
Rules with an empty direct premise cannot demand any new names. -/
def infer (l : LanguageDef.Source) (x : Pattern) (names : List String) : List String :=
  (close names (seed l x) l.rewrites).eraseDups

private theorem seed_iff (someCheck : check l s b names) :
    seed l s ⊆ a ↔ checkConstructorsIn a s ∧ l.terms.all (covers a) ∧
      l.equations.all (balanced a) := by
  have allowed := List.all_eq_true.mp (covers_input someCheck).2.2
  simp only [seed,List.append_subset,flat,tested,List.all_eq_true,carriers,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun e => forall_congr' fun h => (laws (allowed e h)).symm

/-- Among all passing alphabets the procedure returns a least one.
A failed attempt therefore cannot be repaired by guessing more names. -/
theorem minimal (ok : check l s b names) :
    infer l s names ⊆ b ∧ check l s (infer l s names) names := by
  have parts := ok
  simp only [check,Bool.and_eq_true] at parts
  obtain ⟨⟨⟨start,ops⟩,eqs⟩,rules⟩ := parts
  have base := (seed_iff ok).mpr ⟨start,ops,eqs⟩
  have lb := least base (List.all_eq_true.mp rules)
  have lower : infer l s names ⊆ b := by simpa [infer,List.subset_def] using lb
  obtain ⟨contains,closedUnder⟩ := closed names (seed l s) l.rewrites
  have starts : seed l s ⊆ infer l s names := by simpa [infer,List.subset_def] using contains
  obtain ⟨begins,carried,preserved⟩ := (seed_iff ok).mp starts
  refine ⟨lower,?_⟩
  simp only [check,Bool.and_eq_true,begins,carried,preserved,true_and,List.all_eq_true]
  intro rule mem
  apply enough lower (List.all_eq_true.mp rules rule mem)
  have inv (xs : List String) : xs ⊆ infer l s names ↔ xs ⊆ close names (seed l s) l.rewrites := by
    simp [infer,List.subset_def]
  exact fun activeHere => (inv _).mpr (closedUnder rule mem (active
    ((inv _).mp (List.Subset.refl _)) activeHere))

end Alphabet

/-- The caller supplies only the names for which the provider can
certify absence. The remaining information comes from the program. -/
def excludes (l : LanguageDef.Source) (s : Pattern) (names : List String) : Bool :=
  check l s (Alphabet.infer l s names) names

theorem excludes_iff {l : LanguageDef.Source} {s : Pattern} {names : List String} :
    excludes l s names ↔ ∃ a, check l s a names :=
  ⟨fun h => ⟨_,h⟩,fun ⟨_,h⟩ => (Alphabet.minimal h).2⟩

#print axioms Alphabet.minimal

/-! ## The compiled program -/

section Execution

open ReferenceStep (Witness)
variable {env : Engine.RelationEnv} {alphabet names : List String}

/-- Absence has to include built-in answers as well as local rows. -/
def EmptyRelation (env : Engine.RelationEnv) (l : LanguageDef.Source) (n : String) : Prop :=
  ∀ args, Engine.builtinRelationTuples l n args ++ env.tuples n args = []

private theorem no_query {r : String} {args : List Pattern} {T : Setoid Pattern}
    {sites : Frame} {ps : List Premise} {ws : List Witness}
    (seen : Inputs.PremisesValid .schematic env l sites a ps ws b (.equational T))
    (empty : EmptyRelation env l r) (mem : Premise.relationQuery r args ∈ ps) : False := by
  induction ps generalizing sites a ws with
  | nil => cases mem
  | cons p ps ih =>
    cases seen with
    | equationalCons h more =>
      rcases List.mem_cons.mp mem with rfl | tail
      · cases h with
        | equationalStep ends _ _ _ _ _ _ => cases ends
        | equationalQuery q =>
          obtain ⟨tuple,offered,_⟩ := q
          unfold ReferenceStep.Guard.provided at offered
          split at offered
          · cases offered
          · rw [empty] at offered
            cases offered
      · exact ih more tail

private theorem captured_inputs {x : Pattern}
    (hit : Selection allowed read bs keys P Q)
    (bound : ∀ n ∈ x.freeFvarNames, ∃ key ∈ keys, key.1 = n) :
    Inputs.missing bs x = [] := by
  have h : (x.freeFvarNames.filter fun n => (bs.lookup n).isNone) = [] := by
    refine List.filter_eq_nil_iff.mpr ?_
    intro n occ
    obtain ⟨key,member,rfl⟩ := bound n occ
    obtain ⟨v,hv⟩ := hit.bound _ member
    rw [ReferenceStep.MatchProjection.find] at hv
    obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp hv
    simp [Bindings.lookup,h]
  simp [Inputs.missing,h]

private theorem next_input {r : RewriteRule} {x arg : Pattern} {d : ℕ} {result : Bindings}
    (ordinary : r.bindings = none) (seen : a ∈ Inputs.schematic.matchLeft r s)
    (source : ConstructorsWithin allowed s) (pattern : ConstructorsWithin allowed x)
    (bound : ∀ n ∈ x.freeFvarNames, ∃ key ∈ slots true r.left, key.1 = n)
    (sent : Inputs.schematic.request? (Inputs.schematic.start r) a d x result = some arg) :
    ConstructorsWithin allowed arg := by
  have found := select_term (allowed := allowed) (read := Inputs.atBinding r.left) [] 0 r.left s
    (b := a) (by simpa [Inputs.matchLeft,Inputs.leftValue,ordinary,Inputs.equality] using seen)
  have noGaps := captured_inputs found bound
  simp only [Inputs.request?,Inputs.enter?,noGaps,Inputs.additions,List.mapM_nil,
    Option.pure_def,Option.bind_eq_bind,Option.bind_some,mergeBindings,List.foldlM_nil,
    Inputs.send,Inputs.start,ReferenceStep.Address.start,ordinary] at sent
  exact (write sent).forward pattern (projected (found.values (at_binding _) source))

/-- Only the inner conversion of a recursive request matters at the
root. Literal calls use equality. Calls modulo equations use the
constructor invariant of their conversion. -/
theorem no_firing {s t : Pattern} {T : Setoid Pattern}
    (stable : ∀ ⦃x y⦄, T.r x y →
      ConstructorsWithin (· ∈ alphabet) x → ConstructorsWithin (· ∈ alphabet) y)
    (rules : l.rewrites.all (impossible alphabet names) = true)
    (empty : ∀ n ∈ names, EmptyRelation env l n)
    (start : ConstructorsWithin (· ∈ alphabet) s) (w : Witness)
    (step : Inputs.StepValid .schematic env l s w t (.equational T)) :
    False := by
  induction w using WellFounded.induction (measure (fun w : Witness => sizeOf w)).wf generalizing s t with
  | h w ih =>
    cases step with
    | @equationalRule _ _ _ i r a b ws rule hit calls _ =>
      have known := List.all_eq_true.mp rules r (List.mem_of_getElem? rule)
      rcases reasons known with bad | ⟨_,_,mem,absent⟩ | ⟨x,y,ps,first,p,ordinary,bound⟩
      · exact bad ((select_term (read := Inputs.schematic.leftValue r) [] 0 r.left s hit).required start)
      · exact no_query calls (empty _ absent) mem
      · rw [first] at calls
        cases calls with
        | equationalCons h _ =>
          cases h with
          | equationalStep ends sent before child _ _ _ =>
            simp only [ReferenceStep.stepEndpoints,Option.some.injEq,Prod.mk.injEq] at ends
            obtain ⟨rfl,rfl⟩ := ends
            have sub := next_input ordinary hit start p bound sent
            refine ih _ ?_ (stable before sub) child
            simp_wf
            omega

/-- In either interpretation of premises, an arbitrary number of
conversions cannot expose a first contraction. -/
theorem compiled_normal (mode : ScopedContexts.Reading)
    (empty : ∀ n ∈ names, EmptyRelation env l n) (ok : check l s alphabet names) :
    (ScopedContexts.source env l mode).IsNormalForm s := by
  simp only [check,Bool.and_eq_true,checkConstructorsIn_eq_true_iff] at ok
  obtain ⟨⟨⟨start,ops⟩,laws⟩,rules⟩ := ok
  rintro ⟨_,a,b,before,⟨w,step⟩,_⟩
  have within := (scoped_conversion (carriers ops) laws before).mp start
  apply no_firing (t := b) (T := equivalentSetoid env l)
    (fun _ _ h => (scoped_conversion (carriers ops) laws h).mp) rules empty within w
  cases mode with
  | equational => exact step
  | presentation => exact ReferenceStep.stepValid_equational_of_presentation _ w step

/-- No sequence of compiled conversions surrounding a firing can pass
this test, for any choice of focused execution. -/
theorem excludes_compiled (mode : ScopedContexts.Reading) (select : ℕ → Bool)
    (empty : ∀ n ∈ names, EmptyRelation env l n) (ok : check l s alphabet names) :
    ¬ ∃ x y w, ConditionalExecution.conversion (ScopedContexts.compile env l) s x ∧
        ScopedContexts.fires mode select (ScopedContexts.compile env l) x w y ∧
        ConditionalExecution.conversion (ScopedContexts.compile env l) y t := by
  rw [ScopedContexts.step_iff]
  exact fun h => compiled_normal mode empty ok ⟨t,h⟩

/-- A path question is different from a step question. Once the first
proper step is excluded, reachability is precisely conversion. -/
theorem reachable_iff (mode : ScopedContexts.Reading) (select : ℕ → Bool)
    (empty : ∀ n ∈ names, EmptyRelation env l n) (ok : check l s alphabet names) :
    Relation.ReflTransGen (ScopedContexts.move mode select (ScopedContexts.compile env l)) s t ↔
      (equivalentSetoid env l).r s t := by
  have fixed (G : GSLT) {x y : G.Term} (nf : G.IsNormalForm x) (h : G.MultiStep x y) : x = y := by
    cases h with
    | refl => rfl
    | step one _ => exact (nf ⟨_,one⟩).elim
  rw [ScopedContexts.run_iff]
  constructor
  · rintro ⟨last,path,h⟩
    have same : s = last := fixed (ScopedContexts.source env l mode) (compiled_normal mode empty ok) path
    exact same.symm ▸ h
  · exact fun h => ⟨s,.refl _,h⟩

#print axioms excludes_compiled
#print axioms reachable_iff
end Execution

/-! ## An infinite class with and without a ready signal -/

namespace Examples

def zero : Pattern := .apply "Zero" []
def done : Pattern := .apply "Done" []
def delay (x : Pattern) := Pattern.apply "Delay" [x]

def delayLaw : Equation := ⟨"DelayZero",[],[],delay zero,zero,none⟩
def action : RewriteRule :=
  ⟨"Accept",[],[.relationQuery "Ready" []],delay zero,done,none⟩
def inner : RewriteRule :=
  ⟨"Inside",[("x",.base "Term"),("y",.base "Term")],
    [.congruence (.fvar "x") (.fvar "y")],delay (.fvar "x"),delay (.fvar "y"),none⟩
def outOfRange : RewriteRule := ⟨"Absent",[],[],.apply "Other" [],done,none⟩

def constant (name : String) : GrammarRule where
  label := name
  category := "Term"
  params := []
  syntaxPattern := []

def delayOp : GrammarRule := {constant "Delay" with
  params := [.simple "p" (.base "Term")]
  syntaxPattern := [.nonTerminal "p"]}

def language : LanguageDef.Source := LanguageDef.Source.ofRows "Delay" [.plain "Term"]
  [constant "Zero",constant "Done",constant "Other",delayOp]
  [delayLaw] [inner,action,outOfRange]

def answer (yes : Bool) : BasePremiseEvaluator
  | _,bs,.relationQuery "Ready" [] => if yes then [bs] else []
  | _,_,_ => []

def alphabet := ["Zero","Delay"]

theorem valid : language.validate = [] := by decide +kernel

theorem certified : check language zero alphabet ["Ready"] := by decide +kernel

private theorem missing : ∀ name ∈ ["Ready"], EmptyAt (answer false) language name := by
  intro name mem bs args
  obtain rfl : name = "Ready" := List.mem_singleton.mp mem
  cases args <;> rfl

private theorem exposes (base : BasePremiseEvaluator) :
    EquationContextStep base language zero (delay zero) := by
  refine EquationContextStep.inContext .hole (redex := zero) (contractum := delay zero)
    (.inl ⟨0,.reverse (equation := delayLaw) (initialBindings := []) (by exact .head _)
      rfl ?_ (.nil []) (by decide +kernel) (by decide +kernel)⟩)
  decide +kernel

def iterate : ℕ → Pattern
  | 0 => zero
  | n+1 => delay (iterate n)

theorem presentations (base : BasePremiseEvaluator) (n : ℕ) :
    EquationEquiv base language zero (iterate n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    refine .trans _ _ _ (.rel _ _ (exposes base)) ?_
    suffices ∀ x y, EquationEquiv base language x y →
        EquationEquiv base language (delay x) (delay y) from this _ _ ih
    intro x y e
    induction e with
    | refl => exact .refl _
    | symm _ _ _ h => exact .symm _ _ h
    | trans _ _ _ _ _ h k => exact .trans _ _ _ h k
    | rel _ _ h => exact .rel _ _ (equationContextStep_fill (.apply "Delay" [] .hole []) h)

theorem different : Function.Injective iterate := by
  intro i
  induction i with
  | zero =>
    intro j h
    cases j <;> simp [iterate,zero,delay] at h ⊢
  | succ i ih =>
    intro j h
    cases j with
    | zero => simp [iterate,zero,delay] at h
    | succ j =>
      simp only [iterate,delay,Pattern.apply.injEq,List.cons.injEq,and_true,true_and] at h
      exact congrArg Nat.succ (ih h)

theorem all_normal (n : ℕ) :
    (gsltModuloEquations (answer false) language).IsNormalForm (iterate n) := by
  exact normal_forms missing certified (presentations _ n)

theorem with_answer : StepModuloEquations (answer true) language zero done := by
  refine ⟨delay zero,done,.rel _ _ (exposes _),⟨1,?_⟩,.refl _⟩
  refine .rule (rule := action) (initialBindings := []) (finalBindings := [])
    (by exact .tail _ (.head _)) ?_ (.cons (.relationQuery ?_) (.nil [])) ?_
  all_goals decide +kernel

theorem erasure_rejected :
    balanced alphabet ⟨"Forget",[("x",.base "Term")],[],delay (.fvar "x"),zero,none⟩ = false := by
  decide +kernel

theorem under_binder :
    balanced alphabet ⟨"Twice",[("x",.base "Term")],[],
      .lambda none (delay (.fvar "x")),.lambda none (delay (delay (.fvar "x"))),none⟩ := by
  decide +kernel

theorem different_rests :
    balanced alphabet ⟨"ChangeKind",[],[],
      .collection .hashBag [] (some "r"),.collection .hashSet [] (some "r"),none⟩ = false := by
  decide +kernel

#print axioms all_normal
#print axioms with_answer
#print axioms different
#print axioms presentations

/-- Moving through an additional binder is a real change of index.
An occurrence that refers to that very binder cannot leave. -/
def box (x : Pattern) := Pattern.apply "Box" [.lambda (some "z") x]
def push : Equation :=
  ⟨"Push",[("p",.base "Term")],[],delay (.fvar "p"),box (delay (.fvar "p")),none⟩
def boxOp : GrammarRule := {constant "Box" with
  params := [.abstractionNamed (some "z") "body" (.arrow (.base "Term") (.base "Term"))]
  syntaxPattern := [.terminal "box",.nonTerminal "body"]}

def deeper : LanguageDef.Source := {language with
  terms := boxOp :: language.terms
  equations := push :: language.equations}

theorem depth_changes : deeper.validate = [] ∧ keepsPlace push = false ∧
    check deeper zero ("Box" :: alphabet) ["Ready"] = true := by decide +kernel

theorem crossing :
    applyBindingsMoved? push.left [("p",.bvar 0)] 0 push.right = some (box (delay (.bvar 1))) ∧
    applyBindingsMoved? push.right [("p",.bvar 1)] 0 push.left = some (delay (.bvar 0)) ∧
    applyBindingsMoved? push.right [("p",.bvar 0)] 0 push.left = none := by decide +kernel

theorem residual (k : CollType) :
    let tail := Pattern.collection k [] (some "r")
    let values := [("r",Pattern.collection k [.bvar 0,.bvar 1] none)]
    applyBindingsMoved? tail values 0 (box tail) =
      some (box (.collection k [.bvar 1,.bvar 2] none)) ∧
    applyBindingsMoved? (box tail) values 0 tail = none := by
  cases k <;> decide +kernel

theorem no_ready (mode : ScopedContexts.Reading) :
    (ScopedContexts.source .empty deeper mode).IsNormalForm zero := by
  apply compiled_normal _ _ depth_changes.2.2
  intro n mem args
  obtain rfl : n = "Ready" := List.mem_singleton.mp mem
  cases args <;> rfl

/-- A leading request that introduces an input can find a redex
whose head never occurred in its caller. -/
def asks : RewriteRule :=
  ⟨"Ask",[("x",.base "Term"),("y",.base "Term")],
    [.congruence (.fvar "x") (.fvar "y")],zero,.fvar "y",none⟩
def generates := {language with rewrites := [asks,outOfRange]}
def generated : ReferenceStep.Witness :=
  .rule 0 [] [.premiseStep (.rule 1 [] []) done [("y",done)] [("y",done),("x",.apply "Other" [])]]

theorem fresh_request (select : ℕ → Bool) :
    check generates zero alphabet [] = false ∧
    ScopedContexts.fires .presentation select (ScopedContexts.compile .empty generates)
      zero generated done := by
  constructor
  · decide +kernel
  · apply (ScopedContexts.fires_iff ..).mpr
    exact (ReferenceStep.checkStep_eq_some_iff _ _ _).mp (by decide +kernel)

#print axioms no_ready
#print axioms fresh_request

/-- A constructor supplied through an occurrence argument need not
appear in either endpoint pattern. The identity function exposes it. -/
def supplied (value : Pattern) : Equation where
  name := "Supply"
  typeContext := [("p",.base "Term")]
  premises := []
  left := box (.fvar "p")
  right := box (.fvar "p")
  bindings := some {
    dependencies := [("p",[.base "Term"])]
    occurrences :=
      [⟨"p",.left,[0,0],[.bvar 0]⟩,⟨"p",.right,[0,0],[value]⟩] }

def useArgument (value : Pattern) : LanguageDef.Source := {deeper with
  equations := [supplied value]
  rewrites := [⟨"InsideBox",[],[],box (.apply "Other" []),done,none⟩]}

theorem dependency :
    let other := Pattern.apply "Other" []
    let x := box (.bvar 0)
    (useArgument other).validate = [] ∧
    balanced ["Box"] (supplied other) = false ∧
    balanced ["Box","Other"] (supplied other) = true ∧
    ScopedEquationExecution.applyEquationAt (useArgument other) 0 (supplied other) .forward x =
      [box other] ∧
    check (useArgument other) x ["Box","Other"] [] = false ∧
    check (useArgument zero) x ["Box","Zero"] [] = true := by decide +kernel

theorem supplied_step :
    let l := useArgument (.apply "Other" [])
    (ScopedContexts.source .empty l .presentation).Step (box (.bvar 0)) done := by
  intro l
  let other := Pattern.apply "Other" []
  have E := (ReferenceStep.equivalentSetoid .empty l).iseqv
  refine ⟨box other,done,?_,⟨.rule 0 [] [],?_⟩,E.refl _⟩
  · refine ⟨1,.rel _ _ (.apply .hole (.inr ?_))⟩
    refine ⟨supplied other,List.mem_singleton_self _,.forward,0,?_⟩
    simp only [Instance,ite_eq_right (by decide +kernel : ¬readsRaw (supplied other)),
      ite_eq_right (by decide +kernel : ¬ReferenceStep.EquationClosure.needsAssignment .schematic
        (orientedRule (supplied other) .forward))]
    let value : ScopedRuleMatching.Assignment := [("p",⟨[.base "Term"],0,.bvar 0⟩)]
    refine ⟨_,rfl,by decide +kernel,by decide +kernel,by decide +kernel,
      value,by decide +kernel,value,?_,by decide +kernel⟩
    rw [ite_eq_left (by decide +kernel)]
  · exact (ReferenceStep.checkStep_eq_some_iff _ _ _).mp (by decide +kernel)

#print axioms supplied_step

theorem unused (mode : ScopedContexts.Reading) :
    (ScopedContexts.source .empty (useArgument zero) mode).IsNormalForm (box (.bvar 0)) := by
  exact compiled_normal mode (by simp) dependency.2.2.2.2.2

#print axioms dependency
#print axioms unused

/-! ### Requests that introduce further names -/

def request (fromName toName : String) : RewriteRule :=
  ⟨fromName,[],[.congruence (.apply toName []) done],.apply fromName [],done,none⟩

/-- The earlier rule can first be activated by the last one. -/
def indirect (base : Bool) : LanguageDef.Source := {language with
  equations := []
  rewrites := (if base then [⟨"Finish",[],[],done,done,none⟩] else []) ++
    [request "Other" "Done", request "Zero" "Other"]}

theorem order_matters_for_one_pass :
    (indirect false).validate = [] ∧ (indirect true).validate = [] ∧
    check (indirect false) zero ["Zero","Other"] [] = false ∧
    "Done" ∈ Alphabet.infer (indirect false) zero [] ∧
    excludes (indirect false) zero [] ∧ excludes (indirect true) zero [] = false := by
  decide +kernel

theorem no_base (mode : ScopedContexts.Reading) :
    (ScopedContexts.source .empty (indirect false) mode).IsNormalForm zero :=
  compiled_normal mode (names := []) (by simp) order_matters_for_one_pass.2.2.2.2.1

theorem has_base (select : Nat → Bool) :
    ScopedContexts.fires .presentation select (ScopedContexts.compile .empty (indirect true))
      zero (.rule 2 [] [.premiseStep (.rule 1 [] [.premiseStep (.rule 0 [] []) done [] []])
        done [] []]) done := by
  apply (ScopedContexts.fires_iff ..).mpr
  exact (ReferenceStep.checkStep_eq_some_iff _ _ _).mp (by decide +kernel)

theorem dependencies_and_replies :
    excludes (useArgument zero) (box (.bvar 0)) [] ∧
    excludes (useArgument (.apply "Other" [])) (box (.bvar 0)) [] = false ∧
    excludes deeper zero ["Ready"] ∧ excludes deeper zero [] = false ∧
    excludes generates zero [] = false := by decide +kernel

#print axioms no_base
#print axioms has_base
#print axioms dependencies_and_replies

end Examples

end Mettapedia.GSLT.Compilation.Correctness.RedexSupport
