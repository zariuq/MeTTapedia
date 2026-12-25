module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.EquationImages
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.LawPreservation
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StrictChecks

/-!
# Collection congruence under interpretation

A member occurrence has a position on each side of an equation.
Under interpretation both positions are retained. Even when two
members of a set become one, the same subequation is still available.
Ordinary constructor arguments are checked using their own columns.

The separate reflection result applies to renamings with a left
inverse on declared names. It also rules out additional matches.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType GrammarRule)
open ConstantExpansion (constantNames expand)
open DependentJudgments IndCompiler.Contextual
open ConstructorNames (unfoldCollLit collNilName collConsName)
open Motion (Theory Query)
open Motion.Display (FixedLiterals declared declared_constants head head_one literal_image)

namespace FamilyReading.Receiving.CollectionPermissions

/-! ### Terms that a second renaming restores -/

section Restored

variable {n : Nat} {ρ σ : DeclName → DeclName} {x : Term n} {k : CollType}

/-- The second renaming undoes the first one on this term. -/
def Restored (ρ σ : DeclName → DeclName) (x : Term n) : Prop := (x.mapConst ρ).mapConst σ = x

theorem restored (own : ∀ c ∈ constantNames x, σ (ρ c) = c) : Restored ρ σ x := by
  unfold Restored
  induction x <;> simp_all [Tm.mapConst,constantNames,or_imp,forall_and]

variable (fix : FixedLiterals ρ) (back : FixedLiterals σ)

include fix back in
theorem Restored.literal (h : Restored ρ σ x) : unfoldCollLit (x.mapConst ρ) =
    (unfoldCollLit x).map fun v => (v.1,v.2.1.mapConst ρ,v.2.2.map (Tm.mapConst ρ)) := by
  cases seen : unfoldCollLit x with
  | some v => exact literal_image fix seen
  | none =>
    cases image : unfoldCollLit (x.mapConst ρ) with
    | none => rfl
    | some v =>
      have again := literal_image back image
      rw [show (x.mapConst ρ).mapConst σ = x from h,seen] at again
      cases again

include fix back in
theorem Restored.members (h : Restored ρ σ x) {t : Term n} {xs : List (Term n)}
    (seen : unfoldCollLit x = some (k,t,xs)) : ∀ y ∈ xs, Restored ρ σ y := by
  have again := literal_image back (literal_image fix seen)
  rw [show (x.mapConst ρ).mapConst σ = x from h,seen] at again
  have same := (Prod.mk.inj (Prod.mk.inj (Option.some.inj again)).2).2
  rw [List.map_map] at same
  exact List.map_inj_left.mp (same.symm.trans (List.map_id xs).symm)

variable {xs ys : List (Term n)}

theorem restored_list (all : ∀ y ∈ xs, Restored ρ σ y) :
    (xs.map (Tm.mapConst ρ)).map (Tm.mapConst σ) = xs := by
  rw [List.map_map]
  exact (List.map_inj_left.mpr all).trans (List.map_id xs)

variable (left : ∀ y ∈ xs, Restored ρ σ y) (right : ∀ y ∈ ys, Restored ρ σ y)

include left right in
theorem same_list : xs.map (Tm.mapConst ρ) = ys.map (Tm.mapConst ρ) ↔ xs = ys :=
  ⟨fun h => by rw [← restored_list left,h,restored_list right],fun h => h ▸ rfl⟩

include left right in
theorem same_bag : (xs.map (Tm.mapConst ρ)).Perm (ys.map (Tm.mapConst ρ)) ↔ xs.Perm ys :=
  ⟨fun h => by simpa only [restored_list left,restored_list right] using h.map (Tm.mapConst σ),
    fun h => h.map _⟩

private theorem erased_nodup {α : Type} [BEq α] [LawfulBEq α] : ∀ xs : List α, xs.eraseDups.Nodup
  | [] => by simp
  | x :: xs => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨fun h => ?_,erased_nodup _⟩
    simpa using List.mem_eraseDups.mp h
termination_by xs => xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem erased_iff {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α} :
    xs.eraseDups.Perm ys.eraseDups ↔ ∀ z, z ∈ xs ↔ z ∈ ys := by
  rw [List.perm_ext_iff_of_nodup (erased_nodup _) (erased_nodup _)]
  simp only [List.mem_eraseDups]

include left right in
theorem same_set : (xs.map (Tm.mapConst ρ)).eraseDups.Perm (ys.map (Tm.mapConst ρ)).eraseDups ↔
    xs.eraseDups.Perm ys.eraseDups := by
  have image {us vs : List (Term n)} (f : Term n → Term n) (h : ∀ z, z ∈ us ↔ z ∈ vs) :
      ∀ z, z ∈ us.map f ↔ z ∈ vs.map f := fun z => by simp only [List.mem_map,h]
  rw [erased_iff,erased_iff]
  refine ⟨fun h => ?_,image _⟩
  simpa only [restored_list left,restored_list right] using image (Tm.mapConst σ) h

/-- The selected replacement survives every function on members.
Equality reflection would be needed to rule out new matches. -/
theorem replacement_map {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β)
    {k : CollType} {i j : Nat} {xs ys : List α} {y : α}
    (used : collectionReplacement k i j xs ys y) :
    collectionReplacement k i j (xs.map f) (ys.map f) (f y) := by
  unfold collectionReplacement at used ⊢
  simp only [← List.map_set]
  cases k with
  | vec =>
    obtain ⟨slot,same⟩ := of_decide_eq_true used
    exact decide_eq_true ⟨slot,congrArg (List.map f) same⟩
  | hashBag => exact decide_eq_true ((of_decide_eq_true used).map f)
  | hashSet =>
    have members := erased_iff.mp (of_decide_eq_true used)
    exact decide_eq_true (erased_iff.mpr fun z => by simp only [List.mem_map,members])

/-- Identifying source labels can introduce a match at an earlier
position. Position one is still a valid interpretation of the old choice. -/
example :
    let f := fun n : Nat => if n = 3 then 1 else n
    let xs := [0,1,2]
    let ys := [2,3,1]
    collectionReplacement .hashSet 0 1 xs ys 3 ∧
    ¬collectionReplacement .hashSet 0 0 xs ys 2 ∧
    collectionReplacement .hashSet 0 0 (xs.map f) (ys.map f) 2 ∧
    collectionReplacement .hashSet 0 1 (xs.map f) (ys.map f) (f 3) ∧ f 2 ≠ f 3 := by decide

/-- After the member at this place is replaced, the first collection can be
read as the second one with the new member at the other place. -/
def fits (k : CollType) (i : Nat) (xs ys : List (Term n)) (j : Nat) : Bool :=
  match ys[j]? with
  | none => false
  | some y => collectionReplacement k i j xs ys y

include left right in
theorem fits_image (i j : Nat) :
    fits k i (xs.map (Tm.mapConst ρ)) (ys.map (Tm.mapConst ρ)) j = fits k i xs ys j := by
  unfold fits
  rw [List.getElem?_map]
  cases seen : ys[j]? with
  | none => rfl
  | some y =>
    have all : ∀ z ∈ xs.set i y, Restored ρ σ z := by
      intro z mem
      rcases List.mem_or_eq_of_mem_set mem with here | rfl
      · exact left z here
      · exact right z (List.mem_of_getElem? seen)
    simp only [Option.map_some,collectionReplacement,← List.map_set]
    cases k
    · exact decide_eq_decide.mpr (and_congr_right fun _ => same_list all right)
    · exact decide_eq_decide.mpr (same_bag all right)
    · exact decide_eq_decide.mpr (same_set all right)

end Restored

/-! ### Operators that show their members -/

section Carriers

variable {T : Theory} {n : Nat} {k : CollType} {c : DeclName} {f m x y t : Term n}

/-- The kind of the collections that an operator shows: one of them is its
only field, and it has no wrapper. -/
def shownKind (r : GrammarRule) : Option CollType :=
  match r.bareParams with
  | [.simple _ (.collection k _)] => some k
  | _ => none

/-- The first operator with this constant that shows collections of this kind. -/
def carrier (T : Theory) (k : CollType) (c : DeclName) : Option String :=
  (declared T).findSome? fun r =>
    if shownKind r = some k ∧ head T.entry 1 r.label = some c then some r.label else none

/-- An application of this name is the application of a constructor. -/
def headRead (T : Theory) (l : String) : Bool :=
  (constructor T.entry l).isSome || (DependentFormation.Standard.defaults.globals l).isNone

/-- Each operator that shows its members is a constructor of the theory. -/
def carriersRead (T : Theory) : Bool :=
  (declared T).all fun r => (shownKind r).isNone || headRead T r.label

theorem read_one {l : String} (read : headRead T l) (x : Term n) :
    readHead T.entry l [x] = (head T.entry 1 l).map fun c => .app (.const c) x := by
  cases found : head T.entry 1 l with
  | some c => exact head_one found x
  | none =>
    refine Option.eq_none_iff_forall_ne_some.mpr fun t seen => ?_
    cases known : constructor T.entry l with
    | some i =>
      obtain ⟨args,form,_⟩ := (readHead_iff known _ _).mp seen
      have size : i.before.arity = 1 := by
        simpa [forward] using (congrArg List.length form).symm
      simp [head,known,size] at found
    | none =>
      have empty := (Bool.or_eq_true_iff.mp read).resolve_left (by simp [known])
      simp [readHead,known,Option.isNone_iff_eq_none.mp empty] at seen

theorem carrier_head {l : String} (found : carrier T k c = some l) : head T.entry 1 l = some c := by
  obtain ⟨r,_,hit⟩ := List.exists_of_findSome?_eq_some found
  split at hit
  · rename_i both
    cases hit
    exact both.2
  · contradiction

private theorem first_congr {α β : Type} {p q : α → Option β} {xs : List α}
    (same : ∀ x ∈ xs, p x = q x) : xs.findSome? p = xs.findSome? q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.findSome?_cons,List.findSome?_cons,same x List.mem_cons_self,
      ih fun y mem => same y (List.mem_cons_of_mem _ mem)]

private theorem found_eq (read : carriersRead T) {r : GrammarRule} (here : r ∈ declared T) :
    (do
      let [.simple _ (.collection kind _)] := r.bareParams | none
      guard (k = kind ∧ readHead T.entry r.label [m] = some (.app f m))
      return r.label) =
    if shownKind r = some k ∧ (head T.entry 1 r.label).map Tm.const = some f then some r.label
      else none := by
  have known := List.all_eq_true.mp read r here
  unfold shownKind at known ⊢
  generalize r.bareParams = ps at known ⊢
  split
  · rename_i kind _
    rw [read_one (by simpa using known) m]
    have same : (head T.entry 1 r.label).map (fun c => Tm.app (.const c) m) = some (.app f m) ↔
        (head T.entry 1 r.label).map Tm.const = some f := by
      cases head T.entry 1 r.label <;> simp
    by_cases kinds : k = kind
    · subst kinds
      by_cases heads : (head T.entry 1 r.label).map Tm.const = some f
      · simp [guard,same.mpr heads,heads]
      · simp [guard,mt same.mp heads,heads]
    · have other : ¬ kind = k := fun h => kinds h.symm
      simp [guard,kinds,other]
  · split
    · grind
    · simp

theorem fields_literal {xs : List (Term n)} (seen : unfoldCollLit x = some (k,t,xs)) :
    collectionFields T x = some (none,k,t,xs) := by
  unfold collectionFields
  rw [seen]
  rfl

private theorem fields_app (read : carriersRead T) (other : unfoldCollLit (.app f m) = none) :
    collectionFields T (.app f m) = (unfoldCollLit m).bind fun v =>
      ((declared T).findSome? fun r =>
        if shownKind r = some v.1 ∧ (head T.entry 1 r.label).map Tm.const = some f
          then some r.label else none).map fun l => (some l,v) := by
  unfold collectionFields
  rw [other]
  dsimp only
  congr 1
  funext v
  obtain ⟨k,t,xs⟩ := v
  refine (congrArg (Option.bind · fun l => some (some l,k,t,xs))
    (first_congr fun r here => found_eq (k := k) (f := f) (m := m) read here)).trans ?_
  dsimp only
  cases (declared T).findSome? _ <;> rfl

theorem fields_const (read : carriersRead T) (other : unfoldCollLit (.app (.const c) m) = none) :
    collectionFields T (.app (.const c) m) = (unfoldCollLit m).bind fun v =>
      (carrier T v.1 c).map fun l => (some l,v) := by
  rw [fields_app read other]
  congr 1
  funext v
  congr 1
  refine first_congr fun r _ => ?_
  cases head T.entry 1 r.label <;> simp

theorem fields_head (read : carriersRead T) (plain : ∀ c, f ≠ .const c)
    (other : unfoldCollLit (.app f m) = none) : collectionFields T (.app f m) = none := by
  rw [fields_app read other]
  cases unfoldCollLit m with
  | none => rfl
  | some v =>
    have none : (declared T).findSome? (fun r =>
        if shownKind r = some v.1 ∧ (head T.entry 1 r.label).map Tm.const = some f
          then some r.label else none) = none := by
      refine List.findSome?_eq_none_iff.mpr fun r _ => ?_
      cases head T.entry 1 r.label with
      | none => simp
      | some d => simp [Ne.symm (plain d)]
    simp only [Option.bind_some,none,Option.map_none]

theorem fields_other (shape : ∀ f m, x ≠ .app f m) (other : unfoldCollLit x = none) :
    collectionFields T x = none := by
  unfold collectionFields
  rw [other]
  cases x <;> first | rfl | exact absurd rfl (shape _ _)

theorem fields_restored {ρ σ : DeclName → DeclName} (fix : FixedLiterals ρ) (back : FixedLiterals σ)
    (whole : Restored ρ σ x) {l : Option String} {xs : List (Term n)}
    (seen : collectionFields T x = some (l,k,t,xs)) : ∀ z ∈ xs, Restored ρ σ z := by
  cases own : unfoldCollLit x with
  | some v =>
    obtain ⟨k',t',xs'⟩ := v
    rw [fields_literal own] at seen
    cases seen
    exact whole.members fix back own
  | none =>
    cases x with
    | app g m =>
      unfold collectionFields at seen
      rw [own] at seen
      simp only [bind,pure,Option.bind_eq_some_iff] at seen
      obtain ⟨⟨k',t',xs'⟩,inner,_,_,last⟩ := seen
      cases last
      exact Restored.members fix back (show Restored ρ σ m from (Tm.app.inj whole).2) inner
    | _ =>
      rw [fields_other (fun _ _ h => by cases h) own] at seen
      cases seen

variable {Γ : Context n} {hs : List (Call T.judgments n)}

/-- A position names the source and receiving occurrences. An
alternative match in either collection cannot displace them. -/
theorem argument_iff {i j : Nat} {r : Query T} :
    collectionArgument T i ⟨n,Γ,hs,.equation t x y⟩ = some (j,r) ↔
      ∃ (l : Option String) (k : CollType) (u : Term n) (xs ys : List (Term n)) (x₀ y₀ : Term n),
        collectionFields T x = some (l,k,u,xs) ∧ collectionFields T y = some (l,k,u,ys) ∧
        xs[i.unpair.1]? = some x₀ ∧ ys[i.unpair.2]? = some y₀ ∧
        collectionReplacement k i.unpair.1 i.unpair.2 xs ys y₀ ∧ j = i.unpair.2 ∧
        r = ⟨n,Γ,hs,.equation u x₀ y₀⟩ := by
  constructor
  · intro used
    simp only [collectionArgument,bind,pure,Option.bind_eq_some_iff] at used
    obtain ⟨⟨l,k,u,xs⟩,hx,⟨l',k',u',ys⟩,hy,_,same,x₀,atx,y₀,aty,_,ok,last⟩ := used
    obtain ⟨rfl,rfl,rfl⟩ := (Option.guard_eq_some' _).mp same
    cases last
    exact ⟨l,k,u,xs,ys,x₀,y₀,hx,hy,atx,aty,(Option.guard_eq_some' _).mp ok,rfl,rfl⟩
  · rintro ⟨l,k,u,xs,ys,x₀,y₀,hx,hy,atx,aty,valid,rfl,rfl⟩
    simp only [collectionArgument,bind,pure,Option.bind_eq_some_iff]
    exact ⟨_,hx,_,hy,(),(Option.guard_eq_some' _).mpr ⟨rfl,rfl,rfl⟩,x₀,atx,y₀,aty,(),
      (Option.guard_eq_some' _).mpr valid,rfl⟩

end Carriers

/-! ### The conditions on a renaming -/

variable {A B : Program} {a : ActionOf A B} {n : Nat}

/-- The declared names and the constructors of collections. -/
def knownNames (A : Program) : List DeclName :=
  (program A.root.entry).profiles.map Prod.fst ++
    [CollType.vec,.hashBag,.hashSet].flatMap fun k => [collNilName k,collConsName k]

/-- The first known name that is sent to this one. -/
def sourceName (a : ActionOf A B) (d : DeclName) : DeclName :=
  ((knownNames A).find? fun c => nameAt a c == d).getD d

/-- Each known name can be recovered from its image. -/
def keepsApart (a : ActionOf A B) : Bool :=
  (knownNames A).all fun c => decide (sourceName a (nameAt a c) = c)

/-- An operator shows collections of a kind exactly when its image does. -/
def keepsCarriers (a : ActionOf A B) : Bool :=
  carriersRead A.root && carriersRead B.root &&
    ((program A.root.entry).profiles.map Prod.fst).all fun c =>
      [CollType.vec,.hashBag,.hashSet].all fun k =>
        (carrier A.root k c).isSome == (carrier B.root k (nameAt a c)).isSome

theorem literals_known (k : CollType) :
    collNilName k ∈ knownNames A ∧ collConsName k ∈ knownNames A := by
  constructor <;> refine List.mem_append_right _ ?_ <;> cases k <;> simp

theorem source_literals (rename : Renames a (nameAt a)) (apart : keepsApart a) :
    FixedLiterals (sourceName a) := by
  intro k
  have all := fun c mem => of_decide_eq_true (List.all_eq_true.mp apart c mem)
  have one := all _ (literals_known k).1
  have two := all _ (literals_known k).2
  rw [(rename.literals k).1] at one
  rw [(rename.literals k).2] at two
  exact ⟨one,two⟩

theorem restored_typed (apart : keepsApart a) {Γ : Context n} {x t : Term n}
    (typed : FormationSensitive.Typing (rules A.root.entry) Γ x t) :
    Restored (nameAt a) (sourceName a) x :=
  restored fun c inside => of_decide_eq_true (List.all_eq_true.mp apart c
    (List.mem_append_left _ (declared_constants typed c inside)))

/-- The label of the image is found through the constant of the operator. -/
def relabel (a : ActionOf A B) (v : Option String × CollType × Term n × List (Term n)) :
    Option String × CollType × Term n × List (Term n) :=
  (v.1.bind fun l => (head A.root.entry 1 l).bind fun c => carrier B.root v.2.1 (nameAt a c),
    v.2.1,v.2.2.1.mapConst (nameAt a),v.2.2.2.map (Tm.mapConst (nameAt a)))

theorem fields_image (rename : Renames a (nameAt a)) (apart : keepsApart a)
    (carriers : keepsCarriers a) {Γ : Context n} {x t : Term n}
    (typed : FormationSensitive.Typing (rules A.root.entry) Γ x t) :
    collectionFields B.root (x.mapConst (nameAt a)) =
      (collectionFields A.root x).map (relabel a) := by
  obtain ⟨⟨readA,readB⟩,same⟩ := by
    simpa only [keepsCarriers,Bool.and_eq_true] using carriers
  have back := source_literals rename apart
  have whole := restored_typed apart typed
  have literal := whole.literal rename.literals back
  cases seen : unfoldCollLit x with
  | some v =>
    obtain ⟨k,u,xs⟩ := v
    rw [seen,Option.map_some] at literal
    rw [fields_literal literal,fields_literal seen]
    rfl
  | none =>
    rw [seen,Option.map_none] at literal
    cases x with
    | app g m =>
      have part : Restored (nameAt a) (sourceName a) m := (Tm.app.inj whole).2
      cases g with
      | const c =>
        change collectionFields B.root (.app (.const (nameAt a c)) (m.mapConst (nameAt a))) = _
        rw [fields_const readB literal,fields_const readA seen,part.literal rename.literals back]
        cases unfoldCollLit m with
        | none => rfl
        | some v =>
          obtain ⟨k,u,xs⟩ := v
          have here := declared_constants typed c (by simp [constantNames])
          have both : (carrier A.root k c).isSome = (carrier B.root k (nameAt a c)).isSome :=
            beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp same c here) k
              (by cases k <;> simp))
          simp only [Option.map_some,Option.bind_some]
          cases one : carrier A.root k c with
          | none =>
            have two : carrier B.root k (nameAt a c) = none :=
              Option.not_isSome_iff_eq_none.mp fun h =>
                Bool.false_ne_true ((congrArg Option.isSome one).symm.trans (both.trans h))
            rw [two]
            rfl
          | some l =>
            rw [one] at both
            obtain ⟨l',two⟩ := Option.isSome_iff_exists.mp both.symm
            simp only [two,relabel,Option.map_some,Option.bind_some,carrier_head one]
      | _ =>
        exact (fields_head readB (fun _ h => by cases h) literal).trans
          (congrArg (Option.map (relabel a))
            (fields_head readA (fun _ h => by cases h) seen)).symm
    | _ =>
      exact (fields_other (fun _ _ h => by cases h) literal).trans
        (congrArg (Option.map (relabel a)) (fields_other (fun _ _ h => by cases h) seen)).symm

/-- An equation at one member goes to the equation at the image of the member,
at the same places. -/
theorem argument (rename : Renames a (nameAt a)) (apart : keepsApart a) (carriers : keepsCarriers a)
    {Γ : Context n} {hs : List (Call A.root.judgments n)} {x y t : Term n}
    (left : FormationSensitive.Typing (rules A.root.entry) Γ x t)
    (right : FormationSensitive.Typing (rules A.root.entry) Γ y t) {i j : Nat} {r : Query A.root}
    (used : collectionArgument A.root i ⟨n,Γ,hs,.equation t x y⟩ = some (j,r)) :
    collectionArgument B.root i (a.val.sequent ⟨n,Γ,hs,.equation t x y⟩) =
      some (j,a.val.sequent r) := by
  have shape (z : Term n) : expand a.val.symbols z = z.mapConst (nameAt a) :=
    Renaming.sameTerms rename.symbols z
  obtain ⟨l,k,u,xs,ys,x₀,y₀,hx,hy,atx,aty,pick,hj,rfl⟩ := argument_iff.mp used
  simp only [OpenAction.sequent,OpenAction.goal,shape]
  refine argument_iff.mpr ⟨_,k,u.mapConst (nameAt a),xs.map (Tm.mapConst (nameAt a)),
    ys.map (Tm.mapConst (nameAt a)),x₀.mapConst (nameAt a),y₀.mapConst (nameAt a),
    (fields_image rename apart carriers left).trans (congrArg (Option.map (relabel a)) hx),
    (fields_image rename apart carriers right).trans (congrArg (Option.map (relabel a)) hy),
    ?_,?_,replacement_map _ pick,hj,rfl⟩
  · rw [List.getElem?_map,atx]
    rfl
  · rw [List.getElem?_map,aty]
    rfl

/-- A carrier can be renamed, including to a name shared by two
operators. Its image must still show the same collection kind, and
must not coincide with a literal constructor of the calculus. -/
def sendsCarrier (a : ActionOf A B) (k : CollType) (c : DeclName) : Bool :=
  if (carrier A.root k c).isSome then
    match a.val.symbols c with
    | .const d => (ConstructorNames.collOf? collNilName d).isNone && (carrier B.root k d).isSome
    | _ => false
  else true

def sends (a : ActionOf A B) : Bool :=
  carriersRead A.root && carriersRead B.root &&
    ((program A.root.entry).profiles.map Prod.fst).all fun c =>
      [CollType.vec,.hashBag,.hashSet].all fun k => sendsCarrier a k c

def imageLabel (a : ActionOf A B) (k : CollType) (label : Option String) : Option String := do
  let c ← head A.root.entry 1 (← label)
  let .const d := a.val.symbols c | none
  carrier B.root k d

theorem literal_forward (fixed : Motion.Display.FixedHeads a.val.symbols)
    {k : CollType} {t x : Term n} {xs : List (Term n)} (h : unfoldCollLit x = some (k,t,xs)) :
    unfoldCollLit (expand a.val.symbols x) =
      some (k,expand a.val.symbols t,xs.map (expand a.val.symbols)) := by
  rw [ConstructorNames.unfoldCollLit_iff] at h ⊢
  rw [h,fixed.collection]

theorem fields_forward (fixed : Motion.Display.FixedHeads a.val.symbols) (carriers : sends a)
    {Γ : Context n} {x t u : Term n} {l : Option String} {k : CollType} {xs : List (Term n)}
    (typed : FormationSensitive.Typing (rules A.root.entry) Γ x t)
    (seen : collectionFields A.root x = some (l,k,u,xs)) :
    collectionFields B.root (expand a.val.symbols x) =
      some (imageLabel a k l,k,expand a.val.symbols u,xs.map (expand a.val.symbols)) := by
  obtain ⟨⟨readA,readB⟩,all⟩ := by simpa only [sends,Bool.and_eq_true] using carriers
  cases literal : unfoldCollLit x with
  | some v =>
    obtain ⟨k',t',items⟩ := v
    rw [fields_literal literal] at seen
    cases seen
    exact fields_literal (literal_forward fixed literal)
  | none =>
    have outer : ∃ c m, x = .app (.const c) m := by
      by_contra other
      cases x with
      | app f m =>
        have plain : ∀ c, f ≠ .const c := fun c h => other ⟨c,m,by rw [h]⟩
        rw [fields_head readA plain literal] at seen
        contradiction
      | _ => cases seen
    obtain ⟨c,m,rfl⟩ := outer
    rw [fields_const readA literal] at seen
    obtain ⟨⟨kind,typ,items⟩,raw,seen⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨name,src,eq⟩ := Option.map_eq_some_iff.mp seen
    cases eq
    have here := declared_constants typed c (by simp [constantNames])
    have keep := List.all_eq_true.mp (List.all_eq_true.mp all c here) k (by cases k <;> simp)
    simp only [sendsCarrier,src,Option.isSome_some,↓reduceIte] at keep
    cases act : a.val.symbols c with
    | const d =>
      simp only [act,Bool.and_eq_true,Option.isNone_iff_eq_none,Option.isSome_iff_exists] at keep
      obtain ⟨special,target,there⟩ := keep
      have outside : unfoldCollLit (.app (.const d) (expand a.val.symbols m)) = none := by
        rw [unfoldCollLit,special]
      rw [expand,expand,act]
      change collectionFields B.root (.app (.const d) (expand a.val.symbols m)) = _
      rw [fields_const readB outside,literal_forward fixed raw]
      simp only [imageLabel,Option.bind_some,bind,carrier_head src,act,there,Option.map_some]
    | _ => simp [act] at keep

/-- The subequation keeps the selected members even if the image
identifies two values or reorders the operands of a member. -/
theorem argument_forward (fixed : Motion.Display.FixedHeads a.val.symbols) (carriers : sends a)
    {Γ : Context n} {hs : List (Call A.root.judgments n)} {x y t : Term n}
    (left : FormationSensitive.Typing (rules A.root.entry) Γ x t)
    (right : FormationSensitive.Typing (rules A.root.entry) Γ y t) {i j : Nat} {r : Query A.root}
    (used : collectionArgument A.root i ⟨n,Γ,hs,.equation t x y⟩ = some (j,r)) :
    collectionArgument B.root i (a.val.sequent ⟨n,Γ,hs,.equation t x y⟩) =
      some (j,a.val.sequent r) := by
  obtain ⟨l,k,u,xs,ys,x₀,y₀,hx,hy,atx,aty,pick,hj,rfl⟩ := argument_iff.mp used
  simp only [OpenAction.sequent,OpenAction.goal]
  refine argument_iff.mpr ⟨_,_,_,_,_,expand a.val.symbols x₀,expand a.val.symbols y₀,
    fields_forward fixed carriers left hx,fields_forward fixed carriers right hy,
    ?_,?_,replacement_map _ pick,hj,rfl⟩
  · rw [List.getElem?_map,atx]; rfl
  · rw [List.getElem?_map,aty]; rfl

/-- A source position selects a typed member; an ordinary field
has its own proof by the column declarations. -/
theorem member_forward (fixed : Motion.Display.FixedHeads a.val.symbols) (carriers : sends a)
    {q r : Query A.root} {i j : Nat}
    (typed : Motion.Typed A.root q) (hit : collectionArgument A.root i q = some (j,r)) :
    collectionArgument B.root i (a.val.sequent q) = some (j,a.val.sequent r) := by
  obtain ⟨n,Γ,hs,g⟩ := q
  cases g with
  | equation t x y =>
    obtain ⟨hx,hy⟩ := Motion.equation_points A.root (x := ⟨n,Γ,hs,⟨t,x⟩⟩)
      (y := ⟨n,Γ,hs,⟨t,y⟩⟩) rfl typed
    exact argument_forward fixed carriers (formed_iff.mp hx).2.2.typing
      (formed_iff.mp hy).2.2.typing hit
  | _ => simp [collectionArgument] at hit

def checked (a : ActionOf A B) : Bool :=
  sends a && Column.distinct B.root && matchingColumns a

theorem next (fixed : Motion.Display.FixedHeads a.val.symbols) (ok : checked a) {q r : Query A.root}
    {i w : Nat} (typed : Motion.Typed A.root q) (hit : equationContext A.root i q = some (w,r)) :
    ∃ j k, equationContext B.root j (a.val.sequent q) = some (k,a.val.sequent r) := by
  obtain ⟨⟨carriers,clear⟩,columns⟩ := by simpa only [checked,Bool.and_eq_true] using ok
  rcases equationContext_iff.mp ⟨i,hit⟩ with ⟨_,field⟩ | ⟨u,v,used,_⟩
  · exact Column.permission clear (subequation_of_columns columns (Column.inside_column field))
  · obtain ⟨j,seen⟩ := equationContext_iff.mpr
      (.inr ⟨u,v,member_forward fixed carriers typed used,rfl⟩)
    exact ⟨j,0,seen⟩

theorem atField (fixed : Motion.Display.FixedHeads a.val.symbols) (ok : checked a) (x y : A.Claim)
    (i : Nat) (used : A.grants x (.inr (.inr (.inr i,y)))) :
    ∃ j, B.grants (a.claim x) (.inr (.inr (.inr j,a.claim y))) := by
  obtain ⟨_,_,hit⟩ := (A.congruence_iff ..).mp used
  obtain ⟨j,width,transferred⟩ := next fixed ok x.property hit
  exact ⟨j,(B.congruence_iff ..).mpr ⟨rfl,width,transferred⟩⟩

end FamilyReading.Receiving.CollectionPermissions

end Mettapedia.GSLT.Compilation.Correctness
