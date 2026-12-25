module

public import Mettapedia.GSLT.Compilation.Correctness.SettledValues
public import Mettapedia.GSLT.Compilation.Correctness.SettledRenaming

/-!
# The names in a settled term

Computation and the laws of collections add no name. If a settled term
is displayed by a term in which a name does not occur, the name does not
occur in the settled term either. To establish an absence it is
therefore enough to look at one representative.

A unit could only add a free name if it were one itself.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstantExpansion (constantNames)
open ConstructorNames (collLit collOf? collOf?_eq_some collNilName collConsName)

local notation "expand" => ConstantExpansion.expand

variable {T : Theory} {n m : Nat}

/-! ### Equal values have the same names -/

private theorem variables_literal (k : CollType) (a : Term n) (xs : List (Term n)) (i : Fin n) :
    i ∈ (collLit k a xs).freeVariables ↔ i ∈ a.freeVariables ∨ ∃ x ∈ xs, i ∈ x.freeVariables := by
  induction xs with
  | nil =>
    change i ∈ (∅ ∪ a.freeVariables : Set (Fin n)) ↔ _
    simp
  | cons x xs ih =>
    change i ∈ (((∅ ∪ a.freeVariables) ∪ x.freeVariables) ∪ (collLit k a xs).freeVariables :
      Set (Fin n)) ↔ _
    simp only [Set.mem_union,ih,Set.empty_union,List.exists_mem_cons_iff]
    tauto

theorem same_variables {x y : Term n} (h : same x y) : x.freeVariables = y.freeVariables := by
  refine sameAt_least (R := fun _ x y => x.freeVariables = y.freeVariables) ?_ (fun _ => rfl) ?_ h
  · intro n x y one
    cases one <;> simp_all [Tm.freeVariables]
  · intro n k a b eq xs ys ha each all
    obtain ⟨left,right⟩ := sameMembers_partners all
    ext i
    rw [variables_literal,variables_literal,ha]
    refine or_congr_right ⟨?_,?_⟩
    · rintro ⟨x,mem,used⟩
      obtain ⟨y,inside,one⟩ := left x mem
      exact ⟨y,inside,each x y one ▸ used⟩
    · rintro ⟨y,mem,used⟩
      obtain ⟨x,inside,one⟩ := right y mem
      exact ⟨x,inside,(each x y one).symm ▸ used⟩

private theorem words_nil (k : CollType) : headWords (collNilName k) = [] := by cases k <;> decide
private theorem words_cons (k : CollType) : headWords (collConsName k) = [] := by cases k <;> decide

private theorem words_literal (k : CollType) (a : Term n) (xs : List (Term n)) (w : String) :
    w ∈ words (collLit k a xs) ↔ w ∈ words a ∨ ∃ x ∈ xs, w ∈ words x := by
  induction xs with
  | nil =>
    change w ∈ headWords (collNilName k) ++ words a ↔ _
    simp [words_nil]
  | cons x xs ih =>
    change w ∈ ((headWords (collConsName k) ++ words a) ++ words x) ++ words (collLit k a xs) ↔ _
    simp only [words_cons,List.nil_append,List.mem_append,ih,List.exists_mem_cons_iff]
    tauto

theorem same_words {x y : Term n} (h : same x y) (w : String) : w ∈ words x ↔ w ∈ words y := by
  refine sameAt_least (R := fun _ x y => w ∈ words x ↔ w ∈ words y) ?_ (fun _ => Iff.rfl) ?_ h
  · intro n x y one
    cases one <;> simp_all [words]
  · intro n k a b eq xs ys ha each all
    obtain ⟨left,right⟩ := sameMembers_partners all
    rw [words_literal,words_literal,ha]
    refine or_congr_right ⟨?_,?_⟩
    · rintro ⟨x,mem,used⟩
      obtain ⟨y,inside,one⟩ := left x mem
      exact ⟨y,inside,(each x y one).mp used⟩
    · rintro ⟨y,mem,used⟩
      obtain ⟨x,inside,one⟩ := right y mem
      exact ⟨x,inside,(each x y one).mpr used⟩

/-- The constants of equal values have the same properties. -/
theorem same_within {P : DeclName → Prop} {x y : Term n} (h : same x y) :
    Within P x ↔ Within P y := by
  have literal {n : Nat} (k : CollType) (a : Term n) (xs : List (Term n)) :
      Within P (collLit k a xs) ↔ P (collNilName k) ∧ ((∃ x ∈ xs, True) → P (collConsName k)) ∧
        Within P a ∧ ∀ x ∈ xs, Within P x := by
    induction xs with
    | nil =>
      change (P (collNilName k) ∧ Within P a) ↔ _
      simp
    | cons x xs ih =>
      change (((P (collConsName k) ∧ Within P a) ∧ Within P x) ∧ Within P (collLit k a xs)) ↔ _
      rw [ih]
      simp only [List.exists_mem_cons_iff,List.forall_mem_cons,true_or,forall_const]
      tauto
  refine sameAt_least (R := fun _ x y => Within P x ↔ Within P y) ?_ (fun _ => Iff.rfl) ?_ h
  · intro n x y one
    cases one <;> simp_all [Within]
  · intro n k a b eq xs ys ha each all
    rw [literal,literal,ha,sameMembers_all all each,
      sameMembers_any (P := fun _ => True) (Q := fun _ => True) all fun _ _ _ => Iff.rfl]

/-! ### Two settled terms that display one another -/

theorem same_of_shown (values : hasValues T) {x y : Term n} (hx : settled (laws T) x)
    (hy : settled (laws T) y) (h : Related T x y) : same x y :=
  same_of_related (hasValues.parts values).1 (hasValues.parts values).2 hx hy h

/-! ### Variables -/

/-- One representative without the variable is enough. -/
theorem absent_settled (values : hasValues T) {i : Fin n} {t t' : Term n}
    (still : settled (laws T) t) (h : Related T t' t) (gone : absent i t') : absent i t := by
  have read : lawsRead T := (hasValues.parts values).1
  let ρ : Ren n (n+1) := fun j => if j = i then 0 else j.succ
  have apart : Function.Injective ρ := by
    intro j l same
    by_cases left : j = i <;> by_cases right : l = i <;>
      simp only [ρ,left,right,ite_true,ite_false] at same ⊢
    · exact absurd same (Fin.succ_ne_zero _).symm
    · exact absurd same (Fin.succ_ne_zero _)
    · exact Fin.succ_injective _ same
  have agree : rename wk t' = rename ρ t' := by
    refine (rename_eq_iff_agree_freeVariables ..).mpr fun j used => ?_
    have other : j ≠ i := by rintro rfl; exact (absent_iff ..).mp gone used
    exact (ite_eq_right other).symm
  have shown : Related T (rename wk t) (rename ρ t) :=
    (h.moved read wk).symm.trans (by rw [agree]; exact h.moved read ρ)
  have both {v : Ren n (n+1)} (hv : Function.Injective v) : settled (laws T) (rename v t) := by
    rw [← relabel_variables,settled_relabel (.variables _) hv (within_all _) (placed_none _ _)]
    exact still
  have names := same_variables
    (same_of_shown values (both (Fin.succ_injective _)) (both apart) shown)
  rw [absent_iff]
  intro used
  have here : (0 : Fin (n+1)) ∈ (rename ρ t).freeVariables := by
    by_contra none
    have still := (absent_iff _ _).mpr none
    simp only [absent,decide_eq_true_iff,rename_comp] at still
    have := (rename_eq_iff_agree_freeVariables ..).mp still i used
    simp [ρ] at this
  rw [← names] at here
  refine (absent_iff (0 : Fin (n+1)) (rename wk t)).mp ?_ here
  simp only [absent,decide_eq_true_iff,rename_comp]
  exact (rename_eq_iff_agree_freeVariables ..).mpr fun j _ =>
    (ite_eq_right (Fin.succ_ne_zero j)).symm

/-! ### Free names -/

theorem mem_words {w : String} {t : Term n} :
    w ∈ words t ↔ ∃ c ∈ constantNames t, w ∈ headWords c := by
  induction t <;> simp_all [words,constantNames,or_and_right,exists_or]

private theorem constants_mapConst (f : DeclName → DeclName) (t : Term n) :
    constantNames (t.mapConst f) = (constantNames t).map f := by
  induction t <;> simp_all [constantNames,Tm.mapConst]

private theorem expand_constants (f : DeclName → DeclName) (t : Term n) :
    expand (fun c => .const (f c)) t = t.mapConst f := by
  induction t <;> simp_all [ConstantExpansion.expand,Tm.mapConst,liftClosed,rename]

/-- No constant in a law is a free name. -/
def nameless (L : List CollectionLaw) : Bool :=
  L.all fun o => (o.carrier :: (constantNames o.element ++ o.unit.toList)).all
    fun c => (headWords c).isEmpty

/-- Give all constants with this free name another name. -/
private def hide (w : String) (k : Nat) (c : DeclName) : DeclName :=
  if w ∈ headWords c then .num c k else c

private theorem hide_other {w : String} {k : Nat} {c : DeclName} (h : w ∉ headWords c) :
    hide w k c = c := ite_eq_right h

private theorem hide_named {w : String} {k : Nat} {c : DeclName} (h : w ∈ headWords c) :
    hide w k c = .num c k := ite_eq_left h

private theorem hidden (w : String) (k : Nat) (c : DeclName) : w ∉ headWords (hide w k c) := by
  by_cases h : w ∈ headWords c
  · rw [hide_named h]
    exact List.not_mem_nil
  · rwa [hide_other h]

private theorem hide_term {w : String} {k : Nat} {t : Term n} (h : w ∉ words t) :
    t.mapConst (hide w k) = t := by
  induction t <;> simp_all [words,Tm.mapConst,hide_other]

private theorem unused (cs : List DeclName) : ∃ k, ∀ c ∈ cs, ∀ d, c ≠ .num d k := by
  let size : DeclName → Nat := fun c => match c with | .num _ k => k | _ => 0
  refine ⟨(cs.map size).sum + 1,fun c mem d same => ?_⟩
  have small := List.single_le_sum (fun _ _ => Nat.zero_le _) (size c) (List.mem_map_of_mem mem)
  rw [same] at small
  change (cs.map size).sum + 1 ≤ _ at small
  omega

private theorem nameless_at {L : List CollectionLaw} (free : nameless L) {o : CollectionLaw}
    (mem : o ∈ L) (w : String) : w ∉ headWords o.carrier ∧ w ∉ words o.element ∧
      ∀ u ∈ o.unit, w ∉ headWords u := by
  have all := List.all_eq_true.mp (List.all_eq_true.mp free o mem)
  have none {c : DeclName} (inside : c ∈ o.carrier :: (constantNames o.element ++ o.unit.toList)) :
      w ∉ headWords c := by
    rw [List.isEmpty_iff.mp (all c inside)]
    exact List.not_mem_nil
  refine ⟨none List.mem_cons_self,fun used => ?_,fun u here => ?_⟩
  · obtain ⟨c,inside,named⟩ := mem_words.mp used
    exact none (List.mem_cons_of_mem _ (List.mem_append_left _ inside)) named
  · exact none (List.mem_cons_of_mem _ (List.mem_append_right _ (Option.mem_toList.mpr here)))

private theorem hide_law {L : List CollectionLaw} (free : nameless L) {o : CollectionLaw}
    (mem : o ∈ L) (w : String) (k : Nat) : o.mapConst (hide w k) = o := by
  obtain ⟨carrier,element,unit⟩ := nameless_at free mem w
  have same : o.unit.map (hide w k) = o.unit := by
    cases named : o.unit with
    | none => rfl
    | some u => exact congrArg some (hide_other (unit u (by rw [named]; rfl)))
  simp only [CollectionLaw.mapConst,hide_other carrier,hide_term element,same]

/-- One representative without the free name is enough. -/
theorem words_settled (values : hasValues T) (free : nameless (laws T)) {w : String}
    {t t' : Term n} (still : settled (laws T) t) (h : Related T t' t) (gone : w ∉ words t') :
    w ∉ words t := by
  have read : lawsRead T := (hasValues.parts values).1
  let L := laws T
  obtain ⟨k,fresh⟩ := unused (constantNames t ++ L.map CollectionLaw.carrier ++
    L.flatMap (fun o => o.unit.toList) ++ L.flatMap fun o => constantNames o.element)
  let known : DeclName → Prop := fun c => ∀ d, c ≠ .num d k
  have good : Relabels (hide w k) known (fun _ => False) L L := by
    have carrier (c : DeclName) : ∀ o ∈ L, o.carrier ≠ .num c k := fun o mem =>
      fresh _ (by simp only [List.mem_append,List.mem_map]; exact .inl (.inl (.inr ⟨o,mem,rfl⟩))) c
    have unit (c : DeclName) : ∀ o ∈ L, o.unit ≠ some (.num c k) := fun o mem same =>
      fresh (.num c k) (by
        simp only [List.mem_append,List.mem_flatMap]
        exact .inl (.inr ⟨o,mem,by rw [same]; exact List.mem_cons_self⟩)) c rfl
    refine ⟨fun c d hc hd same => ?_,fun c _ => ?_,fun c _ => ?_,fun c _ => ?_,fun c _ _ => ?_,
      fun o mem => ⟨fun d => carrier d o mem,?_,fun u here d same => ?_⟩⟩
    · by_cases left : w ∈ headWords c <;> by_cases right : w ∈ headWords d
      · rw [hide_named left,hide_named right] at same
        exact (Lean.Name.num.inj same).1
      · rw [hide_named left,hide_other right] at same
        exact absurd same.symm (hd c)
      · rw [hide_other left,hide_named right] at same
        exact absurd same (hc d)
      · rwa [hide_other left,hide_other right] at same
    · by_cases named : w ∈ headWords c
      · have left : collOf? collNilName c = none := by
          cases found : collOf? collNilName c with
          | none => rfl
          | some j =>
            rw [collOf?_eq_some found,words_nil] at named
            exact absurd named List.not_mem_nil
        rw [hide_named named,left]
        cases found : collOf? collNilName (Lean.Name.num c k) with
        | none => rfl
        | some j => cases j <;> cases collOf?_eq_some found
      · rw [hide_other named]
    · by_cases named : w ∈ headWords c
      · have left : collOf? collConsName c = none := by
          cases found : collOf? collConsName c with
          | none => rfl
          | some j =>
            rw [collOf?_eq_some found,words_cons] at named
            exact absurd named List.not_mem_nil
        rw [hide_named named,left]
        cases found : collOf? collConsName (Lean.Name.num c k) with
        | none => rfl
        | some j => cases j <;> cases collOf?_eq_some found
      · rw [hide_other named]
    · by_cases named : w ∈ headWords c
      · have none {d : DeclName} (other : ∀ o ∈ L, o.carrier ≠ d) : lawAt L d = none :=
          List.find?_eq_none.mpr fun o mem => by simpa using other o mem
        rw [hide_named named,none (carrier c),none fun o mem same =>
          (nameless_at free mem w).1 (same ▸ named)]
        rfl
      · rw [hide_other named]
        cases found : lawAt L c with
        | none => rfl
        | some o => exact congrArg some (hide_law free (List.mem_of_find?_eq_some found) w k).symm
    · by_cases named : w ∈ headWords c
      · have none {d : DeclName} (other : ∀ o ∈ L, o.unit ≠ some d) : unitIn L d = false :=
          List.any_eq_false.mpr fun o mem => by simpa using other o mem
        rw [hide_named named,none (unit c),none fun o mem same =>
          (nameless_at free mem w).2.2 c same named]
      · rw [hide_other named]
    · refine within_iff.mpr fun c inside => fresh c ?_
      simp only [List.mem_append,List.mem_flatMap]
      exact .inr ⟨o,mem,inside⟩
    · subst same
      exact unit d o mem here
  have inside : Within known t := within_iff.mpr fun c mem => fresh c (by
    simp only [List.mem_append]
    exact .inl (.inl (.inl mem)))
  let b : ConstantExpansion.Bodies Tower.Head := fun c => .const (hide w k c)
  have image {j : Nat} (s : Term j) : expand b s = s.mapConst (hide w k) := expand_constants _ s
  have fixed : FixedHeads b := fun j =>
    ⟨congrArg Tm.const (hide_other (by rw [words_nil]; exact List.not_mem_nil)),
      congrArg Tm.const (hide_other (by rw [words_cons]; exact List.not_mem_nil))⟩
  have sent : lawsSent b T T := by
    refine List.all_eq_true.mpr fun r source => ?_
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp read r source) with none | found
    · exact Bool.or_eq_true_iff.mpr (.inl none)
    · obtain ⟨o,found⟩ := Option.isSome_iff_exists.mp found
      have mem : o ∈ L := List.mem_filterMap.mpr ⟨r,source,found⟩
      obtain ⟨carrier,element,unit⟩ := nameless_at free mem w
      refine Bool.or_eq_true_iff.mpr (.inr ?_)
      rw [found,Option.any_some]
      refine List.any_eq_true.mpr ⟨r,source,?_⟩
      rw [found,Option.any_some]
      simp only [CollectionLaw.sent,Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨⟨⟨⟨trivial,?_⟩,congrArg Tm.const (hide_other carrier)⟩,by simp⟩,?_⟩
      · rw [image,hide_term element]
      · refine (Option.all_eq_true _ _).mpr fun u here => ?_
        exact (Option.any_eq_true _ _).mpr
          ⟨u,here,decide_eq_true (congrArg Tm.const (hide_other (unit u here)))⟩
  have shown : Related T (t.mapConst (hide w k)) t := by
    have moved := h.sent sent fixed
    rw [image,image,hide_term gone] at moved
    exact moved.symm.trans h
  have calm : settled L (t.mapConst (hide w k)) := by
    rw [← relabel_constants,settled_relabel good (v := idRen) (fun _ _ same => same) inside
      (placed_none _ _)]
    exact still
  rw [← same_words (same_of_shown values calm still shown) w]
  intro used
  obtain ⟨c,mem,named⟩ := mem_words.mp used
  rw [constants_mapConst] at mem
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
  exact hidden w k d named

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
