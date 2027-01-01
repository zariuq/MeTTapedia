module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingActions

/-!
# Discovery before and after erasing spelling

The paired reader recognizes an application from its written spine.
It tests the installed parameter count, lowers only that prefix and
leaves the remaining indices at the site. Erasing a successful result
therefore gives the ordinary occurrence, and reconstructing the site
with the raised argument spellings gives back the full term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling

open _root_.Lean (Name)
open Lean4Lean (VLevel)

namespace Term

def appN (f : Term) : List Term → Term
  | [] => f
  | a :: xs => appN (.app f a) xs

def spine : Term → Term × List Term
  | .app f a => (f.spine.1,f.spine.2 ++ [a])
  | t => (t,[])

/-- Erasing a metadata wrapper between a function and its arguments
can expose a new head. The erasure equivalence below makes this
structural requirement explicit. -/
def direct : Term → Bool
  | .app f _ => f.direct
  | .mdata .. => false
  | _ => true

theorem head_direct (t : Term) : t.spine.1.direct = t.direct := by
  induction t with
  | app f a ih => exact ih
  | _ => rfl

theorem spine_erase {t : Term} (visible : t.direct = true) :
    t.erase.unApp = (t.spine.1.erase,t.spine.2.map erase) := by
  induction t with
  | app f a ih _ => simp [erase,Expr.unApp,spine,ih visible]
  | mdata => contradiction
  | _ => rfl

theorem appN_erase (f : Term) (xs : List Term) :
    (appN f xs).erase = Expr.appN f.erase (xs.map erase) := by
  induction xs generalizing f with
  | nil => rfl
  | cons _ _ ih => rw [appN,ih,erase,List.map_cons,Expr.appN]

theorem spine_appN (f : Term) (xs : List Term) :
    (appN f xs).spine = (f.spine.1,f.spine.2 ++ xs) := by
  induction xs generalizing f with
  | nil => simp [appN]
  | cons a xs ih => simp [appN,ih,spine]

theorem appN_spine (t : Term) : appN t.spine.1 t.spine.2 = t := by
  have more (f : Term) (xs : List Term) (a : Term) :
      appN f (xs ++ [a]) = app (appN f xs) a := by
    induction xs generalizing f with
    | nil => rfl
    | cons b xs ih => exact ih (.app f b)
  induction t with
  | app f a ih => rw [spine,more,ih]
  | _ => rfl

theorem lower_lift (t : Term) (k : Nat) : lowerBy k (t.liftN k) = t :=
  ext (by rw [erase_lower,erase_lift,lowerBy_liftN]) (by rw [marks_lower,marks_lift])

def lower (k : Nat) (xs : List Term) : Option (List Term) :=
  let ys := xs.map (lowerBy k)
  if ys.map (·.liftN k) = xs then some ys else none

theorem lower_iff {k : Nat} {xs ys : List Term} :
    lower k xs = some ys ↔ xs = ys.map (·.liftN k) := by
  constructor
  · intro h
    simp only [lower] at h
    split at h
    · rename_i eq
      cases h
      exact eq.symm
    · contradiction
  · rintro rfl
    simp [lower,Function.comp_def,lower_lift]

theorem lower_erase (k : Nat) (xs : List Term) :
    (lower k xs).map (List.map erase) = lowerArgs k (xs.map erase) := by
  cases h : lowerArgs k (xs.map erase) with
  | some ys =>
    obtain ⟨eq,back⟩ := restore h
    simp only [lower,back,↓reduceIte,Option.map_some,eq]
  | none =>
    cases l : lower k xs with
    | none => rfl
    | some ys =>
      have good : lowerArgs k (xs.map erase) = some (ys.map erase) := by
        rw [lowerArgs_iff,lower_iff.mp l]
        simp [Function.comp_def,erase_lift]
      rw [h] at good
      contradiction

end Term

/-- A request carries its written parameters. The erased vector is
determined and never supplied as a separate assertion. -/
structure Key where
  name : Name
  levels : List VLevel
  args : List Term

def Key.erase (key : Key) : Container := ⟨key.name,key.levels,key.args.map Term.erase⟩

def same (a b : Key) : Bool :=
  nameEqB a.name b.name && decide (a.levels = b.levels) && decide (a.args = b.args)

theorem same_iff {a b : Key} : same a b = true ↔ a = b := by
  cases a
  cases b
  simp [same,nameEqB_iff,and_assoc]

theorem key_eq {a b : Key} :
    a = b ↔ a.erase = b.erase ∧ a.args.map Term.marks = b.args.map Term.marks := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · have pair (xs ys : List Term) (terms : xs.map Term.erase = ys.map Term.erase)
        (labels : xs.map Term.marks = ys.map Term.marks) : xs = ys := by
      induction xs generalizing ys with
      | nil => cases ys <;> first | rfl | contradiction
      | cons x xs ih =>
        cases ys with
        | nil => contradiction
        | cons y ys =>
          simp only [List.map_cons,List.cons.injEq] at terms labels
          rw [Term.ext terms.1 labels.1, ih ys terms.2 labels.2]
    cases a
    cases b
    simp only [Key.erase,Container.mk.injEq,Key.mk.injEq]
    exact fun h => ⟨h.1.1,h.1.2.1,pair _ _ h.1.2.2 h.2⟩

structure Hit where
  key : Key
  indices : List Term

def Hit.erase (h : Hit) : Occurrence := ⟨h.key.erase,h.indices.map Term.erase⟩

def Hit.original (k : Nat) (h : Hit) : Term :=
  Term.appN (.const h.key.name h.key.levels) (h.key.args.map (·.liftN k) ++ h.indices)

def query (E : Env) (src : InductDecl) (k : Nat) (t : Term) :
    Except Error (Option Hit) :=
  let (f,xs) := t.spine
  match f with
  | .const I us =>
    match E.lookup I with
    | some (.inductInfo _ _ _ np ..) =>
      if np ≤ xs.length ∧ (xs.take np).any (·.erase.mentions src.typeNames) = true then
        match Term.lower k (xs.take np) with
        | some ys => .ok (some ⟨⟨I,us,ys⟩,xs.drop np⟩)
        | none => .error .localParameter
      else .ok none
    | _ => .ok none
  | _ => .ok none

variable {E : Env} {src : InductDecl} {k : Nat} {t : Term} {h : Hit}

theorem query_erase (E : Env) (src : InductDecl) (k : Nat) {t : Term} (visible : t.direct) :
    (query E src k t).map (Option.map Hit.erase) = occurrence E src k t.erase := by
  have view := Term.spine_erase visible
  have head := (Term.head_direct t).trans visible
  unfold query occurrence
  rw [view]
  generalize t.spine = pair at head ⊢
  obtain ⟨f,xs⟩ := pair
  cases f <;> try rfl
  case mdata => contradiction
  case const I us =>
    simp only [Term.erase]
    cases test : E.lookup I with
    | none => rfl
    | some ci =>
      cases ci <;> try rfl
      simp only [List.length_map,← List.map_take,← List.map_drop,List.any_map,Function.comp_def,
        ← Term.lower_erase]
      split
      · split <;> rename_i eq <;> rw [eq] <;> rfl
      · rfl

theorem direct_of_query (ok : query E src k t = .ok (some h)) : t.direct = true := by
  rw [← Term.head_direct]
  unfold query at ok
  generalize t.spine = pair at ok ⊢
  obtain ⟨f,xs⟩ := pair
  cases f <;> first | rfl | cases ok

theorem query_sound (ok : query E src k t = .ok (some h)) :
    t = h.original k ∧ occurrence E src k t.erase = .ok (some h.erase) := by
  refine ⟨?_, by rw [← query_erase E src k (direct_of_query ok),ok]; rfl⟩
  have view := Term.appN_spine t
  unfold query at ok
  generalize t.spine = pair at ok view
  obtain ⟨f,xs⟩ := pair
  cases f <;> try cases ok
  case const I us =>
    simp only at ok view
    split at ok
    · split at ok
      · split at ok
        · rename_i ys lowered
          cases ok
          simp only [Hit.original,← Term.lower_iff.mp lowered,List.take_append_drop]
          exact view.symm
        · cases ok
      · cases ok
    · cases ok

/-- Recognition is complete for the same written site. The semantic
test fixes its installed arity and its occurrence of a new type. -/
theorem query_iff :
    query E src k t = .ok (some h) ↔
      t = h.original k ∧ occurrence E src k t.erase = .ok (some h.erase) := by
  refine ⟨query_sound,?_⟩
  rintro ⟨rfl,seen⟩
  obtain ⟨_,active,n,U,T,ni,nn,all,cs,recFlag,reflex,risk,lookup⟩ := occurrence_sound seen
  simp only [Hit.erase,Key.erase,List.length_map] at lookup active
  have used : (h.key.args.map (·.liftN k)).any (·.erase.mentions src.typeNames) = true := by
    simpa [Term.erase_lift,Function.comp_def] using active
  have lift := (Term.lower_iff (ys := h.key.args) (k := k)).mpr rfl
  simp only [query,Hit.original,Term.spine_appN,Term.spine,List.nil_append,lookup]
  have count : (h.key.args.map (·.liftN k)).length = h.key.args.length := List.length_map _
  rw [← count, List.take_left, List.drop_left]
  simp [used,lift]

end Mettapedia.Languages.Lean.Spec.Nested.Spelling
