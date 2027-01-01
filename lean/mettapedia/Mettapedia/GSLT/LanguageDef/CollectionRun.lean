module

public import Mettapedia.GSLT.LanguageDef.SortedStep
public import Mettapedia.GSLT.LanguageDef.BagNormalFormTyping

/-!
# Collection terms and the runs they supply

An open term at the structural collection type is a free parameter, a
bound parameter or a sequence of object terms. Only the third branch
can supply a remainder immediately. The classification is before
quotienting by bag permutations or set idempotence. It retains order,
multiplicity, the element type and the surrounding binder context.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.CollectionRun

open Mettapedia.OSLF.MeTTaIL.Syntax
open WellSorted SortedRewriting
open BagNormalForm (elementsHaveType_iff isObjectPatternList_iff hasCanonicalBinderMetadataList_iff)

variable {l : LanguageDef.Source} {f : FreeTypeContext} {Γ : List TypeExpr}
    {k : CollType} {s : TypeExpr}

abbrev Run (l : LanguageDef.Source) (f : FreeTypeContext) (Γ : List TypeExpr) (s : TypeExpr) :=
  List (OpenPattern l f Γ s)

abbrev Value (l : LanguageDef.Source) (f : FreeTypeContext) (Γ : List TypeExpr)
    (k : CollType) (s : TypeExpr) := OpenPattern l f Γ (.collection k s)

def raw (xs : Run l f Γ s) : List Pattern := xs.map Subtype.val

theorem raw_injective : Function.Injective (raw (l := l) (f := f) (Γ := Γ) (s := s)) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil => cases ys <;> simp [raw] at *
  | cons x xs ih =>
    cases ys with
    | nil => simp [raw] at h
    | cons y ys =>
      obtain ⟨eq, tail⟩ := List.cons.inj h
      rw [Subtype.ext eq, ih tail]

@[simp] theorem raw_append (xs ys : Run l f Γ s) : raw (xs ++ ys) = raw xs ++ raw ys :=
  List.map_append

theorem members_iff {xs : List Pattern} {tail : Option String} {other : CollType} :
    OpenPatternWellSorted l f Γ (.collection k s) (.collection other xs tail) ↔
      other = k ∧ tail = none ∧ ∀ x ∈ xs, OpenPatternWellSorted l f Γ s x := by
  constructor
  · rintro ⟨typed, canon, obj, _⟩
    cases typed with
    | collection elems =>
      simp only [isObjectPattern, Bool.and_eq_true, Option.isNone_iff_eq_none,
        isObjectPatternList_iff] at obj
      simp only [Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff] at canon
      refine ⟨rfl, obj.1, ?_⟩
      intro x hx
      have h := elementsHaveType_iff.mp elems x hx
      exact ⟨h, canon x hx, obj.2 x hx, h.isWellScopedAt⟩
  · rintro ⟨rfl, rfl, all⟩
    have typed : HasType l f Γ (.collection other xs none) (.collection other s) :=
      .collection (elementsHaveType_iff.mpr (fun x hx => (all x hx).1))
    exact ⟨typed, hasCanonicalBinderMetadataList_iff.mpr (fun x hx => (all x hx).2.1),
      isObjectPatternList_iff.mpr (fun x hx => (all x hx).2.2.1), typed.isWellScopedAt⟩

def pack (k : CollType) (xs : Run l f Γ s) : Value l f Γ k s :=
  ⟨.collection k (raw xs) none, members_iff.mpr ⟨rfl, rfl, by
    intro x h
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
    exact a.property⟩⟩

theorem pack_injective (kind : CollType) :
    Function.Injective (pack (l := l) (f := f) (Γ := Γ) (s := s) kind) := by
  intro x y h
  exact raw_injective (Pattern.collection.inj (congrArg Subtype.val h)).2.1

inductive Content (l : LanguageDef.Source) (f : FreeTypeContext) (Γ : List TypeExpr)
    (k : CollType) (s : TypeExpr) where
  | free (name : String) (slot : f name = some (.collection k s))
  | bound (index : Nat) (slot : Γ[index]? = some (.collection k s))
  | members (xs : Run l f Γ s)

def write : Content l f Γ k s → Value l f Γ k s
  | .free x h => ⟨.fvar x, .fvar h, rfl, rfl, rfl⟩
  | .bound i h => ⟨.bvar i, .bvar h, rfl, rfl,
      (HasType.bvar (language := l) (free := f) h).isWellScopedAt⟩
  | .members xs => pack k xs

def readRaw : (p : Pattern) → OpenPatternWellSorted l f Γ (.collection k s) p →
    Content l f Γ k s
  | .fvar x, h => .free x (by cases h.1; assumption)
  | .bvar i, h => .bound i (by cases h.1; assumption)
  | .collection _ xs _, h =>
    .members (xs.attach.map fun x => ⟨x.val, (members_iff.mp h).2.2 _ x.property⟩)
  | .apply _ _, h => False.elim (by cases h.1)
  | .lambda _ _, h => False.elim (by cases h.1)
  | .multiLambda _ _ _, h => False.elim (by cases h.1)
  | .subst _ _, h => False.elim (by cases h.2.2.1)

def read (v : Value l f Γ k s) : Content l f Γ k s := readRaw v.val v.property

@[simp] theorem write_read (v : Value l f Γ k s) : write (read v) = v := by
  apply Subtype.ext
  obtain ⟨p, h⟩ := v
  cases p with
  | fvar | bvar => rfl
  | collection other xs tail =>
    obtain ⟨rfl, rfl, _⟩ := members_iff.mp h
    simp [read, readRaw, write, pack, raw, List.map_map]
  | subst => cases h.2.2.1
  | _ => cases h.1

theorem write_injective :
    Function.Injective (write (l := l) (f := f) (Γ := Γ) (k := k) (s := s)) := by
  intro a b h
  have eq := congrArg Subtype.val h
  cases a <;> cases b <;> simp [write, pack] at eq
  · cases eq
    rfl
  · cases eq
    rfl
  · exact congrArg Content.members (raw_injective eq)

@[simp] theorem read_write (c : Content l f Γ k s) : read (write c) = c :=
  write_injective (write_read _)

def classify (l : LanguageDef.Source) (f : FreeTypeContext) (Γ : List TypeExpr)
    (k : CollType) (s : TypeExpr) : Value l f Γ k s ≃ Content l f Γ k s :=
  ⟨read, write, write_read, read_write⟩

def unpack (v : Value l f Γ k s) : Option (Run l f Γ s) :=
  match read v with
  | .members xs => some xs
  | _ => none

@[simp] theorem unpack_pack (kind : CollType) (xs : Run l f Γ s) :
    unpack (pack kind xs) = some xs := by
  change unpack (write (Content.members (k := kind) xs)) = _
  rw [unpack, read_write]

theorem unpack_iff {v : Value l f Γ k s} {xs : Run l f Γ s} :
    unpack v = some xs ↔ v.val = .collection k (raw xs) none := by
  constructor
  · intro h
    have recovers := write_read v
    unfold unpack at h
    cases c : read v <;> rw [c] at h recovers
    · contradiction
    · contradiction
    cases h
    exact congrArg Subtype.val recovers.symm
  · intro h
    have eq : v = pack k xs := Subtype.ext h
    rw [eq, unpack_pack]

/-- Classifying every value as a sequence works precisely in the
contexts free of collection variables. The statement covers all kinds
and all element sorts at once. -/
theorem splicesIn_iff : SplicesIn l f Γ ↔ CollectionFree f Γ := by
  refine ⟨?_, splicesIn_of_collectionFree⟩
  intro all
  constructor
  · intro x t h
    cases t with
    | collection k s =>
      obtain ⟨_, eq⟩ := all (write (Content.free (l := l) (Γ := Γ) x h)).property
      cases eq
    | _ => rfl
  · intro t h
    cases t with
    | collection k s =>
      obtain ⟨j,hj⟩ := List.get_of_mem h
      let i := j.val
      have hi : Γ[i]? = some (.collection k s) := List.getElem?_eq_some_iff.mpr ⟨j.isLt,hj⟩
      obtain ⟨_, eq⟩ := all (write (Content.bound (l := l) (f := f) i hi)).property
      cases eq
    | _ => rfl

end Mettapedia.GSLT.LanguageDef.CollectionRun
