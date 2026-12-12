module

public import Mettapedia.Algorithms.Compression.CompactDag

/-! # Local replacement along ordered part paths
An address within a present atom is a sequence of child indices. Replacing
at that path preserves the constructor and every sibling. This is a value
operation; it neither follows substitutions into unknowns nor changes every
use of a physically shared node. Sibling independence here concerns structural
replacement, not guards which read beyond the replaced parts. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

abbrev Path := List Nat

def part? (t : Tree) : Path → Option Tree
  | [] => some t
  | k :: ks => match t with
    | .leaf _ => none
    | .node _ ts => ts[k]?.bind (fun c => part? c ks)

inductive Edit : Tree → Path → Tree → Tree → Prop where
  | root (t u : Tree) : Edit t [] u u
  | child {tag ts k ks t u v} : ts[k]? = some t → Edit t ks u v →
      Edit (.node tag ts) (k::ks) u (.node tag (ts.set k v))

def replace? (t : Tree) (p : Path) (u : Tree) : Option Tree :=
  match p, t with
  | [], _ => some u
  | _::_, .leaf _ => none
  | k::ks, .node tag ts => do
    let c ← ts[k]?
    let v ← replace? c ks u
    return .node tag (ts.set k v)

theorem replace_exact (t : Tree) (p : Path) (u v : Tree) :
    replace? t p u = some v ↔ Edit t p u v := by
  constructor
  · intro h
    induction p generalizing t v with
    | nil => cases h; exact .root _ _
    | cons k ks ih =>
      cases t with
      | leaf => cases h
      | node tag ts =>
        cases get : ts[k]? with
        | none => simp [replace?,get] at h
        | some c =>
          cases put : replace? c ks u with
          | none => simp [replace?,get,put] at h
          | some w =>
            simp [replace?,get,put] at h
            subst v
            exact .child get (ih _ _ put)
  · intro h
    induction h with
    | root => rfl
    | child get _ ih => simp [replace?,get,ih]

/-- Neither address is a prefix of the other. -/
inductive Apart : Path → Path → Prop where
  | branch {i j : Nat} {p q : Path} : i ≠ j → Apart (i::p) (j::q)
  | underPart (i : Nat) {p q : Path} : Apart p q → Apart (i::p) (i::q)

theorem edit_diamond {t a b x y : Tree} {p q : Path} (apart : Apart p q)
    (left : Edit t p x a) (right : Edit t q y b) :
    ∃ c, Edit a q y c ∧ Edit b p x c := by
  induction apart generalizing t a b with
  | @branch i j p q ne =>
    cases left with
    | @child tag ts _ _ old _ new get inner =>
      cases right with
      | @child _ _ _ _ old' _ new' get' inner' =>
        refine ⟨_, .child (by rwa [List.getElem?_set_ne ne]) inner', ?_⟩
        rw [List.set_comm _ _ ne]
        exact .child (by rwa [List.getElem?_set_ne ne.symm]) inner
  | underPart i _ ih =>
    cases left with
    | @child tag ts _ _ old _ new get inner =>
      cases right with
      | @child _ _ _ _ old' _ new' get' inner' =>
        obtain rfl := Option.some.inj (get.symm.trans get')
        obtain ⟨w, la, rb⟩ := ih inner inner'
        have lt : i < ts.length := (List.getElem?_eq_some_iff.mp get).choose
        refine ⟨.node tag (ts.set i w), ?_, ?_⟩
        · simpa only [List.set_set] using
            (Edit.child (tag := tag) (List.getElem?_set_self (a := new) lt) la)
        · simpa only [List.set_set] using
            (Edit.child (tag := tag) (List.getElem?_set_self (a := new') lt) rb)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
