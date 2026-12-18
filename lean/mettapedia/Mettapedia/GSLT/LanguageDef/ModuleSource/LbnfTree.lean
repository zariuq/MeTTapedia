module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.QuotedIdentifier
public import Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics

/-! # Reading the common labelled LBNF tree representation -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
abbrev Decode := Except String

/-- Scalar text: `(bnf-v1:text-cons codepoint rest)` ending in `(bnf-v1:text-nil)`. -/
def text : Atom → Decode String
  | .expression [.symbol "bnf-v1:text-cons", .grounded (.int point), rest] => do
      pure (String.singleton (Char.ofNat point.toNat) ++ (← text rest))
  | .expression [.symbol "bnf-v1:text-nil"] => pure ""
  | .symbol "bnf-v1:text-nil" => pure ""
  | other => throw s!"not scalar text: {repr other}"
termination_by structural tree => tree

/-- Scalar notation used by the labelled syntax trees. -/
def packText : List Char → Atom
  | [] => .symbol "bnf-v1:text-nil"
  | c :: cs => .expression [.symbol "bnf-v1:text-cons", .grounded (.int c.toNat), packText cs]

theorem text_packText (cs : List Char) : text (packText cs) = .ok (String.ofList cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [packText,text,ih]
    simp only [bind, Except.bind, pure, Except.pure, Int.toNat_natCast, Char.ofNat_toNat]
    congr 1
    apply String.toList_injective
    simp

/-- A finite list `(LCons item rest)` ending in `LNil`. -/
def items : (tree : Atom) → Decode (List Atom)
  | .expression [.symbol "LCons", item, rest] => do pure (item :: (← items rest))
  | .symbol "LNil" => pure []
  | other => throw s!"not a list: {repr other}"
termination_by structural tree => tree

/-- A node: its production label and children. -/
def node : Atom → Decode (String × List Atom)
  | .expression [.symbol "LbnfAstNodeV1", _, .grounded (.string label), _, children] => do
      pure (label, ← items children)
  | other => throw s!"not a node: {repr other}"

/-- A list node's items. -/
def list : Atom → Decode (List Atom)
  | .expression [.symbol "LbnfAstListV1", _, _, children] => items children
  | other => throw s!"not a list node: {repr other}"

/-- A token's decoded text. -/
def token : Atom → Decode String
  | .expression [.symbol "LbnfAstTokenV1", .grounded (.string "QuotedName"), _, value, _, _, _] => do
      let spelling ← text value
      match QuotedIdentifier.decode spelling with
      | some label => pure label
      | none => throw s!"invalid delimited identifier {spelling}"
  | .expression [.symbol "LbnfAstTokenV1", _, _, value, _, _, _] => text value
  | other => throw s!"not a token: {repr other}"

def packItems : List Atom → Atom :=
  List.foldr (fun x rest => .expression [.symbol "LCons", x, rest]) (.symbol "LNil")

theorem items_packItems (xs : List Atom) : items (packItems xs) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change items (.expression [.symbol "LCons",x,packItems xs]) = _
    rw [items, ih]
    rfl

theorem items_smaller {tree : Atom} {xs : List Atom} (h : items tree = .ok xs) :
    ∀ x ∈ xs, sizeOf x < sizeOf tree := by
  induction tree using items.induct generalizing xs with
  | case1 item rest ih =>
    rw [items] at h
    cases e : items rest with
    | error msg => simp [e] at h
    | ok tail =>
      have same : item :: tail = xs := by simpa [e] using h
      subst xs
      intro x m
      rcases List.mem_cons.mp m with rfl | m
      · simp; omega
      · exact lt_trans (ih e x m) (by simp; omega)
  | case2 =>
    have same : [] = xs := Except.ok.inj h
    simp [← same]
  | case3 other noCons noNil =>
    rw [items] at h <;> first | assumption | contradiction

/-- A direct argument of a node carries the structural descent needed
when recursively interpreting its syntax. -/
abbrev Child (parent : Atom) := { child : Atom // sizeOf child < sizeOf parent }

theorem node_smaller {tree : Atom} {label : String} {xs : List Atom}
    (h : node tree = .ok (label,xs)) : ∀ x ∈ xs, sizeOf x < sizeOf tree := by
  unfold node at h
  split at h
  · rename_i _ _ _ children
    cases e : items children with
    | error msg => simp [e] at h
    | ok tail =>
      obtain ⟨_,rfl⟩ := (show _ ∧ tail = xs from by simpa [e] using h)
      exact fun x m => lt_trans (items_smaller e x m) (by simp; omega)
  · contradiction

theorem list_smaller {tree : Atom} {xs : List Atom} (h : list tree = .ok xs) :
    ∀ x ∈ xs, sizeOf x < sizeOf tree := by
  unfold list at h
  split at h
  · exact fun x m => lt_trans (items_smaller h x m) (by simp; omega)
  · contradiction

def subterms (tree : Atom) : Decode (String × List (Child tree)) :=
  match h : node tree with
  | .error msg => .error msg
  | .ok (label,xs) => .ok (label,xs.attachWith _ (node_smaller h))

def elements (tree : Atom) : Decode (List (Child tree)) :=
  match h : list tree with
  | .error msg => .error msg
  | .ok xs => .ok (xs.attachWith _ (list_smaller h))

end Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
