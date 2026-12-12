module

public import Mettapedia.Util.StableCandidatePostings
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaHeadReplayAdmission

/-! # Indexing the first operand of an entered PeTTa equation call

The scope is the stored, structural value matcher. A named block also
carries *all* its arities and head-translation observations: these do not
shrink when an argument bucket is selected. Grounded host values are
unkeyed here; this is not a host-numeric or open-unification contract. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaFirstArgumentPostings
open Mettapedia.Util.StableCandidatePostings
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics
open PeTTaStoredApplication (Slot Hit declarations named select activate)

inductive Shape where
  | symbol (name : String)
  | call (head : String) (arity : Nat)
  deriving DecidableEq, Repr

def shape : Atom → Option Shape
  | .symbol s => some (.symbol s)
  | .expression (.symbol h :: xs) => if h = "cons" then none else some (.call h xs.length)
  | _ => none

def first (xs : List Atom) := xs.head? >>= shape

theorem lengths {xs ys : List Atom} {env out : Subst}
    (ok : matchValue.matchValues env xs ys = some out) : xs.length = ys.length := by
  induction xs generalizing ys env with
  | nil => cases ys <;> simp_all [matchValue.matchValues]
  | cons p ps ih =>
    cases ys with
    | nil => simp [matchValue.matchValues] at ok
    | cons v vs =>
      cases m : matchValue env p v with
      | none => simp [matchValue.matchValues,m] at ok
      | some mid =>
        simp only [matchValue.matchValues,m] at ok
        exact congrArg Nat.succ (ih ok)

private theorem ordinary_hit {h : String} {ps : List Atom} {value : Atom} {env out : Subst}
    (ordinary : h ≠ "cons")
    (ok : matchValue env (.expression (.symbol h :: ps)) value = some out) :
    ∃ vs, value = .expression (.symbol h :: vs) ∧ ps.length = vs.length := by
  have nc : ∀ a b, .symbol h :: ps ≠ [.symbol "cons",a,b] := by simp [ordinary]
  cases value with
  | expression vs =>
    rw [matchValue_expression_of_not_cons _ _ _ nc] at ok
    cases vs with
    | nil => simp [matchValue.matchValues] at ok
    | cons v vs =>
      simp only [matchValue.matchValues, matchValue_literal (Literal.symbol h)] at ok
      split at ok
      · rename_i eq
        subst v
        exact ⟨vs,rfl,lengths ok⟩
      · simp at ok
  | var _ | symbol _ | grounded _ => unfold matchValue at ok; split at ok <;> simp_all

theorem successful_shape {p v : Atom} {k : Shape} {env out : Subst}
    (keyed : shape p = some k) (ok : matchValue env p v = some out) : shape v = some k := by
  unfold shape at keyed
  split at keyed
  · rename_i s
    rw [matchValue_literal (Literal.symbol s)] at ok
    split at ok
    · rename_i same; subst v; exact keyed
    · cases ok
  · split at keyed
    · cases keyed
    · rename_i ordinary
      obtain ⟨vs,rfl,len⟩ := ordinary_hit ordinary ok
      simp [shape,ordinary,← len,keyed]
  · cases keyed

theorem successful_first {ps vs : List Atom} {k : Shape} {env out : Subst}
    (pkey : first ps = some k) (ok : matchValue.matchValues env ps vs = some out) :
    first vs = some k := by
  cases ps with
  | nil => cases pkey
  | cons p ps =>
    cases vs with
    | nil => simp [matchValue.matchValues] at ok
    | cons v vs =>
      cases m : matchValue env p v with
      | none => simp [matchValue.matchValues,m] at ok
      | some mid => exact successful_shape pkey m

private theorem slot_order (atoms : List Atom) (offset : Nat) :
    (∀ s ∈ declarations atoms offset, offset ≤ s.1) ∧
    (declarations atoms offset).Pairwise (fun a b => a.1 < b.1) := by
  induction atoms generalizing offset with
  | nil => simp [declarations]
  | cons a rest ih =>
    obtain ⟨lower,order⟩ := ih (offset+1)
    have step : declarations (a::rest) offset =
        ((PeTTaPresentation.readEquation a).map (offset,·)).toList ++ declarations rest (offset+1) := by
      cases h : PeTTaPresentation.readEquation a <;> simp [declarations,List.zipIdx_cons,h]
    rw [step]
    cases PeTTaPresentation.readEquation a <;>
      simp only [Option.map_none, Option.toList_none, List.nil_append, Option.map_some,
        Option.toList_some, List.cons_append, List.mem_cons, List.pairwise_cons] <;> grind

/-- Hash collisions may be arbitrary. No injectivity of the encoding is needed. -/
def key {n : Nat} (encode : Shape → Fin n) (xs : List Atom) := (first xs).map encode

def block {n : Nat} (encode : Shape → Fin n) (slots : List Slot) :=
  prepare (fun (s : Slot) => key encode s.2.arguments) slots

def indexedHits {n : Nat} (encode : Shape → Fin n) (t : Table Slot) (args : List Atom) :=
  (probe Prod.fst t (key encode args)).filterMap (select args)

private theorem block_exact {n : Nat} (encode : Shape → Fin n) (slots : List Slot)
    (ordered : slots.Pairwise (fun a b => a.1 < b.1)) (vs : List Atom) :
    indexedHits encode (block encode slots) vs = slots.filterMap (select vs) := by
  rw [indexedHits,block,probe_exact _ _ _ ordered]
  clear ordered
  induction slots with
  | nil => rfl
  | cons s rest ih =>
    cases found : matchValue.matchValues [] s.2.arguments vs with
    | none => cases h : keep (key encode s.2.arguments) (key encode vs) <;>
        simp [h,select,found,ih]
    | some b =>
      have incl : keep (key encode s.2.arguments) (key encode vs) = true := by
        cases h : first s.2.arguments with
        | none => cases first vs <;> simp [key,keep,h]
        | some k => simp [key,keep,h,successful_first h found]
      simp [incl,select,found,ih]

def arity (s : Slot) := s.2.arguments.length

def width (slots : List Slot) := slots.foldr (fun s bound => max (arity s+1) bound) 0

private theorem fits (slots : List Slot) (s : Slot) (member : s ∈ slots) : arity s < width slots := by
  induction slots with
  | nil => cases member
  | cons a xs ih =>
    rcases List.mem_cons.mp member with rfl | inXs
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left ..)
    · exact lt_of_lt_of_le (ih inXs) (Nat.le_max_right ..)

def splitArities {n : Nat} (encode : Shape → Fin n) (slots : List Slot) :=
  (Mettapedia.Util.ListBuckets.build arity (width slots) slots).map
    (fun ss => if ss.isEmpty then none else some (block encode ss))

def selected {n : Nat} (encode : Shape → Fin n) (entries : Array (Option (Table Slot))) (vs : List Atom) :=
  ((entries[vs.length]?.join).map (fun b => indexedHits encode b vs)).getD []

private theorem arity_exact (slots : List Slot) (vs : List Atom) :
    (slots.filter (fun s => arity s == vs.length)).filterMap (select vs) = slots.filterMap (select vs) := by
  induction slots with
  | nil => rfl
  | cons s xs ih =>
    by_cases ok : arity s = vs.length
    · simp [ok,List.filterMap_cons,ih]
    · have miss : matchValue.matchValues [] s.2.arguments vs = none := by
        cases h : matchValue.matchValues [] s.2.arguments vs with
        | none => rfl
        | some b => exact False.elim (ok (lengths h))
      simp [ok,select,miss,ih]

private theorem selected_exact {n : Nat} (encode : Shape → Fin n) (slots : List Slot)
    (ordered : slots.Pairwise (fun a b => a.1 < b.1)) (vs : List Atom) :
    selected encode (splitArities encode slots) vs = slots.filterMap (select vs) := by
  rw [← arity_exact slots vs]
  let ss := slots.filter (fun s => arity s == vs.length)
  by_cases inside : vs.length < width slots
  · have eq := block_exact encode ss (ordered.filter _) vs
    cases empty : ss with
    | nil =>
      change slots.filter _ = [] at empty
      simp [selected,splitArities,Mettapedia.Util.ListBuckets.build_eq,inside,empty]
    | cons a as =>
      change slots.filter _ = a :: as at empty
      simpa [selected,splitArities,Mettapedia.Util.ListBuckets.build_eq,inside,empty,ss] using eq
  · have empty : ss = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro s mem
      have := fits slots s mem
      simp; omega
    change slots.filter _ = [] at empty
    simp [selected,splitArities,Mettapedia.Util.ListBuckets.build_eq,inside,empty]

structure Prepared (n : Nat) where
  head : String
  encode : Shape → Fin n
  entries : Array (Option (Table Slot))
  allArities : List Nat
  passive : Bool

def compile {n : Nat} (encode : Shape → Fin n) (log : PeTTaHeadReplayAdmission.Recorded)
    (atoms : List Atom) (head : String) : Prepared n :=
  let slots := named atoms head
  let passive := slots.all (fun s => (PeTTaHeadReplayAdmission.arguments s.2.arguments).all
    (fun h => log s.1 h == some .data))
  if passive then ⟨head,encode,splitArities encode slots,slots.map arity,true⟩
  else ⟨head,encode,#[],[],false⟩

/-- Equality includes the actual one-way bindings and the original physical IDs. -/
theorem hits_exact {n : Nat} (encode : Shape → Fin n) (atoms : List Atom) (head : String) (vs : List Atom) :
    selected encode (splitArities encode (named atoms head)) vs = PeTTaStoredApplication.hits atoms head vs :=
  selected_exact encode _ (List.Pairwise.filter _ (slot_order atoms 0).2) vs

/-- None requests ordinary evaluation; it does not claim that there are no bodies. -/
def checked {n : Nat} (t : Prepared n) (vs : List Atom) : Option Eval.Control :=
  if !t.passive then none else some (match selected t.encode t.entries vs with
    | firstHit::rest => .sequence (activate firstHit :: rest.map activate) []
    | [] =>
      if vs.length ∈ t.allArities then .sequence [] []
      else if t.allArities.all (· < vs.length) && !t.allArities.isEmpty then
        .fault (.overApplication t.head (t.allArities.foldr Eval.insertArity []) vs.length)
      else .returned [Eval.partialValue t.head vs])

theorem checked_exact {n : Nat} (encode : Shape → Fin n) (log : PeTTaHeadReplayAdmission.Recorded)
    (atoms : List Atom) (head : String) (vs : List Atom) :
    checked (compile encode log atoms head) vs =
      PeTTaHeadReplayAdmission.checked log atoms head vs := by
  unfold compile PeTTaHeadReplayAdmission.checked PeTTaHeadReplayAdmission.reads
  simp only [List.all_flatMap,List.all_map,Function.comp_def]
  split
  · simp only [checked,Bool.not_true,Bool.false_eq_true,ite_false,hits_exact,
      PeTTaStoredApplication.dispatch,PeTTaStoredApplication.arities]
    cases PeTTaStoredApplication.hits atoms head vs <;> rfl
  · simp [checked]

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaFirstArgumentPostings

