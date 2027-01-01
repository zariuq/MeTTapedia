module

public import Mettapedia.GSLT.Control.PatternTerms
public import Mettapedia.Languages.MeTTa.PLeaTTa.Source.Reader

/-! # Authored value and strict-position declarations

The declaration names constructors from the module grammar. An ordered position
refers to an ordinary argument of the named constructor. Binder slots stay
opaque at this evaluation boundary. An empty strictness table describes root
evaluation. A sort can have no values, in which case a computation may get stuck.

The source conditions quantify over grammar and declaration rows independently
of refocusing. The executable validator reports the offending row; coverage
and reflection relate these diagnostics to the source conditions.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom Ground)
open Mettapedia.Languages.MeTTa.PLeaTTa.Source.Runtime (parseSExpr)

structure Order where
  head : String
  positions : List Nat
  deriving Repr, DecidableEq

structure Spec where
  values : List String
  orders : List Order
  deriving Repr, DecidableEq

def label : Atom → Except String String
  | .gnd (.str name) => .ok name
  | _ => .error "expected a quoted constructor label"

def position : Atom → Except String Nat
  | .gnd (.int (.ofNat i)) => .ok i
  | _ => .error "expected a nonnegative argument position"

inductive Field where
  | values (names : List String)
  | strict (row : Order)
  deriving Repr, DecidableEq

def nameAtom (c : String) := Atom.gnd (.str c)
def indexAtom (i : Nat) := Atom.gnd (.int (.ofNat i))

def Field.atom : Field → Atom
  | .values cs => .expr (.sym "values" :: cs.map nameAtom)
  | .strict row => .expr (.sym "strict" :: nameAtom row.head :: row.positions.map indexAtom)

def readField : Atom → Except String Field
  | .expr (.sym "values" :: names) => return .values (← names.mapM label)
  | .expr (.sym "strict" :: c :: ps) => return .strict ⟨← label c,← ps.mapM position⟩
  | _ => .error "expected a values or strict declaration"

def Field.valueRow : Field → Option (List String)
  | .values names => some names
  | .strict _ => none

def Field.orderRow : Field → Option Order
  | .values _ => none
  | .strict row => some row

def collect (fields : List Field) : Except String Spec :=
  match fields.filterMap Field.valueRow with
  | [] => .error "missing values declaration"
  | [values] => .ok ⟨values,fields.filterMap Field.orderRow⟩
  | _ => .error "repeated values declaration"

def read (text : String) : Except String Spec := do
  match ← parseSExpr text with
  | .expr (.sym "evaluation" :: es) => collect (← es.mapM readField)
  | _ => throw "expected an evaluation declaration"

/-- The grammar of an authored strategy: one values row at any position and
the strict rows in their authored order. This relation uses the MeTTa lexer
and expression grammar at the lexical boundary. -/
def Written (text : String) (s : Spec) : Prop :=
  ∃ fields : List Field,
    parseSExpr text = .ok (.expr (.sym "evaluation" :: fields.map Field.atom)) ∧
    fields.filterMap Field.valueRow = [s.values] ∧ fields.filterMap Field.orderRow = s.orders

private theorem list_decode {A B : Type} (decode : A → Except String B) (encode : B → A)
    (item : ∀ a b, decode a = .ok b ↔ a = encode b) (xs : List A) (ys : List B) :
    xs.mapM decode = .ok ys ↔ xs = ys.map encode := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [pure,Except.pure]
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [List.map_nil,List.cons_ne_nil,iff_false,List.mapM_cons]
      cases decode x <;> cases xs.mapM decode <;> simp [bind,Except.bind,pure,Except.pure]
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq,← item,← ih,List.mapM_cons]
      cases decode x <;> cases xs.mapM decode <;> simp [bind,Except.bind,pure,Except.pure]

private theorem label_iff (a : Atom) (n : String) : label a = .ok n ↔ a = nameAtom n := by
  cases a with
  | gnd g => cases g <;> simp [label,nameAtom]
  | sym | var | expr => simp [label,nameAtom]

/-- The shared quoted constructor names of evaluation and dispatch fields. -/
def readLabels (xs : List Atom) : Except String (List String) := xs.mapM label

theorem readLabels_iff (xs : List Atom) (names : List String) :
    readLabels xs = .ok names ↔ xs = names.map (fun x => Atom.gnd (.str x)) :=
  list_decode label nameAtom label_iff xs names

private theorem position_iff (a : Atom) (i : Nat) : position a = .ok i ↔ a = indexAtom i := by
  cases a with
  | gnd g =>
    cases g with
    | int n => cases n <;> simp [position,indexAtom]
    | str | float | bool | unit | error | external => simp [position,indexAtom]
  | sym | var | expr => simp [position,indexAtom]

private theorem field_ok (f : Field) : readField f.atom = .ok f := by
  cases f with
  | values cs =>
    have names := (list_decode label nameAtom label_iff (cs.map nameAtom) cs).mpr rfl
    simp [Field.atom,readField,names]
  | strict r =>
    have slots := (list_decode position indexAtom position_iff (r.positions.map indexAtom) r.positions).mpr rfl
    simp [Field.atom,readField,slots,label,nameAtom,bind,Except.bind,pure,Except.pure]

private theorem field_iff (a : Atom) (f : Field) : readField a = .ok f ↔ a = f.atom := by
  refine ⟨?_,fun h => h ▸ field_ok _⟩
  unfold readField
  split
  · rename_i names
    cases h : names.mapM label with
    | error => simp [bind,Except.bind]
    | ok cs =>
      intro same
      have eq : Field.values cs = f := Except.ok.inj same
      subst f
      rw [(list_decode label nameAtom label_iff ..).mp h]; rfl
  · rename_i c ps
    cases h : label c with
    | error => simp [bind,Except.bind]
    | ok n =>
      cases hp : ps.mapM position with
      | error => simp [bind,Except.bind]
      | ok slots =>
        intro same
        have eq : Field.strict ⟨n,slots⟩ = f := Except.ok.inj same
        subst f
        rw [(label_iff ..).mp h,(list_decode position indexAtom position_iff ..).mp hp]; rfl
  · simp

theorem read_iff (text : String) (s : Spec) : read text = .ok s ↔ Written text s := by
  have collected (fields : List Field) : collect fields = .ok s ↔
      fields.filterMap Field.valueRow = [s.values] ∧ fields.filterMap Field.orderRow = s.orders := by
    obtain ⟨vs,os⟩ := s
    unfold collect
    split <;> simp_all [Spec.mk.injEq]
  constructor
  · unfold read
    cases parsed : parseSExpr text with
    | error => simp [bind,Except.bind]
    | ok ast =>
      simp only [bind,Except.bind]
      split
      · rename_i es
        cases h : es.mapM readField with
        | error => simp
        | ok fs =>
          intro ready
          exact ⟨fs,by simpa only [← (list_decode readField Field.atom field_iff ..).mp h] using parsed,
            (collected fs).mp ready⟩
      · intro h; contradiction
  · rintro ⟨fs,parsed,rows,order⟩
    have readRows := (list_decode readField Field.atom field_iff (fs.map Field.atom) fs).mpr rfl
    simpa [read,parsed,readRows,bind,Except.bind] using (collected fs).mpr ⟨rows,order⟩

def Spec.order (s : Spec) (head : String) : List Nat :=
  ((s.orders.find? (fun row => row.head == head)).map Order.positions).getD []

def Spec.declaration (s : Spec) : Declaration TermView.ofPattern :=
  ⟨s.values,s.order⟩

private theorem dropEmpty_order (rows : List Order) (head : String)
    (unique : (rows.map Order.head).Nodup) :
    (((rows.filter (fun r => !r.positions.isEmpty)).find? (fun r => r.head == head)).map Order.positions).getD [] =
      ((rows.find? (fun r => r.head == head)).map Order.positions).getD [] := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨apart, distinct⟩ := List.nodup_cons.mp unique
    have tail := ih distinct
    by_cases empty : row.positions = []
    · by_cases hit : row.head = head
      · subst head
        have miss : rest.find? (fun r => r.head == row.head) = none := by
          apply List.find?_eq_none.mpr
          intro r member
          have ne : r.head ≠ row.head := fun eq => apart (List.mem_map.mpr ⟨r, member, eq⟩)
          simpa using ne
        simpa [List.find?_cons, empty, miss] using tail
      · simpa [List.find?_cons, empty, hit] using tail
    · by_cases hit : row.head = head
      · simp [empty, hit]
      · simpa [List.find?_cons, empty, hit] using tail

/-- After checking unique row labels, omitting every explicit empty demand
row preserves the whole strategy declaration. -/
theorem Spec.dropEmpty_declaration (s : Spec) (unique : (s.orders.map Order.head).Nodup) :
    ({s with orders := s.orders.filter (fun row => !row.positions.isEmpty)} : Spec).declaration = s.declaration := by
  unfold Spec.declaration
  congr 1
  funext head
  exact dropEmpty_order s.orders head unique

def ordinary : TermParam → Bool
  | .simple _ _ => true
  | _ => false

/-- Sorting and binding constraints on a strict position in the source grammar. -/
def OrdinarySlot (language : LanguageDef.Source) (head : String) (index : Nat) : Prop :=
  ∃ g ∈ language.terms, g.label = head ∧ ∃ p ∈ g.params[index]?.toList, ordinary p = true

instance (l : LanguageDef.Source) (c : String) (i : Nat) : Decidable (OrdinarySlot l c i) := by
  unfold OrdinarySlot; infer_instance

def Declared (language : LanguageDef.Source) (name : String) : Prop :=
  ∃ g ∈ language.terms, g.label = name

instance (l : LanguageDef.Source) (c : String) : Decidable (Declared l c) := by unfold Declared; infer_instance

structure WellScoped (language : LanguageDef.Source) (s : Spec) : Prop where
  valuesUnique : s.values.Nodup
  ordersUnique : (s.orders.map Order.head).Nodup
  knownValues : ∀ c ∈ s.values, Declared language c
  knownOrders : ∀ row ∈ s.orders, Declared language row.head
  disjoint : ∀ row ∈ s.orders, row.head ∉ s.values
  distinct : ∀ row ∈ s.orders, row.positions.Nodup
  slots : ∀ row ∈ s.orders, ∀ i ∈ row.positions, OrdinarySlot language row.head i

inductive Issue where
  | duplicateValue | duplicateOrder
  | unknownValue (head : String)
  | unknownStrict (head : String)
  | strictValue (head : String)
  | duplicatePosition (head : String)
  | invalidSlot (head : String) (position : Nat)
  deriving Repr, DecidableEq

def rowIssues (l : LanguageDef.Source) (s : Spec) (row : Order) : List Issue :=
  (if Declared l row.head then [] else [.unknownStrict row.head]) ++
  (if row.head ∈ s.values then [.strictValue row.head] else []) ++
  (if row.positions.Nodup then [] else [.duplicatePosition row.head]) ++
  (row.positions.filter (fun i => !decide (OrdinarySlot l row.head i))).map (.invalidSlot row.head)

def issues (l : LanguageDef.Source) (s : Spec) : List Issue :=
  (if s.values.Nodup then [] else [.duplicateValue]) ++
  (if (s.orders.map Order.head).Nodup then [] else [.duplicateOrder]) ++
  (s.values.filter (fun c => !decide (Declared l c))).map Issue.unknownValue ++
  s.orders.flatMap (rowIssues l s)

private theorem row_iff (l : LanguageDef.Source) (s : Spec) (r : Order) :
    rowIssues l s r = [] ↔ Declared l r.head ∧ r.head ∉ s.values ∧ r.positions.Nodup ∧
      ∀ i ∈ r.positions, OrdinarySlot l r.head i := by
  simp only [rowIssues,List.append_eq_nil_iff,List.map_eq_nil_iff,List.filter_eq_nil_iff,Bool.not_eq_true']
  split_ifs <;> simp_all

theorem issues_iff (l : LanguageDef.Source) (s : Spec) : issues l s = [] ↔ WellScoped l s := by
  simp only [issues,List.append_eq_nil_iff,List.map_eq_nil_iff,List.flatMap_eq_nil_iff,row_iff,
    List.filter_eq_nil_iff,Bool.not_eq_true',decide_eq_false_iff_not,not_not]
  constructor
  · intro h
    obtain ⟨⟨⟨vs,os⟩,known⟩,rows⟩ := h
    refine ⟨?_,?_,known,fun r hr => (rows r hr).1,fun r hr => (rows r hr).2.1,
      fun r hr => (rows r hr).2.2.1,fun r hr => (rows r hr).2.2.2⟩
    · split at vs <;> simp_all
    · split at os <;> simp_all
  · intro h
    exact ⟨⟨⟨by simp [h.valuesUnique],by simp [h.ordersUnique]⟩,h.knownValues⟩,
      fun r hr => ⟨h.knownOrders r hr,h.disjoint r hr,h.distinct r hr,h.slots r hr⟩⟩

theorem WellScoped.wellFormed {l : LanguageDef.Source} {s : Spec} (h : WellScoped l s) :
    s.declaration.WellFormed := by
  constructor
  · intro c
    change (s.order c).Nodup
    unfold Spec.order
    cases found : s.orders.find? (fun row => row.head == c) with
    | none => exact List.nodup_nil
    | some row => exact h.distinct row (List.mem_of_find?_eq_some found)
  · intro c val
    change s.order c = []
    unfold Spec.order
    cases found : s.orders.find? (fun row => row.head == c) with
    | none => rfl
    | some row =>
      have hit := List.find?_some found
      have eq : row.head = c := beq_iff_eq.mp hit
      exact (h.disjoint row (List.mem_of_find?_eq_some found) (eq ▸ val)).elim

end Mettapedia.GSLT.Control.AuthoredEvaluation
