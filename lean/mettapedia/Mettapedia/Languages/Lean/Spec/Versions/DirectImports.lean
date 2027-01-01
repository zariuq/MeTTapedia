module

public import Mettapedia.Languages.Lean.Spec.Versions.StringDirect
public import Mettapedia.Languages.Lean.Spec.Versions.StringImports

/-!
# Restricting the byte-backed representation of a string

The witness may require a proof field. Choosing the first usable
constructor of the proposition is stable under selection by whole
inductive blocks. The body of a constant predicate can name a proposition
which does not occur in the predicate's type. We isolate this last read.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Text.Import

open _root_.Lean (Name)
open Lean4Lean Check Bytes Bytes.Import

variable {E : Env} {keep : Name → Bool} {p n : Name} {d : Shape}
  {g : Condition} {k : Constructors} {e : Expr} {s : String}

def testName : Condition → Name
  | .fixed q | .applied q => q

private theorem target (here : keep (testName g) = true) :
    g.target (select E keep) = g.target E := by
  cases g <;> simp only [testName] at here <;> simp [Condition.target,lookup,here]

private theorem find_same {α : Type} {test other : α → Bool} {xs : List α}
    (same : ∀ a ∈ xs, test a = other a) : xs.find? test = xs.find? other := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.find?_cons,List.find?_cons,same a (by simp),ih (fun x mem => same x (by simp [mem]))]

private theorem find_proof (closed : Closed E keep) (seen : keep p = true) :
    (truthConstructors (select E keep) p).find? (nullary (select E keep) p) =
      (truthConstructors E p).find? (nullary E p) := by
  have eq : truthConstructors (select E keep) p = truthConstructors E p := by
    simp [truthConstructors,lookup,seen]
  rw [eq]
  apply find_same
  intro a mem
  have present : keep a = true := by
    unfold truthConstructors at mem
    split at mem
    · rename_i _ _ _ _ _ _ found
      split at mem
      · exact closed.block found seen a mem
      · contradiction
    · contradiction
  simp [nullary,lookup,present]

/-- Selection cannot replace a chosen witness with a different one.
Losing the proposition as a whole, however, really can lose the proof. -/
theorem witness_iff (closed : Closed E keep) (here : keep (testName g) = true) {c : Name} :
    g.witness (select E keep) = some c ↔
      g.witness E = some c ∧ ∀ q, g.target E = some q → keep q = true := by
  unfold Condition.witness
  rw [target here]
  cases h : g.target E with
  | none => simp
  | some q =>
    by_cases present : keep q = true
    · simp [find_proof closed present,present]
    · have gone : truthConstructors (select E keep) q = [] := by
        simp [truthConstructors,lookup,present]
      simp [gone,present]

private theorem records :
    d.describes E ↔ E.lookup stringName = some d.header ∧ E.lookup d.name = some d.builder ∧
      mono E `ByteArray = some kind ∧ ∀ u ∈ d.condition, u.declared E := by
  simp only [Shape.describes,Bool.and_eq_true,foundB_iff,decide_eq_true_eq,
    Option.all_eq_true,Option.mem_def,and_assoc]

private theorem layout (closed : Closed E keep) (ok : d.describes E)
    (visible : keep stringName = true) :
    keep d.name = true ∧ keep `ByteArray = true ∧
      ∀ u ∈ d.condition, keep (testName u) = true := by
  obtain ⟨header,builder,_⟩ := records.mp ok
  have keepCtor := closed.block header visible d.name (List.mem_singleton_self _)
  have deps := closed.types builder keepCtor
  refine ⟨keepCtor,?_⟩
  rcases d with ⟨name,_ | (_ | _)⟩ <;>
    simp [Shape.builder,ConstInfo.type,Shape.fields,Expr.forallTel,Condition.test,
      bytes,Expr.NamesIn,testName,typeOf] at deps ⊢ <;> grind

private theorem specification (closed : Closed E keep) :
    d.describes (select E keep) ↔ d.describes E ∧ keep stringName = true := by
  constructor
  · intro yes
    obtain ⟨head,ctor,bytesOk,tests⟩ := records.mp yes
    refine ⟨records.mpr ⟨(plain.mp head).1,(plain.mp ctor).1,(fixed.mp bytesOk).1,?_⟩,
      (plain.mp head).2⟩
    intro u mem
    have row := tests u mem
    cases u <;> simp only [Condition.declared,decide_eq_true_eq,fixed] at row ⊢ <;> exact row.1
  · rintro ⟨yes,present⟩
    obtain ⟨ct,b,tests⟩ := layout closed yes present
    obtain ⟨head,ctor,bytesOk,conditions⟩ := records.mp yes
    refine records.mpr ⟨plain.mpr ⟨head,present⟩,plain.mpr ⟨ctor,ct⟩,fixed.mpr ⟨bytesOk,b⟩,?_⟩
    intro u mem
    have row := conditions u mem
    have kept := tests u mem
    cases u <;> simp only [Condition.declared,decide_eq_true_eq,fixed] at row ⊢ <;> exact ⟨row,kept⟩

private theorem parsed (closed : Closed E keep) (ok : d.describes E)
    (visible : keep stringName = true) :
    Shape.parse (select E keep) = Shape.parse E := by
  have head := (records.mp ok).1
  have ctor := (layout closed ok visible).1
  simp only [Shape.parse,lookup,visible,head,Shape.header,ctor,↓reduceIte]

/-- The extra dependency of an applied predicate can be private. -/
def targets (E : Env) (keep : Name → Bool) (d : Shape) :=
  ∀ u ∈ d.condition, ∀ q, u.target E = some q → keep q = true

private theorem proposal (closed : Closed E keep) (ok : d.describes E)
    (visible : keep stringName = true) {proof : Option Expr} :
    d.proposal (select E keep) = some proof ↔
      d.proposal E = some proof ∧ targets E keep d := by
  have ops := (layout closed ok visible).2.2
  cases h : d.condition with
  | none => simp [Shape.proposal,targets,h]
  | some u =>
    have here := ops u h
    simp only [Shape.proposal,h,Option.map_eq_some_iff,targets,Option.mem_def,
      Option.some.injEq,witness_iff closed here]
    grind only

/-- Exact, including the identity of the selected proof constructor.
The names reached through types and whole blocks need no extra roots. -/
theorem direct_iff (closed : Closed E keep) :
    realize (select E keep) k s = some e ↔
      realize E k s = some e ∧ keep stringName = true ∧ keep `UInt8.ofNat = true ∧
      keep listNilName = true ∧ keep listConsName = true ∧
      ∀ a, Shape.parse E = some a → targets E keep a := by
  rw [realize_iff,realize_iff]
  constructor
  · rintro ⟨a,read,desc,bytesOk,pr,chosen,term⟩
    obtain ⟨ok,text⟩ := (specification closed).mp desc
    obtain ⟨bytesFull,ofNat,_,nil,cons⟩ := (Bytes.Import.roots closed).mp bytesOk
    rw [parsed closed ok text] at read
    obtain ⟨chosenFull,extra⟩ := (proposal closed ok text).mp chosen
    refine ⟨⟨a,read,ok,bytesFull,pr,chosenFull,term⟩,text,ofNat,nil,cons,?_⟩
    intro b other
    exact Option.some.inj (read.symm.trans other) ▸ extra
  · rintro ⟨⟨a,read,ok,bytesFull,pr,chosen,term⟩,text,ofNat,nil,cons,extra⟩
    have byteArray := (layout closed ok text).2.1
    exact ⟨a,(parsed closed ok text).trans read,(specification closed).mpr ⟨ok,text⟩,
      (Bytes.Import.roots closed).mpr ⟨bytesFull,ofNat,byteArray,nil,cons⟩,pr,
      (proposal closed ok text).mpr ⟨chosen,extra _ read⟩,term⟩

/-- A loader following constant bodies already fetches the last read. -/
def BodyClosed (E : Env) (keep : Name → Bool) : Prop :=
  ∀ {n a u A v mode}, E.lookup n = some (.defnInfo a u A v mode) →
    keep n = true → v.NamesIn (fun x => keep x = true)

theorem direct_roots (closed : Closed E keep) (bodies : BodyClosed E keep) :
    realize (select E keep) k s = some e ↔
      realize E k s = some e ∧ keep stringName = true ∧ keep `UInt8.ofNat = true ∧
      keep listNilName = true ∧ keep listConsName = true := by
  rw [direct_iff closed]
  constructor
  · rintro ⟨ok,text,ofNat,nil,cons,_⟩
    exact ⟨ok,text,ofNat,nil,cons⟩
  · rintro ⟨ok,text,ofNat,nil,cons⟩
    refine ⟨ok,text,ofNat,nil,cons,?_⟩
    obtain ⟨a,read,valid,_⟩ := realize_iff.mp ok
    intro b more u member q eq
    have same := Option.some.inj (read.symm.trans more)
    subst b
    have kept := (layout closed valid text).2.2 u member
    have step := Condition.target_iff.mp eq
    cases u with
    | fixed n =>
      change n = q at step
      exact step ▸ kept
    | applied f =>
      change E.lookup f = some (.defnInfo f 0 predType (.lam bytes (.const q [])) .safe) at step
      exact (bodies step kept).2

/-- In particular the expression can be checked in the earlier calculus,
with no appeal to a byte-literal rule or to the character encoder. -/
theorem legacy_typed {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    {Γ : List LocalDecl} (given : realize E k s = some e) :
    TypedHasType true pg E eqs 0 .safe Γ e typeOf :=
  Derives.legacy_iff.mp (realize_typed (t := .legacy pg E eqs) given)

/-- The type witness above does not enable the later observation. -/
theorem legacy_no_view (pg : ProjGuardPolicy) (eqs : Equation → Prop)
    (E : Env) (k : Constructors) (s : String) :
    readField (.legacy pg E eqs) k stringName 0 (.lit (.strVal s)) = none := by
  simp [readField,render,Theory.legacy]

end Mettapedia.Languages.Lean.Spec.Revision.Text.Import
