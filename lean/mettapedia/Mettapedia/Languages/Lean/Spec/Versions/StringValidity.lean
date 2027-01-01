module

public import Mettapedia.Languages.Lean.Spec.Versions.ByteObservations

/-!
# Validity evidence from declarations

A string constructor may use a fixed proposition, or one obtained by
applying a declared predicate to the byte field. A safe predicate with
a constant body permits a uniform witness for every byte sequence.
The proposition and a nullary constructor must both be present.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Text

open _root_.Lean (Name)
open Bytes Lean4Lean Check

def typeOf := Expr.const stringName []
def field := Expr.proj stringName 0
def evidence := Expr.proj stringName 1

inductive Condition where
  | fixed (p : Name)
  | applied (f : Name)

def Condition.test (g : Condition) (b : Expr) : Expr :=
  match g with
  | .fixed p => .const p []
  | .applied f => .app (.const f []) b

def proposition := Expr.sort .zero
def predType := Expr.forallE bytes proposition

def Condition.declared (E : Env) : Condition → Bool
  | .fixed p => decide (mono E p = some proposition)
  | .applied f => decide (mono E f = some predType)

/-- Recover the result of the supported constant-predicate fragment.
An opaque declaration has no body for this operation. -/
def Condition.target (E : Env) : Condition → Option Name
  | .fixed p => some p
  | .applied f =>
    match E.lookup f with
    | some (.defnInfo n 0 A (.lam D (.const p [])) .safe) =>
      if nameEqB n f && A.eqB predType && D.eqB bytes then some p else none
    | _ => none

def Condition.Reduces (E : Env) (p : Name) : Condition → Prop
  | .fixed n => n = p
  | .applied f =>
    E.lookup f = some (.defnInfo f 0 predType (.lam bytes (.const p [])) .safe)

def truthConstructors (E : Env) (p : Name) : List Name :=
  match E.lookup p with
  | some (.inductInfo n 0 A 0 0 _ _ cs _ _ false) =>
    if nameEqB n p && A.eqB proposition then cs else []
  | _ => []

def nullary (E : Env) (p c : Name) : Bool :=
  match E.lookup c with
  | some (.ctorInfo n 0 A owner _ 0 0 false) =>
    nameEqB n c && nameEqB owner p && A.eqB (.const p [])
  | _ => false

def Condition.witness (E : Env) (g : Condition) : Option Name := do
  let p ← g.target E
  (truthConstructors E p).find? (nullary E p)

/-- The constructor occurs in the family's own list and belongs
to that very proposition without parameters, indices or fields. -/
def NullaryProof (E : Env) (p c : Name) : Prop :=
  ∃ nn all cs recFlag reflex index,
    E.lookup p = some (.inductInfo p 0 proposition 0 0 nn all cs recFlag reflex false) ∧
    c ∈ cs ∧ E.lookup c = some (.ctorInfo c 0 (.const p []) p index 0 0 false)

variable {E : Env} {t : Theory} {Γ : List LocalDecl} {p c : Name} {g : Condition}
    {x y : Expr}

theorem Condition.target_iff : g.target E = some p ↔ g.Reduces E p := by
  cases g with
  | fixed n => simp [target,Reduces]
  | applied f =>
    constructor
    · intro yes
      rw [target] at yes
      split at yes
      · rename_i n A D out hit
        split at yes
        · rename_i flags
          simp only [Bool.and_eq_true,nameEqB_iff,Expr.eqB_iff] at flags
          obtain ⟨⟨rfl,rfl⟩,rfl⟩ := flags
          cases yes
          exact hit
        · contradiction
      · contradiction
    · intro actual
      change E.lookup f = _ at actual
      simp [target,actual,nameEqB_iff,Expr.eqB_iff]

theorem nullary_iff :
    c ∈ truthConstructors E p ∧ nullary E p c = true ↔ NullaryProof E p c := by
  constructor
  · rintro ⟨member,ok⟩
    unfold truthConstructors at member
    split at member
    · rename_i n A nn all cs recFlag reflex lookup
      split at member
      · rename_i checked
        simp only [Bool.and_eq_true,nameEqB_iff,Expr.eqB_iff] at checked
        obtain ⟨rfl,rfl⟩ := checked
        unfold nullary at ok
        split at ok
        · rename_i name B owner index found
          simp only [Bool.and_eq_true,nameEqB_iff,Expr.eqB_iff] at ok
          obtain ⟨⟨rfl,rfl⟩,rfl⟩ := ok
          exact ⟨nn,all,cs,recFlag,reflex,index,lookup,member,found⟩
        · contradiction
      · contradiction
    · contradiction
  · rintro ⟨_,_,_,_,_,_,header,used,builder⟩
    simp [truthConstructors,nullary,header,builder,nameEqB_iff,Expr.eqB_iff,used]

theorem Condition.witness_sound (ok : g.witness E = some c) :
    ∃ p, g.Reduces E p ∧ NullaryProof E p c := by
  obtain ⟨q,got,chosen⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨q,target_iff.mp got,nullary_iff.mp
    ⟨List.mem_of_find?_eq_some chosen,List.find?_some chosen⟩⟩

/-- An exact criterion for this source of witnesses. Its failure
does not exclude a proof supplied by another declaration. -/
theorem Condition.witness_iff :
    (g.witness E).isSome ↔ ∃ p c, g.Reduces E p ∧ NullaryProof E p c := by
  constructor
  · intro yes
    obtain ⟨h,found⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨q,red,proof⟩ := witness_sound found
    exact ⟨q,h,red,proof⟩
  · rintro ⟨q,h,red,proof⟩
    obtain ⟨present,allowed⟩ := nullary_iff.mpr proof
    unfold witness
    rw [target_iff.mpr red]
    change ((truthConstructors E q).find? (nullary E q)).isSome
    cases found : (truthConstructors E q).find? (nullary E q) with
    | none => exact (List.find?_eq_none.mp found h present allowed).elim
    | some => rfl

local notation "J" => Derives t 0 _root_.Lean.DefinitionSafety.safe Γ

theorem Condition.map (valid : g.declared t.visible) (data : J x y bytes) :
    J (g.test x) (g.test y) proposition := by
  cases g with
  | fixed => exact Core.lift (constJ_sound (of_decide_eq_true valid))
  | applied =>
    exact .appDF (A := bytes) (B := proposition)
      (Core.lift (constJ_sound (of_decide_eq_true valid))) data

theorem NullaryProof.typed (proof : NullaryProof t.visible p c) :
    J (.const p []) (.const p []) proposition ∧
    J (.const c []) (.const c []) (.const p []) := by
  obtain ⟨_,_,_,_,_,_,head,_,ctor⟩ := proof
  exact ⟨.constDF head (by simp [constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial])
      (by change VLevel.zero.WF 0; trivial) (fun _ m => nomatch m)
      (fun _ m => nomatch m) rfl .nil,
    .constDF ctor (by simp [constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial])
      (by change ∀ x ∈ ([] : List VLevel), x.WF 0; simp) (fun _ m => nomatch m)
      (fun _ m => nomatch m) rfl .nil⟩

/-- Derive the proof at the actual payload. The applied predicate
case uses one typed delta step, an application and beta reduction. -/
theorem Condition.prove (ok : g.witness t.visible = some c) (data : J x x bytes) :
    J (.const c []) (.const c []) (g.test x) := by
  obtain ⟨q,red,proof⟩ := witness_sound ok
  have leaf := (proof.typed (t := t) (Γ := Γ)).2
  cases g with
  | fixed n =>
    change n = q at red
    subst n
    exact leaf
  | applied f =>
    change t.visible.lookup f =
      some (.defnInfo f 0 predType (.lam bytes (.const q [])) .safe) at red
    have unfold : J (.const f []) (.lam bytes (.const q [])) predType :=
      .delta red (by simp [constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial]) rfl
        (by change predType.LevelWF 0; decide)
        (by simp [ConstInfo.uvars,Expr.LevelWF,bytes]) (fun _ m => nomatch m) rfl
    have value : J (.app (.lam bytes (.const q [])) x) (.const q []) proposition :=
      .beta (A := bytes) (B := proposition) (proof.typed (Γ := .cdecl bytes :: Γ)).1 data
    have equal : J (.app (.const f []) x) (.const q []) proposition :=
      .trans (.appDF (A := bytes) (B := proposition) unfold data) value
    exact .defeqDF (.symm equal) leaf

end Mettapedia.Languages.Lean.Spec.Revision.Text
