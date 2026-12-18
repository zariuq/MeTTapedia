module

public import Mettapedia.Machines.TIsa.TypeAdmission

/-!
# Admission is monotone in the typing, for statements without loops

A typing **extends** another when it types every register the other types, with the same type
(`Extends`). Every admission rule reads the typing only at the registers it uses and either keeps the
typing or updates one register, so:

* an instruction admitted at a typing is admitted at every extension, with an output extending the
  first output (`admitInstr_mono`);
* a statement without loops is admitted at every extension, with the same verdict on returning and an
  output extending the first output (`admitStmt_mono`);
* a fragment that falls through, admitted at the typing it needs, is admitted at every extension
  (`admits_mono`), so it can be placed in a program wherever the typing there extends it.

Loops are excluded: a loop's invariant is a fixpoint of its body's admission from the entry typing,
and that fixpoint need not grow with the entry typing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.TypeAdmission

open SourceSyntax WordExecution

/-- `wider` types every register `narrower` types, with the same type. -/
def Extends (narrower wider : Typing) : Prop :=
  ∀ register ty, narrower register = some ty → wider register = some ty

theorem Extends.refl (typing : Typing) : Extends typing typing := fun _ _ typed => typed

theorem Extends.update {narrower wider : Typing} (wide : Extends narrower wider) (register : Reg)
    (value : Option Ty) :
    Extends (Function.update narrower register value) (Function.update wider register value) := by
  intro r ty typed
  by_cases same : r = register
  · subst same
    simpa using typed
  · rw [Function.update_of_ne same] at typed ⊢
    exact wide r ty typed

/-- Where two extensions meet, the join of the narrower typings is extended. -/
theorem Extends.join {left right left' right' : Typing} (wideLeft : Extends left left')
    (wideRight : Extends right right') : Extends (joinTyping left right) (joinTyping left' right') := by
  intro r ty typed
  unfold joinTyping at typed ⊢
  cases one : left r with
  | none => simp [one] at typed
  | some a =>
      cases two : right r with
      | none => simp [one, two] at typed
      | some b =>
          simp only [one, two] at typed
          rw [wideLeft r a one, wideRight r b two]
          exact typed

/-- A statement without loops. -/
def LoopFree : Stmt → Prop
  | .seq first second => LoopFree first ∧ LoopFree second
  | .branch _ yes no => LoopFree yes ∧ LoopFree no
  | .counted .. => False
  | .early .. => False
  | _ => True

private theorem refused_or {α : Type} {p : Prop} [Decidable p] {x : Option α} {y : α} :
    (if p then none else x) = some y ↔ ¬p ∧ x = some y := by
  by_cases holds : p <;> simp [holds]

private theorem accepted_if {α : Type} {p : Prop} [Decidable p] {x y : α} :
    (if p then some x else none) = some y ↔ p ∧ x = y := by
  by_cases holds : p <;> simp [holds]

/-- **An admitted instruction stays admitted under a wider typing**, with a wider output. -/
theorem admitInstr_mono {decls : List RegionDecl} {locked : List Reg} {narrower wider next : Typing}
    (wide : Extends narrower wider) {code : Instr}
    (admitted : admitInstr decls locked narrower code = some next) :
    ∃ next', admitInstr decls locked wider code = some next' ∧ Extends next next' := by
  have typedAt : ∀ {r : Reg}, (narrower r).isSome → wider r = narrower r := by
    intro r defined
    obtain ⟨t, typed⟩ := Option.isSome_iff_exists.mp defined
    rw [typed, wide r t typed]
  cases code with
  | immediate ty dst value =>
      simp only [admitInstr] at admitted ⊢
      obtain ⟨lockedDst, admitted⟩ := refused_or.mp admitted
      rw [ite_eq_right lockedDst]
      cases typed : valueType ty with
      | none => simp [typed] at admitted
      | some t =>
          simp only [typed] at admitted ⊢
          obtain ⟨fits, rfl⟩ := accepted_if.mp admitted
          exact ⟨_, accepted_if.mpr ⟨fits, rfl⟩, wide.update dst (some t)⟩
  | move ty dst source =>
      simp only [admitInstr] at admitted ⊢
      obtain ⟨lockedDst, admitted⟩ := refused_or.mp admitted
      rw [ite_eq_right lockedDst]
      cases sourceType : narrower source with
      | none => simp [sourceType] at admitted
      | some s =>
          simp only [sourceType] at admitted
          rw [wide source s sourceType]
          obtain ⟨t, moved, rfl⟩ := Option.map_eq_some_iff.mp admitted
          exact ⟨_, by simp [moved], wide.update dst (some t)⟩
  | binary operation ty dst left right =>
      simp only [admitInstr] at admitted ⊢
      obtain ⟨lockedDst, admitted⟩ := refused_or.mp admitted
      rw [ite_eq_right lockedDst]
      cases leftType : narrower left with
      | none => simp [leftType] at admitted
      | some a =>
          cases rightType : narrower right with
          | none => simp [leftType, rightType] at admitted
          | some b =>
              simp only [leftType, rightType] at admitted
              rw [wide left a leftType, wide right b rightType]
              simp only
              by_cases isBoolean : ty = .boolean
              · rw [ite_eq_left isBoolean] at admitted ⊢
                obtain ⟨allowed, rfl⟩ := accepted_if.mp admitted
                exact ⟨_, accepted_if.mpr ⟨allowed, rfl⟩, wide.update dst (some .boolean)⟩
              · rw [ite_eq_right isBoolean] at admitted ⊢
                obtain ⟨t, integral, rfl⟩ := Option.map_eq_some_iff.mp admitted
                exact ⟨_, by simp [integral], wide.update dst (some t)⟩
  | shift operation ty dst source amount =>
      simp only [admitInstr] at admitted ⊢
      obtain ⟨refused, admitted⟩ := refused_or.mp admitted
      have defined : (narrower source).isSome := by
        cases h : narrower source <;> simp_all
      have notRefused : ¬(dst ∈ locked ∨ wider source = none) := by
        rw [typedAt defined]
        exact refused
      rw [ite_eq_right notRefused]
      cases integral : integer ty with
      | none => simp [integral] at admitted
      | some t =>
          simp only [integral] at admitted ⊢
          obtain ⟨fits, rfl⟩ := accepted_if.mp admitted
          exact ⟨_, accepted_if.mpr ⟨fits, rfl⟩, wide.update dst (some t)⟩
  | extract ty dst source low width =>
      simp only [admitInstr] at admitted ⊢
      obtain ⟨refused, admitted⟩ := refused_or.mp admitted
      have defined : (narrower source).isSome := by
        cases h : narrower source <;> simp_all
      have notRefused : ¬(dst ∈ locked ∨ wider source = none) := by
        rw [typedAt defined]
        exact refused
      rw [ite_eq_right notRefused]
      cases integral : integer ty with
      | none => simp [integral] at admitted
      | some t =>
          simp only [integral] at admitted ⊢
          obtain ⟨fits, rfl⟩ := accepted_if.mp admitted
          exact ⟨_, accepted_if.mpr ⟨fits, rfl⟩, wide.update dst (some t)⟩
  | compare condition ty dst left right =>
      simp only [admitInstr] at admitted ⊢
      obtain ⟨refused, admitted⟩ := refused_or.mp admitted
      have defined : (narrower left).isSome := by
        cases h : narrower left <;> simp_all
      have notRefused : ¬(dst ∈ locked ∨ wider left = none) := by
        rw [typedAt defined]
        exact refused
      rw [ite_eq_right notRefused]
      cases right with
      | register other =>
          simp only at admitted ⊢
          obtain ⟨absent, admitted⟩ := refused_or.mp admitted
          have definedOther : (narrower other).isSome := by
            cases h : narrower other <;> simp_all
          have notAbsent : ¬ wider other = none := by
            rw [typedAt definedOther]
            exact absent
          rw [ite_eq_right notAbsent]
          cases admitted
          exact ⟨_, rfl, wide.update dst (some .boolean)⟩
      | immediate value =>
          simp only at admitted ⊢
          cases admitted
          exact ⟨_, rfl, wide.update dst (some .boolean)⟩
  | select ty dst condition yes no =>
      simp only [admitInstr] at admitted ⊢
      obtain ⟨refused, admitted⟩ := refused_or.mp admitted
      have boolean : narrower condition = some .boolean := by
        by_contra other
        exact refused (.inr other)
      have notRefused : ¬(dst ∈ locked ∨ wider condition ≠ some .boolean) := by
        rw [wide condition _ boolean]
        simpa [boolean] using refused
      rw [ite_eq_right notRefused]
      cases yesType : narrower yes with
      | none => simp [yesType] at admitted
      | some a =>
          cases noType : narrower no with
          | none => simp [yesType, noType] at admitted
          | some b =>
              simp only [yesType, noType] at admitted
              rw [wide yes a yesType, wide no b noType]
              obtain ⟨t, selected, rfl⟩ := Option.map_eq_some_iff.mp admitted
              exact ⟨_, by simp [selected], wide.update dst (some t)⟩
  | address region dst base index scale displacement =>
      simp only [admitInstr] at admitted ⊢
      obtain ⟨refused, admitted⟩ := refused_or.mp admitted
      have pointer : narrower base = some (.pointer region) := by
        by_contra other
        exact refused (.inr (.inr other))
      have notRefused : ¬(dst ∈ locked ∨ declared decls region = false ∨
          wider base ≠ some (.pointer region)) := by
        rw [wide base _ pointer]
        simpa [pointer] using refused
      rw [ite_eq_right notRefused]
      cases index with
      | some other =>
          simp only at admitted ⊢
          obtain ⟨absent, admitted⟩ := refused_or.mp admitted
          have definedOther : (narrower other).isSome := by
            cases h : narrower other <;> simp_all
          have notAbsent : ¬ wider other = none := by
            rw [typedAt definedOther]
            exact absent
          rw [ite_eq_right notAbsent]
          cases admitted
          exact ⟨_, rfl, wide.update dst (some (.pointer region))⟩
      | none =>
          simp only at admitted ⊢
          cases admitted
          exact ⟨_, rfl, wide.update dst (some (.pointer region))⟩
  | load ty width region dst base displacement =>
      simp only [admitInstr] at admitted ⊢
      obtain ⟨refused, admitted⟩ := refused_or.mp admitted
      have pointer : narrower base = some (.pointer region) := by
        by_contra other
        exact refused (.inr (.inr other))
      have notRefused : ¬(dst ∈ locked ∨ declared decls region = false ∨
          wider base ≠ some (.pointer region)) := by
        rw [wide base _ pointer]
        simpa [pointer] using refused
      rw [ite_eq_right notRefused]
      obtain ⟨t, valued, rfl⟩ := Option.map_eq_some_iff.mp admitted
      exact ⟨_, by simp [valued], wide.update dst (some t)⟩
  | loadFrame ty dst slot =>
      simp only [admitInstr] at admitted ⊢
      obtain ⟨lockedDst, admitted⟩ := refused_or.mp admitted
      rw [ite_eq_right lockedDst]
      obtain ⟨t, framed, rfl⟩ := Option.map_eq_some_iff.mp admitted
      exact ⟨_, by simp [framed], wide.update dst (some t)⟩
  | store width region base displacement value =>
      simp only [admitInstr] at admitted ⊢
      obtain ⟨refused, admitted⟩ := refused_or.mp admitted
      have pointer : narrower base = some (.pointer region) := by
        by_contra other
        exact refused (.inr (.inl other))
      have defined : (narrower value).isSome := by
        cases h : narrower value <;> simp_all
      have notRefused : ¬(writable decls region = false ∨ wider base ≠ some (.pointer region) ∨
          wider value = none) := by
        rw [wide base _ pointer, typedAt defined]
        simpa [pointer] using refused
      rw [ite_eq_right notRefused]
      cases admitted
      exact ⟨_, rfl, wide⟩
  | checked operation dst left right =>
      simp only [admitInstr] at admitted ⊢
      obtain ⟨refused, admitted⟩ := refused_or.mp admitted
      have definedLeft : (narrower left).isSome := by
        cases h : narrower left <;> simp_all
      have definedRight : (narrower right).isSome := by
        cases h : narrower right <;> simp_all
      have notRefused : ¬(dst ∈ locked ∨ wider left = none ∨ wider right = none) := by
        rw [typedAt definedLeft, typedAt definedRight]
        exact refused
      rw [ite_eq_right notRefused]
      cases admitted
      exact ⟨_, rfl, wide.update dst (some .u64)⟩

/-- **A loop-free statement admitted at a typing is admitted at every extension**, with the same
verdict on returning and a wider output. -/
theorem admitStmt_mono (decls : List RegionDecl) :
    ∀ (statement : Stmt), LoopFree statement → ∀ (locked : List Reg) {narrower wider output : Typing}
      {returns : Bool}, Extends narrower wider →
      admitStmt decls locked narrower statement = some (output, returns) →
      ∃ output', admitStmt decls locked wider statement = some (output', returns) ∧ Extends output output'
  | .skip, _, _, _, _, _, _, wide, admitted => by
      simp only [admitStmt, Option.some.injEq, Prod.mk.injEq] at admitted
      obtain ⟨rfl, rfl⟩ := admitted
      exact ⟨_, rfl, wide⟩
  | .instruction code, _, locked, _, _, _, _, wide, admitted => by
      simp only [admitStmt] at admitted
      obtain ⟨next, instr, same⟩ := Option.map_eq_some_iff.mp admitted
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      obtain ⟨next', instr', widened⟩ := admitInstr_mono wide instr
      exact ⟨next', by simp [admitStmt, instr'], widened⟩
  | .seq first second, ⟨firstFree, secondFree⟩, locked, narrower, _, _, _, wide, admitted => by
      simp only [admitStmt] at admitted
      cases one : admitStmt decls locked narrower first with
      | none => simp [one] at admitted
      | some result =>
          obtain ⟨middle, oneReturns⟩ := result
          cases two : admitStmt decls locked middle second with
          | none => simp [one, two] at admitted
          | some result' =>
              obtain ⟨after, twoReturns⟩ := result'
              simp only [one, two, Option.some.injEq, Prod.mk.injEq] at admitted
              obtain ⟨rfl, rfl⟩ := admitted
              obtain ⟨middle', one', wideMiddle⟩ := admitStmt_mono decls first firstFree locked wide one
              obtain ⟨after', two', wideAfter⟩ :=
                admitStmt_mono decls second secondFree locked wideMiddle two
              exact ⟨after', by simp [admitStmt, one', two'], wideAfter⟩
  | .branch condition yes no, ⟨yesFree, noFree⟩, locked, narrower, _, _, _, wide, admitted => by
      simp only [admitStmt] at admitted
      obtain ⟨refused, admitted⟩ := refused_or.mp admitted
      have boolean : narrower condition = some .boolean := by
        by_contra other
        exact refused other
      cases left : admitStmt decls locked narrower yes with
      | none => simp [left] at admitted
      | some result =>
          obtain ⟨leftTyping, one⟩ := result
          cases right : admitStmt decls locked narrower no with
          | none => simp [left, right] at admitted
          | some result' =>
              obtain ⟨rightTyping, two⟩ := result'
              simp only [left, right, Option.some.injEq, Prod.mk.injEq] at admitted
              obtain ⟨rfl, rfl⟩ := admitted
              obtain ⟨left', yes', wideLeft⟩ := admitStmt_mono decls yes yesFree locked wide left
              obtain ⟨right', no', wideRight⟩ := admitStmt_mono decls no noFree locked wide right
              refine ⟨if one then right' else if two then left' else joinTyping left' right', ?_, ?_⟩
              · simp [admitStmt, wide condition _ boolean, yes', no']
              · cases one <;> cases two
                · exact Extends.join wideLeft wideRight
                · exact wideLeft
                · exact wideRight
                · exact wideRight
  | .ret outcome source, _, _, narrower, wider, _, _, wide, admitted => by
      simp only [admitStmt] at admitted
      obtain ⟨refused, admitted⟩ := refused_or.mp admitted
      have defined : (narrower source).isSome := by
        cases h : narrower source <;> simp_all
      obtain ⟨t, typed⟩ := Option.isSome_iff_exists.mp defined
      simp only [Option.some.injEq, Prod.mk.injEq] at admitted
      obtain ⟨rfl, rfl⟩ := admitted
      refine ⟨_, ?_, wide⟩
      have notRefused : ¬(wider source = none ∨
          ¬(outcome = .completed ∨ outcome = .refused ∨ outcome = .unsupported)) := by
        rw [wide source t typed]
        simpa [typed] using refused
      simp only [admitStmt]
      rw [ite_eq_right notRefused]
  | .fund units, _, _, _, _, _, _, wide, admitted => by
      simp only [admitStmt] at admitted
      obtain ⟨zero, admitted⟩ := refused_or.mp admitted
      simp only [Option.some.injEq, Prod.mk.injEq] at admitted
      obtain ⟨rfl, rfl⟩ := admitted
      exact ⟨_, by simp [admitStmt, zero], wide⟩

/-- **A fragment that falls through stays admitted under a wider typing.** -/
theorem admits_mono {decls : List RegionDecl} {narrower wider : Typing} (wide : Extends narrower wider)
    {statement : Stmt} (loopFree : LoopFree statement) (admitted : Admits decls narrower statement) :
    Admits decls wider statement := by
  obtain ⟨output, found⟩ := admitted
  obtain ⟨output', found', _⟩ := admitStmt_mono decls statement loopFree [0] wide found
  exact ⟨output', found'⟩

namespace Controls

/-- `v2 : U64`. -/
def narrow : Typing := fun register => if register = 2 then some .u64 else none

/-- `v2, v3 : U64`. -/
def broad : Typing := fun register => if register = 2 ∨ register = 3 then some .u64 else none

theorem narrow_extended : Extends narrow broad := by
  intro register ty typed
  simp only [narrow] at typed
  split_ifs at typed with two
  simp [broad, two, typed]

/-- A fragment adding `v2` to itself into `v1`. -/
def addTwice : Stmt := .instruction (.binary .add .u64 1 2 2)

/-- **Admitted where it is typed, and so at every extension.** -/
theorem addTwice_admitted : Admits decls narrow addTwice ∧ Admits decls broad addTwice :=
  ⟨⟨_, rfl⟩, admits_mono narrow_extended trivial ⟨_, rfl⟩⟩

/-- **Monotone, not antitone**: the fragment is refused where `v2` is untyped. -/
theorem addTwice_needs_its_typing : ¬ Admits decls (fun _ => none) addTwice := by
  rintro ⟨_, found⟩
  cases found

end Controls

end Mettapedia.Machines.TIsa.TypeAdmission
