module

public import Mettapedia.Languages.MM0.LeanLogic.ArenaStatement

/-!
# Reading a monomorphic MM0 typing question

Read both occurrences of a value and its type before interpreting the question
in a model. Only uninstantiated constants from the given prefix and the sort
Prop are available. Scopes have exactly the meaning used for MM0 proofs.
The public question fixes the world and empty telescope. This translation
checks neither the preceding declarations nor the typing judgment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.StatementReading

open Lean4Lean Kernel Binding ArenaStatement
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON

variable (names : List Lean.Name)

/-- The fragment for which the target needs no hierarchy of universes. -/
def Supported : VExpr → Prop
  | .bvar _ => True
  | .sort u => u = .zero
  | .const c ls => c ∈ names ∧ ls = []
  | .app f a | .lam f a | .forallE f a => Supported f ∧ Supported a

def resolve (t : Term) : Option Lean.Name :=
  names.find? fun c => encodeName c == t

theorem resolve_iff {t : Term} {c : Lean.Name} :
    resolve names t = some c ↔ c ∈ names ∧ encodeName c = t := by
  induction names with
  | nil => simp [resolve]
  | cons a xs ih =>
    by_cases h : encodeName a = t
    · subst t
      simp [resolve,name_injective.eq_iff]
      grind
    · simp [resolve] at ih
      simp [resolve,h,ih]
      grind

/-- All operator tests are on the MM0 signature indices. In particular,
a binder is positive and the world variable cannot introduce a binder. -/
def read (ρ : Scope) : Term → Option VExpr
  | .var x => (ρ x).map VExpr.bvar
  | .app (.term k) l =>
      if k = Symbol.univ.ctorIdx ∧ l = level .zero then some (.sort .zero) else none
  | .app (.app (.term k) f) a =>
      if k = Symbol.app.ctorIdx then
        return .app (← read ρ f) (← read ρ a)
      else if k = Symbol.constant.ctorIdx ∧ a = levels [] then
        return .const (← resolve names f) []
      else none
  | .app (.app (.app (.term k) (.var x)) A) b =>
      if 0 < x then
        if k = Symbol.lam.ctorIdx then
          return .lam (← read ρ A) (← read (push x ρ) b)
        else if k = Symbol.pi.ctorIdx then
          return .forallE (← read ρ A) (← read (push x ρ) b)
        else none
      else none
  | _ => none

variable {names} {ρ : Scope} {t : Term} {e : VExpr}

theorem complete (h : Reads ρ t e) (hs : Supported names e) :
    read names ρ t = some e := by
  induction h with
  | var h => simp [read,h]
  | sort l =>
    obtain rfl : l = .zero := hs
    rfl
  | const c ls =>
    obtain ⟨hc,rfl⟩ : c ∈ names ∧ ls = [] := hs
    have hc' := (resolve_iff names (t := encodeName c)).mpr ⟨hc,rfl⟩
    simp [read,op,Symbol.ctorIdx,hc',levels]
  | app _ _ f a =>
    simp [read,op,f hs.1,a hs.2]
  | lam hx _ _ A b | pi hx _ _ A b =>
    simp [read,op,Symbol.ctorIdx,hx,A hs.1,b hs.2]

theorem sound (h : read names ρ t = some e) : Reads ρ t e ∧ Supported names e := by
  induction ρ, t using read.induct generalizing e with
  | case1 ρ x =>
    obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨.var hi,trivial⟩
  | case2 ρ k l eq =>
    obtain ⟨rfl,rfl⟩ := eq
    simp [read] at h
    subst e
    exact ⟨.sort _,rfl⟩
  | case4 ρ f a ihf iha =>
    simp [read] at h
    obtain ⟨g,hg,b,hb,rfl⟩ := h
    exact ⟨.app (ihf hg).1 (iha hb).1,(ihf hg).2,(iha hb).2⟩
  | case5 ρ k f a _ eq =>
    obtain ⟨rfl,rfl⟩ := eq
    simp [read,Symbol.ctorIdx] at h
    obtain ⟨c,hc,rfl⟩ := h
    obtain ⟨mem,rfl⟩ := (resolve_iff names).mp hc
    exact ⟨.const _ _,mem,rfl⟩
  | case7 ρ x A b hx ihA ihb | case8 ρ x A b hx _ ihA ihb =>
    simp [read,Symbol.ctorIdx,hx] at h
    obtain ⟨B,hB,u,hu,rfl⟩ := h
    first
    | exact ⟨.lam hx (ihA hB).1 (ihb hu).1,(ihA hB).2,(ihb hu).2⟩
    | exact ⟨.pi hx (ihA hB).1 (ihb hu).1,(ihA hB).2,(ihb hu).2⟩
  | _ => simp_all [read]

theorem read_iff : read names ρ t = some e ↔ Reads ρ t e ∧ Supported names e :=
  ⟨sound,fun h => complete h.1 h.2⟩

/-- At fixed ambient depth, alpha-equivalent MM0 inputs succeed or fail together. -/
theorem alpha {k : Nat} {s : Term} (h : Alpha k t s) :
    read names (Binding.ambient k) t = read names (Binding.ambient k) s := by
  obtain ⟨u,ht,hs⟩ := h
  by_cases hu : Supported names u
  · rw [complete ht hu,complete hs hu]
  have decline {v : Term} (hv : Reads (Binding.ambient k) v u) :
      read names (Binding.ambient k) v = none := by
    cases he : read names (Binding.ambient k) v with
    | none => rfl
    | some e =>
      obtain ⟨hr,he'⟩ := sound he
      exact (hu ((hr.unique hv rfl) ▸ he')).elim
  rw [decline ht,decline hs]

/-- A typing claim has the same value on both sides. Check this after
resolving the binders, so the two occurrences may use different names. -/
def question (names : List Lean.Name) : Term → Option (VExpr × VExpr)
  | .app (.app (.app head t) u) A => do
    guard (head = op .eq [world,num 0,op .empty])
    let a ← read names (Binding.ambient 0) t
    let b ← read names (Binding.ambient 0) u
    guard (a = b)
    return (a, ← read names (Binding.ambient 0) A)
  | _ => none

variable {v T : VExpr}

theorem question_iff :
    question names t = some (v,T) ↔
      (∃ x y A, t = op .eq [world,num 0,op .empty,x,y,A] ∧
        Reads (Binding.ambient 0) x v ∧ Reads (Binding.ambient 0) y v ∧ Reads (Binding.ambient 0) A T) ∧
      Supported names v ∧ Supported names T := by
  constructor
  · intro h
    unfold question at h
    split at h
    · rename_i head x y A
      simp [read_iff] at h
      obtain ⟨rfl,⟨hx,sv⟩,⟨hy,_⟩,hA,sT⟩ := h
      exact ⟨⟨x,y,A,rfl,hx,hy,hA⟩,sv,sT⟩
    contradiction
  · rintro ⟨⟨x,y,A,rfl,hx,hy,hA⟩,hv,hT⟩
    simp [op,question,complete hx hv,complete hy hv,complete hA hT]

/-- Exact source statement. A citation requires the earlier constant
to occur in the supplied environment. -/
theorem statement_iff (d : ArenaTheorem) :
    question names (statementConclusion d) = some (v,T) ↔
      d.levelParams = [] ∧ d.value = v ∧ d.type = T ∧
      Supported names v ∧ Supported names T := by
  obtain ⟨h,hv,hT,_⟩ := statementConclusion_meaning d
  rw [question_iff,h]
  constructor
  · rintro ⟨⟨x,y,A,eq,rx,_,rA⟩,sv,sT⟩
    simp [op,Universe.num_injective.eq_iff] at eq
    grind [Reads.unique]
  · rintro ⟨h0,rfl,rfl,sv,sT⟩
    exact ⟨⟨_,_,_,by simp [h0],hv,hv,hT⟩,sv,sT⟩

theorem formation_iff (d : ArenaTheorem) :
    question names (statementFormation d) = some (v,T) ↔
      d.levelParams = [] ∧ d.type = v ∧ VExpr.sort .zero = T ∧ Supported names v := by
  let f : ArenaTheorem := {
    name := d.name, levelParams := d.levelParams
    type := .sort .zero, value := d.type
    typeClosed := trivial, valueClosed := d.typeClosed }
  change question names (statementConclusion f) = some (v,T) ↔ _
  rw [statement_iff]
  refine ⟨fun ⟨h,hv,ht,hs,_⟩ => ⟨h,hv,ht,hs⟩,?_⟩
  rintro ⟨h,hv,rfl,hs⟩
  exact ⟨h,hv,rfl,hs,rfl⟩

/-- Two obligations per theorem, each relative to its own cited prefix. -/
def obligations (s : PublicStatement) : Option ((VExpr × VExpr) × (VExpr × VExpr)) := do
  let f ← question (s.formationCited.map Prod.fst) s.formationConclusion
  let j ← question (s.cited.map Prod.fst) s.conclusion
  return (f,j)

theorem obligations_iff {decls : List ArenaTheorem} {ss : List PublicStatement}
    (built : buildStatements decls = .ok ss) {s : PublicStatement} (hs : s ∈ ss)
    {f j : VExpr × VExpr} :
    obligations s = some (f,j) ↔
      f = (s.decl.type,.sort .zero) ∧ j = (s.decl.value,s.decl.type) ∧
      s.decl.levelParams = [] ∧
      Supported (s.formationCited.map Prod.fst) s.decl.type ∧
      Supported (s.cited.map Prod.fst) s.decl.value ∧
      Supported (s.cited.map Prod.fst) s.decl.type := by
  have hf := (buildStatements_formation_spec built s hs).1
  have hj := ((buildStatements_spec built).2 s hs).1
  obtain ⟨a,b⟩ := f
  obtain ⟨c,d⟩ := j
  simp [obligations,hf,hj,formation_iff,statement_iff]
  grind

/-- The input keeps let annotations. Decline them before zeta reduction,
since the two obligations above would omit the annotation checks. -/
def theoremDecl : ArenaDecl → Except String ArenaTheorem
  | .thm d =>
    if hasLetE d.rawType.expr || hasLetE d.rawValue.expr then
      .error "let annotations need separate obligations"
    else .ok d
  | _ => .error "the model requires a sequence of theorems"

theorem theoremDecl_iff {d : ArenaDecl} {t : ArenaTheorem} :
    theoremDecl d = .ok t ↔ d = .thm t ∧
      hasLetE t.rawType.expr = false ∧ hasLetE t.rawValue.expr = false := by
  cases d <;> simp [theoremDecl]
  split <;> simp_all <;> grind

namespace Controls

def idAt (x : Nat) : Term :=
  op .lam [.var x,op .univ [level .zero],.var x]

theorem alpha_pair :
    question [] (op .eq [world,num 0,op .empty,idAt 1,idAt 9,
      op .pi [.var 3,op .univ [level .zero],op .univ [level .zero]]]) =
      some (.lam (.sort .zero) (.bvar 0),.forallE (.sort .zero) (.sort .zero)) := by decide

theorem bad_world (x y A : Term) :
    question names (op .eq [.var 1,num 0,op .empty,x,y,A]) = none := by
  simp [question,op,world]

theorem shadowing :
    read [] (Binding.ambient 0) (op .lam [.var 2,op .univ [level .zero],
      op .lam [.var 2,.var 2,.var 2]]) =
        some (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))) := by decide

theorem different_endpoints :
    question [] (op .eq [world,num 0,op .empty,idAt 1,op .univ [level .zero],
      op .univ [level .zero]]) = none := by decide

theorem escaped :
    read [] (Binding.ambient 0) (op .lam [.var 2,op .univ [level .zero],.var 3]) = none := by decide

theorem uncited (c : Lean.Name) :
    read [] (Binding.ambient 0) (op .constant [encodeName c,levels []]) = none := by
  simp [read,op,Symbol.ctorIdx,levels,resolve]

end Controls

end Mettapedia.Languages.MM0.LeanLogic.StatementReading
