module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Open

/-!
# Discharging a test while retaining the clause's binders

A test and the response of its clause are open in the same scope.
Subpatterns are functions of this environment. A test of a literal
can be discharged after an exact comparison. Opening a tuple leaves
one equation per child, in the same scope as the other tests and the
body. Occurrences of a variable constrain the same value wherever
they occur. The order and multiplicity of retained tests are unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

namespace Clauses

variable {S K A : Type}

/-- An expression is still open in the clause variables. -/
abbrev Open (S : Type) := S → Payload

inductive Pattern (S : Type) where
  | variableAt (get : Open S)
  | literal (v : Literal)
  | form (parts : List (Open S))

def Pattern.fill (s : S) : Pattern S → Payload
  | .variableAt get => get s
  | .literal v => .atom v
  | .form parts => .tuple (parts.map (fun p => p s))

def Pattern.asks : Pattern S → Bool
  | .variableAt _ => false
  | _ => true

structure Test (K S : Type) where
  key : K
  pattern : Pattern S

abbrev Tests (K S : Type) := List (Test K S)

def Accepts (input : K → Payload) (tests : Tests K S) (s : S) :=
  ∀ t ∈ tests, t.pattern.fill s = input t.key

def Produces (input : K → Payload) (tests : Tests K S) (body : S → A) (a : A) :=
  ∃ s, Accepts input tests s ∧ body s = a

variable [DecidableEq K]

def selected (key : K) (t : Test K S) : Bool := t.key == key && t.pattern.asks

def unasked (key : K) : Tests K S → Tests K S
  | [] => []
  | t::ts =>
    let rest := unasked key ts
    if selected key t then rest else t :: rest

theorem kept (key : K) (tests : Tests K S) :
    unasked key tests = tests.filter (fun t => !(selected key t)) := by
  induction tests with
  | nil => rfl
  | cons t ts ih =>
    rw [unasked,ih,List.filter_cons]
    cases selected key t <;> rfl

theorem removes (key : K) (tests : Tests K S) (input : K → Payload) (s : S) :
    Accepts input tests s ↔ Accepts input (unasked key tests) s ∧
      ∀ t ∈ tests, selected key t → t.pattern.fill s = input t.key := by
  rw [kept]
  constructor
  · intro h
    exact ⟨fun _ m => h _ (List.mem_filter.mp m).1,fun t m _ => h t m⟩
  · rintro ⟨other,tested⟩ t mem
    by_cases active : selected key t
    · exact tested t mem active
    · exact other t (List.mem_filter.mpr ⟨mem,by simp [active]⟩)

/-- The successful branch has already chosen the literal. -/
theorem settle {key : K} {v : Literal} {input : K → Payload} {tests : Tests K S}
    (hit : input key = .atom v)
    (same : ∀ t ∈ tests, selected key t → t.pattern = .literal v) (s : S) :
    Accepts input tests s ↔ Accepts input (unasked key tests) s := by
  rw [removes key tests input s]
  refine and_iff_left ?_
  intro t mem ok
  have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1
  rw [same _ mem ok,eq,hit]
  rfl

omit [DecidableEq K] in
theorem split_tuple (patterns : List (Open S)) (parts : List Payload) (s : S) :
    (Pattern.form patterns).fill s = .tuple parts ↔
      patterns.length = parts.length ∧
      ∀ i (hi : i < patterns.length) (hj : i < parts.length), patterns[i] s = parts[i] := by
  rw [Pattern.fill,Payload.tuple.injEq]
  constructor
  · rintro rfl
    simp
  · rintro ⟨len,all⟩
    refine List.ext_getElem (by simpa) (fun i hi hj => ?_)
    rw [List.getElem_map]
    exact all i _ hj

def testsFor (key : Nat → K) (patterns : List (Open S)) : Tests K S :=
  (List.finRange patterns.length).map fun i =>
    ⟨key i.val,.variableAt (patterns.get i)⟩

omit [DecidableEq K] in
theorem split_fields (input : K → Payload) (key : Nat → K) (patterns : List (Open S))
    (parts : List Payload) (len : patterns.length = parts.length)
    (fields : ∀ i : Fin parts.length, input (key i.val) = parts.get i) (s : S) :
    Accepts input (testsFor key patterns) s ↔
      (Pattern.form patterns).fill s = .tuple parts := by
  rw [split_tuple,and_iff_right len]
  constructor
  · intro h i hi hj
    have mem : Test.mk (key i) (.variableAt patterns[i]) ∈ testsFor key patterns :=
      List.mem_map.mpr ⟨⟨i,hi⟩,List.mem_finRange _,rfl⟩
    exact (h _ mem).trans (fields ⟨i,hj⟩)
  · intro h t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    have hj : i.val < parts.length := by omega
    exact (h i.val i.isLt hj).trans (fields ⟨i.val,hj⟩).symm

/-- Only the chosen test is expanded. In particular every other
variable still reads from the environment used by the body. -/
theorem expand {input : K → Payload} {key : K} {parts : List Payload}
    {patterns : List (Open S)} {fieldKey : Nat → K} {tests : Tests K S}
    (hit : input key = .tuple parts)
    (len : patterns.length = parts.length)
    (fields : ∀ i : Fin parts.length, input (fieldKey i.val) = parts.get i)
    (pending : ∀ t ∈ tests, selected key t = false)
    (s : S) :
    let full := (⟨key,.form patterns⟩ : Test K S) :: tests
    Accepts input full s ↔ Accepts input (testsFor fieldKey patterns ++ unasked key full) s := by
  have same : unasked key tests = tests := by
    rw [kept]
    exact List.filter_eq_self.mpr fun t mem => by simp [pending t mem]
  simp only [unasked,same,selected,beq_self_eq_true,Pattern.asks,Bool.and_self,↓reduceIte]
  have yes := split_fields input fieldKey patterns parts len fields s
  simp only [Accepts,List.forall_mem_cons,List.forall_mem_append,hit] at yes ⊢
  rw [yes]

end Clauses

end Mettapedia.Machines.TIsa.EquationCompiler.Records
