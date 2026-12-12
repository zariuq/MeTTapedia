module

public import Mettapedia.GSLT.Compilation.PositionedEvaluationRunner
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RulePositions

/-! # Operand paths in a plain expression whose head occupies slot zero

The source evaluator numbers the operands of an application. A stored
MeTTa expression numbers all its elements. The public metagraph part API uses operand positions. At each descent the
underlying expression-element index is one plus the operand index. Reading a symbol
as a nullary constructor or writing the corresponding one-element
expression are both supported. Foreign or opaque payloads are atomic.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationOperandPaths
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open KolmogorovComplexity (BinString)

def positions (p : Path) : Path := p.map Nat.succ

def operands? : Path → Option Path
  | [] => some []
  | 0 :: _ => none
  | (i+1) :: rest => (operands? rest).map (i :: ·)

@[simp] theorem operands_positions (p : Path) : operands? (positions p) = some p := by
  induction p <;> simp_all [positions,operands?]

theorem operands_iff (raw p : Path) : operands? raw = some p ↔ raw = positions p := by
  constructor
  · intro h
    induction raw generalizing p with
    | nil => simpa [operands?,positions] using congrArg (Option.map positions) h
    | cons i rest ih =>
      cases i with
      | zero => contradiction
      | succ i =>
        obtain ⟨suffix,decoded,rfl⟩ := Option.map_eq_some_iff.mp h
        simp [positions,ih _ decoded]
  · rintro rfl; exact operands_positions _

/-- The permission domain excludes paths that descend into a head,
including when a head's spelling is also a valid nullary guest term. -/
theorem operands_absent_iff (raw : Path) : operands? raw = none ↔ 0 ∈ raw := by
  induction raw with
  | nil => simp [operands?]
  | cons i rest ih => cases i <;> simp [operands?,ih]

def header (tag : BinString) : Tree := .leaf (true :: tag)
def atom (payload : BinString) : Tree := .leaf (false :: payload)

/-- A signature may designate which nullaries use bare symbols. The two
leaf prefixes distinguish symbol and opaque data in the value model. -/
def application (bare : BinString → Bool) (tag : BinString) : List Tree → Tree
  | [] => if bare tag then header tag else .node [] [header tag]
  | t :: ts => .node [] (header tag :: t :: ts)

mutual
  def encode (bare : BinString → Bool) : Tree → Tree
    | .leaf bits => atom bits
    | .node tag xs => application bare tag (encodeList bare xs)
  def encodeList (bare : BinString → Bool) : List Tree → List Tree
    | [] => []
    | x :: xs => encode bare x :: encodeList bare xs
end

@[simp] theorem encodeList_eq_map (bare : BinString → Bool) (xs : List Tree) :
    encodeList bare xs = xs.map (encode bare) := by induction xs <;> simp_all [encodeList]

mutual
  def decode? : Tree → Option Tree
    | .leaf (false :: payload) => some (.leaf payload)
    | .leaf (true :: tag) => some (.node tag [])
    | .node [] (.leaf (true :: tag) :: xs) => (decodeList? xs).map (.node tag)
    | _ => none
  def decodeList? : List Tree → Option (List Tree)
    | [] => some []
    | x :: xs => do return (← decode? x) :: (← decodeList? xs)
end

private theorem decode_application (bare : BinString → Bool) (tag : BinString) (xs : List Tree) :
    decode? (application bare tag xs) = (decodeList? xs).map (.node tag) := by
  cases xs with
  | nil => by_cases h : bare tag <;> simp [application,header,decode?,decodeList?,h]
  | cons x xs => rfl

mutual
  @[simp] theorem decode_encode (bare : BinString → Bool) : ∀ t : Tree, decode? (encode bare t) = some t
    | .leaf _ => rfl
    | .node tag xs => by rw [encode,decode_application,decode_encode_list]; rfl
  theorem decode_encode_list (bare : BinString → Bool) : ∀ xs : List Tree, decodeList? (encodeList bare xs) = some xs
    | [] => rfl
    | x :: xs => by rw [encodeList,decodeList?,decode_encode,decode_encode_list]; rfl
end

theorem encode_injective (bare : BinString → Bool) : Function.Injective (encode bare) :=
  fun _ _ h => Option.some.inj (by simpa only [decode_encode] using congrArg decode? h)

private theorem read_application (bare : BinString → Bool) (tag : BinString) (xs : List Tree) (i : Nat) (p : Path) :
    part? (application bare tag xs) ((i+1) :: p) = xs[i]?.bind (fun v => part? v p) := by
  cases xs with
  | nil => by_cases h : bare tag <;> simp [application,part?,header,h]
  | cons x xs => rfl

theorem read (bare : BinString → Bool) (t : Tree) (p : Path) :
    part? (encode bare t) (positions p) = (part? t p).map (encode bare) := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    cases t with
    | leaf bits => rfl
    | node tag xs =>
      simp only [positions,List.map_cons,encode,read_application,encodeList_eq_map,List.getElem?_map,part?]
      cases h : xs[i]? with
      | none => rfl
      | some x => exact ih x

private theorem put_application (bare : BinString → Bool) (tag : BinString) (xs : List Tree) (i : Nat) (p : Path) (v : Tree) :
    replace? (application bare tag xs) ((i+1) :: p) v = do
      let x ← xs[i]?
      let y ← replace? x p v
      return application bare tag (xs.set i y) := by
  cases xs with
  | nil => by_cases h : bare tag <;> simp [application,replace?,header,h]
  | cons x xs =>
    simp only [application,replace?,List.getElem?_cons_succ,List.set_cons_succ]
    cases h : (x::xs)[i]? <;> simp_all only [Option.bind_eq_bind,Option.bind_none,Option.bind_some]
    rename_i c
    cases e : replace? c p v <;> cases i <;> rfl

theorem replace (bare : BinString → Bool) (t u : Tree) (p : Path) :
    replace? (encode bare t) (positions p) (encode bare u) = (replace? t p u).map (encode bare) := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    cases t with
    | leaf bits => rfl
    | node tag xs =>
      simp only [positions,List.map_cons,encode,put_application,encodeList_eq_map,List.getElem?_map,replace?]
      cases h : xs[i]? with
      | none => rfl
      | some x =>
        simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
        rw [show replace? (encode bare x) (p.map Nat.succ) (encode bare u) = _ from ih x]
        cases e : replace? x p u <;> simp [encode]

theorem edit_iff (bare : BinString → Bool) (t u v : Tree) (p : Path) :
    Edit (encode bare t) (positions p) (encode bare u) (encode bare v) ↔ Edit t p u v := by
  rw [←replace_exact,replace,←replace_exact,Option.map_eq_some_iff]
  exact ⟨fun ⟨w,h,eq⟩ => encode_injective bare eq ▸ h,fun h => ⟨v,h,rfl⟩⟩

open RulePositions (Policy probe ContextStep context_exact)

def elementPolicy (policy : Policy) : Policy := fun outer xs i => match i,outer,xs with
  | 0,_,_ => false
  | i+1,[],.leaf (true :: tag) :: children =>
      (decodeList? children).any (fun args => policy tag args i)
  | _,_,_ => false

private theorem policy_node (bare : BinString → Bool) (policy : Policy) (tag : BinString)
    (xs : List Tree) (i : Nat) (p : Path) :
    probe (elementPolicy policy) (encode bare (.node tag xs)) ((i+1)::p) =
      if policy tag xs i then (xs[i]?).bind (fun x => probe (elementPolicy policy) (encode bare x) p) else none := by
  cases xs with
  | nil => by_cases h : bare tag <;> simp [encode,encodeList,application,h,header,probe,elementPolicy,decodeList?]
  | cons x xs =>
    have dec := decode_encode_list bare (x::xs)
    simp only [encodeList] at dec
    simp only [encode,encodeList,application,header,probe,elementPolicy,dec,Option.any_some,
      List.getElem?_cons_succ]
    rw [show encode bare x :: encodeList bare xs = (x::xs).map (encode bare) by simp]
    rw [List.getElem?_map]
    cases (x::xs)[i]? <;> rfl

theorem permission (bare : BinString → Bool) (policy : Policy) (t : Tree) (p : Path) :
    probe (elementPolicy policy) (encode bare t) (positions p) = (probe policy t p).map (encode bare) := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    cases t with
    | leaf bits => rfl
    | node tag xs =>
      change probe (elementPolicy policy) (encode bare (.node tag xs)) ((i+1) :: positions p) = _
      rw [policy_node]
      simp only [probe]
      split
      · cases h : xs[i]? with
        | none => rfl
        | some x => exact ih x
      · rfl

theorem permission_reflects (bare : BinString → Bool) (policy : Policy) (t : Tree) (p : Path) (v : Tree)
    (h : probe (elementPolicy policy) (encode bare t) p = some v) : ∃ q, p = positions q := by
  by_contra absent
  have zero : 0 ∈ p := (operands_absent_iff p).mp (by
    cases read : operands? p with
    | none => rfl
    | some q => exact (absent ⟨q,(operands_iff p q).mp read⟩).elim)
  suffices veto : ∀ (root : Tree) (path : Path), 0 ∈ path → probe (elementPolicy policy) root path = none by
    simp [veto _ _ zero] at h
  intro root path
  induction path generalizing root with
  | nil => simp
  | cons i rest ih =>
    intro contains
    cases root with
    | leaf _ => rfl
    | node tag xs =>
      cases i with
      | zero =>
        have skip : elementPolicy policy tag xs 0 = false := rfl
        simp [probe,skip]
      | succ i =>
        have later : 0 ∈ rest := by simpa using contains
        simp [probe,ih _ later]

end Mettapedia.GSLT.Compilation.EvaluationOperandPaths
