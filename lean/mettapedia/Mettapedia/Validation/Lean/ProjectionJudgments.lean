module

public import Mettapedia.Validation.Lean.ProjectionGraph
public import Mettapedia.Languages.MM0.LeanLogic.ProjDerive
public import Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSemantics
public import Mettapedia.Languages.Lean.Spec.Check
public import Mettapedia.Languages.Lean.Spec.Invariants
public import Mettapedia.Languages.Lean.Spec.LiteralAdmission
public import Mettapedia.Languages.Lean.Spec.LevelScope

/-!
# The judgments that a graph derives

A graph is read in the history of the declarations before it. Here is what is known about a history
(`Known`): its records are closed and well scoped, the equations of some literal operations hold, and the
last graphs derived what their lines say. A step derives a judgment in that history (`Shared`, about the
objects of a table, or `Entry`, about trees) or a family of literal operations (`Fam`). `Read` is the
monad in which the steps are read.
-/

public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.ProjectionReplay

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Languages.MM0.LeanLogic.ProjDerive
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON (specClosedN specClosedN_iff specLevelWF specLevelWF_iff)
open DerivationReplay (ReadGraphWith)
open SharedTerms

/-- How much work the specification's checkers may spend on one question. -/
def checkerFuel : Nat := 256

abbrev History := List ProjAdmittedEntry

/-- All claims use the strict projection guard and the safe fragment. -/
abbrev Equal (h : History) (u : Nat) (Γ : List Expr) :=
  TypedDefEq true .strictNeverZero (specEnvOfProjHistory h) (specEqsOfProjHistory h)
    u .safe (Γ.map LocalDecl.cdecl)

/-- **Weakening.** What holds at the scope without its `k` innermost entries holds at the whole
scope, with both sides and the type lifted by `k`. -/
theorem Equal.weaken {h : History} {u k : Nat} {Γ : List Expr} {a b T : Expr}
    (closed : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h)) (fits : k ≤ Γ.length)
    (e : Equal h u (Γ.drop k) a b T) : Equal h u Γ (a.liftN k) (b.liftN k) (T.liftN k) := by
  have w := TypedDefEq.weakN closed e
    (LiftCtx.zero (n := k) ((Γ.take k).map LocalDecl.cdecl) (by simp [fits]))
  rwa [← List.map_append, List.take_append_drop] at w

/-! ## What is known about a history -/

private def scopedAt (u : Nat) (e : Expr) := specClosedN 0 e && specLevelWF u e

private def infoScoped (ci : ConstInfo) : Bool :=
  scopedAt ci.uvars ci.type &&
    match ci.deltaValue? with
    | none => true
    | some v => scopedAt ci.uvars v

/-- Check each record when it enters the history, including the equations
of a generated recursor. Earlier entries retain their evidence. -/
def entryScoped (e : ProjAdmittedEntry) : Bool :=
  e.constInfos.all infoScoped && e.equations.all fun df =>
    scopedAt df.uvars df.lhs && scopedAt df.uvars df.rhs && scopedAt df.uvars df.type

theorem wellFormed_of_scoped {h : History} (scope : ∀ e ∈ h, entryScoped e = true) :
    SpecEnvWF (specEnvOfProjHistory h) (specEqsOfProjHistory h) := by
  constructor
  · intro c ci found
    obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
    have props := scope e he
    simp only [entryScoped, Bool.and_eq_true, List.all_eq_true] at props
    have h := props.1 ci hc
    simp only [infoScoped, scopedAt, Bool.and_eq_true, specClosedN_iff, specLevelWF_iff] at h
    refine ⟨h.1.1, h.1.2, ?_⟩
    intro val hv
    simpa [hv, scopedAt, specClosedN_iff, specLevelWF_iff] using h.2
  · intro df hd
    obtain ⟨e, he, hf⟩ := List.mem_flatMap.mp hd
    have props := scope e he
    simp only [entryScoped, Bool.and_eq_true, List.all_eq_true] at props
    have h := props.2 df hf
    simp only [scopedAt, Bool.and_eq_true, specClosedN_iff, specLevelWF_iff] at h
    obtain ⟨⟨⟨l, lu⟩, r, ru⟩, t, tu⟩ := h
    exact ⟨l, r, t, lu, ru, tu⟩

/-- Later declarations change no earlier record. -/
theorem env_append (h later : History) :
    (specEnvOfProjHistory h).LE (specEnvOfProjHistory (h ++ later)) where
  lookup := by
    intro c ci found
    simp only [specEnvOfProjHistory, List.flatMap_append, List.find?_append] at found ⊢
    rw [found]
    rfl
  quotInit := id

theorem eqs_append (h later : History) (df : Equation) (hd : specEqsOfProjHistory h df) :
    specEqsOfProjHistory (h ++ later) df := by
  obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hd
  exact List.mem_flatMap.mpr ⟨e, List.mem_append_left _ he, hm⟩

/-- A proof checked at the point of use stays valid after appending
future declarations. No later equation is needed by the original proof. -/
theorem Equal.append {h : History} {u : Nat} {Γ : List Expr} {a b T : Expr}
    (proof : Equal h u Γ a b T) (later : History) : Equal (h ++ later) u Γ a b T :=
  TypedDefEq.envMono (env_append h later).lookup (eqs_append h later) proof

@[expose] def Graph.Holds (h : History) (g : Graph) : Prop :=
  ∀ J, some J ∈ g.lines →
    Equal h g.levels (J.scope.map Term.expr) J.left.expr J.right.expr J.type.expr

/-- Target for the number of earlier lines retained alongside the latest graph
between declarations. A citation of a discarded graph is refused. -/
def maxKeptLines : Nat := 1048576

/-- The constants of a history in a table. -/
structure Constants (h : History) where
  table : Std.HashMap Lean.Name ConstInfo
  table_eq : ∀ c, table[c]? = (specEnvOfProjHistory h).lookup c

namespace Constants

variable {h : History}

def empty : Constants [] := ⟨∅, by simp [specEnvOfProjHistory]⟩

/-- The environment of the history, which looks constants up in the table. -/
def env (constants : Constants h) : Env := ⟨fun c => constants.table[c]?, false⟩

theorem env_eq (constants : Constants h) : constants.env = specEnvOfProjHistory h :=
  congrArg (Env.mk · false) (funext constants.table_eq)

theorem mem_iff (constants : Constants h) {c : Lean.Name} :
    c ∈ constants.table ↔ c ∈ (h.flatMap ProjAdmittedEntry.constInfos).map ConstInfo.name := by
  rw [Std.HashMap.mem_iff_isSome_getElem?, constants.table_eq]
  simp only [specEnvOfProjHistory, List.find?_isSome, beq_iff_eq, List.mem_map]

def extend (constants : Constants h) (e : ProjAdmittedEntry)
    (fresh : e.names.Nodup ∧ ∀ c ∈ e.names, c ∉ constants.table) : Constants (h ++ [e]) where
  table := constants.table.insertMany (e.constInfos.map fun ci => (ci.name, ci))
  table_eq c := by
    have split : (specEnvOfProjHistory (h ++ [e])).lookup c =
        ((specEnvOfProjHistory h).lookup c).or (e.constInfos.find? fun ci => ci.name == c) := by
      simp [specEnvOfProjHistory, List.find?_append]
    rw [split, ← constants.table_eq]
    by_cases hc : c ∈ e.names
    · obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hc
      rw [Std.HashMap.getElem?_eq_none (fresh.2 _ hc), Option.none_or]
      have distinct : e.constInfos.Pairwise fun a b => a.name ≠ b.name :=
        List.pairwise_map.mp fresh.1
      rw [Std.HashMap.getElem?_insertMany_list_of_mem (l := e.constInfos.map fun ci => (ci.name, ci))
        (k := ci.name) (k' := ci.name) (v := ci) (by simp)
        (List.pairwise_map.mpr (distinct.imp fun h => by simpa using h))
        (List.mem_map.mpr ⟨ci, hci, rfl⟩)]
      refine (List.find?_eq_some_iff_append.mpr ⟨by simp, ?_⟩).symm
      obtain ⟨l, r, hlr⟩ := List.append_of_mem hci
      refine ⟨l, r, hlr, fun x hx => ?_⟩
      rw [hlr] at distinct
      simpa using (List.pairwise_append.mp distinct).2.2 x hx ci List.mem_cons_self
    · rw [Std.HashMap.getElem?_insertMany_list_of_contains_eq_false (by
        simpa [ProjAdmittedEntry.names, Function.comp_def] using hc)]
      have none : (e.constInfos.find? fun ci => ci.name == c) = none := by
        refine List.find?_eq_none.mpr fun x hx hxc => hc ?_
        exact List.mem_map.mpr ⟨x, hx, by simpa using hxc⟩
      rw [none, Option.or_none]

end Constants

/-- What the reader knows about a history: its records, by position and by name, and what was proved
about it. A proof speaks about its own history: one that declares an operation otherwise has nothing
from it, and neither has a sibling extension. -/
structure Known (h : History) where
  entries : Array ProjAdmittedEntry
  entries_eq : entries.toList = h
  env : Env
  env_eq : env = specEnvOfProjHistory h
  scope : ∀ e ∈ h, entryScoped e = true
  /-- Are the derivations wanted, for a receipt? -/
  receipt : Bool := false
  /-- The literal operations whose defining equations were checked. -/
  laws : List NatLitArith.NatOp := []
  valid : ∀ op ∈ laws, LiteralAdmission.Valid (specEnvOfProjHistory h) (specEqsOfProjHistory h) op :=
    by simp
  /-- The graphs that were read last, by number, with `lines` lines in all. Later ones may cite them.
  The number of the oldest is `first`, and that of the next graph `next`. -/
  graphs : Graphs := {}
  first : Nat := 0
  next : Nat := 0
  lines : Nat := 0
  holds : ∀ (g : Nat) (graph : Graph), graphs[g]? = some graph → graph.Holds h := by simp

namespace Known

variable {h : History}

/-- A history about which nothing is known but its scope. -/
def ofScoped (h : History) (scope : ∀ e ∈ h, entryScoped e = true) : Known h :=
  { entries := h.toArray, entries_eq := rfl, env := specEnvOfProjHistory h, env_eq := rfl, scope }

theorem wellFormed (known : Known h) :
    SpecEnvWF (specEnvOfProjHistory h) (specEqsOfProjHistory h) :=
  wellFormed_of_scoped known.scope

/-- The stored terms are closed. -/
theorem closed (known : Known h) : EnvClosed (specEnvOfProjHistory h) (specEqsOfProjHistory h) where
  type_closed h := (known.wellFormed.constants _ _ h).1
  value_closed h hv := ((known.wellFormed.constants _ _ h).2.2 _ hv).1
  eqn_closed h := let r := known.wellFormed.equations _ h; ⟨r.1, r.2.1, r.2.2.1⟩

theorem lookup (known : Known h) {c : Lean.Name} {ci : ConstInfo}
    (found : known.env.lookup c = some ci) : (specEnvOfProjHistory h).lookup c = some ci :=
  known.env_eq ▸ found

def equationList (known : Known h) : List Equation :=
  known.entries.toList.flatMap ProjAdmittedEntry.equations

theorem equationList_allowed (known : Known h) :
    ∀ df ∈ known.equationList, specEqsOfProjHistory h df := by
  intro df hd
  rw [equationList, known.entries_eq] at hd
  exact hd

def derivation (known : Known h) (d : Unit → ProjDeriv) : Option ProjDeriv :=
  if known.receipt then some (d ()) else none

/-- What was proved stays when an entry is appended. -/
def extend (known : Known h) (e : ProjAdmittedEntry) (scope : entryScoped e = true)
    (constants : Constants (h ++ [e])) : Known (h ++ [e]) where
  entries := known.entries.push e
  entries_eq := by rw [Array.toList_push, known.entries_eq]
  env := constants.env
  env_eq := constants.env_eq
  scope x hx := by
    rcases List.mem_append.mp hx with h | h
    · exact known.scope x h
    · exact List.mem_singleton.mp h ▸ scope
  receipt := known.receipt
  laws := known.laws
  valid op hop := LiteralAdmission.transport (known.valid op hop) (env_append h [e])
    (eqs_append h [e])
  graphs := known.graphs
  first := known.first
  next := known.next
  lines := known.lines
  holds g graph found J line := (known.holds g graph found J line).append [e]

/-- Reclaim old graphs between declarations. Formation, value and
annotation graphs in one packet may cite each other and the same
earlier proofs. Clearing the table between them can break a citation
even when all its premises have already been checked. -/
def retain (known : Known h) (limit : Nat := maxKeptLines) : Known h :=
  -- The next packet may start by citing the most recent graph.
  -- Apply the older-line allowance to its predecessors only.
  let latest := (known.graphs[known.next - 1]?.map (·.lines.size)).getD 0
  let left := known.graphs.forget (limit + latest)
    (known.next - known.first - 1) known.first known.lines
  { known with
    graphs := left.1
    first := left.2.1
    lines := left.2.2
    holds g found get := known.holds g found (Graphs.forget_kept get) }

theorem retain_next (known : Known h) (limit : Nat) :
    (known.retain limit).next = known.next := by simp [retain]

theorem retain_source (known : Known h) {limit g : Nat} {graph : Graph}
    (saved : (known.retain limit).graphs[g]? = some graph) :
    known.graphs[g]? = some graph :=
  Graphs.forget_kept saved

/-- Add one checked graph to the current declaration's packet. -/
def read (known : Known h) (graph : Graph) (holds : graph.Holds h) : Known h :=
  { known with
    graphs := known.graphs.insert known.next graph
    next := known.next + 1
    lines := known.lines + graph.lines.size
    holds := by
      intro g found get
      rw [Std.TreeMap.getElem?_insert] at get
      split at get
      · exact Option.some.inj get ▸ holds
      · exact known.holds g found get }

theorem read_earlier (known : Known h) (graph : Graph) (holds : graph.Holds h)
    {g : Nat} (older : g < known.next) :
    (known.read graph holds).graphs[g]? = known.graphs[g]? := by
  simp only [read, Std.TreeMap.getElem?_insert]
  split
  · rename_i eq
    simp at eq
    omega
  · rfl

theorem read_latest (known : Known h) (graph : Graph) (holds : graph.Holds h) :
    (known.read graph holds).graphs[known.next]? = some graph := by
  simp [read]

/-- An oversized last graph remains available for the next declaration.
The width of the retained prefix may depend on the older graphs. -/
theorem retain_latest (known : Known h) (limit : Nat) (ordered : known.first < known.next) :
    (known.retain limit).graphs[known.next - 1]? = known.graphs[known.next - 1]? :=
  Graphs.forget_after _ _ _ _ _ _ (by omega)

end Known

/-! ## Judgments about shared terms

A step of a graph is read once. Its terms are objects of one table, so what they share is there once
(`SharedTerms`). The steps of the core calculus work on these objects. Projections, literals and
families are read as judgments about trees (`Entry`). -/

attribute [local instance] sameTerm

structure Entry (h : History) (u : Nat) (Γ : List Expr) where
  left : Expr
  right : Expr
  type : Expr
  /-- The derivation, if a receipt is wanted. -/
  deriv : Option ProjDeriv
  valid : Equal h u Γ left right type

variable {h : History} {u : Nat} {Γ : List Expr}

def Entry.expect (d : Entry h u Γ) (a b T : Expr) :
    Option (PLift (Equal h u Γ a b T)) :=
  if ok : d.left = a ∧ d.right = b ∧ d.type = T then
    some ⟨by rw [← ok.1, ← ok.2.1, ← ok.2.2]; exact d.valid⟩
  else none

/-- The terms that a scope lists. -/
abbrev exprs (Γ : List Term) : List Expr := Γ.map Term.expr

/-- Do two scopes list the same terms? The steps of one scope mostly hold one list. -/
@[instance_reducible] def sameExprs (Γ Δ : List Term) : Decidable (exprs Γ = exprs Δ) :=
  if shared : withPtrEq Γ Δ (fun _ => (sameTerms Term.expr Γ Δ).decide) (by rintro rfl; simp) = true then
    isTrue (by simpa [withPtrEq] using shared)
  else isFalse (by simpa [withPtrEq] using shared)

/-- A judgment about objects of the table, in the scope with the entries `Γ`. -/
structure Shared (h : History) (u : Nat) (Γ : List Expr) where
  left : Term
  right : Term
  type : Term
  deriv : Option ProjDeriv
  valid : Equal h u Γ left.expr right.expr type.expr

def Shared.entry (d : Shared h u Γ) : Entry h u Γ :=
  ⟨d.left.expr, d.right.expr, d.type.expr, d.deriv, d.valid⟩

def Shared.expect (d : Shared h u Γ) (a b T : Term) :
    Option (PLift (Equal h u Γ a.expr b.expr T.expr)) :=
  if ok : d.left.expr = a.expr ∧ d.right.expr = b.expr ∧ d.type.expr = T.expr then
    some ⟨by rw [← ok.1, ← ok.2.1, ← ok.2.2]; exact d.valid⟩
  else none

/-- A judgment that says `left ≡ left`. -/
def Shared.reflexive (d : Shared h u Γ) :
    Option (PLift (Equal h u Γ d.left.expr d.left.expr d.type.expr)) := d.expect d.left d.left d.type

/-- The Boolean function of a bitwise operation: `Nat.land`, `Nat.lor` and `Nat.xor` are
`Nat.bitwise` of these. -/
inductive BitOp where
  | land | lor | xor
  deriving DecidableEq

@[expose] def BitOp.fn : BitOp → Bool → Bool → Bool
  | .land => and
  | .lor => or
  | .xor => bne

open Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSemantics
open Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSemantics
open NatLitArith (natE zeroE succC succE litE app2 binTy)

/-- A family, by the operation constant or the helper terms it is about. -/
inductive FamKey where
  | add (c : Lean.Name) | pred (c : Lean.Name) | sub (c : Lean.Name) | mul (c : Lean.Name)
  | pow (c : Lean.Name) | shl (c : Lean.Name) | beq (c : Lean.Name) | ble (c : Lean.Name)
  | cond (e : Expr) | branch (R br : Expr) | eager (e : Expr)
  | div (c : Lean.Name) | mod (c : Lean.Name) | gcd (c : Lean.Name) | log2 (c : Lean.Name)
  | bitwise (c : Lean.Name) | land (c : Lean.Name) | lor (c : Lean.Name) | xor (c : Lean.Name)
  | shr (c : Lean.Name)
  deriving DecidableEq

/-- The family key of a bitwise operation's constant. -/
def BitOp.key : BitOp → Lean.Name → FamKey
  | .land => .land
  | .lor => .lor
  | .xor => .xor

/-- What a receipt needs of a verified family: the families its `mk*` rule cites, in the rule's
order; its auxiliary terms; its variant (`mod`: core 0, wrap 1; `eager`: identity 0,
equality 1); the typing of its constant or own term; and the derivations of the rule's
premises, in the rule's order. -/
structure FamilyCert where
  key : FamKey
  deps : List FamKey := []
  extra : List Expr := []
  variant : Nat := 0
  opTy : Option ProjDeriv
  roles : List (Option ProjDeriv)

/-- A verified family, with the terms it is about and its certificate data. -/
inductive Fam (h : History) : Type where
  | branch (R br : Expr) (cert : FamilyCert)
      (ok : PLift (IsBoolBranchFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h)
        natName `Bool `Bool.true `Bool.false R br))
  | cond (e : Expr) (cert : FamilyCert)
      (ok : PLift (IsBoolCondFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h)
        natName `Bool `Bool.true `Bool.false e))
  | eager (e : Expr) (cert : FamilyCert)
      (ok : PLift (IsNatEagerFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) e))
  | div (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatDivFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | mod (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatModFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | gcd (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatGcdFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | log2 (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatLog2Family (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | bitwise (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatBitwiseFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h)
        `Bool `Bool.true `Bool.false c))
  | bitop (op : BitOp) (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (∀ (U : Nat) (Γ : List LocalDecl) (m n : Nat),
        TypedDefEq true .strictNeverZero (specEnvOfProjHistory h) (specEqsOfProjHistory h) U .safe Γ
          (app2 c (litE m) (litE n)) (litE (Nat.bitwise op.fn m n)) natE))
  | shr (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatShrFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | add (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatAddFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | pred (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatPredFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | sub (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatSubFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | mul (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatMulFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | pow (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatPowFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | shl (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatShlFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h) c))
  | beq (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatBeqFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h)
        c `Bool `Bool.true `Bool.false))
  | ble (c : Lean.Name) (cert : FamilyCert)
      (ok : PLift (IsNatBleFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h)
        c `Bool `Bool.true `Bool.false))

def Fam.cert : Fam h → FamilyCert
  | .branch _ _ c _ | .cond _ c _ | .eager _ c _ | .div _ c _ | .mod _ c _ | .gcd _ c _
  | .log2 _ c _ | .bitwise _ c _ | .bitop _ _ c _ | .shr _ c _ | .add _ c _ | .pred _ c _
  | .sub _ c _ | .mul _ c _ | .pow _ c _ | .shl _ c _ | .beq _ c _ | .ble _ c _ => c

/-- A node is read at a scope, or, if it is a family node, at none. -/
inductive Slot where
  | ctx (Γ : List Term)
  | family

@[expose] def Result (h : History) (u : Nat) : Slot → Type
  | .ctx Γ => Shared h u (exprs Γ)
  | .family => Fam h

/-- An address has one result. It is read again only at a scope with the same entries. -/
def Slot.agrees : (s t : Slot) → Option (PLift (Result h u s = Result h u t))
  | .ctx Γ, .ctx Δ =>
    match sameExprs Γ Δ with
    | isTrue same => some ⟨by rw [Result, Result, same]⟩
    | isFalse _ => none
  | .family, .family => some ⟨rfl⟩
  | _, _ => none

/-- What is known about the history, and the table of the terms. -/
structure Reading (h : History) where
  known : Known h
  table : Table := {}

/-- Reading a graph: its results so far, what is known about the history, and the terms. -/
abbrev Read (h : History) (u : Nat) := ReadGraphWith (Result h u) (Reading h)

@[inline] def getKnown : Read h u (Known h) := return (← getThe (Reading h)).known

/-- Work on the terms. The table is taken out of the state meanwhile, so that it is changed in place. -/
@[inline] def onTable {α : Type} (work : WithTable α) : Read h u α :=
  modifyGetThe (Reading h) fun ⟨known, table⟩ => let (a, table) := work table; (a, ⟨known, table⟩)

/-- A judgment about trees, with the terms of the table. Some of its terms may be among `terms`: then
their trees are not walked. -/
def share (terms : List Term) (e : Entry h u Γ) : Read h u (Shared h u Γ) := onTable do
  let ⟨left, hl⟩ ← internAmong terms e.left
  let ⟨right, hr⟩ ← internAmong (left :: terms) e.right
  let ⟨type, ht⟩ ← internAmong terms e.type
  return ⟨left, right, type, e.deriv, by rw [hl, hr, ht]; exact e.valid⟩

/-- The defining equations of a literal operation hold. They are checked where they are needed
first. -/
def law (op : NatLitArith.NatOp) : Read h u (PLift (LiteralAdmission.Valid
    (specEnvOfProjHistory h) (specEqsOfProjHistory h) op)) := do
  let known ← getKnown
  if kept : op ∈ known.laws then return ⟨known.valid op kept⟩
  if yes : LiteralAdmission.check known.env known.equationList checkerFuel op = true then
    have valid := known.env_eq ▸ LiteralAdmission.checked (known.env_eq ▸ known.closed)
      known.equationList_allowed yes
    modifyThe (Reading h) fun reading => { reading with
      known := { known with laws := op :: known.laws, valid := by simpa using ⟨valid, known.valid⟩ } }
    return ⟨valid⟩
  failure

theorem constant_typed (known : Known h) {c : Lean.Name} {ci : ConstInfo} {ls ms : List VLevel}
    (found : known.env.lookup c = some ci)
    (ok : constAllowed .safe ci ∧ (∀ l ∈ ls, l.WF u) ∧ (∀ l ∈ ms, l.WF u) ∧ ls.length = ci.uvars)
    (same : List.Forall₂ (· ≈ ·) ls ms) :
    Equal h u Γ (.const c ls) (.const c ms) (ci.type.instL ls) :=
  have found := known.lookup found
  .constDF found ok.1 (known.wellFormed.constants c ci found).2.1 ok.2.1 ok.2.2.1 ok.2.2.2 same

/-- The constant `c` without levels. -/
def constant (known : Known h) (u : Nat) (Γ : List Expr) (c : Lean.Name) :
    Option (Entry h u Γ) :=
  match found : known.env.lookup c with
  | none => none
  | some ci =>
    if ok : constAllowed .safe ci ∧ ci.uvars = 0 then
      have typed : Equal h u Γ (.const c []) (.const c []) (ci.type.instL []) :=
        constant_typed known found ⟨ok.1, by simp, by simp, ok.2.symm⟩ .nil
      have stored : ci.type.instL [] = ci.type := Interned.instL_keeps
        (ok.2 ▸ (known.wellFormed.constants c ci (known.lookup found)).2.1) []
      some ⟨.const c [], .const c [], ci.type, known.derivation fun _ => .constDF c 0 ci.type [] [],
        stored ▸ typed⟩
    else none

namespace Controls

def recordWith (e : Expr) : ProjAdmittedEntry :=
  ⟨[], [⟨1, .sort .zero, e, .sort (.succ .zero), false⟩], []⟩

/-- Scope alone checks variables. Admission must justify the equation. -/
theorem scoped_equation : entryScoped (recordWith (.sort .zero)) = true := by decide +kernel

theorem loose_equation : entryScoped (recordWith (.bvar 0)) = false := by decide +kernel

theorem escaping_level : entryScoped (recordWith (.sort (.param 1))) = false := by decide +kernel

end Controls

end Mettapedia.Validation.Lean.ProjectionReplay
