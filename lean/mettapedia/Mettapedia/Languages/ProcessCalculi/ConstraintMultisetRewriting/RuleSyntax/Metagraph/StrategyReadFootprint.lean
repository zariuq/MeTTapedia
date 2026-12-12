module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveFiringPolicy
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckInterchange
public import Mettapedia.Machines.ReadOnlyQueryExpansion
public import Mettapedia.Machines.ReadOnlyQuery.RecordedReplay

/-! # The shape of an ancestor is not the value of the ancestor
An authorized replacement strictly below a node preserves its tag and
arity, but need not preserve its value. Missing addresses are observations
too. The key describes the observation, not a required storage path. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StrategyReads
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open KolmogorovComplexity (BinString)
open Publication
open Mettapedia.Machines.ReadOnlyQuery

inductive Head where
  | leaf
  | node (tag : BinString) (arity : Nat)
  deriving DecidableEq, Repr

def shape : Tree → Head
  | .leaf _ => .leaf
  | .node tag xs => .node tag xs.length

inductive Field where | shape | value
  deriving DecidableEq, Repr

local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq
inductive Datum where | shape (h : Head) | value (t : Tree)
  deriving DecidableEq

def observe (field : Field) (v : Option Tree) : Option Datum :=
  v.map (fun t => match field with | .shape => .shape (shape t) | .value => .value t)

abbrev Key (O : Type) := Address O × Field
abbrev Q (O A : Type) := Mettapedia.Machines.ReadOnlyQuery.Program (Key O) (Option Datum) A
variable {O A : Type} [DecidableEq O]

def store (s : Store O) (k : Key O) := observe k.2 (s.read k.1)

def below : Path → Path → Bool
  | [],_::_ => true
  | i::ps,j::qs => i == j && below ps qs
  | _,_ => false

def independent (k : Key O) (w : Write O) : Bool :=
  separated w.address k.1 || (match w,k.2 with
    | .put loc _,.shape => decide (loc.1 = k.1.1) && below k.1.2 loc.2
    | _,_ => false)

private theorem edit_below {s t v : Tree} {p : Path} (ed : Edit s p v t) (q : Path) (sub : below q p = true) :
    (part? t q).map shape = (part? s q).map shape := by
  induction ed generalizing q with
  | root => cases q <;> cases sub
  | @child tag xs j js x y z atJ _ ih =>
    cases q with
    | nil => simp [part?,shape]
    | cons i qs =>
      have eq : i = j := beq_iff_eq.mp (Bool.and_eq_true_iff.mp sub).1
      subst j
      have tails : below qs js = true := by simpa [below] using sub
      have inside := (List.getElem?_eq_some_iff.mp atJ).1
      have at_ : xs[i] = x := (List.getElem?_eq_some_iff.mp atJ).2
      simpa [part?,List.getElem?_set,inside,at_] using ih qs tails

theorem read_one_stable {s t : Store O} {w : Write O} (yes : One s w t) (k : Key O)
    (apart : independent k w = true) : store t k = store s k := by
  rcases Bool.or_eq_true_iff.mp apart with sep | shallow
  · simp [store,read_one yes k.1 sep]
  · rcases k with ⟨⟨o,q⟩,field⟩
    cases yes with
    | erase | insert => cases shallow
    | @put i p v z live ed =>
      cases field with
      | value => cases shallow
      | shape =>
        obtain ⟨eq,sub⟩ := Bool.and_eq_true_iff.mp shallow
        obtain rfl : i=o := of_decide_eq_true eq
        have h := congrArg (Option.map Datum.shape) (edit_below ed q sub)
        simpa [store,observe,Store.read,live,Option.map_map,Function.comp_def] using h

theorem read_batch_stable {s t : Store O} {ws can} (batch : Batch can s ws t) (k : Key O)
    (apart : ∀ w ∈ ws, independent k w = true) : store t k = store s k := by
  induction batch with
  | nil => rfl
  | cons _ step _ ih => exact (ih (fun w h => apart w (List.mem_cons_of_mem _ h))).trans
                            (read_one_stable step k (apart _ List.mem_cons_self))

def unaffected (reads : Reads (Key O) (Option Datum)) (writes : List (Write O)) : Bool :=
  reads.all (fun r => writes.all (independent r.1))

theorem query_stable {s t : Store O} {ws can} (batch : Batch can s ws t) (query : Q O A)
    (clean : unaffected (run (store s) query).reads ws = true) :
    run (store t) query = run (store s) query := by
  apply run_eq_of_agrees
  intro r member
  have stable := read_batch_stable batch r.1 (List.all_eq_true.mp (List.all_eq_true.mp clean r member))
  exact stable.trans (run_agrees _ _ r member)

/-- Check only potentially affected entries against the new store.
This is sound for an observed word from the old store, not an
authentication mechanism for arbitrary reports. -/
def validate (s : Store O) (rs : Reads (Key O) (Option Datum)) (ws : List (Write O)) : Bool :=
  rs.all fun r => ws.all (independent r.1) || decide (store s r.1 = r.2)

theorem validate_iff {s t : Store O} {can ws} (batch : Batch can s ws t)
    (rs : Reads (Key O) (Option Datum)) (source : Agrees (store s) rs) :
    validate t rs ws = true ↔ Agrees (store t) rs := by
  simp only [validate,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · intro test r mem
    rcases test r mem with away | equal
    · exact (read_batch_stable batch r.1 away).trans (source r mem)
    · exact equal
  · intro h r mem; exact .inr (h r mem)

theorem part_append (t : Tree) (p q : Path) :
    part? t (p++q) = (part? t p).bind (fun v => part? v q) := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    cases t with
    | leaf => rfl
    | node tag xs => cases h : xs[i]? <;> simp [part?,h,ih]

theorem local_read {s : Store O} {a : Address O} {t : Tree} (hit : s.read a = some t) (q : Path) :
    s.read (a.1,a.2++q) = part? t q := by
  unfold Store.read at hit ⊢
  split at hit
  · rename_i live
    simp [live,part_append,hit]
  · cases hit

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StrategyReads

