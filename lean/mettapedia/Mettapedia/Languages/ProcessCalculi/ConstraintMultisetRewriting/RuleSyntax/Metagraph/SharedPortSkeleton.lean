module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointPartRequests

/-! # Finite shared observations of constructor ports
An address is an occurrence and a path, not a physical node identity.
Every demanded edge must be a child of the *same* parent value at that
address. A common prefix need not be guessed separately for each query. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.SharedPortSkeleton
open Mettapedia.Logic.LP PrincipalPart JointPartRequests
variable {σ : LPSignature} {O : Type}

abbrev Addr (O : Type) := O × List Nat
abbrev Edge (O : Type) := Addr O × Nat
def child (a : Addr O) (i : Nat) : Addr O := (a.1,a.2 ++ [i])

def demands (a : Addr O) : List Nat → List (Edge O)
  | [] => []
  | i::p => (a,i) :: demands (child a i) p

def edges (qs : List (Request σ O)) := qs.flatMap fun q => demands (q.occurrence,[]) q.path

def atPort (t : Term σ) (i : Nat) : Option (Term σ) :=
  match t with
  | .app f args => if h : i < σ.functionArity f then some (args ⟨i,h⟩) else none
  | _ => none

def walk (t : Term σ) : List Nat → Option (Term σ)
  | [] => some t
  | i::p => (atPort t i).bind (fun s => walk s p)

theorem walk_hit (t : Term σ) (p : List Nat) (u : Term σ) :
    walk t p = some u ↔ follow t p = .hit u := by
  induction p generalizing t with
  | nil => simp [walk,follow]
  | cons i p ih =>
    cases t with
    | const | var => simp [walk,atPort,follow]
    | app f args =>
      by_cases h : i < σ.functionArity f <;> simp [walk,atPort,follow,h,ih]

theorem walk_append (t : Term σ) (p s : List Nat) :
    walk t (p++s) = (walk t p).bind (fun v => walk v s) := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    simp only [List.cons_append,walk]; cases atPort t i <;> simp [ih]

def lookup (w : World σ O) (δ : Subst σ) (a : Addr O) :=
  (w a.1).bind (fun t => walk (δ.applyTerm t) a.2)

theorem lookup_child (w : World σ O) (δ : Subst σ) (a : Addr O) (i : Nat) :
    lookup w δ (child a i) = (lookup w δ a).bind (fun t => atPort t i) := by
  simp only [lookup,child]; cases w a.1 with
  | none => rfl
  | some t =>
    simp only [Option.bind_some,walk_append]
    cases walk (δ.applyTerm t) a.2 with
    | none => rfl
    | some u => simp [walk]

/-- Every requested port has a witness when its entire path succeeds. -/
theorem traversed (w : World σ O) (δ : Subst σ) (a : Addr O) (p : List Nat)
    {t u : Term σ} (start : lookup w δ a = some t) (hit : walk t p = some u)
    {e : Edge O} (need : e ∈ demands a p) :
    ∃ f args, lookup w δ e.1 = some (.app f args) ∧ e.2 < σ.functionArity f := by
  induction p generalizing a t with
  | nil => simp [demands] at need
  | cons i p ih =>
    obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp hit
    rcases List.mem_cons.mp need with rfl | later
    · cases t with
      | const | var => simp [atPort] at hv
      | app f args =>
        refine ⟨f,args,start,?_⟩
        by_contra no
        simp [atPort,no] at hv
    · exact ih (child a i) (by rw [lookup_child,start]; exact hv) rest later

/-- A valuation of address names is a witness on selected paths only.
Nothing requires building trees for other occurrences or positions. -/
theorem read_path (value : Addr O → Term σ) (a : Addr O) (p : List Nat)
    (connected : ∀ e ∈ demands a p, atPort (value e.1) e.2 = some (value (child e.1 e.2))) :
    walk (value a) p = some (value (a.1,a.2++p)) := by
  induction p generalizing a with
  | nil => simp [walk]
  | cons i p ih =>
    have step := connected (a,i) (.head _)
    have tail := ih (child a i) (fun e h => connected e (.tail _ h))
    rw [walk,step,Option.bind_some]; simpa [child,List.append_assoc] using tail

theorem parent_lookup (w : World σ O) (δ : Subst σ) (value : Addr O → Term σ)
    (a : Addr O) (p : List Nat) (start : lookup w δ a = some (value a))
    (connected : ∀ e ∈ demands a p, atPort (value e.1) e.2 = some (value (child e.1 e.2)))
    {e : Edge O} (need : e ∈ demands a p) : lookup w δ e.1 = some (value e.1) := by
  induction p generalizing a with
  | nil => simp [demands] at need
  | cons i p ih =>
    rcases List.mem_cons.mp need with rfl | later
    · exact start
    · apply ih (child a i) _ (fun n m => connected n (.tail _ m)) later
      rw [lookup_child,start,Option.bind_some]; exact connected _ (.head _)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.SharedPortSkeleton
