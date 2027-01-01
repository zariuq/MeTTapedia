module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWork
public import Mettapedia.Languages.MeTTa.SpaceTheory.ModuleNoninterference

/-!
# Dynamic calls in the nondeterministic equational language

An indexed reading of the existing module semantics. A variable in
function position can call every head supplied to it, including a
computed head. Each occurrence of each operator answer is paired with
every argument tuple. Named clauses and headless patterns are merged
in source order before matching. The semantics of built-in operations
can depend on the same live theory through further reads.

The depth bound yields an approximation, including multiplicity. Zero
depth does not assert exhaustion. Equality at every depth gives equality
of derivability and of finite or infinite multiplicities.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.Reachable.Calls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Machines.ReadOnlyQuery (run bind map flatTraverse run_bind run_map run_flatTraverse)
open ModuleNoninterference (Code Program Operations)

/-- A declaration with no literal head is never thrown away by the
dispatch index. Decoding the selected occurrences gives exactly the
subprogram identified by the original `forCall`. -/
theorem decode (closed : String → Bool) (p : List Atom) (c : Atom) :
    Program.read closed (p.filter (Bucket.definitions (Atoms.literalHead c)).accepts) =
      (Program.read closed p).forCall c := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    rw [Program.read, List.filter_cons]
    cases dec : Atoms.definition? a with
    | none =>
      simpa [Program.read,Program.forCall,Bucket.accepts,dec] using ih
    | some e =>
      obtain ⟨l,r⟩ := e
      by_cases head : Atoms.literalHead l = none ∨ Atoms.literalHead l = Atoms.literalHead c
      · simp [Program.read, Program.forCall, Bucket.accepts,dec,head,
          ModuleNoninterference.Equation.defines] at ih ⊢
        exact ih
      · simp [Program.read, Program.forCall, Bucket.accepts,dec,head,
          ModuleNoninterference.Equation.defines] at ih ⊢
        exact ih

abbrev Ask := Atom → Query (List Atom)
abbrev Primitive := Atom → Query (Option (List Atom))

variable (ask : Ask) (σ : Subst)

mutual
def body : Code → Query (List Atom)
  | .var x => .pure [(σ.lookup x).getD (.var x)]
  | .grounded v => .pure [.grounded v]
  | .quote t => .pure [applySubst σ t]
  | .name shut s => if shut then .pure [.symbol s] else ask (.symbol s)
  | .call shut s as => bind (args as) fun ts =>
      let calls := ts.map (fun xs => Atom.expression (.symbol s :: xs))
      if shut then .pure calls else flatTraverse calls ask
  | .apply op as => bind (body op) fun fs =>
      flatTraverse fs fun f => bind (args as) fun ts =>
        flatTraverse ts fun vs => ask (.expression (f::vs))

def args : List Code → Query (List (List Atom))
  | [] => .pure [[]]
  | x::xs => bind (body x) fun vs => flatTraverse vs fun v => map (List.map (v::·)) (args xs)
end

variable (p : List Atom)

def resolved (c : Atom) := (run (Reachable.read p) (ask c)).answer

mutual
theorem body_exact : ∀ e,
    (run (Reachable.read p) (body ask σ e)).answer = e.eval (resolved ask p) σ
  | .var _ | .grounded _ | .quote _ => rfl
  | .name b s => by cases b <;> rfl
  | .call b s as => by
    rw [body,run_bind]
    simp only [args_exact,Code.eval]
    cases b
    · exact run_flatTraverse _ _ _
    · rfl
  | .apply op as => by
    simp only [body,run_bind,body_exact op,run_flatTraverse,args_exact as,Code.eval]
    rfl

theorem args_exact : ∀ es,
    (run (Reachable.read p) (args ask σ es)).answer = Code.evalAll (resolved ask p) σ es
  | [] => rfl
  | x::xs => by simp only [args,run_bind,run_flatTraverse,run_map,
      body_exact x,args_exact xs,Code.evalAll]
end

def posting (c : Atom) : Request := .rows (.definitions (Atoms.literalHead c))

variable (closed : String → Bool) (op : Primitive)

/-- Reads on an unsuccessful resolution are retained, even when
the unrecognized call is returned as data. -/
def call : Nat → Ask
  | 0, _ => .pure []
  | n+1, c => bind (op c) fun
    | some results => .pure results
    | none => .read (posting c) fun
      | .rows rows =>
        match (Program.read closed rows).uses c with
        | [] => .pure [c]
        | r::rs => flatTraverse (r::rs) fun u => body (call n) u.1 u.2
      | .classOf _ => .pure []

def operations : Operations := fun c => (run (Reachable.read p) (op c)).answer

theorem call_exact (n : Nat) :
    resolved (call closed op n) p = (Program.read closed p).answers (operations p op) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext c
    rw [resolved,call,run_bind,Program.answers]
    change (run (Reachable.read p) (match operations p op c with
        | some results => .pure results
        | none => _)).answer = _
    cases operations p op c with
    | some => rfl
    | none =>
      simp only [run,posting,Reachable.read,decode,Program.uses_forCall]
      cases (Program.read closed p).uses c with
      | nil => rfl
      | cons u us =>
        rw [run_flatTraverse]
        exact List.flatMap_congr fun v _ => (body_exact _ v.1 p v.2).trans (by rw [ih])

def reaches (c : Atom) (key : Request) :=
  ∃ n v, (key,v) ∈ (run (Reachable.read p) (call closed op n c)).reads

def Avoids (a : List Atom) (c : Atom) :=
  ∀ key, reaches p closed op c key → Outside p a key

variable {p closed op} {a : List Atom} {c : Atom}

theorem Avoids.same (no : Avoids p closed op a c) (n : Nat) :
    (Program.read closed (p++a)).answers (operations (p++a) op) n c =
      (Program.read closed p).answers (operations p op) n c ∧
    charge (call closed op n c) (p++a) indexedPrice =
      charge (call closed op n c) p indexedPrice := by
  have avoided : Unreached p a (call closed op n c) := by
    rintro ⟨key,value⟩ atRead
    exact no key ⟨n,value,atRead⟩
  rw [← call_exact,← call_exact]
  exact answer_and_work _ _ _ avoided indexedPrice

theorem Avoids.bag (no : Avoids p closed op a c) (v : Atom) :
    let before := Program.read closed p
    let now := Program.read closed (p++a)
    (now.Answers (operations (p++a) op) c v ↔ before.Answers (operations p op) c v) ∧
    now.multiplicity (operations (p++a) op) c v = before.multiplicity (operations p op) c v := by
  have same (n : Nat) := (no.same n).1
  simp only [Program.answers_iff,Program.multiplicity,same,and_self]

end Mettapedia.Languages.MeTTa.SpaceTheory.Reachable.Calls
