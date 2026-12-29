module

public import Mettapedia.OSLF.Syntax.ProcRequests

/-!
# Computing the free inputs of an open process

Read requests come from the syntax alone. In particular a simultaneous
input discharges the uses of its pattern variables in the body and
leaves requests for its own channels visible.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ProcMigration

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene


def nameUses : Name → List Request
  | .var x => [(.channel,x)]
  | _ => []

mutual
def valueUses : Data → List Request
  | .var x => [(.datum,x)]
  | .atom _ => []
  | .name n => nameUses n
  | .tuple ds => valuesUses ds
termination_by structural d => d

def valuesUses : List Data → List Request
  | [] => []
  | d :: ds => valueUses d ++ valuesUses ds
termination_by structural ds => ds
end

def channelUses : List JoinClause → List Request
  | [] => []
  | c :: cs => nameUses c.channel ++ channelUses cs

def inputUses (cs : List JoinClause) (body : List Request) : List Request :=
  channelUses cs ++ external (joinClausesVars cs) body

mutual
def uses : Proc → List Request
  | .nil => []
  | .par ps => usesList ps
  | .send n d => nameUses n ++ valueUses d
  | .recv n q p | .contract n q p => inputUses [⟨n,q⟩] (uses p)
  | .join cs p | .pjoin cs p => inputUses cs (uses p)
  | .join2 n q m r p | .pjoin2 n q m r p => inputUses [⟨n,q⟩,⟨m,r⟩] (uses p)
  | .quote p => (uses p).map freeze
  | .drop p => uses p
  | .fresh x p => external [x] (uses p)
termination_by structural p => p

def usesList : List Proc → List Request
  | [] => []
  | p :: ps => uses p ++ usesList ps
termination_by structural ps => ps
end

variable {Γ : Ctx psig}

theorem reads_name (n : Name) : Reads (Γ := Γ) (nameUses n) (fun v => v.active.name n) := by
  cases n with
  | var x => exact Reads.one (.channel,x)
  | free n => exact Reads.fixed (some (.op (.freeN n) .nil : N Γ))
  | fresh x => exact Reads.fixed (some (.op (.freshN x) .nil : N Γ))

mutual
theorem reads_value : ∀ d : Data, Reads (Γ := Γ) (valueUses d) (fun v => v.active.value d)
  | .atom a => Reads.fixed (some (.op (.atomD a) .nil : D Γ))
  | .var x => Reads.one (.datum,x)
  | .name n => (reads_name n).map nameD
  | .tuple ds => (reads_values ds).map tuple
termination_by structural d => d

theorem reads_values : ∀ ds : List Data, Reads (Γ := Γ) (valuesUses ds) (fun v => v.active.values ds)
  | [] => Reads.fixed (some [])
  | d :: ds => (reads_value d).pair (reads_values ds) (fun x xs => some (x :: xs))
termination_by structural ds => ds
end

theorem reads_channels (cs : List JoinClause) :
    Reads (Γ := Γ) (channelUses cs) (fun v => v.active.channels cs) := by
  induction cs with
  | nil => exact Reads.fixed (some [])
  | cons c cs ih => exact (reads_name c.channel).pair ih (fun x xs => some (x :: xs))

theorem reads_input (kind : InputKind) (cs : List JoinClause) (p : Proc)
    (ih : Reads (Γ := locals (joinClausesVars cs).length Γ) (uses p) (fun v => v.process p)) :
    Reads (Γ := Γ) (inputUses cs (uses p))
      (fun v => v.input kind cs ((v.under (joinClausesVars cs)).process p)) :=
  (reads_channels cs).pair (ih.under (joinClausesVars cs))
    (fun ns b => buildInput kind (testsOf cs) (prepareInput b ns))

mutual
theorem reads_process : ∀ {Γ} (p : Proc), Reads (Γ := Γ) (uses p) (fun v => v.process p)
  | Γ,.nil => Reads.fixed (some (.op .nil .nil : P Γ))
  | _,.par ps => (reads_processes ps).map parallel
  | _,.send n d => (reads_name n).pair (reads_value d) (fun c x => some (output c x))
  | _,.recv n q p => reads_input .recv [⟨n,q⟩] p (reads_process p)
  | _,.contract n q p => reads_input .contract [⟨n,q⟩] p (reads_process p)
  | _,.join cs p => reads_input .join cs p (reads_process p)
  | _,.pjoin cs p => reads_input .pjoin cs p (reads_process p)
  | _,.join2 n q m r p => reads_input .join2 [⟨n,q⟩,⟨m,r⟩] p (reads_process p)
  | _,.pjoin2 n q m r p => reads_input .pjoin2 [⟨n,q⟩,⟨m,r⟩] p (reads_process p)
  | _,.quote p => (reads_process p).seal.map quotation
  | _,.drop p => by
    by_cases h : isQuote p = true
    · simp only [Scope.process,uses,ite_eq_left h]
      exact (reads_process p).map dropped
    · simp only [Scope.process,uses,ite_eq_right h]
      exact Reads.fail _
  | Γ,.fresh x p =>
    ((reads_process (Γ := PSrt.dat :: Γ) p).under (Γ := Γ) [x]).map restrict
termination_by structural _ p => p

theorem reads_processes : ∀ {Γ} (ps : List Proc),
    Reads (Γ := Γ) (usesList ps) (fun v => v.processes ps)
  | _,[] => Reads.fixed (some [])
  | _,p :: ps => (reads_process p).pair (reads_processes ps) (fun x xs => some (x :: xs))
termination_by structural _ ps => ps
end

end Mettapedia.OSLF.Binding.ProcMigration
