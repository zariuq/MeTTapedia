module

public import Mettapedia.Machines.TIsa.Places.Counted

/-!
# From instruction choices to a program on physical places

A derivation makes a choice at each occurrence. Two uses of one
subtree have independent premises for placement, even in a single
sequence. Only a primitive instruction requires a local execution
law. The rules for control give the rest of the simulation.

The three edges after a statement describe normal flow, an escape
from the current paid loop, and a return from the invocation. In a
closed program normal flow and escape both end the computation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution FundedLoop Extended


variable {P F E : Type}

/-- An assembly of instructions, selected at their actual uses. -/
inductive Emits (ops : E → Block) (r : Edge P F) :
    Form E → Edge P F → Edge P F → Edge P F → RegionCode P F → Prop
  | skip {a c} : Emits ops r .skip a a c (append pass)
  | word {a b c u} (i : Instr)
      (step : Runs a b r (.ofStmt (.instruction i)) u) :
      Emits ops r (.instruction i.toStore) a b c (append u)
  | immediate {a b c u op dst src k}
      (step : Runs a b r (.immediate op dst src k) u) :
      Emits ops r (Extended.literal op dst src k) a b c (append u)
  | target {a b c u op} (step : Runs a b r (ops op) u) :
      Emits ops r (extra (.target op)) a b c (append u)
  | fund {a c} (units : BitVec 32) (ret : Supplies a r) :
      Emits ops r (.fund units) a a c (append (debitAt units))
  | ret {a b c src} (tag : ExitStatus) (available : src ∈ a.live) (ret : Supplies a r) :
      Emits ops r (.ret tag src) a b c (append (result tag (a.layout src)))
  | leave {a b} : Emits ops r (extra .leave) a b a (fun _ => pass)
  | seq {a b c d x y u v}
      (left : Emits ops r x a b b u) (right : Emits ops r y b c d v) :
      Emits ops r (.seq x y) a c d (fun k => append (u pass) (v k))
  | branch {a b c x y u v test}
      (haveTest : test ∈ a.live) (ret : Supplies a r)
      (left : Emits ops r x a b c u) (right : Emits ops r y a b c v) :
      Emits ops r (.branch test x y) a b c (fun k => choose (a.layout test) (u k) (v k))
  | counted {a b c x u i n cap start put}
      (body : Emits ops r x b b b u)
      (bound : n ∈ a.live) (idx : i ∈ b.live)
      (init : Sets a b i start) (write : Sets b b i put)
      (before : Supplies a r) (inside : Supplies b r) :
      Emits ops r (.counted i n cap x) a b c
        (append (Places.counted (a.layout n) cap start (b.layout i) none put (u pass)))
  | early {a b c x u i n g cap start put}
      (body : Emits ops r x b b b u)
      (bound : n ∈ a.live) (idx : i ∈ b.live) (flag : g ∈ b.live)
      (init : Sets a b i start) (write : Sets b b i put)
      (before : Supplies a r) (inside : Supplies b r) :
      Emits ops r (.early i n g cap x) a b c
        (append (Places.counted (a.layout n) cap start (b.layout i) (some (b.layout g)) put (u pass)))
  | funded {a b c x y u v} (price : Funding.Grade)
      (body : Emits ops r x a a b u) (pause : Emits ops r y a b b v) :
      Emits ops r (Extended.funded price x y) a b c (append (Places.funded price u (v pass)))
  | before {a b c d x u move} (h : Emits ops r x b c d u) (align : Aligns a b move) :
      Emits ops r x a c d (fun k => transfer move (u k))
  | after {a b c d x u move} (h : Emits ops r x a b d u) (align : Aligns b c move) :
      Emits ops r x a c d (fun k => u (transfer move k))

namespace Emits

variable {ops : E → Block} {a b c r : Edge P F} {x : Form E} {t : RegionCode P F}

/-- The back edge can be any later computation expecting the words
established at the end of the body. -/
theorem compositional (h : Emits ops r x a b c t) :
    Connects a b c r (meaning ops x) t := by
  induction h with
  | skip =>
    rw [meaning]
    exact Runs.skip.atom
  | word i step =>
    rw [show Statement.instruction (i.toStore (Effect := Extra E)) =
      (Stmt.instruction i).toStore from rfl, Extended.ordinary]
    exact step.atom
  | immediate step =>
    simp only [Extended.literal, extra, meaning, Instruction.view]
    exact step.atom
  | target step =>
    simp only [extra, meaning, Instruction.view]
    exact step.atom
  | fund u ret =>
    rw [meaning]
    exact (Runs.fund u ret).atom
  | ret tag available ret =>
    rw [meaning]
    exact (Runs.ret tag available ret).atom
  | leave =>
    simp only [extra, meaning, Instruction.view]
    exact Connects.leave
  | seq _ _ i j =>
    rw [meaning]
    exact i.seq j
  | branch test ret _ _ i j =>
    rw [meaning]
    exact Connects.branch test ret i j
  | counted _ bound idx init write before inside i =>
    rw [meaning]
    exact (i.close.counted _ bound idx (fun _ h => by cases h) init write before inside).atom
  | early _ bound idx flag init write before inside i =>
    rw [meaning]
    exact (i.close.counted _ bound idx
      (fun z hz => by cases hz; exact flag) init write before inside).atom
  | funded price _ _ i j =>
    simp only [Extended.funded, extra, meaning, Instruction.view]
    exact (Runs.funded price i j.close).atom
  | before _ move i => exact i.first move
  | after _ move i => exact i.last move

theorem program (h : Emits ops r x a b b t) {s m} (ready : Fits a s m) :
    Matches b r ((meaning ops x).close.run s) (t pass m) :=
  h.compositional.close ready

theorem ordinary {term : Stmt} (h : Emits ops r term.toStore a b b t)
    {s m} (ready : Fits a s m) :
    Matches b r (execute s term) (t pass m) := by
  rw [← Extended.conserves ops]
  exact h.program ready

end Emits

end Mettapedia.Machines.TIsa.Places
