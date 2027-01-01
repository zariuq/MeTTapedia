module

public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Handoff
public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Single
public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Declarations
public import Mettapedia.Machines.TIsa.EquationCompiler.CheckedWords

/-!
# Controls for changes of function

The tail-only example alternates between two functions. The second
example has two distinct lexical binders at the identical source path,
and reaches a return with both binders live. The handoff example
has already entered a different function and changed arity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

namespace Examples

open Stack (Env)

abbrev two : Signature Bool :=
  ⟨false,[false,true],by intro f;cases f <;> simp,by decide,fun _ => 1⟩

def parity (f : Bool) : Code two 1 :=
  .choose (.var 0) (· == 0) (.answer (.num (if f then 0 else 1)))
    (.again ⟨!f,fun _ => .pair (Checked.machine .minus) (.var 0) (.num 1)⟩)

def evenOdd : Family two := parity

def alternation : Table evenOdd :=
  ⟨[.start true],by decide,by
    intro k hit ne
    simp [controlPoints,two,points,evenOdd,parity,Stack.sites] at hit
    rcases hit with rfl|rfl
    · contradiction
    · exact List.mem_cons_self⟩

theorem tail (f : Bool) : Stack.demand (evenOdd f) = 0 := rfl

def read {n : Nat} : Stack.Event n → Option Word
  | .answer v => some v
  | _ => none

def args (w : Word) : Stack.Env 1 := fun _ => w

theorem across_zero :
    read (run alternation 0 [1,2,1] ⟨false,args 3⟩ (fun _ => 20) (fun _ => 91)) = some 0 ∧
    read (run alternation 0 [0,1,1,3] ⟨false,args 4⟩ (fun _ => 31) (fun _ => 0)) = some 1 := by
  decide +kernel

/-- Two waiting sites at the same path must have different labels. -/
def nesting : Family two := fun f =>
  .wait (if f then .choose (.var (0 : Fin 1)) (· == 3) (.answer (.num 4))
      (.again ⟨true,fun _ => .num 3⟩)
    else .again ⟨true,fun _ => .var (0 : Fin 1)⟩)
    (.answer (.pair (Checked.machine .plus) (.var (0 : Fin 2)) (.var (1 : Fin 2))))

def both : Table nesting :=
  ⟨[.resume true [],.start true,.resume false []],by decide,by
    intro k hit ne
    simp [controlPoints,two,points,nesting,Stack.sites] at hit
    simp at ne
    rcases hit with rfl|rfl|rfl|rfl <;> simp_all⟩

theorem same_path : both.word (.resume true []) ≠ both.word (.resume false []) :=
  same_path_two_owners both (by decide) (by decide) (by decide)

theorem final_sum :
    read (run both 4 [1,1,2] ⟨false,args 3⟩ (fun _ => 77) (fun _ => 99)) = some 10 := by
  decide +kernel

abbrev mixed : Signature Bool :=
  ⟨false,[false,true],by intro f;cases f <;> simp,by decide,fun f => if f then 2 else 1⟩

def different : Family mixed
  | false => .again ⟨true,fun i => if i.val = 0 then .var (0 : Fin 1) else .num 9⟩
  | true => .other

def pass : Table different :=
  ⟨[.start true],by decide,by
    intro k hit ne
    simp [controlPoints,mixed,points,different,Stack.sites] at hit
    rcases hit with rfl|rfl
    · contradiction
    · exact List.mem_cons_self⟩

def displayed (c : Call mixed) := (c.name,(List.finRange _).map c.args)

def beforeFailure (w : Word) : Option (Bool × List Word) :=
  let c : Call mixed := ⟨false,args w⟩
  match run pass 0 [1] c (fun _ => 741) (fun _ => 0) with
  | .next z => some (displayed (recover pass c z))
  | _ => none

theorem changed_arity : beforeFailure 7 = some (true,[7,9]) := by decide +kernel

def missing : Scope.Program Empty :=
  .new (.new (.define (some none) ⟨1,.answer (.var 0)⟩ (.main (some none))))

def duplicate : Scope.Program Empty :=
  .new (.define none ⟨1,.answer (.var 0)⟩ (.define none ⟨1,.other⟩ (.main none)))

def forward : Scope.Program Empty :=
  .new (.new (.define (some none) ⟨1,.again ⟨some none,[.var 0]⟩⟩
    (.define none ⟨1,.answer (.var 0)⟩ (.main (some none)))))

theorem names_checked :
    Scope.check forward [] = true ∧ Scope.check missing [] = false ∧
      Scope.check duplicate [] = false := by decide +kernel

theorem wrong_arity :
    let dead : Source Bool 1 := .choose (.num 0) (· == 0) (.answer (.num 7))
      (.again ⟨some true,[.var 0]⟩)
    (link mixed false dead).isSome = false := by decide +kernel

end Examples

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
