module

public import Mettapedia.Machines.TIsa.Funded.SpanLayout
public import Mettapedia.Machines.TIsa.Funded.Correspondence

/-!
# Controls for source attribution

The same object occurs twice. An address or a syntax value alone
cannot determine which path to record. Good intervals and compatible
instruction families do not rule out swapping two identical sources.
The path must be carried during composition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Origins.Controls

open SourceSyntax Regions Extended ProgramCapture

abbrev Code := Form WordOperation

def repeated : Code := literal (.plain .bxor .u64) 1 1 7

def shared : Site := ⟨.seq repeated (.seq repeated (.ret .completed 1)),false⟩

theorem no_inverse :
    ¬ ∃ lookup : Code → List ℕ,
      ∀ p x, atPath shared.code p = some x → lookup x = p := by
  rintro ⟨f,inverse⟩
  have a := inverse [0] repeated rfl
  have b := inverse [1,0] repeated rfl
  cases a.symm.trans b

def fragment (r : List ℕ) : List Span :=
  [⟨0,4,"BIN-IMM",some [0]⟩,⟨4,4,"BIN-IMM",some r⟩,⟨8,3,"RETURN",some [1,1]⟩]

theorem duplicate_control :
    valid shared 0 11 (fragment [1,0]) = true ∧
    valid shared 0 11 (fragment [1]) = false ∧
    valid shared 0 11 (fragment [0]) = true := by decide

def write : Code := extra (.target (.inr ⟨.word32,0,1,-4,1024⟩))

def quotient : Code := extra (.target (.inl ⟨.quotient .u64,1,1,.immediate 7⟩))

def branch : Code := .branch 2 (.ret .completed 1) quotient

def bothArms : Site := ⟨funded single branch branch,false⟩

/-- Pause first, with the exit of the body deferred to the end. -/
def pieces (latch : List ℕ) : List Span :=
  [⟨0,2,"FUNDED-LOOP-ENTRY",some []⟩,
   ⟨2,3,"IF-EXIT",some [1]⟩,⟨5,3,"BIN-DIVIDE",some [1,2]⟩,
   ⟨8,2,"RETURN",some [1,1]⟩,⟨10,1,"FUNDED-LOOP-TOP",some []⟩,
   ⟨11,2,"IF-FLAGS-EXIT",some [0]⟩,⟨13,3,"BIN-DIVIDE",some [0,2]⟩,
   ⟨16,2,"FUNDED-LOOP-LATCH",some latch⟩,⟨18,3,"RETURN",some [0,1]⟩]

theorem tail_matters :
    valid bothArms 0 21 (pieces [0]) = true ∧
    valid bothArms 0 21 (pieces [1]) = false ∧
    valid bothArms 0 22 (pieces [0]) = false := by decide

theorem no_skips :
    valid shared 0 4 [⟨1,3,"BIN-IMM",some [0]⟩] = false ∧
    valid shared 0 4 [⟨0,0,"BIN-IMM",some [0]⟩,⟨0,4,"BIN-IMM",some [1,0]⟩] = false ∧
    valid shared 0 4 [⟨0,3,"BIN-IMM",some [0]⟩,⟨2,2,"BIN-IMM",some [1,0]⟩] = false := by decide

theorem store_label :
    valid ⟨write,false⟩ 0 4 [⟨0,4,"STORE-DIRECT",some []⟩] = true ∧
    valid ⟨write,false⟩ 0 4 [⟨0,4,"LOAD-DIRECT",some []⟩] = false := by decide

theorem narrow_after_division :
    SignedArithmetic.Op.result (.quotient .u32z) 4294967296 2 = some 2147483648 ∧
    SignedArithmetic.Op.result (.quotient .i32s) 4294967296 2 = some (-2147483648) ∧
    SignedArithmetic.Op.result (.quotient .u32z) 0 2 = some 0 := by decide +kernel

open Algorithms.MeTTa.Simple.Parser (SExpr)

theorem bad_product :
    WordOperation.signed? (.atom "BinSMulChk") (.atom "TyU32Z") = none ∧
    WordOperation.signed? (.atom "BinSDiv") (.atom "TyBool") = none := by decide

end Mettapedia.Machines.TIsa.FundedLoop.Origins.Controls
