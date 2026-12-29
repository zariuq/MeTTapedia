module

public import Mettapedia.OSLF.Syntax.RhoScopedFiniteReactions

/-!
# Effective constructor inventory for intrinsic scoped rho

A scan of the canonical parallel components recovers typed names, payloads
and open continuations. A continuation is decoded with its extra name
binder in scope. The correspondence is with the independently defined
sets of all constructor arguments, at every ambient binding telescope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.RhoScopedSearch

open RhoSchema RhoQuotationClassFibres RhoEquationConstructorControls
open RhoSchema.IntrinsicEncoding RhoIntrinsicReadback RhoCanonicalNamePairs
open RhoIntrinsicCanonicalBag RhoScopedConstructorInventory
open RhoScopedReactionReadout RhoScopedParallelEvents RhoScopedParallelInventory
open MeTTaIL.Syntax

variable {Γ Δ : Ctx sig}

/-- A partial inverse only needs to recognize the image of the constructor.
Rechecking its encoding excludes noncanonical inputs. -/
def recognize {α : Type} (encode : α → Pattern) (parse : Pattern → Option α)
    (p : Pattern) : Option α :=
  (parse p).filter fun a => decide (encode a = p)

theorem recognize_iff {α : Type} {encode : α → Pattern} {parse : Pattern → Option α}
    (complete : ∀ a, parse (encode a) = some a) (a : α) (p : Pattern) :
    recognize encode parse p = some a ↔ encode a = p := by
  constructor
  · intro h
    exact of_decide_eq_true (Option.filter_eq_some_iff.mp h).2
  · rintro rfl
    exact Option.filter_eq_some_iff.mpr ⟨complete a, decide_eq_true rfl⟩

def parseInput (Γ : Ctx sig) : Pattern → Option (Input Γ)
  | .apply "PInput" [channel,.lambda none body] => do
    let x ← classRead Γ Srt.nm channel
    let c ← classRead (Srt.nm :: Γ) Srt.pr body
    pure (x,c)
  | _ => none

def parseOutput (Γ : Ctx sig) : Pattern → Option (Output Γ)
  | .apply "POutput" [channel,payload] => do
    let x ← classRead Γ Srt.nm channel
    let p ← classRead Γ Srt.pr payload
    pure (x,p)
  | _ => none

def parseDrop (Γ : Ctx sig) : Pattern → Option (Name Γ)
  | .apply "PDrop" [channel] => classRead Γ Srt.nm channel
  | _ => none

theorem parse_input (a : Input Γ) : parseInput Γ (inputPattern a) = some a := by
  rcases a with ⟨channel,body⟩
  simp only [inputPattern, parseInput, read_encoded_equation_class]
  rfl

theorem parse_output (a : Output Γ) : parseOutput Γ (outputPattern a) = some a := by
  rcases a with ⟨channel,payload⟩
  simp only [outputPattern, parseOutput, read_encoded_equation_class]
  rfl

theorem parse_drop (a : Name Γ) : parseDrop Γ (dropPattern a) = some a :=
  read_encoded_equation_class a

def receivers (whole : Process Γ) : List (Input Γ) :=
  (contents whole).filterMap (recognize inputPattern (parseInput Γ))

def senders (whole : Process Γ) : List (Output Γ) :=
  (contents whole).filterMap (recognize outputPattern (parseOutput Γ))

def reflections (whole : Process Γ) : List (Name Γ) :=
  (contents whole).filterMap (recognize dropPattern (parseDrop Γ))

theorem recognizes {α : Type} {encode : α → Pattern} {parse : Pattern → Option α}
    (complete : ∀ a, parse (encode a) = some a)
    (whole : Process Γ) (a : α) :
    a ∈ (contents whole).filterMap (recognize encode parse) ↔
      encode a ∈ patternSet whole := by
  change _ ↔ encode a ∈ contents whole
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p,hp,e⟩
    rwa [(recognize_iff complete a p).mp e]
  · exact fun h => ⟨_,h,(recognize_iff complete a _).mpr rfl⟩

theorem receivers_iff (whole : Process Γ) (a : Input Γ) :
    a ∈ receivers whole ↔ a ∈ inputs whole :=
  recognizes parse_input whole a

theorem senders_iff (whole : Process Γ) (a : Output Γ) :
    a ∈ senders whole ↔ a ∈ outputs whole :=
  recognizes parse_output whole a

theorem reflections_iff (whole : Process Γ) (a : Name Γ) :
    a ∈ reflections whole ↔ a ∈ drops whole :=
  recognizes parse_drop whole a

/-- Keep the implicit drop and the explicit body of a quoted process.
A bound name has just the former. -/
def origins (n : Name Γ) : List (Process Γ) :=
  drop n :: (RhoFiniteQuotationOrigins.bodyOrigin Γ (encodeEquationClass n)).toList

theorem origins_iff (n : Name Γ) (x : Process Γ) : x ∈ origins n ↔ quote x = n := by
  rw [RhoFiniteQuotationOrigins.quotation_fibre_iff, RhoFiniteQuotationOrigins.mem_origins]
  simp [origins]

end Mettapedia.OSLF.Binding.RhoScopedSearch

