module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRecords

/-!
# Codes for complete proof records

The decoder recovers every offered proof, its offer index, the path
of its request and the ordered inference receipt. No quotient by
endpoints or by equality of the resulting tuples is used.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Mettapedia.OSLF.MeTTaIL
open EngineCoded.Schematic (Decoder)
open EngineCoded.Schematic.Uniform.Conversion.Decode (lines)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments (Claim)
open Mettapedia.Computability CodeComputable
open Paths (Mode Lines Chain)
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric

namespace Codes

def claim : Decoder Claim where
  read n := if n = 0 then .holds .step else if n = 1 then .holds .equation
    else if n = 2 then .path else .apart
  read_code := by
    intro k
    cases k with
    | holds r => cases r <;> rfl
    | path | apart => rfl
  computable := by
    refine (CodeComputable.ite (nat_eq CodeComputable.id (const 0)) (const (Claim.holds .step))
      (CodeComputable.ite (nat_eq CodeComputable.id (const 1)) (const (Claim.holds .equation))
        (CodeComputable.ite (nat_eq CodeComputable.id (const 2)) (const Claim.path) (const Claim.apart)))).of_eq ?_
    intro z
    simp only [decide_eq_true_eq]

def tests : Decoder Numeric.Test :=
  Decoder.pair claim (Decoder.pair Decoder.nat (Decoder.pair Paths.state Paths.state))

def requests : Decoder Request :=
  Decoder.pair (Decoder.list Decoder.nat) (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat tests))

abbrev Fields (m : Mode) :=
  Option (Nat × m.Proof) × Option (Nat × Lines) × Option (Nat × Chain m.Proof)

def fields (m : Mode) : Decoder (Fields m) :=
  Decoder.pair (Decoder.option (Decoder.pair Decoder.nat m.certificate))
    (Decoder.pair (Decoder.option (Decoder.pair Decoder.nat lines))
      (Decoder.option (Decoder.pair Decoder.nat (Paths.chain m.certificate))))

variable {m : Mode}

def encode : Choice m → Fields m
  | .step i w => (some (i,w),none,none)
  | .equation i h => (none,some (i,h),none)
  | .path i p => (none,none,some (i,p))
  | .apart => (none,none,none)

def decode (p : Fields m) : Choice m :=
  match p.1,p.2.1,p.2.2 with
  | some w,_,_ => .step w.1 w.2
  | none,some h,_ => .equation h.1 h.2
  | none,none,some c => .path c.1 c.2
  | none,none,none => .apart

end Codes

scoped instance {m : Mode} : Coded (Choice m) := ⟨fun c => code (Codes.encode c)⟩
scoped instance {m : Mode} : Coded (Record m) := ⟨fun r => code (r.receipt,r.trace)⟩

namespace Codes

variable {m : Mode}

theorem pack {α : Type} [Coded α] {f : α → Choice m}
    (h : CodeComputable (fun x => encode (f x))) : CodeComputable f := h

theorem step : CodeComputable₂ (Choice.step (m := m)) :=
  pack (option_some CodeComputable.id |>.pair (pair option_none option_none))

theorem equation : CodeComputable₂ (Choice.equation (m := m)) :=
  pack (pair option_none (pair (option_some CodeComputable.id) option_none))

theorem path : CodeComputable₂ (Choice.path (m := m)) :=
  pack (pair option_none (pair option_none (option_some CodeComputable.id)))

theorem decode_computable : CodeComputable (decode (m := m)) := by
  let Path := fun p : Fields m => Option.casesOn (motive := fun _ => Choice m) p.2.2 .apart
    (fun c => .path c.1 c.2)
  let Law := fun p : Fields m => Option.casesOn (motive := fun _ => Choice m) p.2.1 (Path p)
    (fun h => .equation h.1 h.2)
  have byPath : CodeComputable Path :=
    option_casesOn (onSome := fun (_ : Fields m) (c : Nat × Chain m.Proof) => Choice.path (m := m) c.1 c.2)
      (snd.comp snd) (const (Choice.apart (m := m))) (((path (m := m)).comp snd).of_eq fun _ => rfl)
  have byLaw : CodeComputable Law :=
    option_casesOn (onSome := fun (_ : Fields m) (h : Nat × Lines) => Choice.equation (m := m) h.1 h.2)
      (fst.comp snd) byPath (((equation (m := m)).comp snd).of_eq fun _ => rfl)
  refine (option_casesOn (onSome := fun (_ : Fields m) (w : Nat × m.Proof) => Choice.step (m := m) w.1 w.2)
    fst byLaw (((step (m := m)).comp snd).of_eq fun _ => rfl)).of_eq ?_
  rintro ⟨_ | w, _ | h, _ | c⟩ <;> rfl

def choice (m : Mode) : Decoder (Choice m) where
  read n := decode ((fields m).read n)
  read_code c := by
    change decode ((fields m).read (code (encode c))) = c
    rw [Decoder.read_code]
    cases c <;> rfl
  computable := decode_computable.comp (fields m).computable

def trace (m : Mode) : Decoder (List (Item m)) := Decoder.list (Decoder.pair requests (choice m))

theorem make : CodeComputable₂ (Record.mk (m := m)) := ⟨_root_.id,Computable.id,fun _ => rfl⟩

theorem fields_of : CodeComputable fun r : Record m => (r.receipt,r.trace) :=
  ⟨_root_.id,Computable.id,fun _ => rfl⟩

def record (m : Mode) : Decoder (Record m) where
  read n := Function.uncurry Record.mk ((Decoder.pair Numeric.receipts (trace m)).read n)
  read_code r := by
    change (fun p => Record.mk p.1 p.2)
      ((Decoder.pair Numeric.receipts (trace m)).read (code (r.receipt,r.trace))) = _
    rw [Decoder.read_code]
  computable := make.comp (Decoder.pair Numeric.receipts (trace m)).computable

end Codes

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
