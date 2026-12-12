module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedAddressEdits
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressPublication

/-! # Typed part reads and writes across occurrences
Each retained occurrence has its own outer variable context and result sort.
A missing occurrence is not an atom. This view changes no space semantics. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOccurrences
open Mettapedia.OSLF.Binding
open ScopedEncoding (Scope)
open Publication (Address separated apart_of_separate)
open ScopedAddress (At)
variable {S : Signature} {O : Type} [DecidableEq S.Srt] [DecidableEq O] {outer : O → Scope S}

abbrev Roots (outer : O → Scope S) := (o : O) → Option (At (outer o))

def read (r : Roots outer) (a : Address O) (h : Scope S) :=
  (r a.1).bind (fun t => ScopedAddress.read t a.2 h)

def write (r : Roots outer) (a : Address O) (h : Scope S) (v : At h) : Option (Roots outer) := do
  let t ← r a.1
  let next ← ScopedAddress.put t a.2 h v
  return Function.update r a.1 (some next)

theorem write_iff {r next : Roots outer} {a : Address O} {h : Scope S} {v : At h} :
    write r a h v = some next ↔ ∃ t out, r a.1 = some t ∧ ScopedAddress.put t a.2 h v = some out ∧
        next = Function.update r a.1 (some out) := by
  cases m : r a.1 with
  | none => simp [write,m]
  | some t =>
    cases w : ScopedAddress.put t a.2 h v with
    | none => simp [write,m,w]
    | some out => simp [write,m,w,eq_comm (a:=next)]

theorem read_after {r next : Roots outer} {a b : Address O} {h k : Scope S} {v : At h}
    (separate : separated a b = true) (w : write r a h v = some next) : read next b k = read r b k := by
  rcases a with ⟨o,p⟩; rcases b with ⟨other,q⟩
  obtain ⟨t,out,entry,done_,rfl⟩ := write_iff.mp w
  by_cases same : o=other
  · subst other
    have parts := apart_of_separate p q (by simpa [separated] using separate)
    simpa [read,entry] using ScopedAddress.read_away parts done_ k
  · simp [read,Function.update_of_ne (Ne.symm same)]

theorem write_square {r left right : Roots outer} {a b : Address O} {h k : Scope S} {v : At h} {w : At k}
    (separate : separated a b = true) (l : write r a h v = some left) (rr : write r b k w = some right) :
    ∃ common, write left b k w = some common ∧ write right a h v = some common := by
  rcases a with ⟨o,p⟩; rcases b with ⟨other,q⟩
  obtain ⟨t,y,readY,stepY,rfl⟩ := write_iff.mp l
  obtain ⟨u,z,readZ,stepZ,rfl⟩ := write_iff.mp rr
  by_cases same : o=other
  · subst other
    obtain rfl : t=u := Option.some.inj (readY.symm.trans readZ)
    have parts := apart_of_separate p q (by simpa [separated] using separate)
    obtain ⟨both,sy,sz⟩ := ScopedAddress.diamond parts stepY stepZ
    refine ⟨Function.update r o (some both),?_,?_⟩
    · simp [write,sy,Function.update_idem]
    · simp [write,sz,Function.update_idem]
  · refine ⟨Function.update (Function.update r o (some y)) other (some z),?_,?_⟩
    · simp [write,Function.update_of_ne (Ne.symm same),readZ,stepZ]
    · simp [write,Function.update_of_ne same,readY,stepY,Function.update_comm (Ne.symm same)]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOccurrences
