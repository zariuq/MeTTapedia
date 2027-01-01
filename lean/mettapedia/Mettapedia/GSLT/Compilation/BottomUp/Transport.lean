module

public import Mettapedia.GSLT.Compilation.BottomUp.PortMatching
public import Mettapedia.GSLT.Compilation.AnswerSearch.AnswerEncoding

/-!
# Changing the vocabulary of a selected implementation

Rewriting the heads alone is insufficient. Payloads, later calls,
binder operands and the whole bag seen by an aggregate have to travel
together. Equivalent semantic carriers let the control library work
with its own private spelling throughout. The public questions need
only be related, not in bijection with all private labels.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Transport

open AnswerSearch AnswerSearch.Search AnswerSearch.PortUse

universe u v w z

variable {Q : Type u} {R : Type w} {V : Type v} {W : Type z}

def vocabulary (e : V ≃ W) : Encoding V W :=
  ⟨e,fun w => some (e.symm w),fun x => congrArg some (e.symm_apply_apply x)⟩

abbrev recode (e : V ≃ W) : Code Q V → Code Q W := (vocabulary e).code

/-- All bags can be decoded in this case, retaining their multiplicities. -/
theorem bag_read (e : V ≃ W) (xs : Multiset W) :
    (vocabulary e).bag xs = some (xs.map e.symm) := by
  have inv : (xs.map e.symm).map e = xs := by
    induction xs using Quot.inductionOn
    simp [List.map_map]
  have ok := (vocabulary e).read_bag (xs.map e.symm)
  change (vocabulary e).bag ((xs.map e.symm).map e) = _ at ok
  rwa [inv] at ok

theorem reopen (e : V ≃ W) (c : Code Q V) (k : V → Code Q V) :
    recode e (.letE c k) = .letE (recode e c) (fun v => recode e (k (e.symm v))) := by
  rw [recode,Encoding.code]
  rfl

theorem reopen_all (e : V ≃ W) (c : Code Q V) (k : Multiset V → Code Q V) :
    recode e (.collapse c k) = .collapse (recode e c) (fun b => recode e (k (b.map e.symm))) := by
  simp only [recode,Encoding.code,bag_read]

theorem bags (e : V ≃ W) (o : Order) (P : Equations Q V) (q : Q) (b : Multiset V) :
    Equations.Returns (recode e ∘ P) o q (b.map e) ↔ P.Returns o q b :=
  (vocabulary e).returns P o q b

/-- A new vocabulary, different private labels and different implementations
on unrelated ports all coexist. The conclusion mentions the original rules. -/
theorem selected (e : V ≃ W) {D : Definition Q V} {T : Equations R W}
    (s : Slice (recode e ∘ compile D) T)
    {q : Q} {r : R} (port : s.ports q r .bag) (o : Order) (b : Multiset V) :
    T.Returns o r (b.map e) ↔ D.Ends o q b :=
  ((s.bags o port _).symm.trans (bags e o (compile D) q b)).trans (compile_iff D o q b)

end Mettapedia.GSLT.Compilation.BottomUp.Transport
