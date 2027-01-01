module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Construction

/-!
# Exact space and value of one constructing turn

The source determines how far the selected path goes before returning
or handing back. Failing a reservation is a distinct event. The heap
still has its old prefix in all three cases.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

variable {X : Type} {h g : Heap} {env : X → Payload} {regs : X → Word}
    {w : Word} {x : Payload} {n limit : Nat} {bill : Reading} {out : Output}

inductive Related (h : Heap) : Option Word → Option Payload → Prop where
  | absent : Related h none none
  | value {w : Word} {x : Payload} : Holds h w x → Related h (some w) (some x)

theorem packed_word (h : Heap) (w : Word) : Related h (pack w) (inject w) := by
  by_cases ok : encodable w.toInt
  · have eq : (BitVec.ofInt 63 w.toInt).signExtend 64 = w := by
      apply BitVec.toInt_inj.mp
      rw [signed_value,BitVec.toInt_ofInt_eq_self (by decide) ok.1 ok.2]
    simp only [pack,inject,ite_eq_left eq,ite_eq_left (show -(2^62 : Int) ≤ w.toInt ∧
      w.toInt < 2^62 from ok)]
    exact .value (.atom _)
  · have miss : pack w = none := by
      cases hw : pack w with
      | none => rfl
      | some code => exact (ok ((pack_ok w).mp (by rw [hw];rfl))).elim
    unfold encodable at ok
    rw [miss,inject,ite_eq_right ok]
    exact .absent

theorem projected (encoded : Holds h w x) (fits : n < 2^64) (i : Fin n) :
    Related h (projectWord h w i) (project x i) := by
  rw [projectWord,encoded.test_eq (.tuple n) fits]
  cases encoded with
  | atom | foreign => exact .absent
  | @tuple p xs row fields =>
    by_cases len : xs.length = n
    · subst n
      simp only [agrees,beq_self_eq_true,project,↓reduceIte,row.child i,
        List.getElem?_eq_getElem i.isLt]
      exact .value (fields i)
    · simp [agrees,project,len]
      exact .absent

theorem equal_test (encoded : Holds h w x) (lit : Literal) :
    agrees x (.is lit) = true ↔ w = lit.word := by
  rw [encoded.literal]
  cases x <;> simp [agrees]

theorem make_env (valid : Bindings h env regs) (well : Layout h)
    (args : List X) (fits : limit < 2^61) (room : h.used + 2 + args.length ≤ limit) :
    ∃ g, make limit h (fun i : Fin args.length => regs (args.get i)) = some (ptr (h.used+1),g) ∧
      Layout g ∧ Extends h g ∧ g.used = h.used + 2 + args.length ∧
        Bindings g (extend env (.tuple (args.map env))) (extend regs (ptr (h.used+1))) := by
  have enough := room.trans_lt fits
  let operands := fun i : Fin args.length => regs (args.get i)
  let after := append h operands enough
  refine ⟨after,?_,well.add,append_extends,rfl,
    Bindings.add (valid.later append_extends) ?_⟩
  · rw [make,dite_eq_left ⟨room,enough⟩]
  · apply Holds.tuple
    · rw [List.length_map];exact append_header
    · intro i
      have inside : i.val < args.length := by simpa using i.isLt
      have eq := append_field (parts := operands) (room := enough) ⟨i.val,inside⟩
      rw [eq,List.get_eq_getElem,List.getElem_map]
      exact (valid _).later append_extends

inductive Reflects (h : Heap) : Status → Option Payload → Prop where
  | answer {w : Word} {x : Payload} : Holds h w x → Reflects h (.answer w) (some x)
  | back : Reflects h .back none

structure Effect (h : Heap) (limit : Nat) (bill : Reading) (out : Output) : Prop where
  well : Layout out.privateHeap
  later : Extends h out.privateHeap
  fits : out.privateHeap.used ≤ limit
  full : out.status = .full ↔ limit < h.used + bill.words
  exactResult : h.used + bill.words ≤ limit →
    out.privateHeap.used = h.used + bill.words ∧ Reflects out.privateHeap out.status bill.result

theorem Effect.add (first : Extends h g) (endAt : g.used = h.used + n)
    (more : Effect g limit bill out) : Effect h limit (bill.charge n) out where
  well := more.well
  later := first.trans more.later
  fits := more.fits
  full := by rw [more.full,endAt,Nat.add_assoc];rfl
  exactResult := by
    intro room
    have le : g.used + bill.words ≤ limit := by rw [endAt,Nat.add_assoc];exact room
    obtain ⟨eq,value⟩ := more.exactResult le
    rw [endAt,Nat.add_assoc] at eq
    exact ⟨eq,value⟩

theorem no_space (well : Layout h) (extent : h.used ≤ limit)
    (miss : limit < h.used + bill.words) :
    Effect h limit bill ⟨.full,h⟩ :=
  ⟨well,.refl _,extent,iff_of_true rfl miss,fun ok => (Nat.not_lt_of_le ok miss).elim⟩

theorem returned (well : Layout h) (extent : h.used ≤ limit)
    {result : Option Payload} {code : Status} (ok : Reflects h code result) :
    Effect h limit ⟨result,0⟩ ⟨code,h⟩ := by
  refine ⟨well,.refl _,extent,?_,fun _ => ⟨rfl,ok⟩⟩
  exact iff_of_false (by cases ok <;> simp) (Nat.not_lt_of_le extent)

end Mettapedia.Machines.TIsa.EquationCompiler.Records
