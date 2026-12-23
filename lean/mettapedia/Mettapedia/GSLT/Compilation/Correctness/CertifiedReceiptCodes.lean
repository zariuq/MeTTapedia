module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceEnumeration

/-!
# Numerical coding and generation of whole inference receipts

The constructor tag is followed by the occurrence, assignment and
ordered children. The list decoder does not discard duplicates.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric

open Mettapedia.Computability CodeComputable
open Mettapedia.OSLF.MeTTaIL EngineCoded.Schematic

abbrev Packet := Nat × Nat × Values × List Receipt
abbrev Fields := Nat × Nat × Values × List Nat

def packet : Receipt → Packet
  | .hyp i => (0,i,[],[])
  | .rule i vs ds => (1,i,vs,ds)

mutual
def number : Receipt → Nat
  | .hyp i => code ((0,i,[],[]) : Fields)
  | .rule i vs ds => code ((1,i,vs,numbers ds) : Fields)
termination_by structural d => d

def numbers : List Receipt → List Nat
  | [] => []
  | d :: ds => number d :: numbers ds
termination_by structural ds => ds
end

scoped instance : Coded Receipt := ⟨number⟩

theorem numbers_eq (ds : List Receipt) : numbers ds = ds.map Coded.code := by
  induction ds with
  | nil => rfl
  | cons _ _ ih => rw [numbers,ih]; rfl

theorem list_numbers (ds : List Receipt) : code (numbers ds) = code ds := by
  rw [numbers_eq,code_list,code_list]
  simp only [List.map_map,show (Coded.code : Nat → Nat) = _root_.id from rfl,Function.id_comp]

theorem packet_code (d : Receipt) : code (packet d) = code d := by
  change _ = number d
  cases d with
  | hyp => rfl
  | rule i vs ds =>
    simp only [number,packet,code_pair,list_numbers]

theorem packet_computable : CodeComputable packet :=
  ⟨_root_.id,Computable.id,fun d => (packet_code d).symm⟩

theorem child_lt {d : Receipt} {ds : List Receipt} (i : Nat) (vs : Values) (mem : d ∈ ds) :
    code d < code (Receipt.rule i vs ds) := by
  have small : code d < code ds := by
    rw [code_list]
    exact lt_encode_of_mem (List.mem_map.mpr ⟨_,mem,rfl⟩)
  rw [← packet_code (.rule i vs ds),packet,code_pair,code_pair,code_pair]
  exact small.trans_le ((Nat.right_le_pair _ _).trans ((Nat.right_le_pair _ _).trans
    (Nat.right_le_pair _ _)))

def fields : Decoder Fields :=
  Decoder.pair Decoder.nat (Decoder.pair Decoder.nat
    (Decoder.pair valuesDecoder (Decoder.list Decoder.nat)))

def receiptNode (fs : Fields) (ds : List Receipt) : Receipt :=
  if fs.1 = 0 then .hyp fs.2.1 else .rule fs.2.1 fs.2.2.1 ds

theorem pack {α : Type} [Coded α] {f : α → Receipt}
    (h : CodeComputable (fun z => packet (f z))) : CodeComputable f := by
  obtain ⟨fn,c,e⟩ := h
  exact ⟨fn,c,fun z => (e z).trans (packet_code _)⟩

theorem receiptNode_computable : CodeComputable₂ receiptNode := by
  apply pack
  let Input := Fields × List Receipt
  have idx : CodeComputable fun z : Input => z.1.2.1 := fst.comp (snd.comp fst)
  refine (CodeComputable.ite (nat_eq (fst.comp fst) (const 0))
    (pair (const 0) (pair idx (pair list_nil list_nil)))
    (pair (const 1) (pair idx (pair (fst.comp (snd.comp (snd.comp fst))) snd)))).of_eq ?_
  intro z
  simp only [receiptNode,decide_eq_true_eq]
  split <;> rfl

def decode : Nat → Nat → Receipt
  | 0,_ => .hyp 0
  | k+1,n => receiptNode (fields.read n) ((fields.read n).2.2.2.map (decode k))

theorem decode_computable : CodeComputable₂ decode :=
  fuel (base := fun _ => .hyp 0)
    (calls := fun _ n => (fields.read n).2.2.2)
    (combine := fun _ n => receiptNode (fields.read n))
    (fun _ => rfl) (fun _ _ => rfl) (const _)
    ((snd.comp (snd.comp (snd.comp fields.computable))).comp snd)
    (receiptNode_computable.comp (pair (fields.computable.comp (fst.comp snd)) (snd.comp snd)))

theorem decoded (d : Receipt) (k : Nat) (le : code d < k) : decode k (code d) = d := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    rw [decode]
    cases d with
    | hyp i =>
      have read : fields.read (code (Receipt.hyp i)) = (0,i,[],[]) :=
        fields.read_code (0,i,[],[])
      rw [read]
      rfl
    | rule i vs ds =>
      have read : fields.read (code (Receipt.rule i vs ds)) = (1,i,vs,numbers ds) :=
        fields.read_code (1,i,vs,numbers ds)
      rw [read,numbers_eq]
      change Receipt.rule i vs ((ds.map Coded.code).map (decode k)) = _
      rw [List.map_map]
      apply congrArg (Receipt.rule i vs)
      exact List.map_congr_left (g := _root_.id)
        (fun d hd => ih d (lt_of_lt_of_le (child_lt i vs hd) (Nat.le_of_lt_succ le))) |>.trans
          (List.map_id _)

def receipts : Decoder Receipt where
  read n := decode (n+1) n
  read_code d := decoded d _ (Nat.lt_succ_self _)
  computable := decode_computable.comp (pair (nat_add CodeComputable.id (const 1)) CodeComputable.id)

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric
