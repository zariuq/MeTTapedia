module

public import Mettapedia.Languages.MM0.Formats.MMB.Encode

/-!
# Round trips for MMB instructions inside a file

Both streams may start after an arbitrary prefix. Their terminator belongs
to the stream. Reading a proof also returns the exact position of the next
instruction, independently of the bytes beyond the terminator.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.Encode

theorem u8_bytes (xs : List UInt8) (i : Nat) :
    Decode.u8 (bytes xs) i = (xs[i]?).map (·.toNat) := by
  by_cases h : i < xs.length
  · have hb : i < (bytes xs).size := by simpa [bytes, ByteArray.size] using h
    rw [Decode.u8, getElem?_pos (bytes xs) i hb, getElem?_pos xs i h, ByteArray.getElem_eq_getElem_data]
    simp [bytes]
  · have hb : (bytes xs).size ≤ i := by simp [bytes, ByteArray.size]; omega
    rw [Decode.u8, getElem?_neg (bytes xs) i (Nat.not_lt_of_le hb), getElem?_neg xs i h]

theorem u8_cons (pre post : List UInt8) (x : Nat) :
    Decode.u8 (bytes (pre ++ x.toUInt8 :: post)) pre.length = some (x % 256) := by
  rw [u8_bytes, List.getElem?_append_right (Nat.le_refl pre.length)]
  simp

@[simp] theorem le_length (n x : Nat) : (le n x).length = n := by
  induction n generalizing x <;> simp [le, *]

theorem le_read (pre post : List UInt8) (n x : Nat) (fits : x < 256^n) :
    Decode.le (bytes (pre ++ le n x ++ post)) pre.length n = some x := by
  induction n generalizing pre x with
  | zero =>
    simp only [Nat.pow_zero] at fits
    have : x = 0 := by omega
    subst x
    rfl
  | succ n ih =>
    have bound : x / 256 < 256^n := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 256)]
      simpa only [Nat.pow_succ] using fits
    have high := ih (pre ++ [x.toUInt8]) (x / 256) bound
    simp only [List.append_assoc, List.nil_append, List.length_append, List.length_cons,
      List.length_nil, List.cons_append, Nat.zero_add] at high
    rw [Decode.le,le, List.append_assoc, List.cons_append, u8_cons]
    rw [high]
    exact congrArg some (Nat.mod_add_div x 256)

/-- Read a command with an explicit one-, two- or four-byte operand. -/
theorem command_with_width (pre post : List UInt8) (op data tag : Nat)
    (small : op < 64) (tags : tag = 1 ∨ tag = 2 ∨ tag = 3)
    (fits : data < 256^(2^(tag-1))) :
    let n := 2^(tag-1)
    Decode.command (bytes (pre ++ ((op + 64 * tag).toUInt8 :: le n data) ++ post))
      pre.length = some (op, data, n + 1) := by
  intro n
  have high := le_read (pre ++ [(op + 64 * tag).toUInt8]) post n data fits
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
    List.length_cons, List.length_nil, Nat.zero_add] at high
  have v : (op + 64 * tag) % 256 = op + 64 * tag := by omega
  have w : (op + 64 * tag) / 64 = tag := by omega
  have r : (op + 64 * tag) % 64 = op := by omega
  rw [Decode.command, List.append_assoc, List.cons_append, u8_cons, v]
  simp only [bind, Option.bind, w, r]
  rcases tags with rfl | rfl | rfl
  · have one : Decode.u8 (bytes (pre ++ (op + 64 * 1).toUInt8 :: (le n data ++ post)))
        (pre.length + 1) = some data := by
      have h := u8_cons (pre ++ [(op + 64 * 1).toUInt8]) post data
      rw [Nat.mod_eq_of_lt (show data < 256 from fits)] at h
      simpa only [n, le, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
        List.append_assoc, List.cons_append, List.nil_append] using h
    rw [one]
    rfl
  · have two : Decode.u16 (bytes (pre ++ (op + 64 * 2).toUInt8 :: (le n data ++ post)))
        (pre.length + 1) = some data := high
    rw [two]
    rfl
  · have four : Decode.u32 (bytes (pre ++ (op + 64 * 3).toUInt8 :: (le n data ++ post)))
        (pre.length + 1) = some data := high
    rw [four]
    rfl

theorem command_read (pre post : List UInt8) (op data : Nat) (small : op < 64)
    (fits : data < 2^32) :
    Decode.command (bytes (pre ++ command op data ++ post)) pre.length =
      some (op, data, (command op data).length) := by
  unfold command
  split
  · subst data
    rw [Decode.command,List.append_assoc,List.cons_append,List.nil_append,u8_cons,
      Nat.mod_eq_of_lt (by omega : op < 256)]
    simp only [bind, Option.bind, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
    rfl
  · split
    · rename_i h
      exact command_with_width pre post op data 1 small (by decide) h
    · split
      · rename_i h
        exact command_with_width pre post op data 2 small (by decide) h
      · exact command_with_width pre post op data 3 small (by decide) fits

theorem proof_op (c : ProofCmd) :
    (proofOp c).1 < 64 ∧ (proofOp c).1 ≠ 0 ∧
      Decode.proofCmd (proofOp c).1 (proofOp c).2 = some c := by
  cases c <;> simp only [proofOp] <;> exact ⟨by decide, by decide, rfl⟩

theorem stream_cons {α : Type} (op : α → Nat × Nat) (c : α) (cs : List α) :
    stream op (c :: cs) = command (op c).1 (op c).2 ++ stream op cs := by
  simp [stream]

/-- Every fitting proof, including repeated references and conversion
commands, is read back verbatim. Parsing stops immediately after END. -/
theorem proofStream_read (pre post : List UInt8) (cs : List ProofCmd) (fuel : Nat)
    (enough : cs.length < fuel) (fits : ∀ c ∈ cs, (proofOp c).2 < 2^32) :
    Decode.proofStream (bytes (pre ++ stream proofOp cs ++ post)) fuel pre.length =
      some (cs, pre.length + (stream proofOp cs).length) := by
  induction cs generalizing pre fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ k =>
      rw [Decode.proofStream]
      have h := command_read pre post 0 0 (by decide) (by decide)
      change Decode.command (bytes (pre ++ stream proofOp [] ++ post)) pre.length =
        some (0,0,1) at h
      rw [h]
      rfl
  | cons c cs ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      obtain ⟨small, nonzero, inverse⟩ := proof_op c
      let code := command (proofOp c).1 (proofOp c).2
      have step := ih (pre ++ code) k (by simp at enough; exact enough)
        (fun d hd => fits d (List.mem_cons_of_mem _ hd))
      have read := command_read pre (stream proofOp cs ++ post) (proofOp c).1 (proofOp c).2
        small (fits c List.mem_cons_self)
      rw [List.append_assoc (pre ++ code)] at step
      rw [stream_cons, ← List.append_assoc, List.append_assoc (pre ++ code), Decode.proofStream, read]
      simp only [code, List.length_append, Nat.add_assoc] at step ⊢
      simp only [bind, Option.bind, nonzero, ↓reduceIte, inverse, step]
      rfl

theorem unifyStream_read (pre post : List UInt8) (cs : List UnifyCmd) (fuel : Nat)
    (enough : cs.length < fuel) (fits : ∀ c ∈ cs, (unifyOp c).2 < 2^32) :
    Decode.unifyStream (bytes (pre ++ stream unifyOp cs ++ post)) fuel pre.length = some cs := by
  induction cs generalizing pre fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ k =>
      rw [Decode.unifyStream]
      have h := command_read pre post 0 0 (by decide) (by decide)
      change Decode.command (bytes (pre ++ stream unifyOp [] ++ post)) pre.length =
        some (0,0,1) at h
      rw [h]
      rfl
  | cons c cs ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      let code := command (unifyOp c).1 (unifyOp c).2
      have step := ih (pre ++ code) k (by simp at enough; exact enough)
        (fun d hd => fits d (List.mem_cons_of_mem _ hd))
      have read := command_read pre (stream unifyOp cs ++ post) (unifyOp c).1 (unifyOp c).2
        (by cases c <;> simp only [unifyOp] <;> decide) (fits c List.mem_cons_self)
      rw [List.append_assoc (pre ++ code)] at step
      rw [stream_cons, ← List.append_assoc, List.append_assoc (pre ++ code), Decode.unifyStream, read]
      simp only [code, List.length_append] at step ⊢
      cases c <;> simp only [unifyOp] at step ⊢ <;> simp only [bind, Option.bind, step] <;> rfl

theorem bytes_append (a b : List UInt8) :
    bytes (a ++ b) = bytes a ++ bytes b := by
  apply ByteArray.ext
  simp [bytes, ByteArray.data_append]

@[simp] theorem bytes_size (a : List UInt8) : (bytes a).size = a.length := by
  simp [bytes,ByteArray.size]

theorem bytes_data (b : ByteArray) : bytes b.data.toList = b := by
  simp [bytes]

theorem checkedStream_ok {α : Type} (op : α → Nat × Nat)
    {cs : List α} {out : ByteArray} (ok : checkedStream op cs = .ok out) :
    out = bytes (stream op cs) ∧ ∀ c ∈ cs, (op c).2 < 2^32 := by
  unfold checkedStream at ok
  by_cases h : cs.all (fun c => decide ((op c).2 < 2 ^ 32)) = true
  · have eq : bytes (stream op cs) = out := by
      simp [h] at ok
      exact Except.ok.inj ok
    exact ⟨eq.symm, by simpa [List.all_eq_true] using h⟩
  · simp [h] at ok

theorem checkedProof_read (pre post : ByteArray) {cs : List ProofCmd} {out : ByteArray}
    (ok : checkedStream proofOp cs = .ok out) (fuel : Nat) (enough : cs.length < fuel) :
    Decode.proofStream (pre ++ out ++ post) fuel pre.size = some (cs, pre.size + out.size) := by
  obtain ⟨rfl, fits⟩ := checkedStream_ok proofOp ok
  have eq := proofStream_read pre.data.toList post.data.toList cs fuel enough fits
  rw [bytes_append, bytes_append, bytes_data, bytes_data] at eq
  simpa only [Array.length_toList, ByteArray.size, bytes, List.size_toArray] using eq

theorem checkedUnify_read (pre post : ByteArray) {cs : List UnifyCmd} {out : ByteArray}
    (ok : checkedStream unifyOp cs = .ok out) (fuel : Nat) (enough : cs.length < fuel) :
    Decode.unifyStream (pre ++ out ++ post) fuel pre.size = some cs := by
  obtain ⟨rfl, fits⟩ := checkedStream_ok unifyOp ok
  have eq := unifyStream_read pre.data.toList post.data.toList cs fuel enough fits
  rw [bytes_append, bytes_append, bytes_data, bytes_data] at eq
  simpa only [Array.length_toList, ByteArray.size, bytes, List.size_toArray] using eq

theorem command_bytes (pre post : ByteArray) (op data : Nat) (small : op < 64)
    (fits : data < 2^32) :
    Decode.command (pre ++ bytes (command op data) ++ post) pre.size =
      some (op, data, (bytes (command op data)).size) := by
  have eq := command_read pre.data.toList post.data.toList op data small fits
  rw [bytes_append, bytes_append, bytes_data, bytes_data] at eq
  simpa only [Array.length_toList, ByteArray.size, bytes, List.size_toArray] using eq

/-- The distance recorded by a public theorem includes the variable-sized
statement command itself, even when adding it crosses a width boundary. -/
theorem theorem_shape {cs : List ProofCmd} {out : ByteArray}
    (ok : statement .theoremDecl false true cs = .ok out) :
    ∃ body, checkedStream proofOp cs = .ok body ∧
      out.size < 2^32 ∧ out = bytes (command 6 out.size) ++ body := by
  unfold statement at ok
  cases h : checkedStream proofOp cs with
  | error e => simp [h,bind,Except.bind,pure,Except.pure] at ok
  | ok b =>
    refine ⟨b, rfl, ?_⟩
    let n := b.size
    let k := if n + 2 < 256 then 2 else if n + 3 < 65536 then 3 else 5
    have length : (bytes (command 6 (n+k))).size = k := by
      rw [bytes_size]
      unfold k
      split
      · rw [command, ite_eq_right (by omega), ite_eq_left (by omega)]
        rfl
      · split
        · rw [command, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          rfl
        · rw [command, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          rfl
    by_cases bound : n + k < 2^32
    · have eq : bytes (command 6 (n+k)) ++ b = out := by
        simp only [h, bind, Except.bind, pure, Except.pure] at ok
        change (do
          unless n + k < 2^32 do throw "MMB statement too long"
          pure (bytes (command 6 (n+k)) ++ b) : Except String ByteArray) = .ok out at ok
        simp [bound, pure, Except.pure] at ok
        exact ok
      subst out
      rw [ByteArray.size_append, length, show k + b.size = n+k from Nat.add_comm _ _]
      exact ⟨bound,rfl⟩
    · simp only [h, bind, Except.bind, pure, Except.pure] at ok
      change (do
        unless n + k < 2^32 do throw "MMB statement too long"
        pure (bytes (command 6 (n+k)) ++ b) : Except String ByteArray) = .ok out at ok
      simp [bound, bind, Except.bind, pure, Except.pure] at ok
/-- A public theorem packet contributes precisely one statement and
preserves the rest of the stream, including its cursor and term count. -/
theorem theorem_read (pre post : ByteArray) {cs : List ProofCmd} {out : ByteArray}
    (ok : statement .theoremDecl false true cs = .ok out)
    (defs : List Bool) (fuel terms : Nat) (enough : cs.length < fuel) :
    let file := pre ++ out ++ post
    let next := pre.size + out.size
    Decode.statements file defs (fuel+1) pre.size terms =
      (Decode.statements file defs fuel next terms).map
        (⟨⟨.theoremDecl, cs⟩, false, pre.size, next, 6⟩ :: ·) := by
  intro file next
  obtain ⟨body, write, fits, shape⟩ := theorem_shape ok
  let head := bytes (command 6 out.size)
  have size : out.size = head.size + body.size :=
    (congrArg ByteArray.size shape).trans ByteArray.size_append
  have format : file = pre ++ head ++ body ++ post := by
    exact (congrArg (fun x => pre ++ x ++ post) shape).trans
      (congrArg (· ++ post) ByteArray.append_assoc.symm)
  have first : Decode.command file pre.size = some (6,out.size,head.size) := by
    rw [format, ByteArray.append_assoc]
    exact command_bytes pre (body ++ post) 6 out.size (by decide) fits
  have second : Decode.proofStream file fuel (pre.size + head.size) = some (cs,next) := by
    have read := checkedProof_read (pre ++ head) post write fuel enough
    rw [ByteArray.size_append, Nat.add_assoc, ← size, ← format] at read
    exact read
  rw [Decode.statements, first]
  simp only [bind, Option.bind, second, next, ↓reduceIte]
  cases Decode.statements file defs fuel (pre.size + out.size) terms <;> rfl

/-- Reference widths at the three transitions. -/
theorem shortest_ref : command 0x12 0 = [0x12] ∧
    (command 0x12 255).length = 2 ∧ (command 0x12 256).length = 3 ∧
    (command 0x12 65535).length = 3 ∧ (command 0x12 65536).length = 5 := by
  decide +kernel

theorem overflowing_ref_refused :
    (checkedStream proofOp [.ref (2^32)]).toOption = none := by decide +kernel

theorem missing_end_refused :
    Decode.proofStream (bytes (command 0x12 1)) 3 0 = none := by decide +kernel

end Mettapedia.Languages.MM0.Formats.MMB.Encode
