module

public import Mettapedia.Languages.MM0.Formats.MMB.ProofEncoding
public import Mettapedia.Languages.MM0.Formats.MMB.HeapGrowth
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.ExecutedSoundness
public import Mettapedia.Languages.MM0.Formats.MMB.EncodeCorrectness
public import Mettapedia.Languages.MM0.Kernel.DerivedTheoremExtension

/-!
# Reading public theorem statements back from an MMB proof

The unify program references only variables. It visits the conclusion, then
hypotheses from last to first. The proof machine expects the original
hypothesis order when it installs the theorem. The following comparison
uses the kernel's ordinary typing judgment, with no restrictions on
binder nesting or the number of premises.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.ProofEncoding

open Mettapedia.Languages.MM0.Kernel
open Statements (initial decodeExpr decodeExprs decodeHyps arityOf)

theorem pattern_append (t : Preterm) (tail : List UnifyCmd) :
    pattern t tail = pattern t [] ++ tail := by
  induction t generalizing tail with
  | var | term => rfl
  | app f x hf hx =>
    rw [pattern, pattern, hf (pattern x tail), hx, ← List.append_assoc, ← hf (pattern x [])]

theorem pattern_nonempty (t : Preterm) : 0 < (pattern t []).length := by
  induction t with
  | var | term => exact Nat.zero_lt_succ _
  | app f x hf _ =>
    rw [pattern, pattern_append, List.length_append]
    omega

def patterns (args : List Preterm) (tail : List UnifyCmd) :=
  args.foldr pattern tail

theorem patterns_cons (x : Preterm) (xs : List Preterm) (tail : List UnifyCmd) :
    patterns (x :: xs) tail = pattern x (patterns xs tail) := rfl

theorem pattern_apply (f : Preterm) (args : List Preterm) (tail : List UnifyCmd) :
    pattern (Preterm.applyArgs f args) tail = pattern f (patterns args tail) := by
  induction args generalizing f with
  | nil => rfl
  | cons x xs ih => rw [Preterm.applyArgs, ih, pattern, patterns_cons]

variable {arity : Nat → Option Nat} {n : Nat}

/-- The suffix can contain siblings, further hypotheses, or the end of
the theorem. An unshared expression leaves the initial slots untouched. -/
def Readable (arity : Nat → Option Nat) (n : Nat) (t : Preterm) : Prop :=
  ∀ (tail : List UnifyCmd) (fuel : Nat), 2 * (pattern t []).length ≤ fuel →
    decodeExpr arity n fuel (initial n) (pattern t tail) = some (t, initial n, tail)

theorem readable_var {i : Nat} (lt : i < n) :
    Readable arity n (.var i) := by
  intro tail fuel enough
  cases fuel with
  | zero => simp [pattern] at enough
  | succ k =>
    rw [pattern, decodeExpr]
    simp [initial, lt]

theorem read_patterns (args : List Preterm) (tail : List UnifyCmd)
    (read : ∀ a ∈ args, Readable arity n a)
    (fuel : Nat) (enough : 2 * (patterns args []).length < fuel) :
    decodeExprs arity n fuel args.length (initial n) (patterns args tail) =
      some (args,initial n,tail) := by
  induction args generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons x xs ih =>
    rw [patterns_cons, pattern_append, List.length_append] at enough
    have pos := pattern_nonempty x
    cases fuel with
    | zero => omega
    | succ k =>
      have first := read x List.mem_cons_self (patterns xs tail) k (by omega)
      have rest := ih (fun a ha => read a (List.mem_cons_of_mem _ ha)) k (by omega)
      rw [patterns_cons, List.length_cons, decodeExprs, first]
      simp [rest]

theorem readable_apply (f : Nat) (args : List Preterm) (head : arity f = some args.length)
    (read : ∀ a ∈ args, Readable arity n a) :
    Readable arity n (Preterm.applyArgs (.term f) args) := by
  intro tail fuel enough
  rw [pattern_apply, pattern, List.length_cons] at enough
  cases fuel with
  | zero => omega
  | succ k =>
    have rest := read_patterns args tail read k (by omega)
    rw [pattern_apply, pattern, decodeExpr]
    simp [head, rest]

/-- A signature need only agree with the table on arities for parsing.
Scope and fully applied spines come from typing. -/
theorem readable_typed {sig : TermSignature} {ctx : Context} {t : Preterm}
    {remaining : Context} {s : Nat}
    (arities : ∀ i d, sig i = some d → arity i = some d.arguments.length)
    (ht : Preterm.HasType sig ctx t remaining s)
    (args : List Preterm) (size : args.length = remaining.length)
    (read : ∀ a ∈ args, Readable arity ctx.length a) :
    Readable arity ctx.length (Preterm.applyArgs t args) := by
  induction ht generalizing args with
  | var lookup =>
    obtain rfl : args = [] := List.eq_nil_of_length_eq_zero size
    apply readable_var
    exact (List.getElem?_eq_some_iff.mp lookup).choose
  | term lookup =>
    exact readable_apply _ args ((arities _ _ lookup).trans (congrArg some size.symm)) read
  | @bound f i _ _ _ _ lookup ih =>
    apply ih (.var i :: args) (by simp [size])
    exact List.forall_mem_cons.mpr
      ⟨readable_var (List.getElem?_eq_some_iff.mp lookup).choose,read⟩
  | @regular f a _ _ _ _ _ _ ih ia =>
    apply ih (a :: args) (by simp [size])
    exact List.forall_mem_cons.mpr ⟨ia [] rfl (by simp), read⟩

theorem readable {sig : TermSignature} {ctx : Context} {t : Preterm} {s : Nat}
    (arities : ∀ i d, sig i = some d → arity i = some d.arguments.length)
    (ht : Preterm.HasType sig ctx t [] s) :
    Readable arity ctx.length t :=
  readable_typed arities ht [] rfl (by simp)

def hypotheses (hs : List Preterm) : List UnifyCmd :=
  hs.foldl (fun tail h => .hyp :: pattern h tail) []

theorem read_hypotheses (hs : List Preterm) (read : ∀ h ∈ hs, Readable arity n h)
    (fuel : Nat) (enough : 2 * (hypotheses hs).length ≤ fuel) :
    decodeHyps arity n fuel (initial n) (hypotheses hs) = some hs := by
  induction hs using List.reverseRecOn generalizing fuel with
  | nil => cases fuel <;> rfl
  | append_singleton hs h ih =>
    have step : hypotheses (hs ++ [h]) = .hyp :: pattern h (hypotheses hs) := by
      simp [hypotheses]
    rw [step, List.length_cons, pattern_append, List.length_append] at enough
    cases fuel with
    | zero => omega
    | succ k =>
      have first := read h (by simp) (hypotheses hs) k (by omega)
      have rest := ih (fun a ha => read a (by simp [ha])) k (by omega)
      rw [step, decodeHyps, first]
      simp only [bind, Option.bind, show (initial n).dummies = [] from rfl, rest]
      rfl

def positions (start : Nat) (args : List ExprType) :=
  ((args.zipIdx start).filter (·.1.bound)).map (·.2)

theorem at_prior (prior rest : List Nat) (k : Nat) (h : k < prior.length) :
    (prior ++ rest).getD k k = prior.getD k k := by
  simp [List.getD, List.getElem?_append_left h]

theorem decode_ranks (prior rest : List Nat) (deps : Finset Nat)
    (earlier : deps ⊆ prior.toFinset) :
    (ranks prior deps).image (fun k => (prior ++ rest).getD k k) = deps := by
  ext i
  simp only [Finset.mem_image, ranks, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨k, ⟨less,mem⟩, rfl⟩
    rwa [at_prior _ _ k less]
  · intro h
    obtain ⟨k,lt,eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (earlier h))
    have get : prior.getD k k = i := by simp [List.getD, lt, eq]
    exact ⟨k, ⟨lt, get.symm ▸ h⟩, (at_prior prior rest k lt).trans get⟩

theorem read_descriptorsFrom {pos : Nat} {prior : List Nat} {ctx : Context} {args : List ExprType}
    (ok : descriptorsFrom pos prior ctx = .ok args) :
    args.map (Statements.binder (prior ++ positions pos args)) = ctx := by
  induction ctx generalizing pos prior args with
  | nil => simp [descriptorsFrom] at ok; cases ok; rfl
  | cons b rest ih =>
    cases b with
    | bound s =>
      rw [descriptorsFrom] at ok
      split at ok
      · cases ok
      split at ok
      · cases ok
      cases h : descriptorsFrom (pos+1) (prior ++ [pos]) rest with
      | error e => rw [h] at ok; cases ok
      | ok ds =>
        rw [h] at ok
        obtain rfl := Except.ok.inj ok
        have tail := ih h
        simp only [List.append_assoc, List.singleton_append] at tail
        rw [List.map_cons]
        exact congrArg (Binder.bound s :: ·) tail
    | regular s deps =>
      rw [descriptorsFrom] at ok
      split at ok
      · cases ok
      split at ok
      · rename_i earlier
        cases h : descriptorsFrom (pos+1) prior rest with
        | error e => rw [h] at ok; cases ok
        | ok ds =>
          rw [h] at ok
          obtain rfl := Except.ok.inj ok
          rw [List.map_cons]
          congr 1
          · exact congrArg (Binder.regular s) (decode_ranks prior (positions (pos+1) ds) deps earlier)
          · exact ih h
      · cases ok

/-- A public statement is read at the declared term arities. These are
the only facts about the term table needed for this round trip. -/
theorem read_entry {sig : TermSignature} {terms : List TermEntry} {d : TheoremDecl}
    {args : List ExprType}
    (arities : ∀ i td, sig i = some td → arityOf terms i = some td.arguments.length)
    (ht : ∃ s, Preterm.HasType sig d.arguments d.conclusion [] s)
    (hyps : ∀ h ∈ d.hypotheses, ∃ s, Preterm.HasType sig d.arguments h [] s)
    (ok : descriptorsFrom 0 [] d.arguments = .ok args) :
    Statements.theoremDecl terms ⟨args,pattern d.conclusion (hypotheses d.hypotheses)⟩ = some d := by
  have ctx : Statements.context args = d.arguments := read_descriptorsFrom ok
  have len : args.length = d.arguments.length := by
    simpa [Statements.context] using congrArg List.length ctx
  let code := pattern d.conclusion (hypotheses d.hypotheses)
  let fuel := 2 * code.length + 2
  have size : code.length = (pattern d.conclusion []).length + (hypotheses d.hypotheses).length := by
    unfold code
    rw [pattern_append, List.length_append]
  obtain ⟨_,hc⟩ := ht
  have c := readable arities hc (hypotheses d.hypotheses) fuel (by unfold fuel; omega)
  have read : ∀ h ∈ d.hypotheses, Readable (arityOf terms) d.arguments.length h := by
    intro h m
    obtain ⟨_,t⟩ := hyps h m
    exact readable arities t
  have hs := read_hypotheses d.hypotheses read fuel (by unfold fuel; omega)
  unfold fuel code at c hs
  unfold Statements.theoremDecl
  simp only [len, c, bind, Option.bind, show (initial d.arguments.length).dummies = [] from rfl, hs, ctx]
  rfl

theorem declaration_read {sig : TermSignature} {terms : List TermEntry} {d : TheoremDecl}
    {entry : ThmEntry}
    (arities : ∀ i td, sig i = some td → arityOf terms i = some td.arguments.length)
    (ht : ∃ s, Preterm.HasType sig d.arguments d.conclusion [] s)
    (hyps : ∀ h ∈ d.hypotheses, ∃ s, Preterm.HasType sig d.arguments h [] s)
    (ok : declaration d = .ok entry) :
    Statements.theoremDecl terms entry = some d := by
  unfold declaration at ok
  cases h : descriptorsFrom 0 [] d.arguments with
  | error e => rw [h] at ok; cases ok
  | ok args =>
    rw [h] at ok
    obtain rfl := Except.ok.inj ok
    exact read_entry arities ht hyps h


/-- Successful proof compilation preserves the entire public statement,
including the dependency sets and the order of the premises. -/
theorem encode_read {sig : TermSignature} {terms : List TermEntry} {d : TheoremDecl}
    {rules : TheoremSignature} {dummies : Array Nat} {pf : ProofWitness} {r : Encoded}
    (arities : ∀ i td, sig i = some td → arityOf terms i = some td.arguments.length)
    (ht : ∃ s, Preterm.HasType sig d.arguments d.conclusion [] s)
    (hyps : ∀ h ∈ d.hypotheses, ∃ s, Preterm.HasType sig d.arguments h [] s)
    (ok : encode rules d dummies pf = .ok r) :
    Statements.theoremDecl terms r.entry = some d := by
  unfold encode at ok
  cases h : declaration d with
  | error e => rw [h] at ok; cases ok
  | ok t =>
    rw [h] at ok
    cases he : (emit ⟨rules,t.args.length,dummies⟩ d.hypotheses pf).run
        {next := t.args.length, bound := t.args.countP (·.bound)} with
    | error e => simp [bind, Except.bind, he] at ok
    | ok res =>
      simp [bind, Except.bind, he, pure, Except.pure] at ok
      subst r
      exact declaration_read arities ht hyps h

section Controls

example : (descriptorsFrom 0 [] [.regular 1 ∅, .bound 0, .regular 1 {1}, .bound 0,
    .regular 1 {1,3}]).toOption.map (fun xs => xs.map (·.deps)) =
      some [∅,{0},{0},{1},{0,1}] := by decide +kernel

example : (descriptorsFrom 0 [] [.bound 0, .regular 1 {2}, .bound 0]).toOption.isNone :=
  by decide +kernel

example : (descriptorsFrom 55 (List.range 55) [.bound 0]).toOption.isNone := by decide +kernel

end Controls


/-! ## Declaration order and the actual proof stream -/

private theorem cmd_nonempty (o n : Nat) : 0 < (Encode.command o n).length := by
  unfold Encode.command
  split
  · simp
  · split
    · simp
    · split <;> simp

private theorem packed_length (cs : List ProofCmd) :
    cs.length < (Encode.stream Encode.proofOp cs).length := by
  unfold Encode.stream
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons] at *
    have pos := cmd_nonempty (Encode.proofOp c).1 (Encode.proofOp c).2
    omega

private theorem push_eq {a b : Builder} {r : Encoded} (ok : a.push r = .ok b) :
    ∃ packet, Encode.statement .theoremDecl false true r.proof = .ok packet ∧
      r.proof.length < packet.size ∧
      b = ⟨a.base, a.publicEntries.push r.entry, a.body ++ packet⟩ := by
  unfold Builder.push at ok
  cases h : Encode.statement .theoremDecl false true r.proof with
  | error e => rw [h] at ok; cases ok
  | ok packet =>
    rw [h] at ok
    refine ⟨packet, rfl, ?_, (Except.ok.inj ok).symm⟩
    obtain ⟨body, stream, _, shape⟩ := Encode.theorem_shape h
    have length := congrArg ByteArray.size shape
    simp only [ByteArray.size_append, (Encode.checkedStream_ok _ stream).1, Encode.bytes_size] at length
    have := packed_length r.proof
    omega

private theorem end_read (pre : ByteArray) (defs : List Bool) (fuel terms : Nat) :
    Decode.statements (pre ++ Encode.bytes [0,0,0,0,0]) defs (fuel+1) pre.size terms = some [] := by
  have cmd := Encode.command_bytes pre (Encode.bytes [0,0,0,0]) 0 0 (by decide) (by decide)
  rw [ByteArray.append_assoc, ← Encode.bytes_append] at cmd
  change Decode.command (pre ++ Encode.bytes [0,0,0,0,0]) pre.size = some (0,0,_) at cmd
  rw [Decode.statements, cmd]
  rfl


private theorem body_mono (b start : Builder) (xs : List Encoded) :
    xs.foldlM Builder.push start = .ok b → start.body.size ≤ b.body.size := by
  induction xs generalizing start with
  | nil =>
    intro eq
    obtain rfl := Except.ok.inj eq
    exact Nat.le_refl _
  | cons x xs ih' =>
    intro eq
    rw [List.foldlM_cons] at eq
    cases hh : start.push x with
    | error e => rw [hh] at eq; cases eq
    | ok c =>
      rw [hh] at eq
      have step := ih' c eq
      obtain ⟨p,_,_,rfl⟩ := push_eq hh
      simp only [ByteArray.size_append] at step
      omega

/-- Read just the theorems added since a builder checkpoint. In particular
the available fuel may already have been depleted by reading a prefix. -/
theorem read_after_pushes (a b : Builder) (rs : List Encoded)
    (ok : rs.foldlM Builder.push a = .ok b) (head : ByteArray)
    (defs : List Bool) (terms fuel : Nat)
    (enough : (Encode.finish head b.body).size ≤ (head ++ a.body).size + fuel) :
    b.base = a.base ∧
    b.publicEntries.toList = a.publicEntries.toList ++ rs.map (·.entry) ∧
    ∃ tail, Encode.finish head b.body = (head ++ a.body) ++ tail ∧
      ∃ source, Decode.statements (Encode.finish head b.body) defs fuel
        (head ++ a.body).size terms = some source ∧
        source.map (fun d => (d.isLocal, d.statement)) =
          rs.map (fun r => (false, (⟨.theoremDecl, r.proof⟩ : Statement))) := by
  induction rs generalizing a fuel with
  | nil =>
    obtain rfl := Except.ok.inj ok
    refine ⟨rfl, by simp, Encode.bytes [0,0,0,0,0], rfl, [], ?_, rfl⟩
    cases fuel with
    | zero =>
      simp only [Encode.finish, ByteArray.size_append, Encode.bytes_size, List.length_cons,
        List.length_nil] at enough
      omega
    | succ k => exact end_read _ _ _ _
  | cons r rs ih =>
    rw [List.foldlM_cons] at ok
    cases h : a.push r with
    | error e => rw [h] at ok; cases ok
    | ok c =>
      rw [h] at ok
      obtain ⟨packet, write, size, rfl⟩ := push_eq h
      have tailOK : rs.foldlM Builder.push
          ⟨a.base, a.publicEntries.push r.entry, a.body ++ packet⟩ = .ok b := ok
      have mono := body_mono b _ _ tailOK
      simp only [Encode.finish, ByteArray.size_append, Encode.bytes_size, List.length_cons,
        List.length_nil] at enough mono
      cases fuel with
      | zero => omega
      | succ k =>
        obtain ⟨base, entries, tail, file, source, read, proof⟩ :=
          ih _ tailOK k (by simp only [Encode.finish, ByteArray.size_append, Encode.bytes_size,
            List.length_cons, List.length_nil]; omega)
        rw [← ByteArray.append_assoc] at file
        have readOne := Encode.theorem_read (head ++ a.body) tail write defs k terms (by omega)
        rw [← ByteArray.append_assoc] at read
        rw [show (head ++ a.body ++ packet).size = (head ++ a.body).size + packet.size from
          ByteArray.size_append] at read
        dsimp only at readOne
        rw [← file, read] at readOne
        refine ⟨base, ?_, packet ++ tail, file.trans ByteArray.append_assoc, ?_⟩
        · simpa only [Array.toList_push, List.append_assoc, List.singleton_append, List.map_cons] using entries
        · refine ⟨_, readOne, ?_⟩
          simp [proof]


/-- The actual file contains all new public theorem packets in table
order. Starting after the previously serialized library, the MMB reader
recovers precisely their original proof commands and the final END. -/
theorem Builder.finish_read {a b : Builder} {rs : List Encoded} {file : ByteArray}
    (ok : rs.foldlM Builder.push a = .ok b) (done : b.finish = .ok file)
    (defs : List Bool) (terms : Nat) :
    ∃ header, Encode.header {a.base with thms :=
        a.base.thms ++ (a.publicEntries.toList ++ rs.map (·.entry))} = .ok header ∧
      ∃ source, Decode.statements file defs (file.size+1)
        (header ++ a.body).size terms = some source ∧
        source.map (fun d => (d.isLocal, d.statement)) =
          rs.map (fun r => (false, (⟨.theoremDecl, r.proof⟩ : Statement))) := by
  dsimp only [Builder.finish] at done
  cases h : Encode.header {b.base with thms := b.base.thms ++ b.publicEntries.toList} with
  | error e => rw [h] at done; cases done
  | ok hdr =>
    rw [h] at done
    have eq : Encode.finish hdr b.body = file := Except.ok.inj done
    subst file
    obtain ⟨hb, hp, _, _, read⟩ := read_after_pushes a b rs ok hdr defs terms
      ((Encode.finish hdr b.body).size+1) (by omega)
    rw [hb, hp] at h
    exact ⟨hdr, h, read⟩


/-! ## Backward references

Count heap cells according to the proof machine. A reference is defined
only when its target has already been allocated. This check is independent
of both the writer's dictionary and the sorts or values in the heap. -/

/-- Count allocations and reject a reference past the current heap. -/
def heapStep (n : Nat) : ProofCmd → Option Nat
  | .ref i => if i < n then some n else none
  | c => some (n + c.heapGrowth)

private def Extends (a b : Output) : Prop :=
  ∃ suffix, b.code.toList = a.code.toList ++ suffix ∧
    suffix.foldlM heapStep a.next = some b.next

private theorem Extends.refl (a : Output) : Extends a a :=
  ⟨[], by simp, rfl⟩

private theorem Extends.trans {a b c : Output} (left : Extends a b) (right : Extends b c) :
    Extends a c := by
  obtain ⟨xs, px, sx⟩ := left
  obtain ⟨ys, py, sy⟩ := right
  refine ⟨xs ++ ys, by rw [py, px, List.append_assoc], ?_⟩
  rw [List.foldlM_append, sx]
  exact sy

private theorem Extends.same {a b : Output} (code : b.code.toList = a.code.toList)
    (n : b.next = a.next) : Extends a b :=
  ⟨[], by simp [code], by rw [n]; rfl⟩

private theorem Extends.one {a b : Output} {c : ProofCmd}
    (code : b.code = a.code.push c) (step : heapStep a.next c = some b.next) : Extends a b := by
  refine ⟨[c], by simp [code], ?_⟩
  rw [List.foldlM_cons, step]
  rfl

private theorem split_run {α β : Type} {x : Emit α} {f : α → Emit β}
    {a b : Output} {y : β} (ok : (x >>= f).run a = .ok (y,b)) :
    ∃ z t, x.run a = .ok (z,t) ∧ (f z).run t = .ok (y,b) := by
  rw [StateT.run_bind] at ok
  cases h : x.run a with
  | error e => rw [h] at ok; cases ok
  | ok r => rw [h] at ok; exact ⟨_,_,rfl,ok⟩

private theorem read_reference {i r : Nat} {a b : Output}
    (ok : (reference i).run a = .ok (r,b)) : Extends a b := by
  by_cases lt : i < a.next
  · have eq : (reference i).run a =
        .ok (i,{a with code := a.code.push (.ref i)}) := by
      simp [reference, StateT.run_bind, StateT.run_get, StateT.run_modify, not_le.mpr lt]
      rfl
    rw [eq] at ok
    cases ok
    exact Extends.one rfl (by simp [heapStep, lt])
  · have hv : i ≥ a.next := by omega
    simp [reference, StateT.run_bind, StateT.run_get, hv] at ok
    obtain ⟨_,_,fail,_⟩ := ok
    cases fail


private theorem read_save {k : Key} {c : ProofCmd} {a b : Output} {r : Nat}
    (add : ∀ n, heapStep n c = some (n+1)) (ok : (save k c).run a = .ok (r,b)) : Extends a b := by
  cases ok
  exact Extends.one rfl (add _)

/-- Shrinking a speculative suffix is valid only when it has allocated
no new slots. Its replacement still has to cite an earlier cell. -/
private theorem read_reuse {a t b : Output} {i r : Nat} (pre : Extends a t)
    (ok : (reuse ⟨a.code.size,a.next⟩ i).run t = .ok (r,b)) : Extends a b := by
  by_cases eq : t.next = a.next
  · have step : (reference i).run {t with code := t.code.shrink a.code.size} = .ok (r,b) := by
      simpa only [reuse, StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind, eq,
        ↓reduceIte] using ok
    apply Extends.trans _ (read_reference step)
    obtain ⟨suffix, code, _⟩ := pre
    apply Extends.same
    · simp only [Array.toList_shrink, code]
      simpa only [Array.length_toList] using List.take_left (l₁ := a.code.toList) (l₂ := suffix)
    · exact eq
  · simp [reuse, StateT.run_bind, StateT.run_get, eq] at ok
    cases ok

private theorem read_intern {a t b : Output} {f r : Nat} {xs : List Nat} (pre : Extends a t)
    (ok : (internTerm ⟨a.code.size,a.next⟩ f xs).run t = .ok (r,b)) : Extends a b := by
  simp only [internTerm, StateT.run_bind, StateT.run_get, pure_bind] at ok
  split at ok
  · exact read_reuse pre ok
  · exact pre.trans (read_save (fun _ => rfl) ok)


private theorem read_variable {a b : Output} {n i r : Nat} {dummies : Array Nat}
    (ok : (variableSlot n dummies i).run a = .ok (r,b)) : Extends a b := by
  simp only [variableSlot] at ok
  split at ok
  · exact read_reference ok
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ok
  split at ok
  · exact read_reference ok
  split at ok
  · simp only [StateT.run_bind, StateT.run_get, pure_bind] at ok
    split at ok
    · cases ok
    · exact (Extends.same (a := a) (b := {a with bound := a.bound + 1}) rfl rfl).trans
        (read_save (fun _ => rfl) ok)
  · cases ok


private def Advances {α : Type} (x : Emit α) : Prop :=
  ∀ ⦃a b r⦄, x.run a = .ok (r,b) → Extends a b

private theorem Advances.bind {α β : Type} {x : Emit α} {f : α → Emit β}
    (hx : Advances x) (hf : ∀ v, Advances (f v)) : Advances (x >>= f) := by
  intro a b r ok
  obtain ⟨z,t,h₁,h₂⟩ := split_run ok
  exact (hx h₁).trans (hf z h₂)

private theorem pure_advances {α : Type} (x : α) : Advances (pure x) := by
  intro a b r ok
  cases ok
  exact Extends.refl _

private theorem expression_advances (n : Nat) (ds : Array Nat) (t : Preterm) :
    Advances (expression n ds t) ∧ Advances (operands n ds t) := by
  induction t with
  | var i =>
    rw [expression, operands]
    constructor
    · exact fun {_ _ _} ok => read_variable ok
    · intro a b r ok; cases ok
  | term f =>
    rw [expression, operands]
    refine ⟨?_, pure_advances _⟩
    intro a b r ok
    obtain ⟨_,_,hm,hi⟩ := split_run ok
    cases hm
    exact read_intern (Extends.refl _) hi
  | app f x ihf ihx =>
    rw [expression, operands]
    constructor
    · intro a b r ok
      obtain ⟨_,_,hm,ho⟩ := split_run ok
      cases hm
      obtain ⟨⟨head,args⟩,_,hop,hx⟩ := split_run ho
      obtain ⟨_,_,he,hi⟩ := split_run hx
      exact read_intern ((ihf.2 hop).trans (ihx.1 he)) hi
    · apply ihf.2.bind
      rintro ⟨head,args⟩
      exact ihx.1.bind fun _ => pure_advances _


private theorem expressions_advance (n : Nat) (ds : Array Nat) (args : List Preterm) :
    Advances (args.mapM (expression n ds)) := by
  induction args with
  | nil => rw [List.mapM_nil]; exact pure_advances _
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact (expression_advances n ds x).1.bind fun _ => ih.bind fun _ => pure_advances _

mutual
private theorem proof_advances (i : Input) (p : ProofWitness) :
    Advances (witness i p) := by
  cases p with
  | hyp idx =>
    rw [witness]
    intro a b r ok
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at ok
    split at ok
    · exact read_reference ok
    · cases ok
  | conversion =>
    rw [witness]
    intro a b r ok
    cases ok
  | theoremApp id args ps =>
    rw [witness]
    intro a b r ok
    split at ok
    · rename_i decl hdecl
      cases ar : (decide (args.length = decl.arguments.length) && decide (ps.length = decl.hypotheses.length))
      · rw [ar] at ok; cases ok
      rw [ar] at ok
      obtain ⟨_,_,hm,ok⟩ := split_run ok
      cases hm
      obtain ⟨_,_,hp,ok⟩ := split_run ok
      obtain ⟨_,t,hx,ok⟩ := split_run ok
      have pre := (proofs_advance i ps hp).trans (expressions_advance _ _ args hx)
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at ok
      split at ok
      · have bump : Extends t {t with shared := t.shared + 1} := Extends.same rfl rfl
        exact read_reuse (pre.trans bump) ok
      · split at ok
        · obtain ⟨_,u,he,hs⟩ := split_run ok
          have bump : Extends u {u with applications := u.applications + 1} :=
            Extends.same rfl rfl
          exact pre.trans ((expression_advances _ _ _).1 he |>.trans
            (bump.trans (read_save (fun _ => rfl) hs)))
        · cases ok
    · cases ok
termination_by structural p

private theorem proofs_advance (i : Input) (ps : List ProofWitness) :
    Advances (witnesses i ps) := by
  cases ps with
  | nil => rw [witnesses]; exact pure_advances _
  | cons p ps =>
    rw [witnesses]
    exact (proof_advances i p).bind fun _ => (proofs_advance i ps).bind fun _ => pure_advances _
termination_by structural ps
end


private theorem advances_forIn {α β : Type} (xs : List α) (init : β)
    (f : α → β → Emit (ForInStep β)) (hf : ∀ x a, Advances (f x a)) :
    Advances (forIn xs init f) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact pure_advances _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply (hf x init).bind
    intro step
    cases step with
    | done => exact pure_advances _
    | yield => exact ih _

private theorem emit_advances (i : Input) (hs : List Preterm) (p : ProofWitness) :
    Advances (emit i hs p) := by
  unfold emit
  apply Advances.bind
  · apply advances_forIn
    intro h _
    apply (expression_advances _ _ h).1.bind
    intro _ a b r ok
    cases ok
    exact Extends.one rfl rfl
  · intro _
    apply (proof_advances i p).bind
    intro _
    exact pure_advances _

/-- All heap references in a successfully compiled proof point backwards,
including those created by sharing. The final allocation count is exact. -/
theorem encode_heap {rules : TheoremSignature} {d : TheoremDecl}
    {ds : Array Nat} {pf : ProofWitness} {r : Encoded}
    (ok : encode rules d ds pf = .ok r) :
    r.proof.foldlM heapStep r.entry.args.length = some r.heapSize := by
  unfold encode at ok
  cases h : declaration d with
  | error e => rw [h] at ok; cases ok
  | ok t =>
    rw [h] at ok
    cases he : (emit ⟨rules,t.args.length,ds⟩ d.hypotheses pf).run
        {next := t.args.length, bound := t.args.countP (·.bound)} with
    | error e => simp [bind, Except.bind, he] at ok
    | ok res =>
      simp [bind, Except.bind, he, pure, Except.pure] at ok
      subst r
      obtain ⟨_, code, count⟩ := emit_advances _ _ _ he
      simp only [List.nil_append] at code
      exact code.symm ▸ count


theorem heapStep_run {t : Tables} {m : Mode} {a b : State} {cs : List ProofCmd} {n : Nat}
    (size : cs.foldlM heapStep a.heap.length = some n) (ok : run t m a cs = some b) :
    b.heap.length = n := by
  induction cs generalizing a with
  | nil => simp [run] at ok; subst b; exact Option.some.inj size
  | cons c cs ih =>
    rw [run] at ok
    obtain ⟨mid, stepOK, rest⟩ := Option.bind_eq_some_iff.mp ok
    rw [List.foldlM_cons] at size
    apply ih _ rest
    rw [step_heap_length stepOK]
    cases c with
    | ref i =>
      rw [heapStep] at size
      split at size
      · exact size
      · cases size
    | _ => exact size

/-- At every reachable reference in the emitted program, the actual
machine has already allocated the referenced cell. No successful execution
of the reference or of the following commands is assumed. -/
theorem reference_allocated {rules : TheoremSignature} {d : TheoremDecl}
    {ds : Array Nat} {pf : ProofWitness} {r : Encoded}
    (ok : encode rules d ds pf = .ok r)
    {before after : List ProofCmd} {idx : Nat}
    (atRef : r.proof = before ++ .ref idx :: after)
    {t : Tables} {m : Mode} {a b : State}
    (size : a.heap.length = r.entry.args.length)
    (executed : run t m a before = some b) :
    ∃ cell, b.heap[idx]? = some cell := by
  have count := encode_heap ok
  rw [atRef, ← size, List.foldlM_append] at count
  obtain ⟨n,hpre,hpost⟩ := Option.bind_eq_some_iff.mp count
  have len := heapStep_run hpre executed
  rw [List.foldlM_cons,heapStep] at hpost
  split at hpost
  · have lt : idx < b.heap.length := by omega
    exact ⟨_, List.getElem?_eq_getElem lt⟩
  · cases hpost

example : [ProofCmd.dummy 0, .ref 1].foldlM heapStep 1 = some 2 := by decide +kernel
example : [ProofCmd.ref 1, .dummy 0].foldlM heapStep 1 = none := by decide +kernel


/-! ## Each public proof derives its own statement over the fixed theory -/

open Mettapedia.Languages.MM0.MeTTa.ExecutedSoundness
open Mettapedia.Languages.MM0.MeTTa.MMBStateScopeSoundness (dummySorts)

theorem matchesLibrary_sound {T : Theory} {base : Tables} (ok : matchesLibrary T base = true) :
    KernelDeclarations T.termSignature (fun _ => none) T.theoremSignature base := by
  simp only [matchesLibrary, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨_,arity⟩, terms⟩, rules⟩ := ok
  constructor
  · intro i e he
    obtain ⟨_, key⟩ := terms (e,i) (List.mem_zipIdx_iff_getElem?.mpr he)
    cases h : Statements.termDecl base.terms e with
    | none => simp [h] at key
    | some pair =>
      rcases pair with ⟨d,_ | b⟩
      · exact ⟨d, none, rfl, by simpa [h] using key⟩
      · simp [h] at key
  · intro i e _ he hv
    obtain ⟨noBody, _⟩ := terms (e,i) (List.mem_zipIdx_iff_getElem?.mpr he)
    simp [hv] at noBody
  · intro i e he
    have key := rules (e,i) (List.mem_zipIdx_iff_getElem?.mpr he)
    cases h : Statements.theoremDecl base.terms e with
    | none => simp [h] at key
    | some d => exact ⟨d, rfl, by simpa [h] using key⟩
  · intro i d lookup
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp lookup
    exact of_decide_eq_true (by simpa using arity (i,d) (by simp [eq]))

private theorem step_restrict {t : Tables} {m : Mode} {s : State} {c : ProofCmd}
    {n k : Nat} (le : n ≤ k) (fixed : withinLibrary n c = true) :
    step {t with thms := t.thms.take n} m s c =
      step {t with thms := t.thms.take k} m s c := by
  cases c with
  | thm i | thmSave i =>
    have lt : i < n := of_decide_eq_true fixed
    simp only [step, stepThm, List.getElem?_take_of_lt lt,
      List.getElem?_take_of_lt (lt.trans_le le)]
  | _ => rfl

theorem run_restrict {t : Tables} {m : Mode} {s : State} {cs : List ProofCmd}
    {n k : Nat} (le : n ≤ k) (fixed : cs.all (withinLibrary n) = true) :
    run {t with thms := t.thms.take n} m s cs =
      run {t with thms := t.thms.take k} m s cs := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [List.all_cons, Bool.and_eq_true] at fixed
    obtain ⟨hc,hs⟩ := fixed
    rw [run, run, step_restrict le hc]
    simp only [ih hs]

theorem checkAssertion_restrict {t : Tables} {e : ThmEntry} {cs : List ProofCmd}
    {n k : Nat} (le : n ≤ k) (fixed : cs.all (withinLibrary n) = true) :
    checkAssertion {t with thms := t.thms.take n} e cs false =
      checkAssertion {t with thms := t.thms.take k} e cs false := by
  unfold checkAssertion
  simp only [run_restrict (t := t) le fixed]
  rfl

private theorem statement_ctx {table : List TermEntry} {e : ThmEntry} {d : TheoremDecl}
    (read : Statements.theoremDecl table e = some d) : Statements.context e.args = d.arguments := by
  unfold Statements.theoremDecl at read
  obtain ⟨⟨c, state, rest⟩,_, read⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at read
  split at read
  · cases read
  obtain ⟨hs, _, read⟩ := Option.bind_eq_some_iff.mp read
  cases read
  rfl


/-- Each theorem is checked with precisely the fixed library available.
The only local syntax carried across is its own dummy variable context. -/
theorem public_checked {t : Tables} {n i : Nat} {ss : List Statement} {ds : List TheoremDecl}
    (le : n ≤ i)
    (claims : matchesPublic n t.terms (t.thms.drop i) ss ds = true)
    (ok : verifyFrom t t.sorts.length t.terms.length i ss = true)
    {d : TheoremDecl} (member : d ∈ ds) :
    ∃ e p, Statements.theoremDecl t.terms e = some d ∧
      checkAssertion {t with thms := t.thms.take n} e p false = true := by
  induction ds generalizing i ss with
  | nil => simp at member
  | cons h hs ih =>
    cases ss with
    | nil => cases tmp : t.thms.drop i <;> rw [tmp] at claims <;> cases claims
    | cons s ss =>
      cases drop : t.thms.drop i with
      | nil => rw [drop] at claims; cases claims
      | cons e es =>
        rw [drop, matchesPublic] at claims
        simp only [Bool.and_eq_true, beq_iff_eq] at claims
        obtain ⟨⟨⟨kind,localProof⟩,decoded⟩,tail⟩ := claims
        have get : t.thms[i]? = some e := by
          have head : (t.thms.drop i)[0]? = some e := by rw [drop]; rfl
          rw [List.getElem?_drop] at head
          exact head
        simp only [verifyFrom, kind, get, List.take_length, Bool.and_eq_true] at ok
        rcases List.mem_cons.mp member with rfl | later
        · exact ⟨e, s.proof, decoded, (checkAssertion_restrict le localProof).trans ok.1⟩
        · have rest : t.thms.drop (i+1) = es := by
            simpa using congrArg (List.drop 1) drop
          rw [← rest] at tail
          exact ih (by omega) tail ok.2 later

example : [ProofCmd.thm 0, .thmSave 1].all (withinLibrary 2) = true := by decide +kernel
example : [ProofCmd.thm 2].all (withinLibrary 2) = false := by decide +kernel
example : [ProofCmd.thmSave 2].all (withinLibrary 2) = false := by decide +kernel

/-! ## Local helper theorems and conservative elimination back to the fixed library -/

private def SlotsBelow (bound : Nat) (slots : List (Option Preterm)) : Prop :=
  ∀ s ∈ slots, ∀ e, s = some e → Preterm.VarsBelow bound e

private theorem slotsBelow_mono {a b : Nat} (hle : a ≤ b) {slots : List (Option Preterm)}
    (h : SlotsBelow a slots) : SlotsBelow b slots :=
  fun s hs e he => (h s hs e he).mono hle

private theorem slotsBelow_append {bound : Nat} {s1 s2 : List (Option Preterm)}
    (h1 : SlotsBelow bound s1) (h2 : SlotsBelow bound s2) :
    SlotsBelow bound (s1 ++ s2) := by
  intro s hs e he
  rcases List.mem_append.mp hs with hm | hm
  · exact h1 s hm e he
  · exact h2 s hm e he

private theorem mem_of_mem_set {α : Type} {l : List α} {i : Nat} {x y : α}
    (h : y ∈ l.set i x) : y ∈ l ∨ y = x := by
  induction l generalizing i with
  | nil => cases h
  | cons a as ih =>
      cases i with
      | zero =>
          rcases List.mem_cons.mp h with rfl | hm
          · exact .inr rfl
          · exact .inl (List.mem_cons_of_mem a hm)
      | succ i =>
          rcases List.mem_cons.mp h with rfl | hm
          · exact .inl (List.mem_cons_self ..)
          · rcases ih hm with h1 | h2
            · exact .inl (List.mem_cons_of_mem a h1)
            · exact .inr h2

private theorem slotsBelow_set {bound : Nat} {slots : List (Option Preterm)}
    (h : SlotsBelow bound slots) (idx : Nat) {e : Preterm} (he : Preterm.VarsBelow bound e) :
    SlotsBelow bound (slots.set idx (some e)) := by
  intro s hs e' he'
  rcases mem_of_mem_set hs with hm | hEq
  · exact h s hm e' he'
  · rw [hEq] at he'
    cases he'
    exact he

mutual

private theorem decodeExpr_varsBelow
    {arity : Nat → Option Nat} {arguments fuel : Nat}
    {state next : Statements.Decoding} {cmds rest : List UnifyCmd} {e : Preterm}
    (hSlots : SlotsBelow (arguments + state.dummies.length) state.slots)
    (hDec : decodeExpr arity arguments fuel state cmds = some (e, next, rest)) :
    state.dummies.length ≤ next.dummies.length ∧
      Preterm.VarsBelow (arguments + next.dummies.length) e ∧
      SlotsBelow (arguments + next.dummies.length) next.slots := by
  cases fuel with
  | zero => simp [decodeExpr] at hDec
  | succ fuel =>
      cases cmds with
      | nil => simp [decodeExpr] at hDec
      | cons cmd cmds =>
          cases cmd with
          | hyp => simp [decodeExpr] at hDec
          | ref index =>
              simp only [decodeExpr, Option.bind_eq_bind, Option.pure_def] at hDec
              cases hget : state.slots[index]?.bind id with
              | none =>
                  rw [hget] at hDec
                  cases hDec
              | some v =>
                  rw [hget] at hDec
                  simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hDec
                  obtain ⟨rfl, rfl, rfl⟩ := hDec
                  cases hlk : state.slots[index]? with
                  | none => simp [hlk] at hget
                  | some ov =>
                      rw [hlk] at hget
                      dsimp only [Option.bind_some, id] at hget
                      exact ⟨Nat.le_refl _, hSlots ov (List.mem_of_getElem? hlk) v hget, hSlots⟩
          | dummy sort =>
              simp only [decodeExpr, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
                Prod.mk.injEq] at hDec
              obtain ⟨rfl, rfl, rfl⟩ := hDec
              have hLen : (state.dummies ++ [sort]).length = state.dummies.length + 1 := by simp
              have hVar : Preterm.VarsBelow (arguments + (state.dummies ++ [sort]).length)
                  (.var (arguments + state.dummies.length)) := by
                rw [hLen]
                simp only [Preterm.VarsBelow]
                omega
              refine ⟨by dsimp only; rw [hLen]; omega, hVar, ?_⟩
              refine slotsBelow_append (slotsBelow_mono (by dsimp only; rw [hLen]; omega) hSlots) ?_
              intro s hs e' he'
              simp only [List.mem_singleton] at hs
              rw [hs] at he'
              cases he'
              exact hVar
          | term t =>
              simp only [decodeExpr, Option.bind_eq_bind, Option.pure_def] at hDec
              cases har : arity t with
              | none => simp [har] at hDec
              | some cnt =>
                  rw [har] at hDec
                  dsimp only [Option.bind_some] at hDec
                  cases hArgs : decodeExprs arity arguments fuel cnt state cmds with
                  | none => simp [hArgs] at hDec
                  | some triple =>
                      rcases triple with ⟨args, next', rest'⟩
                      simp only [hArgs, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hDec
                      obtain ⟨rfl, rfl, rfl⟩ := hDec
                      obtain ⟨hle, hAll, hSlots'⟩ := decodeExprs_varsBelow hSlots hArgs
                      exact ⟨hle, (Preterm.varsBelow_applyArgs _ _ _).mpr
                        ⟨by simp [Preterm.VarsBelow], hAll⟩, hSlots'⟩
          | termSave t =>
              simp only [decodeExpr, Option.bind_eq_bind, Option.pure_def] at hDec
              cases har : arity t with
              | none => simp [har] at hDec
              | some cnt =>
                  rw [har] at hDec
                  dsimp only [Option.bind_some] at hDec
                  have hSlots0 : SlotsBelow (arguments + state.dummies.length)
                      (state.slots ++ [none]) := by
                    refine slotsBelow_append hSlots ?_
                    intro s hs e' he'
                    simp only [List.mem_singleton] at hs
                    rw [hs] at he'
                    cases he'
                  cases hArgs : decodeExprs arity arguments fuel cnt
                      { state with slots := state.slots ++ [none] } cmds with
                  | none => simp [hArgs] at hDec
                  | some triple =>
                      rcases triple with ⟨args, next', rest'⟩
                      simp only [hArgs, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hDec
                      obtain ⟨rfl, rfl, rfl⟩ := hDec
                      obtain ⟨hle, hAll, hSlots'⟩ := decodeExprs_varsBelow hSlots0 hArgs
                      have hApp : Preterm.VarsBelow (arguments + next'.dummies.length)
                          (Preterm.applyArgs (.term t) args) :=
                        (Preterm.varsBelow_applyArgs _ _ _).mpr ⟨by simp [Preterm.VarsBelow], hAll⟩
                      exact ⟨hle, hApp, slotsBelow_set hSlots' state.slots.length hApp⟩

private theorem decodeExprs_varsBelow
    {arity : Nat → Option Nat} {arguments fuel count : Nat}
    {state next : Statements.Decoding} {cmds rest : List UnifyCmd} {es : List Preterm}
    (hSlots : SlotsBelow (arguments + state.dummies.length) state.slots)
    (hDec : decodeExprs arity arguments fuel count state cmds = some (es, next, rest)) :
    state.dummies.length ≤ next.dummies.length ∧
      (∀ e ∈ es, Preterm.VarsBelow (arguments + next.dummies.length) e) ∧
      SlotsBelow (arguments + next.dummies.length) next.slots := by
  cases count with
  | zero =>
      simp only [decodeExprs, Option.some.injEq, Prod.mk.injEq] at hDec
      obtain ⟨rfl, rfl, rfl⟩ := hDec
      exact ⟨Nat.le_refl _, by simp, hSlots⟩
  | succ count =>
      cases fuel with
      | zero => simp [decodeExprs] at hDec
      | succ fuel =>
          simp only [decodeExprs, Option.bind_eq_bind, Option.pure_def] at hDec
          cases hFirst : decodeExpr arity arguments fuel state cmds with
          | none => simp [hFirst] at hDec
          | some p1 =>
              rcases p1 with ⟨first, mid, rest1⟩
              simp only [hFirst, Option.bind_some] at hDec
              cases hRest : decodeExprs arity arguments fuel count mid rest1 with
              | none => simp [hRest] at hDec
              | some p2 =>
                  rcases p2 with ⟨tail, fin, rest2⟩
                  simp only [hRest, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hDec
                  obtain ⟨rfl, rfl, rfl⟩ := hDec
                  obtain ⟨hle1, hFirstB, hSlots1⟩ := decodeExpr_varsBelow hSlots hFirst
                  obtain ⟨hle2, hTailB, hSlots2⟩ := decodeExprs_varsBelow hSlots1 hRest
                  refine ⟨Nat.le_trans hle1 hle2, ?_, hSlots2⟩
                  intro e he
                  rcases List.mem_cons.mp he with rfl | hm
                  · exact hFirstB.mono (Nat.add_le_add_left hle2 arguments)
                  · exact hTailB e hm

end

private theorem decodeHyps_varsBelow
    {arity : Nat → Option Nat} {arguments fuel : Nat}
    {state : Statements.Decoding} {cmds : List UnifyCmd} {hs : List Preterm}
    (hD0 : state.dummies = [])
    (hSlots : SlotsBelow arguments state.slots)
    (hDec : decodeHyps arity arguments fuel state cmds = some hs) :
    ∀ h ∈ hs, Preterm.VarsBelow arguments h := by
  induction fuel generalizing state cmds hs with
  | zero =>
      cases cmds with
      | nil =>
          simp only [decodeHyps, Option.some.injEq] at hDec
          subst hDec; simp
      | cons _ _ => simp [decodeHyps] at hDec
  | succ fuel ih =>
      cases cmds with
      | nil =>
          simp only [decodeHyps, Option.some.injEq] at hDec
          subst hDec; simp
      | cons cmd cmds =>
          cases cmd with
          | hyp =>
              simp only [decodeHyps, Option.bind_eq_bind, Option.pure_def] at hDec
              cases hOne : decodeExpr arity arguments fuel state cmds with
              | none => simp [hOne] at hDec
              | some p =>
                  rcases p with ⟨hyp, mid, rest⟩
                  simp only [hOne, Option.bind_some] at hDec
                  split at hDec
                  · cases hDec
                  rename_i hNoD
                  have hMidD : mid.dummies = [] := by
                    cases hm : mid.dummies with
                    | nil => rfl
                    | cons x xs => exact absurd (by simp [hm]) hNoD
                  have hSlots0 : SlotsBelow (arguments + state.dummies.length) state.slots := by
                    simpa [hD0] using hSlots
                  obtain ⟨_, hHypB, hMidSlots⟩ := decodeExpr_varsBelow hSlots0 hOne
                  simp only [hMidD, List.length_nil, Nat.add_zero] at hHypB hMidSlots
                  cases hEar : decodeHyps arity arguments fuel mid rest with
                  | none => simp [hEar] at hDec
                  | some earlier =>
                      simp only [hEar, Option.bind_some, Option.some.injEq] at hDec
                      subst hDec
                      intro h hm
                      rcases List.mem_append.mp hm with h1 | h2
                      · exact ih hMidD hMidSlots hEar h h1
                      · simp only [List.mem_singleton] at h2
                        subst h2
                        exact hHypB
          | _ => simp [decodeHyps] at hDec

private theorem theoremDecl_varsBelow {terms : List TermEntry} {e : ThmEntry} {d : TheoremDecl}
    (h : Statements.theoremDecl terms e = some d) :
    (∀ hyp ∈ d.hypotheses, Preterm.VarsBelow d.arguments.length hyp) ∧
      Preterm.VarsBelow d.arguments.length d.conclusion := by
  unfold Statements.theoremDecl at h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  cases hC : decodeExpr (arityOf terms) e.args.length (2 * e.unify.length + 2)
      (initial e.args.length) e.unify with
  | none => simp [hC] at h
  | some p =>
      rcases p with ⟨concl, st, rest⟩
      simp only [hC, Option.bind_some] at h
      split at h
      · cases h
      rename_i hNoD
      have hStD : st.dummies = [] := by
        cases hm : st.dummies with
        | nil => rfl
        | cons x xs => exact absurd (by simp [hm]) hNoD
      cases hH : decodeHyps (arityOf terms) e.args.length (2 * e.unify.length + 2) st rest with
      | none => simp [hH] at h
      | some hyps =>
          simp only [hH, Option.bind_some, Option.some.injEq] at h
          subst h
          have hInitSlots : SlotsBelow (e.args.length + (initial e.args.length).dummies.length)
              (initial e.args.length).slots := by
            intro s hs e' he'
            simp only [initial, List.mem_map, List.mem_range] at hs
            obtain ⟨pos, hPos, rfl⟩ := hs
            cases he'
            simp only [Preterm.VarsBelow, initial, List.length_nil, Nat.add_zero]
            exact hPos
          obtain ⟨_, hConclB, hStSlots⟩ := decodeExpr_varsBelow hInitSlots hC
          simp only [hStD, List.length_nil, Nat.add_zero] at hConclB hStSlots
          have hHypsB := decodeHyps_varsBelow hStD hStSlots hH
          have hArgLen : (Statements.context e.args).length = e.args.length := by
            simp [Statements.context]
          simpa [hArgLen] using And.intro hHypsB hConclB

private theorem loadArgs_step_deps (sorts : List SortInfo) (l : List (ExprType × Nat))
    (st fin : State)
    (hok : l.foldlM (fun state (p : ExprType × Nat) => do
      let info ← sorts[p.1.sort]?
      if p.1.bound then
        if info.strict = false ∧ p.1.deps = {state.nextBound} then
          let (state, e) := state.alloc ⟨.var p.2, p.1⟩
          some { state with
            heap := state.heap ++ [.expr e], nextBound := state.nextBound + 1
            varCount := state.varCount + 1 }
        else none
      else if p.1.deps ⊆ Finset.range state.nextBound then
          let (state, e) := state.alloc ⟨.var p.2, p.1⟩
          some { state with heap := state.heap ++ [.expr e], varCount := state.varCount + 1 }
        else none) st = some fin) :
    fin.nextBound = st.nextBound + (l.filter (·.1.bound)).length ∧
      ∀ p ∈ l, p.1.bound = false → ∀ r ∈ p.1.deps, r < st.nextBound + (l.filter (·.1.bound)).length := by
  induction l generalizing st with
  | nil =>
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hok
      subst hok
      simp
  | cons hd tl ih =>
      simp only [List.foldlM_cons, Option.bind_eq_bind] at hok
      cases hInfo : sorts[hd.1.sort]? with
      | none => simp [hInfo] at hok
      | some info =>
          simp only [hInfo, Option.bind_some] at hok
          cases hB : hd.1.bound with
          | true =>
              simp only [hB, ↓reduceIte] at hok
              split at hok
              · rename_i hCond
                simp only [Option.bind_some] at hok
                obtain ⟨hFin, hRest⟩ := ih _ hok
                simp only [State.alloc] at hFin hRest
                have hFilt : ((hd :: tl).filter (·.1.bound)).length =
                    (tl.filter (·.1.bound)).length + 1 := by
                  simp [hB]
                refine ⟨by simp [hFin, hFilt]; omega, ?_⟩
                intro p hp hpF r hr
                rcases List.mem_cons.mp hp with rfl | htl
                · simp [hB] at hpF
                · have := hRest p htl hpF r hr
                  simp only [hFilt] at *
                  omega
              · simp at hok
          | false =>
              simp only [hB, Bool.false_eq_true, ↓reduceIte] at hok
              split at hok
              · rename_i hSub
                simp only [Option.bind_some] at hok
                obtain ⟨hFin, hRest⟩ := ih _ hok
                simp only [State.alloc] at hFin hRest
                have hFilt : ((hd :: tl).filter (·.1.bound)).length =
                    (tl.filter (·.1.bound)).length := by
                  simp [hB]
                refine ⟨by simpa [hFilt] using hFin, ?_⟩
                intro p hp hpF r hr
                rcases List.mem_cons.mp hp with rfl | htl
                · have hrLt : r < st.nextBound := Finset.mem_range.mp (hSub hr)
                  rw [hFilt]
                  omega
                · simpa [hFilt] using hRest p htl hpF r hr
              · simp at hok

private theorem loadArgs_context_depsBelow {sorts : List SortInfo} {args : List ExprType}
    {loaded : State} (h : loadArgs sorts args = some loaded) :
    (Statements.context args).DepsBelow := by
  obtain ⟨_, hDeps⟩ := loadArgs_step_deps sorts args.zipIdx ⟨[], [], [], [], 0, 0⟩ loaded h
  have hBoundPosLen : (Statements.boundPositions args).length =
      (args.zipIdx.filter (·.1.bound)).length := by
    simp [Statements.boundPositions]
  have hBoundPosLt : ∀ p ∈ Statements.boundPositions args, p < args.length := by
    intro p hp
    simp only [Statements.boundPositions, List.mem_map, List.mem_filter] at hp
    obtain ⟨⟨t, pos⟩, ⟨hMem, _⟩, rfl⟩ := hp
    have hZ := List.mem_zipIdx_iff_getElem?.mp hMem
    exact (List.getElem?_eq_some_iff.mp hZ).1
  intro i sort deps hget d hd
  simp only [Statements.context, List.length_map, List.getElem?_map] at hget ⊢
  cases hArg : args[i]? with
  | none => simp [hArg] at hget
  | some t =>
      simp only [hArg, Option.map_some, Option.some.injEq] at hget
      unfold Statements.binder at hget
      cases hTB : t.bound with
      | true => simp [hTB] at hget
      | false =>
          simp only [hTB, Bool.false_eq_true, ↓reduceIte, Binder.regular.injEq] at hget
          obtain ⟨_, rfl⟩ := hget
          obtain ⟨r, hrMem, rfl⟩ := Finset.mem_image.mp hd
          have hPairMem : (t, i) ∈ args.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hArg
          have hrLt : r < (Statements.boundPositions args).length := by
            rw [hBoundPosLen]
            simpa using hDeps (t, i) hPairMem hTB r hrMem
          have hGetD : (Statements.boundPositions args).getD r r =
              (Statements.boundPositions args)[r] := by
            simp [List.getD, List.getElem?_eq_getElem hrLt]
          rw [hGetD]
          exact hBoundPosLt _ (List.getElem_mem hrLt)

private def AllowedSort (T : Theory) (s : Nat) : Prop :=
  ∃ info, T.sortSignature s = some info ∧ info.strict = false ∧ info.free = false

private def prefixSig (T : Theory) (n : Nat) (t : Tables) (k : Nat) : TheoremSignature :=
  fun i =>
    if i < n then T.theoremSignature i
    else if i < k then (t.thms[i]?).bind (Statements.theoremDecl t.terms)
    else none

private theorem kernelDeclarations_prefixSig {T : Theory} {n k : Nat} {t : Tables}
    (_hle : n ≤ k)
    (hBase : KernelDeclarations T.termSignature (fun _ => none) T.theoremSignature
      {t with thms := t.thms.take n})
    (hMid : ∀ j, n ≤ j → j < k → ∀ e, t.thms[j]? = some e →
      ∃ d, Statements.theoremDecl t.terms e = some d) :
    KernelDeclarations T.termSignature (fun _ => none) (prefixSig T n t k)
      {t with thms := t.thms.take k} where
  terms := hBase.terms
  definitions := hBase.definitions
  arities := hBase.arities
  theorems := by
    intro i e he
    have hiLt : i < k := by
      have := (List.getElem?_eq_some_iff.mp he).1
      rw [List.length_take] at this
      omega
    have heOrig : t.thms[i]? = some e := by
      rwa [List.getElem?_take_of_lt hiLt] at he
    by_cases hIn : i < n
    · have heTake : (t.thms.take n)[i]? = some e := by
        rw [List.getElem?_take_of_lt hIn]; exact heOrig
      obtain ⟨d, hRead, hSig⟩ := hBase.theorems i e heTake
      exact ⟨d, hRead, by simp [prefixSig, hIn, hSig]⟩
    · have hGe : n ≤ i := Nat.not_lt.mp hIn
      obtain ⟨d, hRead⟩ := hMid i hGe hiLt e heOrig
      exact ⟨d, hRead, by simp [prefixSig, hIn, hiLt, heOrig, hRead]⟩

private theorem dummy_flags {t : Tables} {m : Mode} {a b : State} {cs : List ProofCmd}
    (exec : run t m a cs = some b) {s : Nat} (mem : s ∈ dummySorts cs) :
    ∃ info, t.sorts[s]? = some info ∧ info.strict = false ∧ info.free = false := by
  induction cs generalizing a with
  | nil => simp [dummySorts] at mem
  | cons c cs ih =>
    rw [run] at exec
    obtain ⟨mid, stepOK, rest⟩ := Option.bind_eq_some_iff.mp exec
    by_cases tail : s ∈ dummySorts cs
    · exact ih rest tail
    unfold dummySorts at mem tail
    cases c <;> simp [tail] at mem
    subst s
    obtain ⟨info,get,strict,free,_⟩ :=
      Mettapedia.Languages.MM0.MeTTa.MMBStateScopeSoundness.step_dummy_shape _ _ _ _ _ stepOK
    exact ⟨info,get,strict,free⟩

private theorem postLibrary_derives_with_sorts
    {T : Theory} {n : Nat} {t : Tables}
    (hFlags : matchesSorts T t.sorts = true)
    (hBase : KernelDeclarations T.termSignature (fun _ => none) T.theoremSignature
      {t with thms := t.thms.take n})
    {k : Nat} (hle : n ≤ k)
    {allowed : Array Bool}
    {ss : List Decode.DecodedStatement} {ds : List TheoremDecl}
    (hClaims : matchesPostLibrary allowed t.terms (t.thms.drop k) ss ds = true)
    (hRun : verifyFrom t t.sorts.length t.terms.length k (Decode.proofStatements ss) = true)
    (hPast : ∀ j, n ≤ j → j < k → ∀ e, t.thms[j]? = some e →
      ∃ d, Statements.theoremDecl t.terms e = some d ∧
        (∀ h ∈ d.hypotheses, Preterm.VarsBelow d.arguments.length h) ∧
        Preterm.VarsBelow d.arguments.length d.conclusion ∧
        ∃ dummies : List Nat, (∀ s ∈ dummies, AllowedSort T s) ∧
          Derives T.termSignature (fun _ => none) T.theoremSignature
            (d.arguments ++ dummies.map Binder.bound) d.hypotheses d.conclusion)
    {d : TheoremDecl} (member : d ∈ ds) :
    ∃ dummies : List Nat, (∀ s ∈ dummies, AllowedSort T s) ∧
      Derives T.termSignature (fun _ => none) T.theoremSignature
        (d.arguments ++ dummies.map Binder.bound) d.hypotheses d.conclusion := by
  induction ss generalizing k allowed ds with
  | nil =>
      cases hdrop : t.thms.drop k <;> cases ds <;> simp [hdrop, matchesPostLibrary] at hClaims
      cases member
  | cons s ss ih =>
      cases hdrop : t.thms.drop k with
      | nil => simp [hdrop, matchesPostLibrary] at hClaims
      | cons e es =>
          have hGetK : t.thms[k]? = some e := by
            have h0 : (t.thms.drop k)[0]? = some e := by rw [hdrop]; rfl
            rwa [List.getElem?_drop, Nat.add_zero] at h0
          have hRestDrop : t.thms.drop (k + 1) = es := by
            have := congrArg (List.drop 1) hdrop
            simpa [List.drop_drop, Nat.add_comm] using this
          unfold matchesPostLibrary at hClaims
          rw [hdrop] at hClaims
          dsimp only at hClaims
          by_cases hKind : s.statement.kind != .theoremDecl
          · simp [hKind] at hClaims
          have hIsThm : s.statement.kind = .theoremDecl := by
            cases hk : s.statement.kind <;> simp [hk] at hKind ⊢
          simp only [hKind, Bool.false_eq_true, ↓reduceIte] at hClaims
          by_cases hAllow : !s.statement.proof.all (withinAllowed allowed)
          · simp [hAllow] at hClaims
          simp only [hAllow, Bool.false_eq_true, ↓reduceIte] at hClaims
          simp only [Decode.proofStatements, List.map_cons, verifyFrom, hIsThm, hGetK,
            List.take_length, Bool.and_eq_true] at hRun
          have hCheck : checkAssertion {t with thms := t.thms.take k} e s.statement.proof false = true :=
            hRun.1
          have hTailRun : verifyFrom t t.sorts.length t.terms.length (k + 1)
              (Decode.proofStatements ss) = true := hRun.2
          have hKD : KernelDeclarations T.termSignature (fun _ => none) (prefixSig T n t k)
              {t with thms := t.thms.take k} :=
            kernelDeclarations_prefixSig hle hBase (fun j hj1 hj2 ej hej =>
              let ⟨dj, hdj, _⟩ := hPast j hj1 hj2 ej hej
              ⟨dj, hdj⟩)
          have hStepDerives : ∀ {dk : TheoremDecl}, Statements.theoremDecl t.terms e = some dk →
              (∀ h ∈ dk.hypotheses, Preterm.VarsBelow dk.arguments.length h) ∧
              Preterm.VarsBelow dk.arguments.length dk.conclusion ∧
              ∃ dummies : List Nat, (∀ s ∈ dummies, AllowedSort T s) ∧
                Derives T.termSignature (fun _ => none) T.theoremSignature
                  (dk.arguments ++ dummies.map Binder.bound) dk.hypotheses dk.conclusion := by
            intro dk hRead
            obtain ⟨hHypsB, hConclB⟩ := theoremDecl_varsBelow hRead
            have hDerExt := checkAssertion_derives hKD e dk s.statement.proof hRead hCheck
            rw [statement_ctx hRead] at hDerExt
            obtain ⟨loaded, _, _, _, hLoad, hExec, _, _⟩ := checkAssertion_theorem_witnesses e s.statement.proof hCheck
            have hDeps0 : dk.arguments.DepsBelow := by
              rw [← statement_ctx hRead]
              exact loadArgs_context_depsBelow hLoad
            have hDeps : (dk.arguments ++ (dummySorts s.statement.proof).map Binder.bound).DepsBelow :=
              hDeps0.append_bounds _
            have hJust : ∀ idx decl, prefixSig T n t k idx = some decl →
                T.theoremSignature idx = some decl ∨
                  ∃ dms : List Nat,
                    (∀ s ∈ dms, AllowedSort T s) ∧
                    (∀ h ∈ decl.hypotheses, Preterm.VarsBelow decl.arguments.length h) ∧
                    Preterm.VarsBelow decl.arguments.length decl.conclusion ∧
                    Derives T.termSignature (fun _ => none) T.theoremSignature
                      (decl.arguments ++ dms.map Binder.bound) decl.hypotheses decl.conclusion := by
              intro idx decl hSig
              unfold prefixSig at hSig
              by_cases hIn : idx < n
              · simp [hIn] at hSig; exact .inl hSig
              · simp only [hIn, ↓reduceIte] at hSig
                by_cases hLt : idx < k
                · simp only [hLt, ↓reduceIte] at hSig
                  cases hEj : t.thms[idx]? with
                  | none => simp [hEj] at hSig
                  | some ej =>
                      simp only [hEj, Option.bind_some] at hSig
                      obtain ⟨dj, hdj, hdjH, hdjC, dms, hDmsP, hDmsD⟩ :=
                        hPast idx (Nat.not_lt.mp hIn) hLt ej hEj
                      rw [hdj] at hSig
                      cases hSig
                      exact .inr ⟨dms, hDmsP, hdjH, hdjC, hDmsD⟩
                · simp [hLt] at hSig
            obtain ⟨extra, hExtraP, hDerBase⟩ :=
              Derives.replaceTheoremsWithDummies hJust hDeps hDerExt
            have hOwnP : ∀ stSort ∈ dummySorts s.statement.proof, AllowedSort T stSort := by
              intro stSort hMem
              obtain ⟨info, hGetS, hStrict, hFree⟩ := dummy_flags hExec hMem
              have hAllS := List.all_eq_true.mp hFlags
              exact ⟨info, eq_of_beq (hAllS (info, stSort) (List.mem_zipIdx_iff_getElem?.mpr hGetS)),
                hStrict, hFree⟩
            refine ⟨hHypsB, hConclB, dummySorts s.statement.proof ++ extra, ?_, ?_⟩
            · intro stSort hMem
              rcases List.mem_append.mp hMem with h1 | h2
              · exact hOwnP stSort h1
              · exact hExtraP stSort h2
            · simpa [List.append_assoc, List.map_append] using hDerBase
          by_cases hLoc : s.isLocal
          · simp only [hLoc, ↓reduceIte, Bool.and_eq_true, Option.isSome_iff_exists] at hClaims
            obtain ⟨⟨dk, hRead⟩, hTailClaims⟩ := hClaims
            obtain ⟨hHypsB, hConclB, dms, hDmsP, hDmsD⟩ := hStepDerives hRead
            rw [← hRestDrop] at hTailClaims
            refine ih (Nat.le_succ_of_le hle) hTailClaims hTailRun ?_ member
            intro j hj1 hj2 ej hej
            by_cases hEq : j = k
            · subst hEq
              rw [hGetK] at hej; cases hej
              exact ⟨dk, hRead, hHypsB, hConclB, dms, hDmsP, hDmsD⟩
            · exact hPast j hj1 (by omega) ej hej
          · simp only [hLoc, Bool.false_eq_true, ↓reduceIte] at hClaims
            cases ds with
            | nil => cases hClaims
            | cons hd tl =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hClaims
                obtain ⟨hRead, hTailClaims⟩ := hClaims
                obtain ⟨hHypsB, hConclB, dms, hDmsP, hDmsD⟩ := hStepDerives hRead
                rcases List.mem_cons.mp member with rfl | hLater
                · exact ⟨dms, hDmsP, hDmsD⟩
                · rw [← hRestDrop] at hTailClaims
                  refine ih (Nat.le_succ_of_le hle) hTailClaims hTailRun ?_ hLater
                  intro j hj1 hj2 ej hej
                  by_cases hEq : j = k
                  · subst hEq
                    rw [hGetK] at hej; cases hej
                    exact ⟨hd, hRead, hHypsB, hConclB, dms, hDmsP, hDmsD⟩
                  · exact hPast j hj1 (by omega) ej hej

/-- A verified local sort has exactly the flags of the theory sort.
In particular a dummy variable cannot be made legal by weakening the
file's sort declaration. -/
theorem readExport_sorts {T : Theory} {n : Nat} {file : ByteArray}
    {expected : List TheoremDecl} {result : Tables × List Decode.DecodedStatement}
    (ok : readExport? T n file expected = some result) :
    matchesSorts T result.1.sorts = true := by
  unfold readExport? at ok
  obtain ⟨⟨t,src⟩,_, test⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at test
  split at test
  · rename_i passed
    cases test
    simp only [verifyExport, matchesLibrary, Bool.and_eq_true] at passed
    exact passed.1.1.2.1.1.1.1
  · cases test

theorem readExport_sort {T : Theory} {n : Nat} {file : ByteArray}
    {expected : List TheoremDecl} {result : Tables × List Decode.DecodedStatement}
    (ok : readExport? T n file expected = some result)
    {i : Nat} {s : SortInfo} (get : result.1.sorts[i]? = some s) :
    T.sortSignature i = some s := by
  have all := List.all_eq_true.mp (readExport_sorts ok)
  exact eq_of_beq (all (s,i) (List.mem_zipIdx_iff_getElem?.mpr get))

private theorem takeWhile_append_drop_eq {α : Type} (p : α → Bool) (l : List α) :
    l.takeWhile p ++ l.drop (l.takeWhile p).length = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      cases h : p x <;> simp [List.takeWhile, h, ih]

/-- From checked bytes to MM0 derivability, independent of how the bytes
were produced. This is relative to the supplied world hypotheses. Any local
helper theorems in the file are eliminated back to the fixed library by
admissible instantiation and cut (`Derives.replaceTheoremsWithDummies`),
keeping only allowed dummy sorts in the ambient context. -/
theorem readExport_derives_with_sorts {T : Theory} {n : Nat} {file : ByteArray}
    {expected : List TheoremDecl} {result : Tables × List Decode.DecodedStatement}
    (ok : readExport? T n file expected = some result)
    {d : TheoremDecl} (member : d ∈ expected) :
    ∃ ds : List Nat, (∀ s ∈ ds, ∃ info, T.sortSignature s = some info ∧
      info.strict = false ∧ info.free = false) ∧ Derives T.termSignature (fun _ => none) T.theoremSignature
      (d.arguments ++ ds.map Binder.bound) d.hypotheses d.conclusion := by
  have flags := readExport_sorts ok
  unfold readExport? at ok
  obtain ⟨⟨t,src⟩,_, test⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at test
  split at test
  · rename_i passed
    cases test
    simp only [verifyExport, Bool.and_eq_true, beq_iff_eq] at passed
    obtain ⟨⟨⟨⟨⟨sorts, terms⟩, rules⟩, library⟩, claims⟩, runOK⟩ := passed
    let libSrc := src.takeWhile (fun s => !s.isLocal && s.statement.kind != .theoremDecl)
    let postSrc := src.drop libSrc.length
    have hSplitSrc : libSrc ++ postSrc = src := takeWhile_append_drop_eq _ src
    have hSplitProg : Decode.proofStatements libSrc ++ Decode.proofStatements postSrc =
        Decode.proofStatements src := by
      simp only [Decode.proofStatements, ← List.map_append, hSplitSrc]
    have full : verifyFrom t 0 0 0 (Decode.proofStatements libSrc ++ Decode.proofStatements postSrc) = true := by
      rw [hSplitProg]
      exact runOK
    have suffix := verifyFrom_after_prefix t 0 0 0 _ _ full
    simp only [Nat.zero_add] at suffix
    rw [sorts, terms, rules] at suffix
    exact postLibrary_derives_with_sorts flags (matchesLibrary_sound library) (Nat.le_refl n)
      claims suffix (fun j hj1 hj2 => by omega) member
  · cases test

theorem readExport_derives {T : Theory} {n : Nat} {file : ByteArray}
    {expected : List TheoremDecl} {result : Tables × List Decode.DecodedStatement}
    (ok : readExport? T n file expected = some result)
    {d : TheoremDecl} (member : d ∈ expected) :
    ∃ ds : List Nat, Derives T.termSignature (fun _ => none) T.theoremSignature
      (d.arguments ++ ds.map Binder.bound) d.hypotheses d.conclusion := by
  obtain ⟨ds,_,proof⟩ := readExport_derives_with_sorts ok member
  exact ⟨ds,proof⟩

end Mettapedia.Languages.MM0.Formats.MMB.ProofEncoding
