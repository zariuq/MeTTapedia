module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiNativeBinding

/-! Interpretation and source construction for a chronological Dedukti arena.
Only the source encoder accepts a syntax tree. The execution-side operations
locate and allocate rows by address. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiNative
open Mettapedia.GSLT.LanguageDef LF LFTyping
open Mettapedia.GSLT.Dedukti (instantiate)

/-- Materialization for the interpretation and source inspection APIs.
The resident binding sweeps above operate solely on Node addresses. -/
def decode (g : Arena) : Nat → Nat → Option Term
  | 0,_ => none
  | fuel+1,i => do
    match ← g.rows[i]? with
    | .sort s => return .srt s
    | .con c => return .con c
    | .var n => return .var n
    | .bin h l r => return h.join (← decode g fuel l) (← decode g fuel r)

theorem Reads.decode_eq (read : Reads g i t) (fuel : Nat) (enough : i < fuel) : decode g fuel i = some t := by
  induction fuel generalizing i t with
  | zero => omega
  | succ fuel ih =>
    cases read with
    | sort row | con row | var row => simp [decode,row]
    | @bin _ l t r u h row left right =>
      have ll := g.earlier _ _ row l (by simp [Node.children])
      have rr := g.earlier _ _ row r (by simp [Node.children])
      simp [decode,row,ih left (by omega),ih right (by omega)]

def den (g : Arena) (i : Nat) : Term := (decode g (i+1) i).getD (.srt .type)

theorem den_reads (g : Arena) (i : Nat) (live : i < g.rows.size) : Reads g i (den g i) := by
  obtain ⟨t,read⟩ := readable g i live
  simpa [den,read.decode_eq (i+1) (by omega)] using read

theorem Reads.den_eq (r : Reads g i t) : den g i = t := (den_reads g i r.live).unique r

theorem Extends.live (e : Extends g h) (a : i < g.rows.size) : i < h.rows.size :=
  (Array.getElem?_eq_some_iff.mp (e.row (Array.getElem?_eq_getElem a))).1

theorem Extends.den_eq (e : Extends g h) (a : i < g.rows.size) : den h i = den g i := ((den_reads g i a).later e).den_eq

def binary (head : Head) (left : Built g) (right : Built left.arena) : Option (Built g) :=
  (make right.arena (.bin head left.addr right.addr)).map (Built.after (left.grows.trans right.grows))

theorem binary_ok {p : Built g} {q : Built p.arena} (h : Head)
    (l : Reads p.arena p.addr x) (r : Reads q.arena q.addr y) :
    ∃ b, binary h p q = some b ∧ Reads b.arena b.addr (h.join x y) := by
  obtain ⟨b,ran,found⟩ := bin_ok _ h (l.later q.grows) r
  exact ⟨b.after (p.grows.trans q.grows),by simp [binary,ran],found⟩

def emit : Term → (g : Arena) → Option (Built g)
  | .srt s,g => make g (.sort s)
  | .var k,g => make g (.var k)
  | .con c,g => make g (.con c)
  | .app f x,g => do let p ← emit f g; binary .app p (← emit x p.arena)
  | .pi t b,g => do let p ← emit t g; binary .pi p (← emit b p.arena)
  | .lam t b,g => do let p ← emit t g; binary .lam p (← emit b p.arena)

theorem emit_ok (t : Term) (g : Arena) : ∃ b, emit t g = some b ∧ Reads b.arena b.addr t := by
  induction t generalizing g with
  | srt s => exact sort_ok g s
  | con c => exact con_ok g c
  | var k => exact var_ok g k
  | app a b l r =>
    obtain ⟨p,atA,pa⟩ := l g
    obtain ⟨q,atB,pb⟩ := r p.arena
    simpa [emit,atA,atB,Head.join] using binary_ok .app pa pb
  | lam a b l r =>
    obtain ⟨p,atA,pa⟩ := l g
    obtain ⟨q,atB,pb⟩ := r p.arena
    simpa [emit,atA,atB,Head.join] using binary_ok .lam pa pb
  | pi a b l r =>
    obtain ⟨p,atA,pa⟩ := l g
    obtain ⟨q,atB,pb⟩ := r p.arena
    simpa [emit,atA,atB,Head.join] using binary_ok .pi pa pb

def Alive (g : Arena) (xs : List Nat) := ∀ i ∈ xs, i < g.rows.size

def known (g : Arena) (xs : List Nat) : Bool := xs.all (· < g.rows.size)

theorem known_iff (g : Arena) (xs : List Nat) : known g xs = true ↔ Alive g xs := by
  simp [known,Alive,List.all_eq_true]

theorem Alive.later (h : Alive g xs) (e : Extends g h') : Alive h' xs := fun _ ix => e.live (h _ ix)

theorem Alive.den_eq (h : Alive g xs) (e : Extends g h') : xs.map (den h') = xs.map (den g) :=
  List.map_congr_left fun i mem => e.den_eq (h i mem)

def assigned (g : Arena) (args : List Nat) (i : Nat) : Term :=
  ((args[i]?).map (den g)).getD (.srt .type)

/-- Simultaneous capture-avoiding instantiation of a declared rewrite
schema. A finite substitution denotes the conventional extension by Type.
An admission policy can require all free slots to be supplied. -/
def applySchema (g : Arena) (args : List Nat) (root : Nat) (out : Arena) : Option (Built out) :=
  sweep g (fun depth n cur =>
    if n < depth then make cur (.var n) else
      match args[n-depth]? with
      | none => make cur (.sort .type)
      | some r => shift g depth 0 r cur) 0 root out

theorem applySchema_ok (read : Reads src i t) (e : Extends src g) (live : Alive src args) :
    ∃ b, applySchema src args i g = some b ∧ Reads b.arena b.addr (instantiate (assigned src args) 0 t) := by
  let act d t := instantiate (assigned src args) d t
  have law : Action act := ⟨fun _ _ => rfl,fun _ _ => rfl,fun d h x y => by cases h <;> rfl⟩
  apply sweep_ok (act := act) law _ read e 0
  intro d n cur grown
  by_cases bound : n < d
  · simpa [bound,act,instantiate] using var_ok cur n
  · cases h : args[n-d]? with
    | none => simpa [h,bound,act,instantiate,assigned,lift] using sort_ok cur .type
    | some j =>
      have row := den_reads src j (live j (List.mem_of_getElem? h))
      simpa [h,bound,act,instantiate,assigned] using shift_ok row grown d 0

def lookup (g : Arena) (ctx : List Nat) (i : Nat) : Option (Built g) := do
  let a ← ctx[i]?
  shift g (i+1) 0 a g

theorem lookup_ok {ctx : List Nat} (live : Alive g ctx) (found : ctx[i]? = some a) :
    ∃ b, lookup g ctx i = some b ∧ Reads b.arena b.addr (lift (i+1) 0 (den g a)) := by
  obtain ⟨b,run,good⟩ := shift_ok (den_reads g a (live a (List.mem_of_getElem? found))) (.refl _) (i+1) 0
  exact ⟨b,by simp [lookup,found,run],good⟩

theorem source_lookup (ctx : List Nat) (g : Arena) (i : Nat) :
    ctxLookup (ctx.map (den g)) i = (ctx[i]?).map (fun a => lift (i+1) 0 (den g a)) := by
  suffices general : ∀ (base : Nat) (xs : List Nat) (n : Nat), ctxLookupAux base (xs.map (den g)) n =
      (xs[n]?).map (fun a => lift (base+n+1) 0 (den g a)) by simpa [ctxLookup] using general 0 ctx i
  intro base xs
  induction xs generalizing base with
  | nil => intro n; simp [ctxLookupAux]
  | cons a xs ih =>
    intro n; cases n with
    | zero => simp [ctxLookupAux]
    | succ n => simpa [ctxLookupAux,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (base+1) n

end Mettapedia.Logic.TierZero.Adequacy.DeduktiNative
