module

public import Mettapedia.OSLF.Syntax.BindingWireData
public meta import Mettapedia.OSLF.Syntax.BindingWireData
public import Std.Data.HashMap.Basic

/-! Addressed constructor data for finite proof packets. Each pair points
to two previously issued values. The exporting dictionary is an accelerator:
a proposed address is checked against the actual row before reuse. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.SharedPayload
open Mettapedia.OSLF.Binding.WireCodec

inductive Row where
  | atom (n : Nat)
  | pair (left right : Nat)
  deriving DecidableEq, BEq, Hashable, Repr

def Row.read (values : Array Data) : Row → Option Data
  | .atom n => some (.atom n)
  | .pair l r => return .pair (← values[l]?) (← values[r]?)

def run (values : Array Data) : List Row → Option (Array Data)
  | [] => some values
  | r :: rs => do run (values.push (← r.read values)) rs

theorem run_append (a b : List Row) (vs : Array Data) :
    run vs (a ++ b) = (run vs a).bind (fun ws => run ws b) := by
  induction a generalizing vs with
  | nil => rfl
  | cons r rs ih => cases h : r.read vs <;> simp [run,h,ih]

def Extends (xs ys : Array α) := ∀ (i : Nat) (x : α), xs[i]? = some x → ys[i]? = some x

theorem Extends.refl (xs : Array α) : Extends xs xs := fun _ _ h => h
theorem Extends.trans {xs ys zs : Array α} (a : Extends xs ys) (b : Extends ys zs) :
    Extends xs zs := fun i x h => b i x (a i x h)
theorem Extends.push (xs : Array α) (x : α) : Extends xs (xs.push x) := by
  intro i y h
  have lt := (Array.getElem?_eq_some_iff.mp h).choose
  simp [Array.getElem?_push, Nat.ne_of_lt lt, h]

theorem read_ext {a b : Array Data} (h : Extends a b) {r : Row} {v : Data}
    (ok : r.read a = some v) : r.read b = some v := by
  cases r with
  | atom n => exact ok
  | pair l r =>
    cases x : a[l]? <;> cases y : a[r]? <;> simp [Row.read,x,y] at ok
    rename_i vl vr
    simpa [Row.read,h l vl x,h r vr y] using ok

structure Builder where
  rows : Array Row := #[]
  index : Std.HashMap Row Nat := {}

def intern (b : Builder) (r : Row) : Builder × Nat :=
  match b.index[r]? with
  | some i => if b.rows[i]? = some r then (b,i) else append
  | none => append
where append := (⟨b.rows.push r,b.index.insert r b.rows.size⟩,b.rows.size)

def put (b : Builder) : Data → Builder × Nat
  | .atom n => intern b (.atom n)
  | .pair x y =>
    let (b',l) := put b x
    let (b'',r) := put b' y
    intern b'' (.pair l r)

structure Agrees (rows : Array Row) (vs : Array Data) : Prop where
  size_eq : rows.size = vs.size
  replay : run #[] rows.toList = some vs
  meaning : ∀ (i : Nat) (r : Row), rows[i]? = some r → ∃ d, vs[i]? = some d ∧ r.read vs = some d

theorem empty : Agrees #[] #[] := ⟨rfl,rfl,by simp⟩

private theorem next {rows vs} (h : Agrees rows vs) {r : Row} {d : Data} (ok : r.read vs = some d) :
    Agrees (rows.push r) (vs.push d) := by
  refine ⟨by simp [h.size_eq],?_,?_⟩
  · simp [Array.toList_push,run_append,h.replay,run,ok]
  · intro i old atRow
    by_cases last : i = rows.size
    · subst i
      have e : r = old := by simpa using atRow
      subst old
      exact ⟨d,by simp [h.size_eq],read_ext (Extends.push vs d) ok⟩
    · have oldRow : rows[i]? = some old := by simpa [Array.getElem?_push,last] using atRow
      obtain ⟨v,atV,decoded⟩ := h.meaning _ _ oldRow
      exact ⟨v, Extends.push vs d _ _ atV, read_ext (Extends.push vs d) decoded⟩

private theorem intern_ok {b : Builder} {vs : Array Data} (h : Agrees b.rows vs)
    {r : Row} {d : Data} (ok : r.read vs = some d) :
    ∃ ws, Agrees (intern b r).1.rows ws ∧ Extends vs ws ∧ ws[(intern b r).2]? = some d := by
  have append : Agrees (b.rows.push r) (vs.push d) ∧ Extends vs (vs.push d) ∧
      (vs.push d)[b.rows.size]? = some d :=
    ⟨next h ok, Extends.push vs d, by simp [h.size_eq]⟩
  cases hint : b.index[r]? with
  | none => exact ⟨vs.push d,by simpa [intern,hint,intern.append] using append⟩
  | some i =>
    by_cases valid : b.rows[i]? = some r
    · obtain ⟨v,atV,e⟩ := h.meaning i r valid
      have same := Option.some.inj (e.symm.trans ok)
      exact ⟨vs,by simpa [intern,hint,valid,same] using And.intro h (And.intro (Extends.refl vs) atV)⟩
    · exact ⟨vs.push d,by simpa [intern,hint,valid,intern.append] using append⟩

theorem put_ok (d : Data) (b : Builder) (vs : Array Data) (h : Agrees b.rows vs) :
    ∃ ws, Agrees (put b d).1.rows ws ∧ Extends vs ws ∧ ws[(put b d).2]? = some d := by
  induction d generalizing b vs with
  | atom n => exact intern_ok h (r := .atom n) rfl
  | pair x y ix iy =>
    obtain ⟨vx,hx,ex,ax⟩ := ix b vs h
    obtain ⟨vy,hy,ey,ay⟩ := iy (put b x).1 vx hx
    obtain ⟨ws,ok,ez,atD⟩ := intern_ok hy (d := .pair x y)
      (r := .pair (put b x).2 (put (put b x).1 y).2)
      (by simp [Row.read, ey _ _ ax, ay])
    exact ⟨ws,ok,ex.trans (ey.trans ez),atD⟩

def pack (codec : Codec α) (x : α) := put {} (codec.put x)
def unpack (codec : Codec α) (rows : List Row) (root : Nat) := do
  let values ← run #[] rows
  codec.get (← values[root]?)

theorem unpack_pack (codec : Codec α) (x : α) :
    unpack codec (pack codec x).1.rows.toList (pack codec x).2 = some x := by
  obtain ⟨ws,h,_,atRoot⟩ := put_ok (codec.put x) {} #[] empty
  simp [unpack,pack,h.replay,atRoot,codec.get_put]

/-- Number of constructor occurrences a fully unfolded reader sees. -/
def occurrences : Data → Nat
  | .atom _ => 1
  | .pair x y => 1 + occurrences x + occurrences y

def Row.count (sizes : Array Nat) : Row → Option Nat
  | .atom _ => some 1
  | .pair l r => return 1 + (← sizes[l]?) + (← sizes[r]?)

def countFrom (sizes : Array Nat) : List Row → Option (Array Nat)
  | [] => some sizes
  | r :: rs => do countFrom (sizes.push (← r.count sizes)) rs

private theorem count_read (vs : Array Data) (r : Row) :
    r.count (vs.map occurrences) = (r.read vs).map occurrences := by
  cases r with
  | atom => rfl
  | pair l r =>
    cases a : vs[l]? <;> cases b : vs[r]? <;> simp [Row.count,Row.read,a,b,occurrences]

/-- One arithmetic operation sequence per physical pair measures the complete
unfolded syntax without visiting a shared descendant twice. Integers are exact. -/
theorem count_exact (vs : Array Data) (rs : List Row) :
    countFrom (vs.map occurrences) rs = (run vs rs).map (·.map occurrences) := by
  induction rs generalizing vs with
  | nil => rfl
  | cons r rs ih =>
    cases h : r.read vs with
    | none => simp [countFrom,run,count_read,h]
    | some d => simpa [countFrom,run,count_read,h] using ih (vs.push d)

def expandedAt (rs : List Row) (root : Nat) : Option Nat := do
  let sizes ← countFrom #[] rs
  sizes[root]?

theorem expandedAt_exact (rs : List Row) (root : Nat) :
    expandedAt rs root = (do let vs ← run #[] rs; (vs[root]?).map occurrences) := by
  have eq := count_exact #[] rs
  simp only [Array.map_empty] at eq
  cases h : run #[] rs <;> simp [expandedAt,eq,h]

#print axioms expandedAt_exact
example : run #[] [.atom 0,.pair 1 0] = none := rfl
#guard (put {} (.pair (.atom 4) (.atom 4))).1.rows == #[.atom 4,.pair 0 0]
#print axioms unpack_pack
end Mettapedia.Logic.TierZero.SharedPayload
