module

public import Mettapedia.GSLT.Control.LocalStrategyRuns

/-! # Evaluation indexed by the nesting depth of term calls

A root contraction and a field visit start a new term call. Resuming the
remaining local word uses the same depth as its parent. This gives
equational proofs a common induction parameter independent of the number
of frame-machine steps. A successful answer retains the entire event word.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.LocalStrategy.Depth
variable {T M F E : Type}

abbrev Result (E T : Type) := Option (List E × T)
abbrev Calls (M E T : Type) := M → T → Result E T

def bindTrace (a : Result E T) (k : T → Result E T) : Option (List E × T) := do
  let (w,u) ← a
  let (s,v) ← k u
  return (w ++ s,v)

theorem bindTrace_iff (a : Result E T) (k : T → Result E T) (word : List E) (v : T) :
    bindTrace a k = some (word,v) ↔ ∃ w u s, a = some (w,u) ∧ k u = some (s,v) ∧ w ++ s = word := by
  cases a with
  | none => simp [bindTrace]
  | some pair =>
    obtain ⟨w,u⟩ := pair
    cases h : k u with
    | none => simp [bindTrace,h]
    | some second => obtain ⟨s,x⟩ := second; simp [bindTrace,h,and_comm,and_left_comm]

def descend (l : Language T M F E) (call : Calls M E T) (m : M) (t : T) (key : F) (sub : Option M)
    (tail : T → Result E T) : Option (List E × T) := do
  let place ← l.locate t key
  bindTrace (call (sub.getD m) place.child) (fun u => tail (place.put u))

def body (l : Language T M F E) (call : Calls M E T) (m : M) (t : T) : List (Item M F) → Result E T
  | [] => if l.accepts m t then some ([],t) else none
  | .field key sub :: rest => descend l call m t key sub (fun u => body l call m u rest)
  | .guarded guard key sub :: rest =>
    match test l t guard with
    | some true => descend l call m t key sub (fun u => body l call m u rest)
    | some false => body l call m t rest
    | none => none
  | .root :: rest =>
    match l.roots t with
    | [] => if l.closed t then body l call m t rest else none
    | [(e,u)] => (call m u).map (fun (w,v) => (e :: w,v))
    | _ => none

def run (l : Language T M F E) : Nat → Calls M E T
  | 0,_,_ => none
  | n+1,m,t => body l (run l n) m t (l.word m t)

private def offered (l : Language T M F E) (call : Calls M E T) (m : M) (t : T) : Offer T M F E → Result E T
  | .value => some ([],t)
  | .stuck | .pending => none
  | .root (e,u) [] => (call m u).map (fun (w,v) => (e :: w,v))
  | .root _ (_ :: _) => none
  | .child sub x rest => bindTrace (call sub x.child) (fun u => body l call m (x.put u) rest)

private theorem selected {l : Language T M F E} {m t items out} (o : Offers l m t items out) (call : Calls M E T) :
    body l call m t items = offered l call m t out := by
  induction o with
  | fire found => cases ‹List (E × T)› <;> simp_all [body,offered]
  | _ => simp_all [body,descend,offered]

private theorem shorter {l : Language T M F E} {m t items sub place rest}
    (o : Offers l m t items (.child sub place rest)) : rest.length < items.length := by
  generalize eq : Offer.child sub place rest = out at o
  induction o <;> cases eq <;> simp_all <;> omega

private theorem fromBody {l : Language T M F E} {call : Calls M E T}
    (sound : ∀ m t w v, call m t = some (w,v) → Evaluates l m t (l.word m t) w v)
    (m : M) (t : T) (items : List (Item M F)) {w v} (done_ : body l call m t items = some (w,v)) :
    Evaluates l m t items w v := by
  have choice := (inspect_iff l m t items _).mp rfl
  rw [selected choice] at done_
  cases h : inspect l m t items with
  | value => rw [h] at done_ choice; cases done_; exact .value choice
  | stuck | pending => rw [h] at done_; contradiction
  | root e more =>
    rw [h] at done_ choice
    cases more with
    | cons => contradiction
    | nil =>
      obtain ⟨event,result⟩ := e
      obtain ⟨⟨s,x⟩,got,eq⟩ := Option.map_eq_some_iff.mp done_
      cases eq
      exact .contract choice List.mem_cons_self (sound _ _ _ _ got)
  | child sub p rest =>
    rw [h] at done_ choice
    change bindTrace (call sub p.child) (fun u => body l call m (p.put u) rest) = some (w,v) at done_
    obtain ⟨before,u,after_,got,tail,rfl⟩ := (bindTrace_iff ..).mp done_
    exact .field choice (sound _ _ _ _ got) (fromBody sound m (p.put u) rest tail)
termination_by items.length
decreasing_by exact shorter (h ▸ choice)

theorem run_sound {l : Language T M F E} (n : Nat) (m : M) (t : T) (w : List E) (v : T) :
    run l n m t = some (w,v) → Evaluates l m t (l.word m t) w v := by
  induction n generalizing m t w v with
  | zero => intro impossible; cases impossible
  | succ n ih => exact fun h => fromBody ih m t _ h

def Extends (a b : Calls M E T) := ∀ m t out, a m t = some out → b m t = some out

private theorem liftBind {a b : Result E T} {f g : T → Result E T} {out}
    (first : ∀ r, a = some r → b = some r) (next : ∀ t r, f t = some r → g t = some r)
    (yes : bindTrace a f = some out) : bindTrace b g = some out := by
  obtain ⟨word,v⟩ := out
  obtain ⟨w,u,s,one,two,eq⟩ := (bindTrace_iff ..).mp yes
  exact (bindTrace_iff ..).mpr ⟨w,u,s,first _ one,next _ _ two,eq⟩

theorem body_mono {l : Language T M F E} {a b : Calls M E T} (more : Extends a b)
    (m : M) (t : T) (items : List (Item M F)) {out} (yes : body l a m t items = some out) :
    body l b m t items = some out := by
  have choice := (inspect_iff l m t items _).mp rfl
  rw [selected choice] at yes ⊢
  cases h : inspect l m t items with
  | value | stuck | pending => rw [h] at yes; exact yes
  | root pair es =>
    rw [h] at yes
    cases es with
    | cons => contradiction
    | nil =>
      obtain ⟨e,u⟩ := pair
      obtain ⟨r,got,eq⟩ := Option.map_eq_some_iff.mp yes
      exact Option.map_eq_some_iff.mpr ⟨r,more _ _ _ got,eq⟩
  | child sub place rest =>
    rw [h] at yes choice
    exact liftBind (more sub place.child) (fun u _ got => body_mono more m (place.put u) rest got) yes
termination_by items.length
decreasing_by exact shorter (h ▸ choice)

theorem run_mono (l : Language T M F E) {n k : Nat} (le : n ≤ k) : Extends (run l n) (run l k) := by
  induction n generalizing k with
  | zero => intro _ _ _ eq; cases eq
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => exact fun m t _ read => body_mono (ih (Nat.le_of_succ_le_succ le)) m t _ read

theorem bounded {l : Language T M F E} (single : ∀ t, (l.roots t).length ≤ 1) {m t items w v}
    (ev : Evaluates l m t items w v) : ∃ n, body l (run l n) m t items = some (w,v) := by
  induction ev with
  | value o => exact ⟨0,selected o _⟩
  | @contract m t word e u first more w a o branch _ ih =>
    have root : l.roots t = first :: more := by
      generalize eq : Offer.root first more = out at o
      induction o <;> cases eq <;> simp_all
    have len := single t
    rw [root] at len
    obtain rfl : more = [] := by simpa using len
    obtain rfl : (e,u) = first := List.mem_singleton.mp branch
    obtain ⟨n,done_⟩ := ih
    refine ⟨n+1,(selected o _).trans ?_⟩
    change (run l (n+1) m u).map _ = _
    rw [show run l (n+1) m u = some (w,a) from done_]; rfl
  | @field m t items sub x rest w v z a o _ _ left right =>
    obtain ⟨i,child⟩ := left
    obtain ⟨j,tail⟩ := right
    let n := max (i+1) j
    refine ⟨n,(selected o _).trans ?_⟩
    change bindTrace (run l n sub x.child) (fun u => body l (run l n) m (x.put u) rest) = some (w ++ z,a)
    have one : run l (i+1) sub x.child = some (w,v) := child
    exact (bindTrace_iff ..).mpr ⟨w,v,z,run_mono l (Nat.le_max_left (i+1) j) sub x.child _ one,
      body_mono (run_mono l (Nat.le_max_right (i+1) j)) m (x.put v) rest tail,rfl⟩

theorem run_iff (l : Language T M F E) (single : ∀ t, (l.roots t).length ≤ 1) (m : M) (t v : T) (w : List E) :
    (∃ n, run l n m t = some (w,v)) ↔ Evaluates l m t (l.word m t) w v := by
  constructor
  · rintro ⟨n,h⟩; exact run_sound n m t w v h
  · intro h
    obtain ⟨n,work⟩ := bounded single h
    exact ⟨n+1,work⟩

end Mettapedia.GSLT.Control.LocalStrategy.Depth
