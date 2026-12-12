module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiNativeArena
public import Mettapedia.GSLT.Dedukti.Metatheory
public import Std.Data.HashMap.Lemmas

/-! Addressed capture-avoiding binding operations. Each sweep memoizes the
pair (source address, binder depth), so a shared node is revisited only when
its surrounding depth changes. The implementation never constructs LF trees. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiNative
open Mettapedia.GSLT.LanguageDef LF LFTyping

abbrev Memo := Std.HashMap (Nat × Nat) Nat
-- A variable operation starts in the current arena and returns its extension.
abbrev VariableOp := Nat → Nat → (g : Arena) → Option (Built g)

structure Answer (g : Arena) where
  value : Built g
  memo : Memo

def record (memo : Memo) (depth i : Nat) (result : Option (Built g)) : Option (Answer g) := do
  let value ← result
  return ⟨value,memo.insert (depth,i) value.addr⟩

def walk (src : Arena) (variableOp : VariableOp) : Nat → Nat → Nat → (g : Arena) → Memo → Option (Answer g)
  | 0,_,_,_,_ => none
  | fuel+1,depth,i,g,memo => do
    if let some previous := memo[(depth,i)]? then
      return ⟨← keep g previous,memo⟩
    match ← src.rows[i]? with
    | .sort s => record memo depth i (make g (.sort s))
    | .con c => record memo depth i (make g (.con c))
    | .var n => record memo depth i (variableOp depth n g)
    | .bin h l r =>
      let a ← walk src variableOp fuel depth l g memo
      let b ← walk src variableOp fuel (h.inner depth) r a.value.arena a.memo
      let out ← make b.value.arena (.bin h a.value.addr b.value.addr)
      return ⟨out.after (a.value.grows.trans b.value.grows),b.memo.insert (depth,i) out.addr⟩

def sweep (src : Arena) (v : VariableOp) (depth i : Nat) (g : Arena) : Option (Built g) :=
  (walk src v (i+1) depth i g {}).map Answer.value

private def MemoSound (src g : Arena) (action : Nat → Term → Term) (memo : Memo) :=
  ∀ depth i j, memo[(depth,i)]? = some j → ∀ t, Reads src i t → Reads g j (action depth t)

private theorem MemoSound.later (sound : MemoSound src g act memo) (e : Extends g h) :
    MemoSound src h act memo := fun d i j found t loc => (sound d i j found t loc).later e

private theorem MemoSound.record (sound : MemoSound src g act memo) (fromRow : Reads src i term)
    (toRow : Reads g j (act depth term)) : MemoSound src g act (memo.insert (depth,i) j) := by
  intro d a b hit t read
  by_cases same : (depth,i) = (d,a)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    have eq : j = b := by simpa using hit
    exact eq ▸ (fromRow.unique read ▸ toRow)
  · exact sound _ _ _ (by simpa [Std.HashMap.getElem?_insert,beq_iff_eq,same] using hit) _ read

structure Action (act : Nat → Term → Term) : Prop where
  sort : ∀ d s, act d (.srt s) = .srt s
  con : ∀ d n, act d (.con n) = .con n
  bin : ∀ d (h : Head) x y, act d (h.join x y) = h.join (act d x) (act (h.inner d) y)

/-- The variable case may use resident replacement terms. -/
private theorem walk_ok {src : Arena} {act : Nat → Term → Term} {op : VariableOp} (laws : Action act)
    (vars : ∀ d n g, Extends src g → ∃ b, op d n g = some b ∧ Reads b.arena b.addr (act d (.var n)))
    (fuel i : Nat) (depth : Nat) (t : Term) (read : Reads src i t) (enough : i < fuel)
    (g : Arena) (e : Extends src g) (memo : Memo) (sound : MemoSound src g act memo) :
    ∃ b, walk src op fuel depth i g memo = some b ∧ Reads b.value.arena b.value.addr (act depth t) ∧
      MemoSound src b.value.arena act b.memo := by
  induction fuel generalizing i depth t g memo with
  | zero => omega
  | succ fuel ih =>
    cases cached : memo[(depth,i)]? with
    | some j =>
      have hit := sound _ _ _ cached t read
      exact ⟨⟨⟨g,j,.refl _,hit.live⟩,memo⟩,by simp [walk,cached,keep,hit.live],hit,sound⟩
    | none =>
      cases read with
      | @sort _ sort row =>
        obtain ⟨b,ran,found⟩ := sort_ok g sort
        have newRead : Reads b.arena b.addr (act depth (.srt sort)) := by simpa [laws.sort] using found
        exact ⟨⟨b,memo.insert (depth,i) b.addr⟩,by simp [walk,cached,row,record,ran],newRead,(sound.later b.grows).record (.sort row) newRead⟩
      | @con _ name row =>
        obtain ⟨b,ran,found⟩ := con_ok g name
        have newRead : Reads b.arena b.addr (act depth (.con name)) := by simpa [laws.con] using found
        exact ⟨⟨b,memo.insert (depth,i) b.addr⟩,by simp [walk,cached,row,record,ran],newRead,(sound.later b.grows).record (.con row) newRead⟩
      | @var _ n row =>
        obtain ⟨b,ran,found⟩ := vars depth n g e
        exact ⟨⟨b,memo.insert (depth,i) b.addr⟩,by simp [walk,cached,row,record,ran],found,(sound.later b.grows).record (.var row) found⟩
      | @bin _ l x r y h row left right =>
        have ll := src.earlier i _ row l (by simp [Node.children])
        have rr := src.earlier i _ row r (by simp [Node.children])
        obtain ⟨a,aRun,ra,ma⟩ := ih l depth x left (by omega) g e memo sound
        obtain ⟨b,bRun,rb,mb⟩ := ih r (h.inner depth) y right (by omega) a.value.arena (e.trans a.value.grows) a.memo ma
        obtain ⟨out,result,observed⟩ := bin_ok _ h (ra.later b.value.grows) rb
        have final : Reads out.arena out.addr (act depth (h.join x y)) := by simpa [laws.bin] using observed
        exact ⟨⟨out.after (a.value.grows.trans b.value.grows),b.memo.insert (depth,i) out.addr⟩,by simp [walk,cached,row,aRun,bRun,result],final,
          (mb.later out.grows).record (.bin row left right) final⟩

theorem sweep_ok {src g : Arena} {act : Nat → Term → Term} {op : VariableOp} (laws : Action act)
    (vars : ∀ d n h, Extends src h → ∃ b, op d n h = some b ∧ Reads b.arena b.addr (act d (.var n)))
    (read : Reads src i t) (ext : Extends src g) (d : Nat) :
    ∃ b, sweep src op d i g = some b ∧ Reads b.arena b.addr (act d t) := by
  obtain ⟨b,ran,valid,_⟩ := walk_ok laws vars (i+1) i d t read (by omega) g ext {} (by simp [MemoSound])
  exact ⟨b.value,by simp [sweep,ran],valid⟩

def shift (src : Arena) (amount cutoff i : Nat) (g : Arena) : Option (Built g) :=
  sweep src (fun d n a => make a (.var (if n < d then n else n+amount))) cutoff i g

theorem shift_ok (read : Reads src i t) (ext : Extends src g) (n k : Nat) :
    ∃ out, shift src n k i g = some out ∧ Reads out.arena out.addr (lift n k t) := by
  apply sweep_ok (act := fun d t => lift n d t) _ _ read ext
  · exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun d h a b => by cases h <;> rfl⟩
  · intro d j h _
    exact var_ok h (if j < d then j else j+n)

def substitute (src : Arena) (target replacement body : Nat) (g : Arena) : Option (Built g) :=
  sweep src (fun depth n cur =>
    if n = target+depth then shift src depth 0 replacement cur
    else make cur (.var (if target+depth < n then n-1 else n))) 0 body g

theorem substitute_ok (rep : Reads src replacement arg) (bodyRead : Reads src body t) (ext : Extends src g) (j : Nat) :
    ∃ out, substitute src j replacement body g = some out ∧ Reads out.arena out.addr (subst j arg t) := by
  let act d t := subst (j+d) (lift d 0 arg) t
  have law : Action act := by
    refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro d h x y
    cases h <;> simp [Head.join,Head.inner,act,subst,Mettapedia.GSLT.Dedukti.lift_lift_same,Nat.add_assoc,Nat.add_comm 1 d]
  obtain ⟨b,run,ok⟩ := sweep_ok (act := act) law (op := fun depth n cur =>
    if n = j+depth then shift src depth 0 replacement cur
    else make cur (.var (if j+depth < n then n-1 else n))) (fun d n cur grown => by
      by_cases same : n = j+d
      · simpa [same,act,subst] using shift_ok rep grown d 0
      · by_cases above : j+d < n <;> simp [same,above,act,subst] <;> exact var_ok cur _) bodyRead ext 0
  exact ⟨b,run,by simpa [act,Mettapedia.GSLT.Dedukti.lift_zero] using ok⟩

end Mettapedia.Logic.TierZero.Adequacy.DeduktiNative
