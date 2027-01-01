module

public import Mettapedia.Machines.TIsa.Funded.Correspondence

/-!
# Register demand at the two exits of a funded computation

The continuation of a paid body re-enters the loop. Its LEAVE edge
goes directly to the outer continuation, bypassing the pause handler.
A summary separates the register sets passed to these two destinations.
The sets describe sufficient observations. They need not be minimal for
a branch whose condition can never hold.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Liveness

open SourceSyntax WordExecution WordLiveness

abbrev Live := Finset Reg

structure Demand where
  read : Live
  pass : Live
  escape : Live
  deriving DecidableEq

namespace Demand

def need (d : Demand) (next exit : Live) : Live :=
  d.read ∪ (d.pass ∩ next) ∪ (d.escape ∩ exit)

def fall : Demand := ⟨∅, Finset.univ, ∅⟩
def leave : Demand := ⟨∅, ∅, Finset.univ⟩

def seq (x y : Demand) : Demand :=
  ⟨x.read ∪ (x.pass ∩ y.read), x.pass ∩ y.pass, x.escape ∪ (x.pass ∩ y.escape)⟩

def branch (flag : Reg) (x y : Demand) : Demand :=
  ⟨insert flag (x.read ∪ y.read), x.pass ∪ y.pass, x.escape ∪ y.escape⟩

/-- A closed block joins both edges at the same continuation. -/
def close (x : Demand) : Demand := ⟨x.read, x.pass ∪ x.escape, ∅⟩

def paid (body pause : Demand) : Demand :=
  ⟨body.read ∪ pause.read, pause.pass ∪ body.escape, ∅⟩

@[simp] theorem fall_need (n x : Live) : fall.need n x = n := by simp [fall,need]
@[simp] theorem leave_need (n x : Live) : leave.need n x = x := by simp [leave,need]

theorem seq_need (a b : Demand) (n x : Live) :
    (a.seq b).need n x = a.need (b.need n x) x := by
  ext
  simp only [seq,need,Finset.mem_union,Finset.mem_inter]
  grind

theorem branch_need (r : Reg) (a b : Demand) (n x : Live) :
    (branch r a b).need n x = insert r (a.need n x ∪ b.need n x) := by
  ext
  simp only [branch,need,Finset.mem_insert,Finset.mem_union,Finset.mem_inter]
  grind

@[simp] theorem close_need (a : Demand) (n x : Live) :
    a.close.need n x = a.need n n := by
  ext
  simp [close,need]
  grind

/-- The back edge contributes only registers already in the head set.
The fixed point is least among sets closed under these transfer rules. -/
theorem least_head (body pause : Demand) (out : Live) :
    let h := (paid body pause).need out out
    h = pause.need out ∅ ∪ body.need h out ∧
    ∀ x, pause.need out ∅ ∪ body.need x out ⊆ x → h ⊆ x := by
  intro h
  constructor
  · ext
    simp [h,paid,need]
    grind
  · intro x hyp r mem
    apply hyp
    simp [h,paid,need] at mem ⊢
    grind

end Demand

/-- A continuing computation preserves the requested registers and
storage. A return preserves storage, its status and its payload. -/
def Carries (b : Block) (input output : Live) : Prop :=
  ∀ s t, Agree input s t → Observes output (b.run s) (b.run t)

/-- The two branches are observed by different clients. -/
def Sound (b : OpenBlock) (d : Demand) : Prop :=
  ∀ (k : Block) (next exit : Live), Carries k next exit →
    Carries (b.plug k) (d.need next exit) exit

variable {a b : OpenBlock} {d e : Demand}

theorem Carries.restrict {p : Block} {x y z : Live} (h : Carries p x z)
    (sub : x ⊆ y) : Carries p y z :=
  fun s t same => h s t (same.mono sub)

theorem Carries.seq {p q : Block} {x y z : Live} (first : Carries p x y)
    (second : Carries q y z) : Carries (p.seq q) x z := by
  intro s t same
  change Observes z ((p.run s).thenContinue q.run) ((p.run t).thenContinue q.run)
  have agree := first s t same
  generalize p.run s = u, p.run t = v at agree ⊢
  cases agree with
  | continuing related => exact second _ _ related
  | returned storage => exact .returned storage

theorem skip (out : Live) : Carries (.ofStmt .skip) out out :=
  fun _ _ h => .continuing h

theorem Sound.close (ok : Sound a d) (out : Live) :
    Carries a.close (d.need out out) out := ok _ _ _ (skip _)

theorem Sound.seq (ha : Sound a d) (hb : Sound b e) :
    Sound (.seq a.close b) (d.close.seq e) := by
  intro k n x hk
  rw [Demand.seq_need,Demand.close_need]
  exact (ha.close _).seq (hb _ _ _ hk)

theorem Sound.branch (flag : Reg) (ha : Sound a d) (hb : Sound b e) :
    Sound (.branch flag a b) (.branch flag d e) := by
  intro k n x hk
  rw [Demand.branch_need]
  intro s t same
  have eq := same.registers flag (Finset.mem_insert_self ..)
  simp only [OpenBlock.branch,Block.branch,eq]
  split
  · exact ha _ _ _ hk s t (same.mono fun _ mem =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _ mem))
  · split
    · exact hb _ _ _ hk s t (same.mono fun _ mem =>
        Finset.mem_insert_of_mem (Finset.mem_union_right _ mem))
    · exact .returned same.toStorage

theorem Sound.atom {p : Block} {f : Demand}
    (correct : ∀ n x, Carries p (f.need n x) n) :
    Sound (.atom p) f :=
  fun _ n x hk => (correct n x).seq hk

theorem credit_eq {s t : State} {l : Live} (same : Agree l s t) :
    credit s = credit t := by simp only [credit,same.spent,same.budget]

theorem after_payment {s t : State} {l : Live} (same : Agree l s t) (u : BitVec 32) :
    Agree l (pay s u) (pay t u) :=
  ⟨⟨same.regions,same.frame,same.memory,same.budget,by simp [pay,same.spent]⟩,same.registers⟩

theorem Sound.iterate (price : Funding.Grade) (ha : Sound a d) (hb : Sound b e)
    (out : Live) (visits : ℕ) :
    Carries (OpenBlock.iterate price a b.close visits)
      ((d.paid e.close).need out out) out := by
  have head := (Demand.least_head d e.close out).1
  rw [Demand.close_need] at head
  have short := (hb.close out).restrict (Finset.subset_union_left.trans (le_of_eq head.symm))
  induction visits with
  | zero => exact short
  | succ n ih =>
    intro s t same
    simp only [OpenBlock.iterate,OpenBlock.enter,credit_eq same]
    split
    · exact ha _ _ _ ih _ _ ((after_payment same _).mono
        (Finset.subset_union_right.trans (le_of_eq head.symm)))
    · exact short _ _ same

theorem Sound.funded (price : Funding.Grade) (ha : Sound a d) (hb : Sound b e) :
    Sound (.atom (OpenBlock.funded price a b.close)) (d.paid e.close) := by
  apply Sound.atom
  intro n x s t same
  simp only [OpenBlock.funded,credit_eq same]
  exact Sound.iterate price ha hb n _ s t same

/-- Counted loops test the bound before initializing the index.
The old value of the index can be forgotten unless it is the bound. -/
def Demand.counted (body : Demand) (i n : Reg) (flag : Option Reg) : Demand :=
  ⟨insert n ((body.read ∪ flag.toList.toFinset).erase i), Finset.univ.erase i, ∅⟩

def header (body : Demand) (i n : Reg) (flag : Option Reg) (out : Live) : Live :=
  insert i (insert n (body.read ∪ flag.toList.toFinset ∪ out))

theorem counted_need (body : Demand) (i n : Reg) (flag : Option Reg) (out exit : Live) :
    (body.counted i n flag).need out exit = insert n ((header body i n flag out).erase i) := by
  ext
  simp [header,Demand.counted,Demand.need]
  grind

private theorem guard_step {head out : Live} {s t : State}
    (flag : Option Reg) (same : Agree head s t) (visible : out ⊆ head)
    (test : flag.toList.toFinset ⊆ head) (action : State → Flow)
    (later : Observes out (action s) (action t)) :
    Observes out (continueLoop s flag action) (continueLoop t flag action) := by
  cases flag with
  | none => exact later
  | some r =>
    simp only [continueLoop, same.registers r (test (by simp))]
    split
    · exact later
    · split
      · exact .continuing (same.mono visible)
      · exact .returned same.toStorage

private theorem chain_step {inside outside : Live} {left right : Flow}
    (same : Observes inside left right) (k : State → Flow)
    (later : ∀ s t, Agree inside s t → Observes outside (k s) (k t)) :
    Observes outside (left.thenContinue k) (right.thenContinue k) := by
  cases same with
  | continuing related => exact later _ _ related
  | returned storage => exact .returned storage

theorem Sound.loop (ha : Sound a d) (i n : Reg) (flag : Option Reg) (out : Live)
    (steps : ℕ) (s t : State) (same : Agree (header d i n flag out) s t) :
    Observes out (WordExecution.loop a.close.run i flag steps s)
      (WordExecution.loop a.close.run i flag steps t) := by
  let h := header d i n flag out
  have visible : out ⊆ h := by intro r mem; simp [h,header,mem]
  have test : flag.toList.toFinset ⊆ h := by intro r mem; simp [h,header,mem]
  have stable : d.need h h ⊆ h := by
    intro r mem
    simp [Demand.need,h,header] at mem ⊢
    grind
  induction steps generalizing s t with
  | zero => exact .continuing (same.mono visible)
  | succ k ih =>
    simp only [WordExecution.loop]
    apply guard_step flag same visible test
    apply chain_step (ha.close h s t (same.mono stable))
    intro left right agree
    apply guard_step flag agree visible test
    rw [agree.registers i (Finset.mem_insert_self ..)]
    exact ih _ _ ((agree.mono (Finset.erase_subset i h)).write _)

theorem Sound.counted (ha : Sound a d) (i n : Reg) (flag : Option Reg) (cap : BitVec 32) :
    Sound (.atom (.counted i n flag cap a.close)) (d.counted i n flag) := by
  apply Sound.atom
  intro out exit
  rw [counted_need]
  intro s t same
  have eq := same.registers n (Finset.mem_insert_self ..)
  simp only [Block.counted,eq]
  split
  · exact .returned same.toStorage
  · exact ha.loop i n flag out _ _ _
      ((same.mono fun _ mem => Finset.mem_insert_of_mem mem).write 0)

def Demand.write (reads : Live) (dst : Option Reg) : Demand :=
  ⟨reads, keeps dst Finset.univ, ∅⟩

theorem write_need (reads : Live) (dst : Option Reg) (out exit : Live) :
    (Demand.write reads dst).need out exit = reads ∪ keeps dst out := by
  ext
  cases dst <;> simp [Demand.write,Demand.need,keeps]

theorem instruction (code : Instr) : Sound (.atom (.ofStmt (.instruction code)))
    (.write (inputs code).toFinset code.destination?) := by
  apply Sound.atom
  intro out exit
  rw [write_need]
  exact instruction_observes code out

theorem immediate (op : BinaryOperand.Op) (dst src : Reg) (k : Word) :
    Sound (.atom (.immediate op dst src k)) (.write {src} (some dst)) := by
  apply Sound.atom
  intro out exit
  rw [write_need]
  intro l r same
  have eq := same.registers src (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  simp only [Block.immediate,BinaryOperand.run,BinaryOperand.value,eq]
  cases op.apply (r.registers src) k with
  | error => exact .returned same.toStorage
  | ok v =>
    have kept : Agree (out.erase dst) l r :=
      same.mono fun _ mem => Finset.mem_union_right _ mem
    exact .continuing (kept.write v)

open Extended

variable {E : Type}

/-- Each target operation supplies its own transfer. The built-in
operations, including nested loops and memory accesses, need none. -/
def analyze (ops : E → Demand) : Form E → Demand
  | .skip | .fund _ => .fall
  | .ret _ r => ⟨{r},∅,∅⟩
  | .instruction i => match _h : i.view with
    | .inl base => .write (inputs base).toFinset base.destination?
    | .inr (.target x) => ops x
    | .inr (.literal _ dst src _) => .write {src} (some dst)
    | .inr .leave => .leave
    | .inr (.funded _ body pause) =>
      (analyze ops body).paid (analyze ops pause).close
  | .seq x y => (analyze ops x).close.seq (analyze ops y)
  | .branch c x y => .branch c (analyze ops x) (analyze ops y)
  | .counted i n _ body => (analyze ops body).counted i n none
  | .early i n k _ body => (analyze ops body).counted i n (some k)
termination_by term => sizeOf term
decreasing_by
  all_goals first
    | decreasing_tactic
    | cases i <;> simp_all [Instruction.view]
      omega

variable (family : E → Block) (ops : E → Demand)
  (target : ∀ i, Sound (.atom (family i)) (ops i))
include target

theorem sound : (term : Form E) → Sound (meaning family term) (analyze ops term)
  | .skip => by
    rw [meaning,analyze]
    apply Sound.atom
    intro n x
    rw [Demand.fall_need]
    exact skip _
  | .fund k => by
    rw [meaning,analyze]
    apply Sound.atom
    intro n x
    rw [Demand.fall_need]
    exact statement_observes (.fund k) n
  | .ret tag r => by
    rw [meaning,analyze]
    apply Sound.atom
    intro n x
    simp only [Demand.need,Finset.empty_inter,Finset.union_empty]
    exact statement_observes (.ret tag r) n
  | .instruction i => by
    rw [meaning,analyze]
    cases view : i.view with
    | inl code => exact instruction code
    | inr ext =>
      cases ext with
      | target op => exact target op
      | literal op dst src k => exact immediate op dst src k
      | leave =>
        intro k n x _
        exact (Demand.leave_need n x).symm ▸ skip x
      | funded price body pause =>
        exact Sound.funded price (sound body) (sound pause)
  | .seq x y => by
    rw [meaning,analyze]
    exact (sound x).seq (sound y)
  | .branch c x y => by
    rw [meaning,analyze]
    exact Sound.branch c (sound x) (sound y)
  | .counted i n cap body => by
    rw [meaning,analyze]
    exact (sound body).counted i n none cap
  | .early i n k cap body => by
    rw [meaning,analyze]
    exact (sound body).counted i n (some k) cap
termination_by term => sizeOf term
decreasing_by
  all_goals first
    | decreasing_tactic
    | cases i <;> simp_all [Instruction.view]
      omega

/-- A branch may consume the comparison directly without writing its
Boolean when neither path reads that register, including through an exit. -/
theorem elide (yes no : Form E) (k : Block) (next exit : Live)
    (later : Carries k next exit) (s : State) (r : Reg) (flag : Bool)
    (dead : r ∉ (analyze ops yes).need next exit ∪ (analyze ops no).need next exit) :
    let chosen := if flag then yes else no
    let run := ((meaning family chosen).plug k).run
    Observes exit (run (s.write r (booleanWord flag))) (run s) := by
  intro chosen run
  apply sound family ops target chosen k next exit later
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  intro i h
  have ne : i ≠ r := by
    rintro rfl
    cases flag
    · exact dead (Finset.mem_union_right _ h)
    · exact dead (Finset.mem_union_left _ h)
  exact Function.update_of_ne ne ..

/-- An immediate operand can replace a scratch register followed by
a register operation. Check both destinations of the actual open suffix.
The scratch register can itself be the result register. -/
theorem fold_literal (rest : Form E) (k : Block) (next exit : Live)
    (later : Carries k next exit) (s : State) (op : BinaryOperand.Op)
    (dst src tmp : Reg) (value : Word) (apart : src ≠ tmp)
    (dead : tmp ∉ ((analyze ops rest).need next exit).erase dst) :
    Observes exit
      (((meaning family (.seq (BinaryOperand.expand op dst src tmp value).toStore rest)).plug k).run s)
      (((meaning family (.seq (literal op dst src value) rest)).plug k).run s) := by
  conv_lhs => rw [meaning]
  conv_rhs => rw [meaning]
  change Observes exit
    (((meaning family (BinaryOperand.expand op dst src tmp value).toStore).close.run s).thenContinue ((meaning family rest).plug k).run)
    (((meaning family (literal op dst src value)).close.run s).thenContinue ((meaning family rest).plug k).run)
  rw [conserves,literal_runs]
  exact chain_step (BinaryOperand.immediate op dst src tmp value s _ apart dead) _
    (sound family ops target rest k next exit later)

omit target in
theorem common (term : Form Empty) (out : Live) :
    Carries (meaning Empty.elim term).close ((analyze Empty.elim term).need out out) out :=
  (sound Empty.elim Empty.elim (fun i => nomatch i) term).close out

omit target

section Graph

open Cells CellEffects Control StatementEdges WordStatementEdges Regions
open Relation (ReflTransGen)

/-- A register effect reads exactly its listed arguments, including
the ones that decide whether the successful exit is taken. -/
theorem registers (op : RegisterEffect) :
    Sound (.atom op.block) (.write op.src.toFinset (some op.dst)) := by
  apply Sound.atom
  intro out exit
  rw [write_need]
  intro s t same
  have args : op.src.map s.registers = op.src.map t.registers := by
    exact List.map_congr_left fun r hr => same.registers r
      (Finset.mem_union_left _ (List.mem_toFinset.mpr hr))
  simp only [RegisterEffect.block,args]
  cases op.compute (op.src.map t.registers) with
  | none => exact .returned same.toStorage
  | some value =>
    have kept : Agree (out.erase op.dst) s t :=
      same.mono fun _ mem => Finset.mem_union_right _ mem
    exact .continuing (kept.write value)

/-- The address stays live even when no later instruction reads it.
The region and pointer decide both the next memory and the exit. -/
theorem immediate_store (op : LiteralStore) :
    Sound (.atom op.block) (.write {op.pointer} none) := by
  apply Sound.atom
  intro out exit
  rw [write_need]
  intro s t same
  have address : op.address s = op.address t := by
    rw [LiteralStore.address,LiteralStore.address,same.regions,
      same.registers op.pointer (Finset.mem_union_left _ (Finset.mem_singleton_self _))]
  simp only [LiteralStore.block,address]
  cases op.address t with
  | none => exact .returned same.toStorage
  | some addr =>
    have kept : Agree out s t := same.mono fun _ mem => Finset.mem_union_right _ mem
    exact .continuing (kept.storeBytes addr _)

def demand : WordOperation → Demand
  | .inl cmd => .write cmd.ports.toFinset (some cmd.dst)
  | .inr st => .write {st.pointer} none

theorem words : ∀ op, Sound (.atom ((WordOperation.family 0).operation op)) (demand op)
  | .inl cmd => registers cmd.effect
  | .inr st => immediate_store st

theorem ready (term : Form WordOperation) (out : Live) :
    Carries (meaning (WordOperation.family 0).operation term).close
      ((analyze demand term).need out out) out :=
  (sound (WordOperation.family 0).operation demand words term).close out

abbrev code (term : Form WordOperation) := Regions.Lowering.lower (WordOperation.family 0) term

def start (term : Form WordOperation) (s : State) (r : Bank) (status payload : Word) : Resources :=
  encode (window (2 + (code term).width)) (config 2 (cells s) r status payload)

/-- A finite prefix has a unique terminal multiset. The readout from
that multiset preserves live results, status, payload and storage.
The two executions need not stop at corresponding instructions. -/
theorem prefixes (term : Form WordOperation) (room : 2 + (code term).width ≤ 2 ^ 64)
    (out : Live) {s t : State}
    (same : Agree ((analyze demand term).need out out) s t)
    {r₁ r₂ : Bank} {status₁ status₂ v₁ v₂ : Word} {x y : Resources}
    (left : ReflTransGen (Rewrite (code term).graph) (start term s r₁ status₁ v₁) x)
    (right : ReflTransGen (Rewrite (code term).graph) (start term t r₂ status₂ v₂) y) :
    let keys := window (2 + (code term).width)
    let g := (code term).graph
    ∃ (f f' : Flow) (z z' : Image),
      Observes out f f' ∧ Describes f z ∧ Describes f' z' ∧
      (∀ a, (ReflTransGen (Rewrite g) x a ∧ Final g a) ↔ a = encode keys z) ∧
      (∀ b, (ReflTransGen (Rewrite g) y b ∧ Final g b) ↔ b = encode keys z') := by
  intro keys g
  obtain ⟨z,h⟩ := Regions.Lowering.lower_exact (WordOperation.family 0) term room s r₁ status₁ v₁
  obtain ⟨z',h'⟩ := Regions.Lowering.lower_exact (WordOperation.family 0) term room t r₂ status₂ v₂
  refine ⟨_,_,z,z',ready term out s t same,h.describes,h'.describes,?_,?_⟩
  · intro a
    constructor
    · rintro ⟨path,last⟩
      exact (h.precisely a).mp ⟨left.trans path,last⟩
    · rintro rfl
      exact ⟨h.continues x left, ((h.precisely _).mpr rfl).2⟩
  · intro b
    constructor
    · rintro ⟨path,last⟩
      exact (h'.precisely b).mp ⟨right.trans path,last⟩
    · rintro rfl
      exact ⟨h'.continues y right, ((h'.precisely _).mpr rfl).2⟩

end Graph

section Control

/-- A handler overwriting the result needs no supplied register.
Applying its demand to LEAVE would lose the value returned on a paid step. -/
def resetAtPause (r : Reg) : Block :=
  OpenBlock.funded single .leave (.ofStmt (.instruction (.immediate .u64 r 0)))

theorem exit_needed (r : Reg) (s : State) (h : Valid s) (enough : 1 ≤ credit s) :
    let paused := Demand.write ∅ (some r)
    paused.need {r} {r} = ∅ ∧
    (Demand.paid .leave paused).need {r} {r} = {r} ∧
    ¬ Observes {r} ((resetAtPause r).run (s.write r 0))
      ((resetAtPause r).run (s.write r 1)) := by
  intro paused
  refine ⟨?_,?_,?_⟩
  · simp [paused,write_need,keeps]
  · simp [paused,Demand.paid,Demand.need,Demand.leave,Demand.write]
  · have paid (v : Word) :
        (resetAtPause r).run (s.write r v) = .continuing (pay (s.write r v) single.units) := by
      unfold resetAtPause
      rw [OpenBlock.step _ _ _ _ (show Valid (s.write r v) from h), ite_eq_left
          (show single.units.toNat ≤ credit (s.write r v) from enough)]
      rfl
    rw [paid,paid]
    intro obs
    cases obs with
    | continuing a =>
      have bad := a.registers r (Finset.mem_singleton_self _)
      simp [pay,State.write] at bad

end Control

#print axioms Demand.least_head
#print axioms sound
#print axioms elide
#print axioms fold_literal
#print axioms common
#print axioms prefixes
#print axioms exit_needed

end Mettapedia.Machines.TIsa.FundedLoop.Liveness
