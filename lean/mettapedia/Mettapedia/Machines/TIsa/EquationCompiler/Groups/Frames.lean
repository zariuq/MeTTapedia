module

public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.ParameterBank
public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Packed

/-!
# A common frame size for different functions

The main table contains one entry for each callee and one label
for each waiting binder. Only a pending value introduces a frame.
The source closures do not know their owners or labels. The relation
to storage supplies the owner and path that recover each body.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

open Stack (Env Path Memory Saved Located Bank)

variable {F : Type} [DecidableEq F] {sig : Signature F} {code : Family sig}
    {d base old : Nat} {f : F} {p : Path} {x : Env d}
    {a : Code sig d} {b : Code sig (d+1)}

def stride (code : Family sig) := depth code + 1

inductive Stored (table : Table code) : List (Waiting sig) → Nat → Memory → Prop where
  | empty (data : Memory) : Stored table [] 0 data
  | push {older : List (Waiting sig)} {pos : Nat} {data : Memory}
      {owner : F} {path : Path} {k : Waiting sig} :
      Stored table older pos data →
      Stack.lookup (code owner) path.reverse = some ⟨k.depth,k.body⟩ →
      Located (code owner) (true :: path) k.body →
      Saved k.saved data pos k.depth →
      data (pos + depth code) = table.word (.resume owner path) →
      Stored table (k::older) (pos + stride code) data

variable {table : Table code} {ks : List (Waiting sig)} {mem : Memory}

theorem Stored.height (stored : Stored table ks base mem) :
    base = ks.length * stride code := by
  induction stored with
  | empty => simp
  | push _ _ _ _ _ ih => rw [ih,List.length_cons,Nat.succ_mul]

theorem Stored.preserve (stored : Stored table ks base mem) (other : Memory)
    (keep : ∀ i < base, other i = mem i) : Stored table ks base other := by
  induction stored with
  | empty => exact .empty _
  | @push older pos data owner path k _ name location saved top ih =>
    have fits : k.depth ≤ depth code := fits_depth name
    unfold stride at keep
    refine .push (ih (fun i h => keep i (by omega))) name location ?_
      ((keep _ (by omega)).trans top)
    intro i hi
    exact (keep _ (by omega)).trans (saved _ hi)

theorem Stored.advance (stored : Stored table ks base mem)
    (whereAt : Located (code f) p (.wait a b)) (prior : Saved x mem base old) :
    Stored table (⟨d,x,b⟩::ks) (base+stride code)
      (Stack.push mem base (depth code) old x (table.word (.resume f p))) := by
  obtain ⟨found,loc⟩ := whereAt.waiting
  have fits : d ≤ depth code := fits_depth found
  exact .push (stored.preserve _ fun i hi => Stack.off_entry x mem old _ fits i (.inl hi))
    found loc (Stack.saved_names prior fits _) (Stack.return_tag ..)

theorem Stored.pop {k : Waiting sig} (stored : Stored table (k::ks) base mem) :
    ∃ owner path, table.jump (mem (base-1)) = some (.resume owner path) ∧
      Stack.lookup (code owner) path.reverse = some ⟨k.depth,k.body⟩ ∧
      Stored table ks (base-stride code) mem ∧
      Located (code owner) (true :: path) k.body ∧
      Saved k.saved mem (base-stride code) k.depth := by
  cases stored with
  | @push older pos data owner path k prior name loc saved top =>
    rw [Nat.add_sub_cancel]
    have last : pos + stride code - 1 = pos + depth code := by unfold stride; omega
    rw [last,top]
    exact ⟨owner,path,table.dispatch (return_site name),name,prior,loc,saved⟩

inductive Represents (table : Table code) : Job sig → Bank (width sig) → Prop where
  | start {c : Call sig} {rest : List (Waiting sig)} {z : Bank (width sig)} :
      Stored table rest z.next z.data →
      z.dest = table.word (.start c.name) →
      params sig c.name z.params = c.args →
      Represents table (.start c rest) z
  | resume {k : Waiting sig} {v : Word} {rest : List (Waiting sig)} {z : Bank (width sig)} :
      Stored table (k :: rest) z.next z.data →
      z.dest = z.data (z.next-1) → z.value = v →
      Represents table (.resume k v rest) z

def beginCall (table : Table code) (c : Call sig) (unused : Env (width sig)) (scratch : Memory) :
    Bank (width sig) :=
  ⟨install sig c.name c.args unused,table.word (.start c.name),0,0,scratch⟩

theorem initial (table : Table code) (c : Call sig) (unused : Env (width sig)) (scratch : Memory) :
    Represents table (.start c []) (beginCall table c unused scratch) :=
  .start (.empty _) rfl (receives ..)

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
