module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Closures
public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Dispatch

/-!
# The stack below its end

An entry is the environment of the pending lexical continuation
followed, after any unused slots, by its nonzero address. An older
entry stays below every new store. A return can pop without erasing
any word and use the exact placement of the saved prefix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Stack

variable {m d : Nat} {f : FunctionBody m} {p : Path} {r : Route}
  {a : Phrase m d} {b : Phrase m (d+1)} {x : Env d} {ks : List (Pending m)}
  {mem : Memory} {base old : Nat}

def stride (f : FunctionBody m) := capacity f + 1

inductive Packed (r : Route) (f : FunctionBody m) :
    List (Pending m) → Nat → Memory → Prop where
  | empty (data : Memory) : Packed r f [] 0 data
  | push {older : List (Pending m)} {position : Nat} {data : Memory}
      {k : Pending m} :
      Packed r f older position data →
      lookup f k.place.reverse = some k.site →
      Located f (true :: k.place) k.site.body →
      Saved k.saved data position k.site.depth →
      data (position + capacity f) = r.tag f k.place →
      Packed r f (k :: older) (position + stride f) data

theorem Packed.height (stored : Packed r f ks base mem) :
    base = ks.length * stride f := by
  induction stored with
  | empty => simp
  | push _ _ _ _ _ ih => rw [ih,List.length_cons,Nat.succ_mul]

theorem Packed.preserve (stored : Packed r f ks base mem) (other : Memory)
    (keep : ∀ i < base, other i = mem i) : Packed r f ks base other := by
  induction stored with
  | empty => exact .empty _
  | @push older pos data k _ name location saved top ih =>
    have fits : k.site.depth ≤ capacity f := (listed name).2
    unfold stride at keep
    refine .push (ih (fun i h => keep i (by omega))) name location ?_
      ((keep _ (by omega)).trans top)
    intro i hi
    exact (keep _ (by omega)).trans (saved _ hi)

theorem Packed.advance (stored : Packed r f ks base mem)
    (located : Located f p (.wait a b)) (earlier : Saved x mem base old) :
    Packed r f (⟨p,⟨d,b⟩,x⟩ :: ks) (base+stride f)
      (Stack.push mem base (capacity f) old x (r.tag f p)) := by
  obtain ⟨there,atBody⟩ := located.waiting
  have fits : d ≤ capacity f := (listed there).2
  exact .push (stored.preserve _ fun i hi => off_entry x mem old _ fits i (.inl hi))
    there atBody (saved_names earlier fits _) (return_tag ..)

theorem Packed.address {k : Pending m} (stored : Packed r f (k :: ks) base mem) :
    mem (base-1) = r.tag f k.place := by
  cases stored with
  | push _ _ _ _ top => simpa [stride,Nat.add_assoc] using top

theorem Packed.pop {k : Pending m} (stored : Packed r f (k :: ks) base mem) (safe : Admitted r f) :
    stride f ≤ base ∧
    r.tag f k.place ≠ 0 ∧
    r.jump f (r.tag f k.place) = some (k.place,k.site) ∧
    Packed r f ks (base-stride f) mem ∧
    Located f (true :: k.place) k.site.body ∧
    Saved k.saved mem (base-stride f) k.site.depth := by
  cases stored with
  | push prior name loc saved _ =>
    rw [Nat.add_sub_cancel]
    obtain ⟨nz,found⟩ := dispatch safe name
    exact ⟨Nat.le_add_left _ _,nz,found,prior,loc,saved⟩

/-- The active words have the same meaning at every paid entry,
independent of how the current call obtained the stack. -/
structure Bank (m : Nat) where
  params : Env m
  dest : Word
  value : Word
  next : Nat
  data : Memory

inductive Holds (r : Route) (f : FunctionBody m) : Job m → Bank m → Prop where
  | call {args : Env m} {rest : List (Pending m)} {state : Bank m} :
      Packed r f rest state.next state.data → state.dest = 0 →
      state.params = args → Holds r f ⟨.call args,rest⟩ state
  | resume {k : Pending m} {v : Word} {rest : List (Pending m)} {state : Bank m} :
      Packed r f (k :: rest) state.next state.data → state.dest = r.tag f k.place →
      state.value = v → Holds r f ⟨.resume k v,rest⟩ state

def entryBank (argsIn : Env m) (scratch : Memory) : Bank m :=
  ⟨argsIn,0,0,0,scratch⟩

theorem begins (argsIn : Env m) (scratch : Memory) :
    Holds r f ⟨.call argsIn,[]⟩ (entryBank argsIn scratch) :=
  .call (.empty _) rfl rfl

end Mettapedia.Machines.TIsa.EquationCompiler.Stack
