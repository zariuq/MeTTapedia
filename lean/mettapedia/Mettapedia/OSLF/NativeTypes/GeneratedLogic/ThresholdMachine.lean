module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ThresholdIteration

/-!
# Executing translated systems

The finite machine takes Boolean atoms, positive tables, and finite
lists of groups. It uses no numerical truth operations. Its block
iteration shares a register bank across all the thresholds. Evaluation
is proved exact first for every Boolean program and then for every
program compiled from a finite truth lattice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued

universe u v w z a b

variable {X : Type z} {V : Type a} {Atom : Type u} {Label : Type v} {k n : ℕ}

def joinCheck (J : Joins V) (f : V → Bool) (t : V) : Bool :=
  (J t).any fun row => row.all f

def gateCheck (rows : Table V k) (v : Fin k → V → Bool) (t : V) : Bool :=
  (rows t).any fun row => (List.finRange k).all fun i => v i (row i)

def modalCheck (J : Joins V) (mode : Mode) (rows : List (List X)) (f : X → V → Bool) (t : V) : Bool :=
  match mode with
  | .someAll => joinCheck J (fun u => rows.any fun row => row.all (fun x => f x u)) t
  | .everySome => rows.all fun row => joinCheck J (fun u => row.any fun x => f x u) t

theorem join_check (J : Joins V) (f : V → Bool) :
    bits (joinCheck J f) = close J (bits f) := by
  ext t
  simp [bits,joinCheck,close,List.any_eq_true,List.all_eq_true]

theorem gate_check (rows : Table V k) (v : Fin k → V → Bool) :
    bits (gateCheck rows v) = read rows (fun i => bits (v i)) := by
  ext t
  simp [bits,gateCheck,read,List.any_eq_true,List.all_eq_true]

def family (groups : Label → X → List (List X)) : Frame Label X :=
  fun l x => {s | ∃ row ∈ groups l x, s = {y | y ∈ row}}

theorem modal_check (J : Joins V) (mode : Mode) (groups : Label → X → List (List X))
    (l : Label) (f : X → V → Bool) (x : X) :
    bits (modalCheck J mode (groups l x) f) =
      alternatives J mode (family groups l) (fun y => bits (f y)) x := by
  cases mode with
  | someAll =>
    change bits (joinCheck _ _) = close J _
    rw [join_check]
    apply congrArg (fun p => close J p)
    ext t
    simp [bits,List.any_eq_true,List.all_eq_true,family]
  | everySome =>
    ext t
    simp [bits,modalCheck,joinCheck,alternatives,close,family,List.all_eq_true,List.any_eq_true]
    exact ⟨fun h _ row mem eq => eq.symm ▸ h row mem,fun h row mem => h _ row mem rfl⟩

structure Machine (Atom : Type u) (Label : Type v) (X : Type z) (V : Type a) where
  worlds : List X
  values : List V
  J : Joins V
  groups : Label → X → List (List X)
  atom : Atom → X → V → Bool

namespace Machine

variable (M : Machine Atom Label X V)

def denotation : Model Atom Label (Table V) X (Bits V) :=
  logical M.J (family M.groups) (fun a x => bits (M.atom a x))

variable [DecidableEq X] [DecidableEq V]

def run : {n : ℕ} → Program Atom Label (Table V) n → Env X (V → Bool) n → X → V → Bool
  | _,.atom a,_ => M.atom a
  | _,.var i,e => e i
  | _,.gate g ps,e => fun x => gateCheck g (fun i => run (ps i) e x)
  | _,.modal m l p,e => fun x => modalCheck M.J m (M.groups l x) (run p e)
  | _,.block (k := k) m j ps,e =>
    let step := fun (bank : Cells X V k → Bool) (c : Cells X V k) =>
      joinCheck M.J (run (ps c.1) (join e (valuesOf bank)) c.2.1) c.2.2
    valuesOf (iterate (cells k M.worlds M.values) m step) j

theorem exact (worlds : ∀ x, x ∈ M.worlds) (values : ∀ t, t ∈ M.values)
    (p : Program Atom Label (Table V) n) (env : Env X (V → Bool) n) :
    (fun x => bits (M.run p env x)) = M.denotation.eval p (change bits env) := by
  induction p with
  | atom a | var a => rfl
  | gate g ps ih =>
    rw [Model.eval]
    funext x
    rw [run,gate_check]
    change read g _ = read g _
    exact congrArg (fun bs => read g bs) (funext fun i => congrFun (ih i env) x)
  | modal m l p ih =>
    rw [Model.eval]
    funext x
    rw [run,modal_check,ih]
    rfl
  | @block n k m j ps ih =>
    let A := Model.equations M.denotation.store (fun i => M.denotation.eval (ps i)) (change bits env)
    let step := fun (bank : Cells X V k → Bool) (c : Cells X V k) =>
      joinCheck M.J (M.run (ps c.1) (join env (valuesOf bank)) c.2.1) c.2.2
    have commute (bank : Cells X V k → Bool) : expand (step bank) = A (expand bank) := by
      funext i x
      change bits (joinCheck M.J (M.run (ps i) (join env (valuesOf bank)) x)) =
        close M.J (M.denotation.eval (ps i) (join (change bits env) (change bits (valuesOf bank))) x)
      rw [join_check,← change_join,← ih]
    rw [run,Model.eval]
    exact congrFun (iterate_exact commute (covered_cells worlds values) m) j

end Machine

section FiniteData

variable [SemilatticeSup V] [OrderBot V] [DecidableLE V]

def load (worlds : List X) (values : List V) (groups : Label → X → List (List X))
    (atom : Atom → X → V) : Machine Atom Label X V :=
  ⟨worlds,values,joins values,groups,fun a x t => decide (t ≤ atom a x)⟩

def inputBits (env : Env X V n) : Env X (V → Bool) n :=
  fun i x t => decide (t ≤ env i x)

end FiniteData

variable [CompleteLattice V] [DecidableLE V]

theorem initialized (env : Env X V n) : change bits (inputBits env) = change cut env := by
  funext i x t
  simp [inputBits,change,bits,cut]

theorem loaded (worlds : List X) (values : List V) (groups : Label → X → List (List X))
    (atom : Atom → X → V) :
    (load worlds values groups atom).denotation =
      logical (joins values) (family groups) (fun a x => cut (atom a x)) := by
  unfold Machine.denotation load
  apply congrArg (logical _ _)
  funext a x t
  simp [bits,cut]

theorem execute [DecidableEq X] [DecidableEq V] {worlds : List X} {values : List V}
    (points : ∀ x, x ∈ worlds) (cuts : ∀ t, t ∈ values)
    (groups : Label → X → List (List X)) (atom : Atom → X → V)
    (p : Program Atom Label (Gate V) n) (env : Env X V n) (x : X) (t : V) :
    (load worlds values groups atom).run (translate (table values) p) (inputBits env) x t = true ↔
      t ≤ (valued (family groups) atom).eval p env x := by
  have eq := (load worlds values groups atom).exact points cuts (translate (table values) p) (inputBits env)
  rw [loaded,initialized] at eq
  exact (Iff.of_eq (congrFun (congrFun eq x) t)).trans
    (threshold_translation cuts _ _ _ _ _ _)

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued
