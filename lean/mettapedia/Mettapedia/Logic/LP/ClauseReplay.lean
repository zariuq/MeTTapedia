module

public import Mettapedia.Logic.LP.ClauseConsequences

/-!
# Replay by parent, literal and argument addresses

Literal offsets are zero-based. Term positions are nonempty paths of
one-based argument numbers. The checker constructs the new clause itself,
including the effect of the unifier on all the other literals. No context
function or unifier is accepted from a search procedure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.ClauseModels.Addressed

open FirstOrderRewriting

variable {σ : LPSignature}

def select {α : Type*} (i : ℕ) (xs : List α) :
    Option {p : α × List α // xs.Perm (p.1 :: p.2)} :=
  if h : i < xs.length then
    some ⟨(xs[i], xs.eraseIdx i), List.getElem_cons_eraseIdx_perm h |>.symm⟩
  else none

def focus (t : Term σ) (path : List ℕ) :
    Option {p : Context σ × Term σ // p.1.fill p.2 = t} :=
  match t, path with
  | .var v, [] => some ⟨(.hole,.var v),rfl⟩
  | .const c, [] => some ⟨(.hole,.const c),rfl⟩
  | .app f as', [] => some ⟨(.hole,.app f as'),rfl⟩
  | .app f as', (j+1) :: rest => do
    if h : j < σ.functionArity f then
      let i : Fin (σ.functionArity f) := ⟨j,h⟩
      let p ← focus (as' i) rest
      return ⟨(.app f as' i p.val.1,p.val.2), by
        change Term.app f (Function.update as' i (p.val.1.fill p.val.2)) = _
        rw [p.property, Function.update_eq_self]⟩
    else none
  | _,_ => none
termination_by structural path

def locate (p : Test σ) (path : List ℕ) :
    Option {q : Position σ × Term σ // q.1.plug q.2 = p} :=
  match p, path with
  | .inl a, (j+1) :: rest => do
    if h : j < σ.relationArity a.symbol then
      let i : Fin (σ.relationArity a.symbol) := ⟨j,h⟩
      let part ← focus (a.args i) rest
      return ⟨(.argument a i part.val.1,part.val.2), by
        simp only [Position.plug]
        rw [part.property, Function.update_eq_self]⟩
    else none
  | .inr (s,t), 1 :: rest => do
    let part ← focus s rest
    return ⟨(.left part.val.1 t, part.val.2), by simpa only [Position.plug, Sum.inr.injEq, Prod.mk.injEq, and_true, true_and] using part.property⟩
  | .inr (s,t), 2 :: rest => do
    let part ← focus t rest
    return ⟨(.right s part.val.1, part.val.2), by simpa only [Position.plug, Sum.inr.injEq, Prod.mk.injEq, and_true, true_and] using part.property⟩
  | _,_ => none

def applyCtx (θ : Subst σ) : Context σ → Context σ
  | .hole => .hole
  | .app f args i inner => .app f (θ.applyTerm ∘ args) i (applyCtx θ inner)

private theorem update_map {k : ℕ} (θ : Subst σ) (args : Fin k → Term σ) (i : Fin k) (s : Term σ) :
    (fun j => θ.applyTerm (Function.update args i s j)) =
      Function.update (θ.applyTerm ∘ args) i (θ.applyTerm s) := by
  funext j
  by_cases e : j = i
  · subst j; simp
  simp [Function.update_of_ne e]

theorem apply_fill (θ : Subst σ) (c : Context σ) (s : Term σ) :
    θ.applyTerm (c.fill s) = (applyCtx θ c).fill (θ.applyTerm s) := by
  induction c with
  | hole => rfl
  | app f args i inner ih =>
    rw [Context.fill, Subst.applyTerm_app, update_map, ih, applyCtx, Context.fill]

def applyPosition (θ : Subst σ) : Position σ → Position σ
  | .argument a i c => .argument (θ.applyAtom a) i (applyCtx θ c)
  | .left c t => .left (applyCtx θ c) (θ.applyTerm t)
  | .right t c => .right (θ.applyTerm t) (applyCtx θ c)

theorem apply_plug (θ : Subst σ) (pos : Position σ) (s : Term σ) :
    instTest θ (pos.plug s) = (applyPosition θ pos).plug (θ.applyTerm s) := by
  cases pos with
  | argument =>
    simp only [Position.plug, instTest, Subst.applyAtom, applyPosition, update_map, apply_fill]
    rfl
  | left | right => simp only [Position.plug, instTest, applyPosition, apply_fill]

abbrev Premise (stock : Problem σ) :=
  {p : Signed σ × Row σ // From stock (p.1 :: p.2)}

def read (stock : Problem σ) (ρ : Subst σ) (address i : ℕ) : Option (Premise stock) := do
  if inRange : address < stock.length then
    let row := stock[address].map (inst ρ)
    let cut ← select i row
    return ⟨cut.val,.permute cut.property (.instantiate ρ (.read (List.getElem_mem inRange)))⟩
  else none

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

def equalize (s t : Term σ) : Option {θ : Subst σ // θ.applyTerm s = θ.applyTerm t} :=
  match h : unifyTotalStructural [(s,t)] with
  | none => none
  | some θ => some ⟨θ, unifyTotal_sound [(s,t)] θ (by rwa [unifyTotalStructural_eq_unifyTotal] at h)
      (s,t) List.mem_cons_self⟩

abbrev Child (stock : Problem σ) := {c : Row σ // Line stock c}

variable [DecidableEq σ.relationSymbols]

/-- Use the same proved size bound for predicate and equality premises.
This form computes in the kernel without unfolding well-founded recursion. -/
def atomSolution (a b : Atom σ) : Option (Subst σ) :=
  if h : a.symbol = b.symbol then
    unifyTotalStructural (finPairsToList a.args (h ▸ b.args))
  else none

theorem atomSolution_eq (a b : Atom σ) : atomSolution a b = unifyAtomsTotal a b := by
  simp only [atomSolution, unifyAtomsTotal, unifyTotalStructural_eq_unifyTotal]

def agree : (p q : Test σ) → Option {θ : Subst σ // instTest θ p = instTest θ q}
  | .inl a, .inl b =>
    match h : atomSolution a b with
    | none => none
    | some θ => some ⟨θ, congrArg Sum.inl (unifyAtomsTotal_sound a b θ ((atomSolution_eq a b).symm.trans h))⟩
  | .inr (s,t), .inr (u,v) =>
    match h : unifyTotalStructural [(s,u),(t,v)] with
    | none => none
    | some θ =>
      have all := unifyTotal_sound [(s,u),(t,v)] θ (by rwa [unifyTotalStructural_eq_unifyTotal] at h)
      some ⟨θ, congrArg Sum.inr (Prod.ext (all (s,u) List.mem_cons_self)
        (all (t,v) (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
  | _,_ => none

def resolve {stock : Problem σ} : Premise stock → Premise stock → Option (Child stock)
  | ⟨(.pos p,c),left⟩, ⟨(.neg q,d),right⟩ => do
    let ⟨θ, unified⟩ ← agree p q
    return ⟨_, .infer (ps := [.pos (instTest θ p) :: c.map (inst θ),
                              .neg (instTest θ p) :: d.map (inst θ)]) (by
      intro row mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .instantiate θ left
      · rw [unified]; exact .instantiate θ right) (.resolve _ _ _)⟩
  | ⟨(.neg p,c),left⟩, ⟨(.pos q,d),right⟩ => do
    let ⟨θ, unified⟩ ← agree p q
    return ⟨_, .infer (ps := [.neg (instTest θ p) :: c.map (inst θ),
                              .pos (instTest θ p) :: d.map (inst θ)]) (by
      intro row mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .instantiate θ left
      · rw [unified]; exact .instantiate θ right) (.resolveNeg _ _ _)⟩
  | _,_ => none

omit [DecidableEq σ.relationSymbols] in
def delete {stock : Problem σ} : Premise stock → Option (Child stock)
  | ⟨(.neg (.inr (s,t)), c), prior⟩ => do
    let ⟨θ,unified⟩ ← equalize s t
    have read' : From stock (.neg (equation (θ.applyTerm s) (θ.applyTerm t)) :: c.map (inst θ)) :=
      .instantiate θ prior
    have projected : From stock (.neg (equation (θ.applyTerm t) (θ.applyTerm t)) :: c.map (inst θ)) := by
      rwa [unified] at read'
    return ⟨_, .infer (fun _ h => (List.mem_singleton.mp h).symm ▸ projected)
                              (.remove (θ.applyTerm t) (c.map (inst θ)))⟩
  | _ => none

def oriented {stock : Problem σ} (reverse : Bool) : Premise stock → Option (Premise stock)
  | ⟨(.pos (.inr (s,t)), c), prior⟩ =>
    if reverse then some ⟨(.pos (equation t s),c), .orient prior⟩
    else some ⟨(.pos (equation s t),c),prior⟩
  | _ => none

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
  [DecidableEq σ.relationSymbols] in
theorem inst_signed (θ : Subst σ) (positive : Bool) (x : Test σ) :
    inst θ (signed positive x) = signed positive (instTest θ x) := by
  cases positive <;> rfl

def superposeAt {stock : Problem σ} {s t : Term σ} {c d : Row σ} {q : Test σ}
    (path : List ℕ) (positive : Bool)
    (left : From stock (.pos (equation s t) :: c))
    (right : From stock (signed positive q :: d)) : Option (Child stock) := do
  let ⟨⟨site,hit⟩,atSite⟩ ← locate q path
  let ⟨θ,unified⟩ ← equalize s hit
  let source := θ.applyTerm s
  let target := θ.applyTerm t
  let place := applyPosition θ site
  let remaining := c.map (inst θ)
  let other := d.map (inst θ)
  have readLeft : From stock (.pos (equation source target) :: remaining) :=
    .instantiate θ left
  have readRight : From stock (signed positive (place.plug source) :: other) := by
    have mapped := From.instantiate θ right
    rw [List.map_cons, inst_signed, ← atSite, apply_plug] at mapped
    unfold source
    rw [unified]
    exact mapped
  return ⟨_, .infer (ps := [.pos (equation source target) :: remaining,
                              signed positive (place.plug source) :: other]) (by
      intro row mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact readLeft
      · exact readRight) (.rewrite source target place positive remaining other)⟩

def superpose {stock : Problem σ} (path : List ℕ) :
    Premise stock → Premise stock → Option (Child stock)
  | ⟨(.pos (.inr (_,_)),_),side⟩,⟨(.pos q,_),main⟩ =>
    superposeAt (q := q) path true side main
  | ⟨(.pos (.inr (_,_)),_),side⟩,⟨(.neg q,_),main⟩ =>
    superposeAt (q := q) path false side main
  | _,_ => none

def splitAgain {stock : Problem σ} (j : ℕ) (p : Premise stock) :
    Option {args : Signed σ × Signed σ × Row σ //
        From stock (args.1 :: args.2.1 :: args.2.2)} := do
  let next ← select j p.val.2
  return ⟨(p.val.1,next.val.1,next.val.2), .permute (.cons _ next.property) p.property⟩

def sameSign : (l r : Signed σ) → Option {θ : Subst σ // inst θ l = inst θ r}
  | .pos p, .pos q => do
    let ⟨θ,h⟩ ← agree p q
    return ⟨θ, congrArg Lit.pos h⟩
  | .neg p, .neg q => do
    let ⟨θ,h⟩ ← agree p q
    return ⟨θ, congrArg Lit.neg h⟩
  | _,_ => none

def factor {stock : Problem σ} (j : ℕ) (p : Premise stock) : Option (Child stock) := do
  let ⟨⟨l,r,c⟩, both⟩ ← splitAgain j p
  let ⟨θ,h⟩ ← sameSign l r
  let kept := inst θ l
  let tail := c.map (inst θ)
  have prior : From stock (kept :: kept :: tail) := by
    have mapped := From.instantiate θ both
    simp only [List.map_cons, ← h] at mapped
    exact mapped
  return ⟨_, .infer (fun _ mem => (List.mem_singleton.mp mem).symm ▸ prior)
      (.factor kept tail)⟩

abbrev Two (stock : Problem σ) :=
  {args : Signed σ × Signed σ × Row σ // From stock (args.1 :: args.2.1 :: args.2.2)}

def second {stock : Problem σ} (reverse : Bool) : Two stock → Option (Two stock)
  | ⟨(lit,.pos (.inr (s,t)),c), both⟩ =>
    if reverse then
      some ⟨(lit,.pos (equation t s),c), by
        have first : From stock (.pos (equation s t) :: lit :: c) :=
          .permute (.swap _ _ _) both
        exact .permute (.swap _ _ _) (.orient first)⟩
    else some ⟨(lit,.pos (equation s t),c),both⟩
  | _ => none

def mergeOriented {stock : Problem σ} : Two stock → Option (Child stock)
  | ⟨(.pos (.inr (s,t)),.pos (.inr (l,r)),tail), both⟩ => do
    let ⟨θ,eq⟩ ← equalize s l
    have mapped : From stock (.pos (equation (θ.applyTerm l) (θ.applyTerm t)) ::
        .pos (equation (θ.applyTerm l) (θ.applyTerm r)) :: tail.map (inst θ)) := by
      have prior : From stock (.pos (equation (θ.applyTerm s) (θ.applyTerm t)) ::
          .pos (equation (θ.applyTerm l) (θ.applyTerm r)) :: tail.map (inst θ)) :=
        .instantiate θ both
      rwa [eq] at prior
    return ⟨_,.infer (fun _ mem => (List.mem_singleton.mp mem).symm ▸ mapped)
       (.merge (θ.applyTerm l) (θ.applyTerm t) (θ.applyTerm r) (tail.map (inst θ)))⟩
  | _ => none

inductive Instruction where
  | resolve (a i b j : ℕ)
  | factor (a i j : ℕ)
  | delete (a i : ℕ)
  | merge (a i : ℕ) (reverse : Bool) (j : ℕ) (swap : Bool)
  | superpose (a i : ℕ) (reverse : Bool) (b j : ℕ) (path : List ℕ)

/-- Freshening is external to rule validity. Even a bad choice can
lose generality, but cannot create a consequence from nowhere. -/
def execute (stock : Problem σ) (lhs rhs : Subst σ) : Instruction → Option (Child stock)
  | .resolve a i b j => do resolve (← read stock lhs a i) (← read stock rhs b j)
  | .factor a i j => do factor j (← read stock lhs a i)
  | .delete a i => do delete (← read stock lhs a i)
  | .merge a i rev j flip => do
    let first ← oriented rev (← read stock lhs a i)
    mergeOriented (← second flip (← splitAgain j first))
  | .superpose a i rev b j path => do
    superpose path (← oriented rev (← read stock lhs a i)) (← read stock rhs b j)

/-- The state type exposes exactly the input plus the rows already
replayed, so a forward reference cannot acquire a denotation. -/
def run (inputs : Problem σ) (lhs rhs : Subst σ) :
    (known : Problem σ) → Replay inputs known → List Instruction →
      Option {final : Problem σ // Replay inputs final}
  | known, proof, [] => some ⟨known,proof⟩
  | known, proof, command :: rest => do
    let ⟨next, line⟩ ← execute known lhs rhs command
    run inputs lhs rhs (known ++ [next]) (.add proof line) rest

def verify (inputs : Problem σ) (lhs rhs : Subst σ) (program : List Instruction) : Bool :=
  match run inputs lhs rhs inputs .start program with
  | none => false
  | some stock => stock.val.any List.isEmpty

theorem verify_refutes {inputs : Problem σ} {lhs rhs : Subst σ} {program : List Instruction}
    {M : Type*} [(FirstOrderBridge.language σ).Structure M] [Nonempty M]
    (accepted : verify inputs lhs rhs program = true) : ¬ Models inputs M := by
  unfold verify at accepted
  split at accepted
  · contradiction
  next stock _ =>
    obtain ⟨c,mem,empty⟩ := List.any_eq_true.mp accepted
    have same := List.isEmpty_iff.mp empty
    subst c
    exact stock.property.refutes mem

end Mettapedia.Logic.LP.ClauseModels.Addressed
