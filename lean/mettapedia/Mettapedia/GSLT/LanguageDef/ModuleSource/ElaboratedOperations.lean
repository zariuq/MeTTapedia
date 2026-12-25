module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationAgreement
public import Mettapedia.GSLT.LanguageDef.ModuleSource.PriorityLines
public import Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations

/-! # Provenance of operations in an elaborated module

An operation returned by an entry theory comes from a block in the module or
its import library. The statement covers lets, parameters, imports and joins.
A module and library with no operation declarations have the original
unsupplemented dependent signatures whenever their entry elaborates.
-/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.ModuleSource
open ContextualOperationDeclarations (Operation)

/-- The literal declarations of a block, before any theory is applied. -/
def Block.operationRows : Block → List Operation
  | .operations xs => xs
  | _ => []

mutual
  def Expr.operationRows : Expr → List Operation
    | .ref _ => []
    | .apply _ args => Expr.argumentOperations args
    | .join a b | .letIn _ a b => a.operationRows ++ b.operationRows
    | .extend none blocks => blocks.flatMap Block.operationRows
    | .extend (some e) blocks => e.operationRows ++ blocks.flatMap Block.operationRows

  def Expr.argumentOperations : List Expr → List Operation
    | [] => []
    | x :: xs => x.operationRows ++ Expr.argumentOperations xs
end

def Module.operationRows (m : Module) : List Operation :=
  m.theories.flatMap (fun t => t.body.operationRows) ++
  m.entry.elim [] (fun e => Expr.argumentOperations e.2)

namespace ElaboratedOperations

private def Respects (p : α → Prop) (xs : List α) := ∀ x ∈ xs, p x
private theorem append_iff {p : α → Prop} {xs ys : List α} :
    Respects p (xs ++ ys) ↔ Respects p xs ∧ Respects p ys := by simp only [Respects, List.mem_append]; grind

private def Returns (m : Except Error α) (p : α → Prop) := ∀ x, m = .ok x → p x
private theorem ret {p : α → Prop} {x : α} (h : p x) : Returns (pure x) p := fun _ eq => Except.ok.inj eq ▸ h
private theorem abort {p : α → Prop} (e : Error) : Returns (.error e) p := by intro x h; cases h
private theorem bindE {p : α → Prop} {q : β → Prop} {m : Except Error α} {k : α → Except Error β}
    (hm : Returns m p) (hk : ∀ x, p x → Returns (k x) q) : Returns (m >>= k) q := by
  intro x h
  cases eq : m with
  | error e => simp [eq,bind,Except.bind] at h
  | ok y => exact hk y (hm y eq) x (by simpa [eq,bind,Except.bind] using h)
private theorem after {p : β → Prop} {m : Except Error α} {k : α → Except Error β}
    (hk : ∀ x, Returns (k x) p) : Returns (m >>= k) p :=
  bindE (p := fun _ => True) (fun _ _ => trivial) fun x _ => hk x
private theorem foldE {step : β → α → Except Error β} (p : β → Prop) (xs : List α) (start : β)
    (init : p start) (pres : ∀ a ∈ xs, ∀ b, p b → Returns (step b a) p) :
    Returns (xs.foldlM step start) p := by
  induction xs generalizing start with
  | nil => exact ret init
  | cons a xs ih =>
    exact bindE (pres a (by simp) _ init) (fun b hb => ih b hb (fun z hz => pres z (by simp [hz])))

private theorem export_preserves (inst : Nat) (v : Value) (x : Export) :
    Returns (elaborateExport inst v x) (fun y => y.operations = v.operations) := by
  unfold elaborateExport
  split
  · split
    · exact ret rfl
    · exact after fun _ => ret rfl
  · dsimp only
    split
    · exact after fun _ => after fun _ => ret rfl
    · exact abort _

private theorem replace_preserves (v : Value) (x : Replacement) :
    Returns (elaborateReplacement v x) (fun y => y.operations = v.operations) := by
  intro y h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hVal⟩ :=
    InterpretationAgreement.elaborateReplacement_meets_spec v x h
  rw [hVal]

private theorem block_preserves (p : Operation → Prop) (inst : Nat) (v : Value) (b : Block)
    (valid : Respects p v.operations) (allowed : Respects p b.operationRows) :
    Returns (applyBlock inst v b) (fun y => Respects p y.operations) := by
  cases b with
  | types | equations | rewrites =>
    exact after fun _ => ret valid
  | terms | presentation =>
    refine bindE (p := fun t => Respects p t.operations) (after fun _ => ret valid) fun _ ok _ ordered => ?_
    obtain ⟨_, rfl⟩ := order_ok ordered
    exact ok
  | operations => exact ret (append_iff.mpr ⟨valid,allowed⟩)
  | inductives => exact abort _
  | exports xs =>
    exact foldE _ xs v valid fun x _ t h _ eq => (export_preserves inst t x _ eq).symm ▸ h
  | replacements xs =>
    exact foldE _ xs v valid fun x _ t h _ eq => (replace_preserves t x _ eq).symm ▸ h

private theorem joined (p : Operation → Prop) (x y : Value) (hx : Respects p x.operations) (hy : Respects p y.operations) :
    Returns (joinValues x y) (fun t => Respects p t.operations) := by
  refine after fun _ => after fun _ => ret fun op inside => ?_
  exact (append_iff.mpr ⟨hx,hy⟩) _ (List.mem_eraseDups.mp inside)

private def Produces (c : M α) (p : α → Prop) := ∀ n, Returns (c n) (fun a => p a.1)
private theorem yieldS {x : α} {p : α → Prop} (h : p x) : Produces (pure x) p :=
  fun _ => ret h
private theorem liftE {m : Except Error α} {p : α → Prop} (h : Returns m p) : Produces (liftExcept m) p := by
  intro n
  exact bindE h (fun _ ok => ret ok)
private theorem bindS {p : α → Prop} {q : β → Prop} {m : M α} {k : α → M β}
    (hm : Produces m p) (hk : ∀ x, p x → Produces (k x) q) : Produces (m >>= k) q :=
  fun n => bindE (hm n) (fun (v,next) yes => hk v yes next)
private theorem afterS {p : β → Prop} {m : M α} {k : α → M β} (hk : ∀ x, Produces (k x) p) :
    Produces (m >>= k) p := bindS (p := fun _ => True) (fun _ _ _ => trivial) (fun x _ => hk x)

private def V (p : Operation → Prop) (v : Value) := Respects p v.operations
private def C (p : Operation → Prop) (c : Closure) :=
  ∀ args, Respects (V p) args → Produces (c.run args) (V p)
private def T (p : Operation → Prop) (ts : List (Path × Closure)) :=
  Respects (fun e => C p e.2) ts

private theorem lookup (p : Operation → Prop) (s : Scope) (hs : T p s.theories) (path : Path) :
    Returns (lookupTheory s path) (C p) := by
  unfold lookupTheory
  split
  · rename_i e eq
    exact ret (hs e (List.mem_of_find?_eq_some eq))
  · exact abort _

mutual
  private theorem expr (p : Operation → Prop) (s : Scope) (inst : Nat) (e : Expr)
      (hs : T p s.theories) (hv : Respects (fun e => V p e.2) s.values)
      (he : Respects p e.operationRows) : Produces (evalExpr s inst e) (V p) := by
    cases e with
    | ref name =>
      rw [evalExpr]
      split
      · rename_i e eq
        exact yieldS (hv e (List.mem_of_find?_eq_some eq))
      · intro _; exact abort _
    | apply path es =>
      rw [evalExpr]
      exact bindS (liftE (lookup p s hs path)) (fun _ hc => bindS (args p s inst es hs hv he) hc)
    | join a b =>
      obtain ⟨ha,hb⟩ := append_iff.mp (show Respects p (a.operationRows ++ b.operationRows) from he)
      rw [evalExpr]
      exact bindS (expr p s inst a hs hv ha) fun x hx =>
        bindS (expr p s inst b hs hv hb) fun y hy => liftE (joined p x y hx hy)
    | extend base bs =>
      have go (v : Value) (ok : V p v) (legal : Respects p (bs.flatMap Block.operationRows)) :
          Produces (liftExcept (bs.foldlM (applyBlock inst) v)) (V p) :=
        liftE (foldE _ bs v ok fun b mem t h => block_preserves p inst t b h
          (fun op hop => legal op (List.mem_flatMap.mpr ⟨b,mem,hop⟩)))
      cases base with
      | none => rw [evalExpr]; exact bindS (yieldS (p := V p) (by simp [V,Respects])) (fun v h => go v h he)
      | some a =>
        rw [evalExpr]
        have both := append_iff.mp (show Respects p (a.operationRows ++ bs.flatMap Block.operationRows) from he)
        exact bindS (expr p s inst a hs hv both.1) fun v h => go v h both.2
    | letIn name a b =>
      obtain ⟨ha,hb⟩ := append_iff.mp (show Respects p (a.operationRows ++ b.operationRows) from he)
      rw [evalExpr]
      refine bindS (expr p s inst a hs hv ha) (fun v h => expr p _ inst b hs ?_ hb)
      intro entry mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact h
      · exact hv _ later
  termination_by sizeOf e

  private theorem args (p : Operation → Prop) (s : Scope) (inst : Nat) (es : List Expr)
      (hs : T p s.theories) (hv : Respects (fun e => V p e.2) s.values)
      (he : Respects p (Expr.argumentOperations es)) : Produces (evalList s inst es) (Respects (V p)) := by
    cases es with
    | nil => rw [evalList]; exact yieldS (by simp [Respects])
    | cons e es =>
      have both := append_iff.mp (show Respects p (e.operationRows ++ Expr.argumentOperations es) from he)
      rw [evalList]
      refine bindS (expr p s inst e hs hv both.1) (fun _ hx => bindS (args p s inst es hs hv both.2) (fun _ hxs => yieldS ?_))
      intro v member
      rcases List.mem_cons.mp member with rfl | rest
      · exact hx
      · exact hxs v rest
  termination_by sizeOf es
end
private theorem makeClosure {policy : ApplicationPolicy} (p : Operation → Prop) (ts : List (Path × Closure)) (canonical : String)
    (t : Theory) (ht : T p ts) (rows : Respects p t.body.operationRows) :
    Returns (closure ts canonical t policy) (C p) := by
  unfold closure
  apply after
  intro ps
  apply ret
  intro vs valid
  dsimp only
  split
  · intro _; exact abort _
  · apply afterS
    intro _
    apply afterS
    intro inst
    apply bindS (expr p _ inst t.body ht ?_ rows)
    · intro v h
      exact yieldS h
    · intro entry inside
      exact valid entry.2 (List.of_mem_zip inside).2

private theorem loopE {step : α → β → Except Error (ForInStep β)} (p : β → Prop) (xs : List α)
    (start : β) (init : p start)
    (pres : ∀ a ∈ xs, ∀ b, p b → Returns (step a b) (fun done_ => p done_.value)) :
    Returns (forIn xs start step) p := by
  induction xs generalizing start with
  | nil => exact ret init
  | cons a xs ih =>
    rw [List.forIn_cons]
    refine bindE (pres a (by simp) _ init) ?_
    intro result ok
    cases result with
    | done b => exact ret ok
    | yield b => exact ih b ok fun x hx => pres x (by simp [hx])

private theorem theories {policy : ApplicationPolicy} (p : Operation → Prop) (library : List (String × Module))
    (imports : ∀ item ∈ library, Respects p item.2.operationRows) (fuel : Nat) (m : Module)
    (rows : Respects p m.operationRows) : Returns (theoriesOf library fuel m policy) (T p) := by
  induction fuel generalizing m with
  | zero => exact abort _
  | succ fuel ih =>
    rw [theoriesOf]
    refine bindE (p := T p) ?_ ?_
    · refine loopE (T p) m.imports [] (by simp [T,Respects]) ?_
      intro entry _ scope before
      split
      · rename_i dep found
        refine bindE (ih dep.2 (imports dep (List.mem_of_find?_eq_some found))) ?_
        intro more hmore
        apply ret
        change T p (scope ++ _)
        apply append_iff.mpr ⟨before,?_⟩
        intro e h
        obtain ⟨old,mem,rfl⟩ := List.mem_map.mp h
        exact hmore old (List.mem_filter.mp mem).1
      · exact abort _
    · intro initial valid
      refine bindE (p := T p) ?_ ?_
      · refine loopE (T p) m.theories initial valid ?_
        intro t inside scope before
        have legal : Respects p t.body.operationRows := by
          intro op member
          exact rows op (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t,inside,member⟩))
        refine bindE (makeClosure (policy := policy) p scope _ t before legal) ?_
        intro c ok
        apply ret
        change T p (scope ++ [(_,c)])
        apply append_iff.mpr ⟨before,?_⟩
        intro e he
        obtain rfl := List.mem_singleton.mp he
        exact ok
      · intro result ok; exact ret ok

private theorem applied {policy : ApplicationPolicy} (p : Operation → Prop) (lib : List (String × Module)) (m : Module)
    (path : Path) (es : List Expr) (libs : ∀ item ∈ lib, Respects p item.2.operationRows)
    (rows : Respects p m.operationRows) (ok : Respects p (Expr.argumentOperations es)) :
    Returns (applyTheory lib m path es policy) (fun result => V p result.2) := by
  unfold applyTheory
  refine bindE (theories (policy := policy) p lib libs _ m rows) (fun ts valid => ?_)
  apply after
  intro c
  have good := expr p {theories := ts} 0 (.apply path es) valid (by simp [Respects]) ok
  exact bindE (p := V p) (by
    intro v h
    cases eq : evalExpr {theories := ts} 0 (.apply path es) 0 with
    | error err => simp [StateT.run',eq,Functor.map,Except.map] at h
    | ok x =>
      have yes := good 0 x eq
      have same : x.1 = v := Except.ok.inj (by simpa only [StateT.run',eq,Functor.map,Except.map] using h)
      exact same ▸ yes) (fun _ hv => ret hv)

/-- Every returned row was written in the entry module or one of its library
modules. This includes rows in argument expressions of an entry. -/
theorem authored {policy : ApplicationPolicy} {lib : List (String × Module)} {m : Module} {ops : List Operation}
    (elaborated : elaborateOperations lib m policy = .ok ops) :
    ∀ op ∈ ops, op ∈ m.operationRows ++ lib.flatMap (fun entry => entry.2.operationRows) := by
  let p := fun op => op ∈ m.operationRows ++ lib.flatMap (fun e => e.2.operationRows)
  have source : Respects p m.operationRows := fun _ h => List.mem_append_left _ h
  have libs : ∀ e ∈ lib, Respects p e.2.operationRows := fun e he _ h =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,h⟩)
  have all : Returns (elaborateOperations lib m policy) (Respects p) := by
    unfold elaborateOperations withEntry
    split
    · rename_i path es found
      have entryRows : Respects p (Expr.argumentOperations es) := by
        intro op mem
        apply source
        apply List.mem_append_right
        simpa [found] using mem
      exact bindE (applied (policy := policy) p lib m path es libs source entryRows) (fun _ h => ret h)
    · exact abort _
  exact all ops elaborated

/-- An operation-free source and library cannot acquire an operation by
instantiating, joining, exporting or replacing declarations. -/
theorem elaborateOperations_eq_nil {policy : ApplicationPolicy} {lib : List (String × Module)} {m : Module} {ops : List Operation}
    (plain : m.operationRows = []) (libraries : ∀ e ∈ lib, e.2.operationRows = [])
    (elaborated : elaborateOperations lib m policy = .ok ops) : ops = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro op inside
  have member := authored elaborated op inside
  rcases List.mem_append.mp member with localRow | imported
  · simp [plain] at localRow
  · obtain ⟨e,he,hop⟩ := List.mem_flatMap.mp imported
    simp [libraries e he] at hop

/-- Omitting the supplement gives precisely the existing dependent-signature reader. -/
theorem profiles_without_operations {policy : ApplicationPolicy} {H : Type} {lib : List (String × Module)} {m : Module} {ops : List Operation}
    (plain : m.operationRows = []) (libraries : ∀ e ∈ lib, e.2.operationRows = [])
    (elaborated : elaborateOperations lib m policy = .ok ops)
    (globals : DependentSignatures.Scope H 0) (projections : DependentSignatures.Projections H)
    (qualify : String → Lean.Name) (families : List InductiveSyntax.Family) :
    ContextualOperationDeclarations.profiles globals projections qualify families ops =
      DependentSignatures.elaborate globals projections families [] qualify := by
  rw [elaborateOperations_eq_nil plain libraries elaborated]
  exact ContextualOperationDeclarations.no_operations globals projections qualify families

end ElaboratedOperations
end Mettapedia.GSLT.LanguageDef.ModuleSource
