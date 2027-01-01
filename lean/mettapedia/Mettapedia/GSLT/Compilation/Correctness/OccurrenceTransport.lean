module

public import Mettapedia.GSLT.Compilation.Correctness.FiringLocals
public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionIdentity
public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionSupport

/-!
# Changing the sites of a typed proof tree

A single source declaration can have several readings. Each occurrence
of a rule records its own site. Transport changes those labels while
keeping the returned bindings, actual query results and conversions.
The receiver can have different rule numbers and local declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedConversion

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open TypedOccurrences (Context Fillers Typing)
open TypedFirings (Program available)
open ScopedPremiseCorrespondence.ToTransform (Test)
open EquationClosure (Theory)

variable {I A B : Type}

namespace Tree

mutual
def relabel (f : I → A) : Tree I → Tree A
  | .rule i bs ws => .rule (f i) bs (relabelList f ws)
  | .fresh bs => .fresh bs
  | .query q bs => .query q bs
  | .call p w matched bs => .call p (relabel f w) matched bs
  | .each ws => .each (relabelList f ws)
termination_by structural w => w

def relabelList (f : I → A) : List (Tree I) → List (Tree A)
  | [] => []
  | w :: ws => relabel f w :: relabelList f ws
termination_by structural ws => ws
end

@[simp] theorem returned_relabel (f : I → A) (w : Tree I) (bs) :
    returned bs (w.relabel f) = returned bs w := by cases w <;> rfl

@[simp] theorem finish_relabel (f : I → A) (ws : List (Tree I)) (bs) :
    finish bs (relabelList f ws) = finish bs ws := by
  induction ws generalizing bs with
  | nil => rfl
  | cons w tail ih => rw [relabelList, finish, returned_relabel, ih, finish]

mutual
@[simp] theorem relabel_id (w : Tree I) : w.relabel id = w := by
  cases w with
  | query | fresh => rfl
  | call _ child _ _ => rw [relabel,relabel_id]
  | rule _ _ ws | each ws => simp only [relabel,relabelList_id,id_eq]
termination_by structural w

@[simp] theorem relabelList_id (ws : List (Tree I)) : relabelList id ws = ws := by
  cases ws with
  | nil => rfl
  | cons w tail => rw [relabelList,relabel_id,relabelList_id]
termination_by structural ws
end

mutual
theorem relabel_comp (f : I → A) (g : A → B) (w : Tree I) :
    (w.relabel f).relabel g = w.relabel (g ∘ f) := by
  cases w with
  | query | fresh => rfl
  | call _ child _ _ => rw [relabel,relabel,relabel_comp,relabel]
  | rule _ _ ws | each ws => simp only [relabel,relabelList_comp,Function.comp_apply]
termination_by structural w

theorem relabelList_comp (f : I → A) (g : A → B) (ws : List (Tree I)) :
    relabelList g (relabelList f ws) = relabelList (g ∘ f) ws := by
  cases ws with
  | nil => rfl
  | cons w tail => rw [relabelList,relabelList,relabel_comp,relabelList_comp,relabelList]
termination_by structural ws
end

mutual
@[simp] theorem visits_relabel (f : I → A) (w : Tree I) :
    (w.relabel f).visits = w.visits.map f := by
  cases w with
  | query | fresh => rfl
  | call _ child _ _ => exact visits_relabel f child
  | rule _ _ ws => rw [relabel,visits,sites_relabel,visits,List.map_cons]
  | each ws => exact sites_relabel f ws
termination_by structural w

@[simp] theorem sites_relabel (f : I → A) (ws : List (Tree I)) :
    sites (relabelList f ws) = (sites ws).map f := by
  cases ws with
  | nil => rfl
  | cons w tail => rw [relabelList,sites,visits_relabel,sites_relabel,sites,List.map_append]
termination_by structural ws
end

mutual
@[simp] theorem ports_relabel (f : I → A) (w : Tree I) :
    (w.relabel f).ports = w.ports := by
  cases w with
  | query | fresh => rfl
  | call _ child _ _ => rw [relabel,ports,ports_relabel,ports]
  | rule _ _ ws | each ws => exact obligations_relabel f ws
termination_by structural w

@[simp] theorem obligations_relabel (f : I → A) (ws : List (Tree I)) :
    obligations (relabelList f ws) = obligations ws := by
  cases ws with
  | nil => rfl
  | cons w tail => rw [relabelList,obligations,ports_relabel,obligations_relabel,obligations]
termination_by structural ws
end

mutual
/-- Each declaration sees exactly its own completed list of returns. -/
def exits : Tree I → List (I × Bindings)
  | .rule i bs ws => (i, finish bs ws) :: exitsList ws
  | .fresh _ | .query .. => []
  | .call _ w .. => w.exits
  | .each ws => exitsList ws
termination_by structural w => w

def exitsList : List (Tree I) → List (I × Bindings)
  | [] => []
  | w :: ws => w.exits ++ exitsList ws
termination_by structural ws => ws
end

mutual
theorem exit_order (w : Tree I) : w.exits.map Prod.fst = w.visits := by
  cases w with
  | rule _ _ ws => rw [exits,List.map_cons,exit_order_list,visits]
  | fresh | query => rfl
  | call _ child _ _ => exact exit_order child
  | each ws => exact exit_order_list ws
termination_by structural w

theorem exit_order_list (ws : List (Tree I)) : (exitsList ws).map Prod.fst = sites ws := by
  cases ws with
  | nil => rfl
  | cons w tail => rw [exitsList,List.map_append,exit_order,exit_order_list,sites]
termination_by structural ws
end

section Ordinals

variable (f : I → A) (old : I → Nat) (new : A → Nat) (rename : Nat → Nat)

mutual
theorem witness_relabel (compatible : ∀ i, new (f i) = rename (old i)) (w : Tree I) :
    (w.relabel f).witness new = (w.witness old).mapRules rename := by
  cases w with
  | fresh | query => rfl
  | rule i _ ws => rw [relabel,witness,witness,Witness.mapRules,compatible,witnesses_relabel compatible]
  | call _ child _ _ => rw [relabel,witness,witness,Witness.mapRules,witness_relabel compatible]
  | each ws => rw [relabel,witness,witness,Witness.mapRules,witnesses_relabel compatible]
termination_by structural w

theorem witnesses_relabel (compatible : ∀ i, new (f i) = rename (old i)) (ws : List (Tree I)) :
    witnesses new (relabelList f ws) = Witness.mapRulesList rename (witnesses old ws) := by
  cases ws with
  | nil => rfl
  | cons w tail =>
    rw [relabelList,witnesses,witnesses,Witness.mapRulesList,witness_relabel compatible,witnesses_relabel compatible]
termination_by structural ws
end
end Ordinals


end Tree

variable {n m k : Nat} {P : Program n} {Q : Program m} {R : Program k}
  {J K L : Typing} {T U V : Theory} {policy : Columns}

/-- Only positive judgments are required to travel. An extension can
introduce constructors, more provider replies, and more conversions. -/
structure Extension (P : Program n) (Q : Program m) (J K : Typing) (T U : Theory) : Prop where
  typed : ∀ {Γ p a}, J Γ p a → K Γ p a
  offers : ∀ j args, P.query j args ⊆ Q.query j args
  converts : ∀ {x y}, T.r x y → U.r x y

theorem Extension.refl : Extension P P J J T T :=
  ⟨fun h => h,fun _ _ => List.Subset.refl _,fun h => h⟩

theorem Extension.trans (h : Extension P Q J K T U) (g : Extension Q R K L U V) :
    Extension P R J L T V :=
  ⟨fun a => g.typed (h.typed a),fun _ _ => List.Subset.trans (h.offers _ _) (g.offers _ _),
    fun a => g.converts (h.converts a)⟩

/-- All views of a single rule in a tree can be interpreted separately.
Code and ordered calls are invariant. Local typing evidence may use
weakening, exchange or contraction at the final assignment. -/
structure Corresponds (P : Program n) (Q : Program m) (i : P.Site) (j : Q.Site)
    (bs : Bindings) : Prop where
  code : Q.code j = P.code i
  input : (Q.formation j).input = (P.formation i).input
  output : (Q.formation j).output = (P.formation i).output
  calls : (Q.formation j).premises = (P.formation i).premises
  assigned : ∀ x Δ a, (x,Δ,a) ∈ (Q.formation j).locals →
    bs.lookup x ≠ none → (x,Δ,a) ∈ (P.formation i).locals
  openSlots : Fillers.covers id bs (P.formation i).locals bs (Q.formation j).locals = true

namespace Corresponds

variable {i : P.Site} {j : Q.Site} {l : R.Site} {bs : Bindings}

theorem refl : Corresponds P P i i bs :=
  ⟨rfl,rfl,rfl,rfl,fun _ _ _ a _ => a,
    Fillers.covers_iff.mpr ⟨Fillers.Selection.identity _ _⟩⟩

theorem trans (h : Corresponds P Q i j bs) (g : Corresponds Q R j l bs) :
    Corresponds P R i l bs :=
  ⟨g.code.trans h.code,g.input.trans h.input,g.output.trans h.output,g.calls.trans h.calls,
    fun x Δ a live known => h.assigned x Δ a (g.assigned x Δ a live known) known,
    Fillers.covers_iff.mpr ⟨(Fillers.select g.openSlots).comp (Fillers.select h.openSlots)⟩⟩

end Corresponds

namespace Extension

variable (h : Extension P Q J K T U)
include h

theorem columns {Γ q ts} (ok : policy.checked J Γ q ts) :
    policy.checked K Γ q ts := by
  cases policy with
  | instantiated => exact List.Forall₂.imp (fun _ _ a => h.typed a) ok
  | all =>
    exact ⟨List.Forall₂.imp (fun _ _ a => h.typed a) ok.1,
      List.Forall₂.imp (fun _ _ a => h.typed a) ok.2.1,
      List.Forall₂.imp (fun _ _ a => h.typed a) ok.2.2⟩

theorem query {Γ ts bs after name args q}
    (ok : Query.accepts policy J T Γ ts bs after name (ScopedPatterns.Columns.offer args)
      (args.read (P.query name)) (fun b => ScopedPatterns.tuple b args.fields) q) :
    Query.accepts policy K U Γ ts bs after name args.offer
      (args.read (Q.query name)) (fun b => ScopedPatterns.tuple b args.fields) q := by
  obtain ⟨label,offered,seen,same,matched,merged,filled,checked⟩ := ok
  refine ⟨label,offered,?_,List.Forall₂.imp (fun _ _ a => h.converts a) same,
    matched,merged,filled,h.columns checked⟩
  simp only [ScopedPatterns.Columns.read,offered] at seen ⊢
  exact h.offers _ _ seen

theorem passage {Γ a b p} (ok : Passage.accepts J T Γ a b p) :
    Passage.accepts K U Γ a b p :=
  ⟨h.typed ok.1,h.converts ok.2.1,h.converts ok.2.2.1,h.typed ok.2.2.2.1,
    h.converts ok.2.2.2.2.1,h.typed ok.2.2.2.2.2⟩

end Extension

theorem Action.retains {Γ Ω before cmd d w} {x : String} {v : Pattern}
    (used : Action (machine P) policy J T Γ Ω before (test P.query cmd) d w)
    (given : before.lookup x = some v) : (Tree.returned before w).lookup x = some v := by
  cases cmd with
  | fresh c b =>
    cases d <;> cases w <;> try contradiction
    exact (TypedFirings.Performs.fresh (P := P) (typed := J) (Γ := Γ) (Ω := Ω)
      (x := c) (term := b) used).retains given
  | relation =>
    cases d <;> cases w <;> try contradiction
    obtain ⟨_,_,_,_,_,merged,_,_⟩ := used
    exact ScopedInputs.keep merged given
  | solve names request =>
    cases request <;> cases d <;> cases w <;> try contradiction
    obtain ⟨_,_,_,_,_,received⟩ := used
    obtain ⟨_,entered,combined⟩ := Option.bind_eq_some_iff.mp received
    obtain ⟨_,_,merged⟩ := Option.bind_eq_some_iff.mp entered
    rw [Tree.returned, DeclaredInstantiation.lookup_of_mergeBindingsWith_eq_some combined,
      ScopedInputs.keep merged given]
    rfl
  | each =>
    cases d <;> cases w <;> try contradiction
    exact given
  | step => cases d <;> cases w <;> contradiction

theorem Corresponds.locals {Γ bs} {i : P.Site} {j : Q.Site} (row : Corresponds P Q i j bs)
    (h : Extension P Q J K T U) (active : available J Γ (P.formation i).locals bs)
    (done : TypedOccurrences.Residual J Γ (P.formation i).locals bs) :
    available K Γ (Q.formation j).locals bs ∧
      TypedOccurrences.Residual K Γ (Q.formation j).locals bs := by
  constructor
  · intro x Δ a m t eq
    exact h.typed (active _ _ _ (row.assigned x Δ a m (by simp [eq])) t eq)
  · exact (Fillers.select row.openSlots).residual (List.map_id Γ) (F := fun _ p => p)
      (fun _ _ _ ok => by simpa using h.typed ok) done


namespace Extension

variable (h : Extension P Q J K T U) (p : I → P.Site) (q : I → Q.Site)
include h

mutual
/-- Each node may choose its receiving site independently. Domains are
compared at the exit of the selected node, after all of its calls. -/
theorem step {Γ a b s t} (w : Tree I)
    (plan : ∀ u ∈ w.exits, Corresponds P Q (p u.1) (q u.1) u.2)
    (ok : Step (machine P) policy J T Γ a b s t (w.relabel p)) :
    Step (machine Q) policy K U Γ a b s t (w.relabel q) := by
  cases w with
  | rule i bs ws =>
    rw [Tree.exits,List.forall_mem_cons] at plan
    have row : Corresponds P Q (p i) (q i) (Tree.finish bs ws) := plan.1
    simp only [Tree.relabel,Step,machine,Tree.finish_relabel] at ok ⊢
    obtain ⟨left,right,src,matched,ready,run,result,dst⟩ := ok
    obtain ⟨entered,checked⟩ := sequence ws plan.2 row ready run
    rw [row.input,row.output,row.calls,row.code]
    exact ⟨left,right,h.typed src,matched,entered,checked,result,h.typed dst⟩
  | _ => contradiction
termination_by structural w

theorem action {Γ Ω before cmd d} (w : Tree I)
    (plan : ∀ u ∈ w.exits, Corresponds P Q (p u.1) (q u.1) u.2)
    (ok : Action (machine P) policy J T Γ Ω before (test P.query cmd) d (w.relabel p)) :
    Action (machine Q) policy K U Γ Ω before (test Q.query cmd) d (w.relabel q) := by
  cases cmd with
  | fresh =>
    cases d <;> cases w <;> try contradiction
    exact ok
  | relation =>
    cases d <;> cases w <;> try contradiction
    exact h.query ok
  | solve names request =>
    cases request <;> cases d <;> cases w <;> try contradiction
    rename_i input output Δ a b passage child matched final
    obtain ⟨fits,sent,change,inside,read,done⟩ := ok
    exact ⟨fits,sent,h.passage change,step child plan inside,read,done⟩
  | each =>
    cases d <;> cases w <;> try contradiction
    obtain ⟨kind,elems,seen,fits,each⟩ := ok
    exact ⟨kind,elems,seen,fits,members _ plan each⟩
  | step => cases d <;> cases w <;> contradiction
termination_by structural w

theorem members {Γ Ω Λ before x a cmd d elems} (ws : List (Tree I))
    (plan : ∀ u ∈ Tree.exitsList ws, Corresponds P Q (p u.1) (q u.1) u.2)
    (ok : Members (machine P) policy J T Γ Ω Λ before x a (test P.query cmd) d elems
      (Tree.relabelList p ws)) :
    Members (machine Q) policy K U Γ Ω Λ before x a (test Q.query cmd) d elems
      (Tree.relabelList q ws) := by
  cases ws with
  | nil => exact ok
  | cons w tail =>
    cases elems with
    | nil => contradiction
    | cons u us =>
      rw [Tree.exitsList,List.forall_mem_append] at plan
      obtain ⟨typed,head,rest⟩ := ok
      exact ⟨h.typed typed,action w plan.1 head,members tail plan.2 rest⟩
termination_by structural ws

theorem sequence {Γ before ds} {cmds : List Test} {i : P.Site} {j : Q.Site}
    (ws : List (Tree I))
    (plan : ∀ u ∈ Tree.exitsList ws, Corresponds P Q (p u.1) (q u.1) u.2)
    (row : Corresponds P Q i j (Tree.finish before ws))
    (ready : available J Γ (P.formation i).locals before)
    (ok : Sequence (machine P) policy J T Γ (P.formation i).locals before
      (cmds.map (test P.query)) ds (Tree.relabelList p ws)) :
    available K Γ (Q.formation j).locals before ∧
    Sequence (machine Q) policy K U Γ (Q.formation j).locals before
      (cmds.map (test Q.query)) ds (Tree.relabelList q ws) := by
  cases ws with
  | nil =>
    cases cmds <;> cases ds <;> simp [Tree.relabelList,Sequence] at ok ⊢
    exact row.locals h ready ok
  | cons w tail =>
    cases cmds <;> cases ds <;> try contradiction
    rw [Tree.exitsList,List.forall_mem_append] at plan
    simp only [Tree.relabelList,List.map_cons,Sequence,Tree.returned_relabel] at ok ⊢
    obtain ⟨head,mid,more⟩ := ok
    obtain ⟨active,checked⟩ := sequence tail plan.2 row mid more
    have moved := action w plan.1 head
    refine ⟨?_,moved,active,checked⟩
    intro x Δ a here t seen
    have retained := moved.retains seen
    rw [Tree.returned_relabel] at retained
    exact active _ _ _ here _ retained
termination_by structural ws
end

end Extension

/-- When renumbering is uniform for each declaration, the target can
use the ordinary rule-index operation on plain witnesses. Only sites
visited by this particular firing must be mapped. -/
theorem Extension.firing (h : Extension P Q J K ⊥ ⊥)
    (f : P.Site → Q.Site) (rename : Nat → Nat)
    (numbers : ∀ i, index Q (f i) = rename (index P i))
    {Γ a b s t w visits}
    (used : TypedFirings.Fires P J Γ a b s w t visits)
    (plan : ∀ i ∈ visits, ∀ bs, Corresponds P Q i (f i) bs) :
    TypedFirings.Fires Q K Γ a b s (w.mapRules rename) t (visits.map f) := by
  obtain ⟨tree,checked,rfl,rfl⟩ := expandStep used
  have move := h.step id f tree
    (fun u mem => plan u.1 (by rw [← Tree.exit_order]; exact List.mem_map_of_mem mem) u.2)
    (by simpa only [Tree.relabel_id] using checked)
  have carried := eraseStep _ move
  rwa [Tree.visits_relabel,Tree.witness_relabel f (index P) (index Q) rename numbers] at carried


section Programs

open TypedOccurrences (Sites)
open TypedFirings (compile)
open Engine (RelationEnv)
open ConversionReads (Ports)

variable {l r : LanguageDef.Source} {S : Sites l} {D : Sites r}
  {env dst : RelationEnv} {Γ : List TypeExpr} {a b : TypeExpr} {s t : Pattern}
  {p : I → S.Site} {q : I → D.Site} {w : Tree I}

/-- The site check depends on the compiled instructions alone. -/
def Aligned (S : Sites l) (D : Sites r) (p : I → S.Site) (q : I → D.Site)
    (w : Tree I) : Prop :=
  ∀ u ∈ w.exits, Corresponds (compile .empty S) (compile .empty D) (p u.1) (q u.1) u.2

theorem Aligned.for_services (plan : Aligned S D p q w) (env dst : RelationEnv) :
    ∀ u ∈ w.exits, Corresponds (compile env S) (compile dst D) (p u.1) (q u.1) u.2 := by
  intro u mem
  have item := plan u mem
  exact ⟨item.code,item.input,item.output,item.calls,item.assigned,item.openSlots⟩

/-- The receiving program needs exactly the comparisons and replies
used at these occurrences. Unrelated services may disappear. -/
theorem step_iff_ports
    (typed : ∀ {Δ p a}, J Δ p a → K Δ p a)
    (plan : Aligned S D p q w)
    (ok : Step (source env S) policy J T Γ a b s t (w.relabel p)) :
    Step (machine (compile dst D)) policy K U Γ a b s t (w.relabel q) ↔
      w.ports.available dst r U := by
  rw [step_iff]
  constructor
  · intro step
    simpa only [Tree.ports_relabel] using (supportStep _ step).1
  · intro given
    -- First carry the receipt with the old answers in scope. Its
    -- finite support then suffices to obtain the real target step.
    let old := compile env S
    let bridge : RelationEnv := ⟨old.query⟩
    have ext : Extension old (compile bridge D) J K T T :=
      ⟨typed,fun _ _ _ mem => List.mem_append_right _ mem,fun h => h⟩
    have first := ext.step p q w (plan.for_services env bridge) ((step_iff ..).mpr ok)
    have replay := (supportStep _ ((step_iff ..).mp first)).2 dst U
    rw [Tree.ports_relabel] at replay
    exact replay given

/-- The receiver's ordinary executable verifier realizes the same
criterion with no separate search policy for a transported tree. -/
theorem replay_iff_ports (check : ResolvedEquations.Use.Check K) (testU : Conversion U)
    (typed : ∀ {Δ p a}, J Δ p a → K Δ p a)
    (plan : Aligned S D p q w)
    (ok : Step (source env S) policy J T Γ a b s t (w.relabel p)) :
    (∃ n, (Replay.step (machine (compile dst D)) policy check testU
        Γ a b s t (w.relabel q)).run n = true) ↔ w.ports.available dst r U :=
  (ResolvedEquations.Use.succeeds _).trans (step_iff_ports typed plan ok)

theorem Aligned.refl (p : I → S.Site) (w : Tree I) : Aligned S S p p w :=
  fun _ _ => Corresponds.refl

theorem Aligned.trans {other : LanguageDef.Source} {E : Sites other} {z : I → E.Site}
    (f : Aligned S D p q w) (g : Aligned D E q z w) :
    Aligned S E p z w := fun u mem => (f u mem).trans (g u mem)

/-- A finite receipt may use facts and conversions obtained in different
batches. Exactly those dependencies are needed for a common replay. -/
theorem batch_replay_iff (supply : ConversionReads.Supply) {B : Sites supply.language}
    {choose : I → B.Site} (check : ResolvedEquations.Use.Check K)
    (hints : List Pattern)
    (typed : ∀ {Δ p a}, J Δ p a → K Δ p a)
    (plan : Aligned S B p choose w)
    (ok : Step (source env S) policy J T Γ a b s t (w.relabel p)) :
    (∃ f : supply.Batch, ∃ n,
      (Replay.step (machine (compile f.provider B)) policy check
        (conditional f.provider supply.language hints) Γ a b s t (w.relabel choose)).run n = true) ↔
      supply.uses w.ports := by
  rw [supply.common]
  exact exists_congr fun f => replay_iff_ports check
    (conditional f.provider supply.language hints) typed plan ok

/-- Plain execution under identity conversion keeps the original query
and matched values. The ordinal is read from the receiving site of
each visit, even when two visits to one source rule separate. -/
theorem occurrence_firing
    (typed : ∀ {Δ p a}, J Δ p a → K Δ p a)
    (plan : Aligned S D p q w)
    (ok : Step (source env S) policy J ⊥ Γ a b s t (w.relabel p))
    (available : w.ports.available dst r ⊥) :
    TypedFirings.Fires (compile dst D) K Γ a b s
      ((w.relabel q).witness (index (compile dst D))) t (w.visits.map q) := by
  have moved := (step_iff_ports typed plan ok).mpr available
  rw [← Tree.visits_relabel]
  exact eraseStep _ moved

/-- Two pointwise plans in opposite directions give reflection for
this receipt when the actual dependencies are available at both ends. -/
theorem reflect_iff (typed : ∀ {Δ p a}, J Δ p a ↔ K Δ p a)
    (toTarget : Aligned S D p q w) (toSource : Aligned D S q p w)
    (old : w.ports.available env l T) (new : w.ports.available dst r U) :
    Step (source env S) policy J T Γ a b s t (w.relabel p) ↔
      Step (machine (compile dst D)) policy K U Γ a b s t (w.relabel q) := by
  refine ⟨fun ok => (step_iff_ports (fun x => typed.mp x) toTarget ok).mpr new,?_⟩
  intro target
  rw [step_iff] at target
  exact (step_iff ..).mp ((step_iff_ports (fun x => typed.mpr x) toSource target).mpr old)

end Programs

#print axioms occurrence_firing
#print axioms reflect_iff
#print axioms Extension.step
#print axioms Extension.firing
#print axioms batch_replay_iff
#print axioms step_iff_ports
#print axioms replay_iff_ports

end Mettapedia.GSLT.Compilation.Correctness.TypedConversion
