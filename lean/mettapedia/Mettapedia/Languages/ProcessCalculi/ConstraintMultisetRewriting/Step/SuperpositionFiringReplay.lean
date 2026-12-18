module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionFiringBatch

/-!
# One local inference as an admitted guarded firing

The occurrence store retains uninstantiated parent clauses. A fresh
inference frame gets local equations. Its principal answer reads the
new occurrence as the generated clause. Two different uses of a
universal premise need not have compatible answers in one frame.

Admitting an arbitrary firing is not logical authorization: the child
must come from the batch for the actual parents. Both conditions are
proved below.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Agenda

open Mettapedia.Logic.LP
open Resolution (A)
open Instruction

variable {sig : LPSignature} [DecidableEq sig.vars] [DecidableEq sig.constants]
  [DecidableEq sig.functionSymbols] {ord : StableOrder sig}
  [DecidableRel ord.gt] [DecidableRel ord.litGt] {O : Type*}
  (code : ClauseCode sig) (reads : List (O × NClause sig)) (made : O)
  (b : Checked ord)

def encoded := reads.map (fun p => (p.1,code.encode p.2))

def firing : GuardedFiring (Term sig) (Subst sig) O :=
  unifyFiring (encoded code reads) b.focus.equation.1 b.focus.equation.2 made
    (code.encode (written ord b.μ b.focus)) (Instruction.guard ord b.μ b.focus)

variable [DecidableEq O] (label : O → Term sig) (s : Configuration (Term sig) O)

def Stored :=
  ∀ p ∈ reads, p.1 ∈ s.present ∧ label p.1 = code.encode p.2

omit [DecidableEq sig.vars] [DecidableEq sig.constants] [DecidableEq sig.functionSymbols]
  [DecidableEq O] in
theorem stored_encoded (stored : Stored code reads label s) :
    (∀ p ∈ encoded code reads, p.1 ∈ s.present) ∧
    (∀ p ∈ encoded code reads, label p.1 = p.2) := by
  constructor <;> intro p mem <;> obtain ⟨q,h,rfl⟩ := List.mem_map.mp mem
  · exact (stored q h).1
  exact (stored q h).2

theorem admits_iff {θ : Subst sig}
    (principal : (A sig).Principal s.equations θ)
    (fixed : θ.applyTerm b.focus.equation.1 = b.focus.equation.1 ∧
      θ.applyTerm b.focus.equation.2 = b.focus.equation.2)
    (labels : ∀ p ∈ reads, label p.1 = code.encode p.2) :
    (guarded (A sig) label).Admits (s := s) (firing code reads made b) ↔
      (∀ p ∈ reads, p.1 ∈ s.present) ∧ made ∉ s.present ∧
      label made = code.encode (written ord b.μ b.focus) := by
  have lab : ∀ p ∈ encoded code reads, label p.1 = p.2 := by
    intro p mem
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp mem
    exact labels q h
  rw [firing,unifyFiring_admits_iff label principal lab fixed made _ (co_stable ord _ _)]
  have check : ∃ μ, (A sig).Principal [(b.focus.equation.1,b.focus.equation.2)] μ ∧
      Instruction.guard ord b.μ b.focus μ := ⟨b.μ,b.principal,b.passes⟩
  simp only [check,and_true,encoded,List.forall_mem_map]

/-- Successful execution includes the answer to the new equations,
not just a syntactically allowed transition. -/
def Realized (θ : Subst sig) :=
  (guarded (A sig) label).Admits (s := s) (firing code reads made b) ∧
  (A sig).Principal ((firing code reads made b).firing.result label s).equations (b.μ ∘ₛ θ) ∧
  (b.μ ∘ₛ θ).applyTerm (label made) = code.encode b.child

theorem realized {θ : Subst sig} (principal : (A sig).Principal s.equations θ)
    (fixed : θ.applyTerm b.focus.equation.1 = b.focus.equation.1 ∧
      θ.applyTerm b.focus.equation.2 = b.focus.equation.2)
    (raw : θ.applyTerm (label made) = label made)
    (stored : Stored code reads label s) (fresh : made ∉ s.present)
    (carries : label made = code.encode (written ord b.μ b.focus)) :
    Realized code reads made b label s θ := by
  refine ⟨(admits_iff code reads made b label s principal fixed
    (fun p m => (stored p m).2)).mpr ⟨fun p m => (stored p m).1,fresh,carries⟩,?_⟩
  rw [carries] at raw ⊢
  obtain ⟨p,h⟩ := unifyFiring_principal label principal (stored_encoded code reads label s stored).2
    fixed made raw (G := Instruction.guard ord b.μ b.focus) b.principal
  exact ⟨p,h.trans (code.encode_subst _ _)⟩

def offers (r : Renamings sig) : List (O × NClause sig) → List (Instruction sig)
  | [(_,c)] => singles c
  | [(_,d),(_,c)] => doubles (d.rename r.side) (c.rename r.main)
  | _ => []

variable (r : Renamings sig)
variable {b}

omit [DecidableEq O] in
theorem from_parents {P : Set (NClause sig)} (live : ∀ p ∈ reads, p.2 ∈ P)
    (fromBatch : b ∈ batch ord (offers r reads)) :
    ∃ side main, Copies P side main ∧ NInference ord side main b.μ b.child := by
  match reads with
  | [(_,c)] =>
    obtain ⟨B,align,inf⟩ := unary_valid (c := c) fromBatch
    exact ⟨none,B,⟨c,live _ List.mem_cons_self,id,Function.injective_id,by rwa [NClause.rename_id],
      fun _ e => by cases e⟩,inf⟩
  | [(_,d),(_,c)] =>
    obtain ⟨D,C,side,main,inf⟩ :=
      binary_valid (d := d.rename r.side) (c := c.rename r.main) fromBatch
    refine ⟨some D,C,⟨c,live _ (List.mem_cons_of_mem _ List.mem_cons_self),
      r.main,r.right,main,?_⟩,inf⟩
    intro X hx
    obtain rfl := Option.some.inj (show some D = some X from hx)
    exact ⟨d,live _ List.mem_cons_self,r.side,r.left,r.apart,side⟩
  | [] | _::_::_::_ => simp [offers,batch] at fromBatch

def parents (reads : List (O × NClause sig)) : Set (NClause sig) :=
  {c | c ∈ reads.map Prod.snd}

omit [DecidableEq sig.vars] [DecidableEq sig.constants] [DecidableEq sig.functionSymbols]
  [DecidableEq O] in
theorem principal_initial (empty : s.equations = []) :
    (A sig).Principal s.equations (Subst.id sig) := by
  rw [empty]
  refine ⟨(fun _ m => by cases m),fun δ _ => ⟨δ,fun t => ?_⟩⟩
  show δ.applyTerm t = (δ ∘ₛ Subst.id sig).applyTerm t
  rw [Subst.comp_id_right]

theorem fresh_frame (empty : s.equations = [])
    (stored : Stored code reads label s) (fresh : made ∉ s.present)
    (carries : label made = code.encode (written ord b.μ b.focus))
    (fromBatch : b ∈ batch ord (offers r reads)) :
    Realized code reads made b label s (Subst.id sig) ∧
    ∃ side main, Copies (parents reads) side main ∧ NInference ord side main b.μ b.child := by
  exact ⟨realized code reads made b label s (principal_initial s empty) ⟨Subst.applyTerm_id _,Subst.applyTerm_id _⟩
    (Subst.applyTerm_id _) stored fresh carries,
    from_parents reads r (fun _ m => List.mem_map_of_mem m) fromBatch⟩

/-- A proof of one concrete conclusion in this local frame. The
semantic check uses the parents' clauses, not the parent's labels
interpreted at the new answer. -/
theorem consequence [LinearOrder (GroundTerm sig)]
    (empty : s.equations = []) (stored : Stored code reads label s) (fresh : made ∉ s.present)
    (carries : label made = code.encode (written ord b.μ b.focus))
    (fromBatch : b ∈ batch ord (offers r reads)) (θ : Grounding sig) :
    Realized code reads made b label s (Subst.id sig) ∧
    Entails (groundInstances (parents reads)) (NClause.ground θ b.child) := by
  obtain ⟨step,_,_,copy,inf⟩ :=
    fresh_frame code reads made label s r empty stored fresh carries fromBatch
  exact ⟨step,inf.consequence copy θ⟩

/-- Reusing the same output occurrence is not replay into a new branch. -/
theorem occupied (used : made ∈ s.present) :
    ¬ (guarded (A sig) label).Admits (s := s) (firing code reads made b) := by
  rintro ⟨⟨⟨_,_,_,_,_,occ,_,_⟩,_⟩,_⟩
  exact Finset.disjoint_left.mp occ.fresh
    (by simp [firing,Selection.commit,unifyFiring]) used

theorem missing_parent {p : O × NClause sig} (h : p ∈ reads) (missing : p.1 ∉ s.present) :
    ¬ (guarded (A sig) label).Admits (s := s) (firing code reads made b) := by
  rintro ⟨⟨⟨_,_,_,_,_,occ,_,_⟩,_⟩,_⟩
  apply missing
  apply occ.kept_subset
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨(p.1,code.encode p.2),List.mem_map.mpr ⟨p,h,rfl⟩,rfl⟩)

/-- Pair an instruction with the names of the occurrences it read. -/
structure Proposal (ord : StableOrder sig) [DecidableRel ord.gt] [DecidableRel ord.litGt]
    (O : Type*) where
  inputs : List (O × NClause sig)
  recipe : Checked ord

variable (ord) in
def proposals (reads : List (O × NClause sig)) : List (Proposal ord O) :=
  (batch ord (offers r reads)).map (fun i => ⟨reads,i⟩)

variable (ord) in
def generate (g : O × NClause sig) (old : List (O × NClause sig)) :=
  proposals ord r [g] ++ (g :: old).flatMap (fun d => proposals ord r [d,g]) ++
    old.flatMap (fun c => proposals ord r [g,c])

open Mettapedia.GSLT.Core.GivenClauseLoop.Generation

omit [DecidableEq O] in
theorem generate_projects (g : O × NClause sig) (old : List (O × NClause sig)) :
    (generate ord r g old).map (fun p => p.recipe.child) =
      expand (rules ord r) g.2 (old.map Prod.snd) := by
  simp only [generate,proposals,List.map_append,List.map_flatMap,List.map_map,Function.comp_def,
    offers,unary_projection,binary_projection,expand,rules,List.flatMap_map,List.flatMap_cons]

variable {g : O × NClause sig} {old : List (O × NClause sig)} {p : Proposal ord O}

omit [DecidableEq O] in
theorem generate_source (h : p ∈ generate ord r g old) :
    p.recipe ∈ batch ord (offers r p.inputs) ∧ p.inputs ⊆ g :: old ∧ g ∈ p.inputs := by
  rw [generate,List.mem_append,List.mem_append] at h
  rcases h with (one | first) | second
  · obtain ⟨i,m,rfl⟩ := List.mem_map.mp one
    exact ⟨m,by simp,List.mem_cons_self⟩
  · obtain ⟨d,h,e⟩ := List.mem_flatMap.mp first
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp e
    exact ⟨m,by simpa using h,List.mem_cons_of_mem _ List.mem_cons_self⟩
  obtain ⟨c,h,e⟩ := List.mem_flatMap.mp second
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp e
  exact ⟨m,by simp [h],List.mem_cons_self⟩

theorem generate_realized (h : p ∈ generate ord r g old)
    (empty : s.equations = []) (live : Stored code (g::old) label s) (fresh : made ∉ s.present)
    (carries : label made = code.encode (written ord p.recipe.μ p.recipe.focus)) :
    Realized code p.inputs made p.recipe label s (Subst.id sig) ∧
    ∃ side main, Copies (parents p.inputs) side main ∧
      NInference ord side main p.recipe.μ p.recipe.child := by
  obtain ⟨fromBatch,sub,_⟩ := generate_source r h
  exact fresh_frame code p.inputs made label s r empty (fun q m => live q (sub m))
    fresh carries fromBatch

/-- Recheck just the actual reads of this proposal. Changes elsewhere
in the store are irrelevant. A well-formed read may be repeated. -/
theorem replay_iff (h : p ∈ generate ord r g old)
    (empty : s.equations = []) (labels : ∀ q ∈ p.inputs, label q.1 = code.encode q.2) :
    Realized code p.inputs made p.recipe label s (Subst.id sig) ↔
      (∀ q ∈ p.inputs, q.1 ∈ s.present) ∧ made ∉ s.present ∧
        label made = code.encode (written ord p.recipe.μ p.recipe.focus) := by
  constructor
  · intro step
    exact (admits_iff code _ _ _ _ _ (principal_initial s empty)
      ⟨Subst.applyTerm_id _,Subst.applyTerm_id _⟩ labels).mp step.1
  rintro ⟨inStore,fresh,carries⟩
  exact (fresh_frame code _ _ _ _ r empty (fun q m => ⟨inStore q m,labels q m⟩) fresh
    carries (generate_source r h).1).1

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Agenda
