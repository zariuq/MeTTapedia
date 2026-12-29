module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordReplySoundness

/-! # Constructing native replies by replaying the rendered scope clauses

An actual demand starts the schema's first stage. Each successful subcall
permits the next stage with the same assignment, until the exit publishes
the requested output. The resulting fact is present at a finite physical
round, also when the surrounding store is doing other work.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.DemandReplay
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax
open Uniform.DemandTransformation (Clause)
open Guest.Wire (Call Schema)
open Publication (form)
open Frames (substitute substitute_form)
open SetExecution (Firing consequence)

def call (rel : String) (input output : Atom) : Call := ⟨rel,input,output⟩
def groundCall (σ : String → Atom) (c : Call) : Call := ⟨c.relation,substitute σ c.input,substitute σ c.output⟩

/-- A semantic implication about the actual, unsorted physical store. -/
def Responds (rows : List Atom) (c : Call) := ∀ seed : Finset Atom,
  c.demand ∈ SetStoreClosure.closure (consequence (code := rows)) seed →
  c.answer ∈ SetStoreClosure.closure (consequence (code := rows)) seed

private theorem grounds {σ : String → Atom} (allGround : ∀ x, isGroundAtom (σ x) = true) :
    ∀ a : Atom, isGroundAtom (substitute σ a) = true
  | .var x => by simpa using allGround x
  | .symbol _ => by simp
  | .grounded _ => by simp [substitute,isGroundAtom]
  | .expression xs => by
    rw [substitute]
    change isGroundAtom.isGroundList _ = true
    have same (ys : List Atom) : isGroundAtom.isGroundList ys = ys.all isGroundAtom := by
      induction ys with | nil => rfl | cons y ys ih => simp [isGroundAtom.isGroundList,ih]
    rw [same,List.all_eq_true]
    intro t inside
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp inside
    exact grounds allGround x.val
termination_by a => sizeOf a
decreasing_by have := List.sizeOf_lt_of_mem x.property; simp_wf; omega

private theorem transfer_fires {p n text} (image : Frames.Inspected p n text) {generated}
    (built : Frames.completeProgram p n = some generated) (id : String) (xs : List Atom) (y : Atom)
    (existsRule : Guest.Wire.transfer id xs y ∈ generated) (σ : String → Atom) (closed : ∀ x, isGroundAtom (σ x) = true)
    (seed : Finset Atom) (present : ∀ x ∈ xs, substitute σ x ∈ SetStoreClosure.closure (consequence (code := image.rows)) seed) :
    substitute σ y ∈ SetStoreClosure.closure (consequence (code := image.rows)) seed := by
  let grounded := Guest.Wire.transfer id (xs.map (substitute σ)) (substitute σ y)
  have exactRule : substitute σ (Guest.Wire.transfer id xs y) = grounded := by
    change substitute σ (form "transform" [.symbol id,form "read" xs,form "make" [y]]) = _
    simp only [substitute_form,Frames.substitute_symbol,List.map_cons,List.map_nil]; rfl
  let f : Firing image.rows := {
    command := grounded
    present := (image.instances built grounded).mpr ⟨_,existsRule,σ,exactRule⟩
    ground := exactRule ▸ grounds closed _
    reads := xs.map (substitute σ), made := substitute σ y
    instruction := .transfer id _ _ }
  apply SetStoreClosure.closure_closed (consequence (code := image.rows)) seed f
  refine ⟨?_,Finset.mem_singleton_self _⟩
  intro t read
  obtain ⟨a,port,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp read)
  exact present a port

private theorem emitted {p n generated}
    (built : Frames.completeProgram p n = some generated) {c : Clause} {i : Nat} {s : Schema}
    (at_ : (Guest.program n)[i]? = some c) (read : Guest.Wire.describe n c = some s) :
    ∀ r ∈ s.emit c i, r ∈ generated := by
  cases allRules : Guest.Wire.rules n with
  | none => simp [Frames.completeProgram,allRules,bind,Option.bind] at built
  | some all =>
    obtain ⟨chunks,mapped,flat⟩ := Option.bind_eq_some_iff.mp allRules
    obtain rfl : chunks.flatten = all := Option.some.inj flat
    obtain rfl := Option.some.inj (by simpa only [Frames.completeProgram,allRules,bind,Option.bind,pure] using built)
    obtain ⟨rs,mem,one⟩ := RawHelper.mapM_member mapped (List.mk_mem_zipIdx_iff_getElem?.mpr at_)
    have eq : rs = s.emit c i := by simpa [Guest.Wire.renderClause,read,eq_comm] using one
    intro r inside
    exact List.mem_append_right _ (List.mem_flatten.mpr ⟨rs,mem,eq ▸ inside⟩)

theorem replay {p n text} (image : Frames.Inspected p n text) {c : Clause} {i : Nat} {s : Schema}
    (at_ : (Guest.program n)[i]? = some c) (read : Guest.Wire.describe n c = some s)
    (σ : String → Atom) (closed : ∀ x, isGroundAtom (σ x) = true)
    (subcalls : ∀ g ∈ s.goals, Responds image.rows (groundCall σ g)) : Responds image.rows (groundCall σ s.head) := by
  obtain ⟨generated,built,_⟩ := (Frames.checkComplete_iff ..).mp image.complete
  have library := emitted built at_ read
  intro seed start
  let table := SetStoreClosure.closure (consequence (code := image.rows)) seed
  have yes (g : Call) : substitute σ g.demand = (groundCall σ g).demand := by
    change substitute σ (form "demand" [.symbol g.relation,g.input]) = _
    simp only [substitute_form,List.map_cons,List.map_nil,Frames.substitute_symbol]; rfl
  have answer (g : Call) : substitute σ g.answer = (groundCall σ g).answer := by
    change substitute σ (form "answer" [.symbol g.relation,g.input,g.output]) = _
    simp only [substitute_form,List.map_cons,List.map_nil,Frames.substitute_symbol]; rfl
  have reach : ∀ j ≤ s.goals.length, substitute σ (s.stage c i j) ∈ table := by
    intro j
    induction j with
    | zero =>
      intro _
      exact transfer_fires image built _ _ _ (library _ List.mem_cons_self) σ closed seed
        (fun a h => (List.mem_singleton.mp h) ▸ (yes s.head ▸ start))
    | succ j ih =>
      intro enough
      let g := s.goals[j]'(by omega)
      have found : (g,j) ∈ s.goals.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem (by omega))
      have prior := ih (by omega)
      have occurs : g ∈ s.goals := List.getElem_mem (by omega)
      have visits : ∀ r ∈ [s.query c i j g,s.advance c i j g], r ∈ generated := by
        intro r mem
        exact library _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(g,j),found,mem⟩)))
      have requested := transfer_fires image built _ _ _ (visits _ List.mem_cons_self) σ closed seed
        (fun a h => (List.mem_singleton.mp h) ▸ prior)
      have replied := subcalls g occurs seed (yes g ▸ requested)
      apply transfer_fires image built _ _ _ (visits (s.advance c i j g) (by simp)) σ closed seed
      intro a mem
      rcases (by simpa using mem : a = s.stage c i j ∨ a = g.answer) with rfl | rfl
      · exact prior
      · exact answer g ▸ replied
  rw [←answer]
  apply transfer_fires image built _ _ _ (library _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))) σ closed seed
  intro a mem
  obtain rfl := List.mem_singleton.mp mem
  exact reach _ le_rfl

def schemaAt (n : Beta.Names) (i : Nat) := (Guest.program n)[i]?.bind (Guest.Wire.describe n)

def assign (values : List Atom) (key : String) : Atom := (key.toNat?.bind fun i => values[i]?).getD (.symbol "nil")

@[simp] theorem register (values : List Atom) (i : Nat) :
    substitute (assign values) (Guest.Wire.reg i) = values[i]?.getD (.symbol "nil") := by
  change substitute _ (.var i.repr) = _
  rw [Frames.substitute_var]; simp [assign,Nat.toNat?_repr]

def instanceAt (n : Beta.Names) (i : Nat) (vs : List Atom) : Option Schema := (schemaAt n i).map fun s =>
  ⟨groundCall (assign vs) s.head,s.goals.map (groundCall (assign vs))⟩

/-- Only the concrete ground clause and its actual subcalls are needed to
replay it; register values may include arbitrary encoded guest terms. -/
theorem applyAt {p n text} (image : Frames.Inspected p n text) (i : Nat) (vs : List Atom)
    (closed : vs.all isGroundAtom = true) {head goals} (identified : instanceAt n i vs = some ⟨head,goals⟩)
    (done_ : ∀ g ∈ goals, Responds image.rows g) : Responds image.rows head := by
  obtain ⟨s,found,eq⟩ := Option.map_eq_some_iff.mp identified
  obtain ⟨c,at_,read⟩ := Option.bind_eq_some_iff.mp found
  cases eq
  apply replay image at_ read
  · intro key
    cases index : key.toNat? with
    | none => simp [assign,index]
    | some j =>
      cases item : vs[j]? with
      | none => simp [assign,index,item]
      | some a => simpa [assign,index,item] using List.all_eq_true.mp closed a (List.mem_of_getElem? item)
  · intro g mem
    exact done_ _ (List.mem_map_of_mem mem)

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.DemandReplay
