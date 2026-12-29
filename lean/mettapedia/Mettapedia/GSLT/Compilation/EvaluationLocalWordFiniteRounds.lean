module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordGroundJoin
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordPublication

/-! # Computing simultaneous Transform rounds on the actual emitted rules

The reference evaluator reads the same snapshot for every join, applies
the optional apart check after matching, collects all made ground rows and
unites them with the starting set. The guard and the output must use
variables established by the reads.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.FiniteRounds
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (atomFreeVars isGroundAtom)
open Frames (substitute)
open Publication (Cmd)
open SetExecution (round rounds Firing Instruction consequence)

def covered (c : Cmd) := (atomFreeVars c.syntax).all ((atomFreeVars (.expression c.reads)).contains ·)
def checked (code : List Atom) := code.all fun r => (Publication.parse r).any covered

def allowed : Cmd → Bool
  | .apart _ _ _ a b => decide (a ≠ b)
  | _ => true

def effects (a : Atom) : Option (List Atom × Atom) := do
  let c ← Publication.parse a
  if allowed c then some (c.reads,c.output) else none

private theorem effects_iff {a rs out} : effects a = some (rs,out) ↔ Instruction a rs out := by
  constructor
  · intro known
    cases read : Publication.parse a with
    | none => simp [effects,read,allowed] at known
    | some c =>
      have same := Publication.parsed read
      cases c with
      | plan xs | beta xs | transfer _ xs _ =>
        obtain ⟨rfl,rfl⟩ := (by simpa [effects,read,allowed] using known : _ = rs ∧ _ = out)
        rw [same]; constructor
      | apart name xs y left right =>
        by_cases equal : left = right
        · simp [effects,read,allowed,equal] at known
        · obtain ⟨rfl,rfl⟩ := (by simpa [effects,read,allowed,equal] using known : _ = rs ∧ _ = out)
          rw [same]; exact .apart _ _ _ _ _ equal
  · intro step
    cases step with
    | plan | beta | transfer => rfl
    | apart name xs y x z apart =>
      change (if decide (x ≠ z) then some (rs,out) else none) = some (rs,out)
      simp [apart]

def outputAt (c : Cmd) (σ : Mettapedia.Languages.ProcessCalculi.MORK.Subst) : Option Atom :=
  let a := substitute (GroundJoin.env σ) c.syntax
  if isGroundAtom a then (effects a).map Prod.snd else none

def makes (rows : List Atom) (c : Cmd) : List Atom :=
  (GroundJoin.solutions rows [] c.reads).filterMap (outputAt c)

def sweep (code rows : List Atom) : List Atom :=
  (rows ++ code.flatMap (fun r => (Publication.parse r).toList.flatMap (makes rows))).eraseDups

def snapshot (rows : List Atom) : Set Atom := {a | a ∈ rows}

/-- One computed sweep equals one relational round on every ground
snapshot for every admitted physical code table. -/
theorem sweep_iff {code rows} (good : checked code = true) (ground : ∀ a ∈ rows, isGroundAtom a = true) (a : Atom) :
    a ∈ sweep code rows ↔ a ∈ SetExecution.round (consequence (code := code)) (snapshot rows) := by
  simp only [sweep,List.mem_eraseDups,List.mem_append,SetExecution.round,Set.mem_union,snapshot,Set.mem_ofPred_eq]
  apply or_congr_right
  constructor
  · intro produced
    obtain ⟨r,member,generated⟩ := List.mem_flatMap.mp produced
    obtain ⟨c,parsed,writes⟩ := List.mem_flatMap.mp generated
    have read := Option.mem_toList.mp parsed
    obtain rfl := Publication.parsed read
    obtain ⟨σ,chosen,exact_⟩ := List.mem_filterMap.mp writes
    let cmd := substitute (GroundJoin.env σ) c.syntax
    change (if isGroundAtom cmd then (effects cmd).map Prod.snd else none) = some a at exact_
    split at exact_ <;> try contradiction
    rename_i fixed
    obtain ⟨⟨ins,out⟩,e,rfl⟩ := Option.map_eq_some_iff.mp exact_
    have step := effects_iff.mp e
    let f : Firing code := ⟨cmd,⟨c.syntax,member,GroundJoin.env σ,rfl⟩,fixed,ins,out,step⟩
    refine ⟨f,?_,Finset.mem_singleton_self _⟩
    obtain ⟨ports,_⟩ := Publication.ground_ports c (GroundJoin.env σ) step
    intro x h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (ports ▸ List.mem_toFinset.mp (show x ∈ ins.toFinset from h))
    exact GroundJoin.sound ground chosen p hp
  · rintro ⟨f,enabled,made⟩
    obtain rfl := Finset.mem_singleton.mp made
    obtain ⟨r,member,θ,instance_⟩ := f.present
    obtain ⟨c,read,safe⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp good r member)
    obtain rfl := Publication.parsed read
    have step := instance_.symm ▸ f.instruction
    obtain ⟨ins,_⟩ := Publication.ground_ports c θ step
    have present (p) (hp : p ∈ c.reads) : substitute θ p ∈ rows := enabled (by
      change substitute θ p ∈ f.reads.toFinset
      rw [ins]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hp))
    obtain ⟨σ,chosen,agree⟩ := GroundJoin.complete ground θ present
    have same := (GroundJoin.sub_ext c.syntax (GroundJoin.env σ) θ (fun k hk =>
      agree k (by simpa using List.all_eq_true.mp safe k hk))).trans instance_
    refine List.mem_flatMap.mpr ⟨_,member,List.mem_flatMap.mpr ⟨c,Option.mem_toList.mpr read,List.mem_filterMap.mpr ⟨σ,chosen,?_⟩⟩⟩
    change (if isGroundAtom (substitute (GroundJoin.env σ) c.syntax) then _ else none) = _
    simp [same,f.ground,effects_iff.mpr f.instruction]

private theorem ground_made {cmd rs out} (step : Instruction cmd rs out) (valid : isGroundAtom cmd = true) : isGroundAtom out = true := by
  cases step with
  | plan | beta => exact valid
  | transfer name _ _ =>
    change isGroundAtom (Publication.form "transform" [.symbol name,Publication.form "read" rs,Publication.form "make" [out]]) = true at valid
    simp [Publication.form,isGroundAtom,isGroundAtom.isGroundList] at valid
    exact valid.2
  | apart name _ _ x z _ =>
    change isGroundAtom (Publication.form "transform" [.symbol name,Publication.form "read" rs,
      Publication.form "check" [Publication.form "/=" [x,z]],Publication.form "make" [out]]) = true at valid
    simp [Publication.form,isGroundAtom,isGroundAtom.isGroundList] at valid
    exact valid.2.2

theorem sweep_ground {code rows} (good : checked code = true) (ground : ∀ a ∈ rows, isGroundAtom a = true) :
    ∀ a ∈ sweep code rows, isGroundAtom a = true := by
  intro a made
  rcases (sweep_iff good ground a).mp made with old | ⟨f,_,out⟩
  · exact ground a old
  · obtain rfl := Finset.mem_singleton.mp out
    exact ground_made f.instruction f.ground

def snapshots (code initial : List Atom) : Nat → List Atom
  | 0 => initial.eraseDups
  | n+1 => sweep code (snapshots code initial n)

theorem snapshots_iff {code seed} (good : checked code = true) (ground : ∀ a ∈ seed, isGroundAtom a = true) (n) :
    snapshot (snapshots code seed n) = rounds (consequence (code := code)) seed.toFinset n := by
  have invariant (j) : ∀ a ∈ snapshots code seed j, isGroundAtom a = true := by
    induction j with
    | zero => simpa [snapshots] using ground
    | succ j ih => exact sweep_ground good ih
  induction n with
  | zero => ext; simp [snapshot,snapshots,rounds]
  | succ n ih =>
    rw [rounds,←ih]
    ext a; exact sweep_iff good (invariant n) a

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.FiniteRounds
