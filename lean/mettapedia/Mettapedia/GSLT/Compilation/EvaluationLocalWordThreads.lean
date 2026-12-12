module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordPublication
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordSiteCoverage

/-! # One control predecessor through a shared Transform set store

At any finite round each control fact has a single chain of control firings
from one seed. Other reads on the chain come from the auxiliary rows available
at that same round. The converse reconstructs the fact in the simultaneous
store. Histories here distinguish entire firing commands, including their
instantiated data. Waiting for an auxiliary answer consumes rounds.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Threads
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Publication (isControl staticControl form)
open SetExecution (round rounds Firing consequence)
open Frames (substitute substitute_form)

theorem classify {r : Atom} {b : Bool} (static_ : staticControl r = some b) (σ : String → Atom) :
    staticControl (substitute σ r) = some b := by
  unfold staticControl at static_
  split at static_
  · rename_i h xs
    change staticControl (substitute σ (form h xs)) = _
    rw [substitute_form]
    exact static_
  · contradiction

private theorem controls_map {rs : List Atom} (fixed : rs.all (fun r => (staticControl r).isSome) = true)
    (σ : String → Atom) : (rs.map (substitute σ)).filter isControl = (rs.filter isControl).map (substitute σ) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro r inside
  obtain ⟨b,read⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp fixed r inside)
  simp [isControl,read,classify read σ]

theorem one_read {p n text} (image : Frames.Inspected p n text) (f : Firing image.rows)
    (produces : isControl f.made = true) : ∃ q, f.reads.filter isControl = [q] := by
  obtain ⟨src,mem,σ,eq⟩ := f.present
  obtain ⟨c,read,accept⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp image.predecessor src mem)
  rw [Publication.parsed read] at eq
  have actual := f.instruction
  rw [←eq] at actual
  obtain ⟨ins,out⟩ := Publication.ground_ports c σ actual
  obtain auxiliary | checked := Bool.or_eq_true_iff.mp accept
  · have aux := classify (beq_iff_eq.mp auxiliary) σ
    simp [out,isControl,aux] at produces
  · obtain ⟨fixed,count⟩ := Bool.and_eq_true_iff.mp checked
    rw [ins,controls_map fixed]
    apply List.length_eq_one_iff.mp
    simpa using (beq_iff_eq.mp count : (c.reads.filter isControl).length = 1)

/-- Time-indexed auxiliary facts are the only shared inputs. Both endpoints
of a chain are actual controller rows. The last fired command is at the head. -/
inductive Chain (code : List Atom) (aux : Nat → Set Atom) : Nat → Atom → List Atom → Nat → Atom → Prop where
  | start (k q) (control : isControl q = true) : Chain code aux k q [] k q
  | wait {k start history j q} (prior : Chain code aux k start history j q) : Chain code aux k start history (j+1) q
  | fire {k start history j q} (prior : Chain code aux k start history j q) (f : Firing code)
      (fromRow : f.reads.filter isControl = [q])
      (side : ∀ a ∈ f.reads, isControl a = false → a ∈ aux j) (control : isControl f.made = true) :
      Chain code aux k start (f.command :: history) (j+1) f.made

theorem Chain.append {code aux k q w j r z t u} (first : Chain code aux k q w j r)
    (second : Chain code aux j r z t u) : Chain code aux k q (z ++ w) t u := by
  induction second with
  | start => exact first
  | wait _ ih => exact .wait ih
  | fire _ f read env control ih => exact .fire ih f read env control

def auxiliary (code : List Atom) (seed : Finset Atom) (k : Nat) : Set Atom :=
  {a | isControl a = false ∧ a ∈ rounds (consequence (code := code)) seed k}

theorem Chain.sound {code : List Atom} {seed : Finset Atom} {k q w j r}
    (chain : Chain code (auxiliary code seed) k q w j r) (started : q ∈ rounds (consequence (code := code)) seed k) :
    isControl r = true ∧ r ∈ rounds (consequence (code := code)) seed j := by
  induction chain with
  | start active => exact ⟨active,started⟩
  | wait prior ih => exact ⟨ih.1,Or.inl ih.2⟩
  | fire prior f fromRow side ctrl ih =>
    refine ⟨ctrl,Or.inr ⟨f,?_,Finset.mem_singleton_self _⟩⟩
    intro a needed
    have read : a ∈ f.reads := List.mem_toFinset.mp needed
    cases active : isControl a with
    | false => exact (side a read active).2
    | true =>
      have input := List.mem_filter.mpr ⟨read,active⟩
      rw [fromRow] at input
      obtain rfl := List.mem_singleton.mp input
      exact ih.2

/-- All auxiliary dependencies were available when the corresponding firing
happened. No second control state may be used to complete its premises. -/
theorem round_iff {p n text} (image : Frames.Inspected p n text) (seed : Finset Atom) (k : Nat) (q : Atom) :
    isControl q = true ∧ q ∈ rounds (consequence (code := image.rows)) seed k ↔
      ∃ origin ∈ seed, ∃ history, Chain image.rows (auxiliary image.rows seed) 0 origin history k q := by
  constructor
  · intro ⟨ctrl,reached⟩
    induction k generalizing q with
    | zero => exact ⟨q,reached,[],.start 0 q ctrl⟩
    | succ k ih =>
      rcases reached with old | ⟨f,ready,made⟩
      · obtain ⟨origin,valid,w,path⟩ := ih q ctrl old
        exact ⟨origin,valid,w,.wait path⟩
      · obtain rfl : q = f.made := Finset.mem_singleton.mp made
        obtain ⟨pred,read⟩ := one_read image f ctrl
        have port : pred ∈ f.reads ∧ isControl pred = true := List.mem_filter.mp (read ▸ List.mem_singleton_self _)
        obtain ⟨origin,valid,w,path⟩ := ih pred port.2 (ready (List.mem_toFinset.mpr port.1))
        exact ⟨origin,valid,_,.fire path f read (fun a member off => ⟨off,ready (List.mem_toFinset.mpr member)⟩) ctrl⟩
  · rintro ⟨_,loaded,_,chain⟩; exact chain.sound loaded

/-- A native frame transfer has no auxiliary read. It extends an actual
control path in the first round available after its input. -/
theorem frame_step {code label aux k start w j x y} (prior : Chain code aux k start w j x)
    (licensed : PortRules.Licensed code label x y) (input : isControl x = true) (output : isControl y = true) :
    Chain code aux k start (PortRules.transfer label (x,y) :: w) (j+1) y := by
  obtain ⟨f,cmd,ins,made⟩ := licensed
  have path := Chain.fire prior f (by simp [ins,input]) (by intro a read; rw [ins] at read; obtain rfl := List.mem_singleton.mp read; simp [input])
    (made ▸ output)
  rwa [cmd,made] at path

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Threads
