module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.FreshChoiceControls

/-!
# Issuing and consuming a transform under a binder

An issuer releases a waiting description holding a fresh atom beside a
bound variable. Reading that description releases its atom. The waiting
row disappears and its matching equation remains. A reader that instead
manufactures a fixed atom violates equivariance.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
set_option backward.isDefEq.respectTransparency false

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open RuleSyntax
open Interface.Frames (Frame)
open Contextual (Terms canonical)
open Reflection.Acting (Transform Language)
open Reflection.Acting.HigherOrder (choose)

namespace RigidNames.Controls

def code (a : Frame sig) (n : ℕ) : Terms sig a :=
  observe (Γ := []) (sort := ()) (.op (.inl (.inl Op.await))
    (.cons (.op (.inl (.inl Op.pair)) (.cons (.var .zero) (.cons (atom n) .nil))) .nil))

def returnRule (n : ℕ) : Rule (Terms sig) :=
  ⟨closed, ⟨[], [], [], [], [row closed n]⟩, []⟩

def waiting (n : ℕ) : Transform ctx where
  mode := .await
  atom a := code a n
  rule := returnRule n
  closed _ := rfl

theorem decoded_unique {m n : ℕ} (a : Frame sig) (eq : code a m = code a n) : m = n := by
  have same : [m] = [n] := congrArg (fun t : Terms sig a => atoms t.2.2) eq
  exact List.singleton_inj.mp same

def reader : Language ctx where
  reads := Set.range waiting
  unique := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ a eq
    exact congrArg waiting (decoded_unique a eq)

theorem reader_stable : EquivariantReader reader := by
  rintro π _ ⟨n, rfl⟩
  exact ⟨waiting (π n), ⟨_, rfl⟩, rfl, fun _ => rfl⟩

def producer (n : ℕ) : Rule (Terms sig) :=
  ⟨closed, ⟨[], [], [], [], [code closed n]⟩, []⟩

def producers : Program (Terms sig) := ⟨ℕ, producer⟩

def allocation : Declaration producers where
  ports r xs := ∃ n, r = producer n ∧ xs = [n]
  transport := by
    rintro π _ _ _ ⟨n, rfl, rfl⟩
    exact ⟨⟨π n, rfl⟩, ⟨π n, rfl, rfl⟩⟩

def give (n : ℕ) : Firing ℕ decl producers closed :=
  canonical (producer n) (Program.occurrence producers n) ⟨[],[],[0]⟩ []

theorem give_admitted (n : ℕ) : (give n).Admits ctx blank := by
  refine ⟨⟨Contextual.canonical_fresh blank (producer n) (Program.occurrence producers n) _ _,
    List.nodup_nil, List.nodup_singleton _, rfl, rfl, rfl, rfl⟩,
    ?_, ⟨_, generator _, fun _ h => (List.not_mem_nil h).elim⟩,
    fun _ _ _ => ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Selection.commit, give, canonical]

abbrev issuers := issuedStep (naming ℕ producers) (canonicalPorts ℕ allocation) ∅ (.all _ _)

theorem give_fresh (n : ℕ) : issuers.Admits (s := (blank, ∅)) (give n, [n]) := by
  refine ⟨give_admitted n, ⟨List.nodup_singleton _, fun _ _ h => h, ?_⟩,
    ⟨⟨n,rfl,rfl⟩, producer n, Program.occurrence producers n, ⟨[],[],[0]⟩, [], rfl⟩,
    fun _ _ h => h⟩
  intro m h
  have hit : m ∈ [n] := by
    rcases (show m ∈ written (give n) from h) with ⟨u, member, atom⟩
    have only : u ∈ [code (Contextual.extend sig closed closed) n] := member
    obtain rfl := List.mem_singleton.mp only
    exact atom
  exact Or.inr hit

theorem allocated_names_match (m n : ℕ) :
    ∃ (π : Equiv.Perm ℕ) (g : Firing ℕ decl producers closed),
      issuers.Admits (s := (blank, ∅)) (g, [n]) ∧ π m = n ∧
      Related π ((give m).result ctx blank) (g.result ctx blank) := by
  have known : Reserved (naming ℕ producers) ∅ (blank, ∅) := by
    intro k h
    change k ∈ live blank ∪ (∅ : Set ℕ) at h
    simp [live, State.Mentions, blank] at h
  obtain ⟨π, g, ok, _, paired, _, same⟩ :=
    (canonicalRenames ℕ allocation).same_up_to_names
      (σ := (blank, ∅)) (τ := (blank, ∅)) (left := .all _ _) (right := .all _ _) (keep := ∅)
      (π := Equiv.refl _) (related_refl _) (fun _ _ => rfl) known known
      (give m, [m]) (give_fresh m) [n] (fun _ _ h => h)
      (List.nodup_singleton _) (fun _ _ h => h) rfl
  exact ⟨π, g, ok, List.singleton_inj.mp paired, same⟩

abbrev holding (n : ℕ) := (give n).result ctx blank
def output : Selection ℕ := ⟨[], [], [1]⟩
abbrev receive (n : ℕ) := (choose (waiting n) (holding n) 0 output []).firing

theorem receive_known (n : ℕ) : (waiting n).Known (holding n) 0 :=
  (waiting n).literal rfl

theorem receive_admitted (n : ℕ) : (receive n).Admits ctx (holding n) := by
  refine ⟨⟨Reflection.Acting.HigherOrder.fresh _ _ _ _ _, List.nodup_singleton _,
    List.nodup_singleton _, rfl, rfl, rfl, rfl⟩, ?_, ?_,
    fun _ _ _ => ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩⟩
  · change MeTTaCalculus.OccurrenceCommits.Enabled (fun _ : ℕ => ()) {0}
      ((⟨[0],[],[1]⟩ : Selection ℕ).commit (T := Unit))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Selection.commit]
  · let target := decl.target (a := (holding n).frame) (receive n).ext
    refine ⟨target, generator target.arity, ?_⟩
    intro e h
    have only : e ∈ [(code target n, code target n)] := h
    obtain rfl := List.mem_singleton.mp only
    rfl

theorem receiving_preserves_support (n : ℕ) :
    written (receive n) ⊆ live blank ∪ written (give n) ∧
    0 ∉ ((receive n).result ctx (holding n)).present ∧
    n ∈ live ((receive n).result ctx (holding n)) := by
  have remaining := taken_still_live (receive n) (receive_admitted n) 0 List.mem_cons_self
  exact ⟨produced_code reader_stable (t := waiting n) ⟨n,rfl⟩ _ (give_admitted n)
    output [] (receive_known n) (receive_admitted n), remaining.1, remaining.2
    (by change n ∈ [n]; exact List.mem_cons_self)⟩

/-- This decoder silently puts a fixed private name into a rule whose
description carries another one. -/
def bad : Transform ctx := {waiting 1 with rule := returnRule 0}

def badReader : Language ctx where
  reads := {bad}
  unique := by rintro _ rfl _ rfl _ _; rfl

theorem manufactures : ¬ EquivariantReader badReader := by
  intro stable
  have use : 0 ∈ text bad.rule :=
    ⟨row closed 0, List.mem_singleton_self _, by change 0 ∈ [0]; exact List.mem_cons_self⟩
  have hidden : 0 ∈ names (bad.atom closed) := decoded_atoms stable (t := bad) rfl closed use
  exact (by decide : 0 ∉ [1]) hidden

#print axioms reader_stable
#print axioms give_fresh
#print axioms allocated_names_match
#print axioms receiving_preserves_support
#print axioms manufactures

end RigidNames.Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
