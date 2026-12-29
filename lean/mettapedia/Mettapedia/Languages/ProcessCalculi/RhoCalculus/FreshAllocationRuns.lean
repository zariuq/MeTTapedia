module

public import Mettapedia.OSLF.MeTTaIL.FreeNameMaps
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.FreshAllocation

/-!
# Support of communication and allocation in ρ

Free atomic names are counted even under a quotation. A COMM can
duplicate its payload or activate a drop, so it preserves absence, though
it need not preserve counts. The allocation step extends the world by
one atom and opens a restriction over just that atom.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.RhoCalculus.FreshAllocation

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.Substitution
open Reduction

private theorem zero_sum {ps : List Pattern} {a : String} :
    (ps.map (nameCount [a])).sum = 0 ↔ ∀ p ∈ ps, nameCount [a] p = 0 := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [Nat.add_eq_zero_iff, ih]

theorem absent_of_not_free {a : String} {p : Pattern}
    (outside : a ∉ p.freeFvarNames) : nameCount [a] p = 0 := by
  induction p using Pattern.inductionOn with
  | hbvar => simp [nameCount]
  | hfvar y =>
    simp [Pattern.freeFvarNames] at outside
    simp [nameCount, Ne.symm outside]
  | happly _ ps ih =>
    rw [nameCount, zero_sum]
    rw [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap] at outside
    exact fun q member => ih q member fun h => outside (List.mem_flatMap.mpr ⟨q, member, h⟩)
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    rw [nameCount]
    exact ih (by simpa only [Pattern.freeFvarNames] using outside)
  | hsubst _ _ left right =>
    simp only [Pattern.freeFvarNames, List.mem_append, not_or] at outside
    rw [nameCount, left outside.1, right outside.2]
  | hcollection _ ps _ ih =>
    rw [nameCount, zero_sum]
    intro q member
    refine ih q member fun h => outside ?_
    rw [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, member, h⟩)

theorem absent_open {a : String} {p u : Pattern} (k : ℕ)
    (hp : nameCount [a] p = 0) (hu : nameCount [a] u = 0) :
    nameCount [a] (openBVar k u p) = 0 := by
  induction p using Pattern.inductionOn generalizing k with
  | hbvar =>
    rw [openBVar]
    split
    · exact hu
    · exact hp
  | hfvar => rwa [openBVar]
  | happly _ ps ih | hcollection _ ps _ ih =>
    rw [nameCount, zero_sum] at hp
    rw [openBVar, nameCount, zero_sum, List.forall_mem_map]
    exact fun q h => ih q h k (hp q h)
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    rw [nameCount] at hp
    rw [openBVar, nameCount]
    exact ih _ hp
  | hsubst _ _ left right =>
    rw [nameCount, Nat.add_eq_zero_iff] at hp
    rw [openBVar, nameCount, left _ hp.1, right _ hp.2]

private theorem marked {a : String} {n u : Pattern} (k : ℕ)
    (hn : nameCount [a] n = 0) (hu : nameCount [a] u = 0) :
    nameCount [a] (semanticSubstName k u n) = 0 := by
  unfold semanticSubstName semanticSubstNameMark
  split
  · exact hu
  · exact (nameCount_SC [a] semanticNormalizeName_sound_struct).trans hn

/-- Neither the replacement nor the process mentions the atom. The
substitution still cannot mention it, including when a drop activates. -/
theorem absent_substitution {a : String} {p u : Pattern} (k : ℕ)
    (hu : nameCount [a] u = 0) (hp : nameCount [a] p = 0) :
    nameCount [a] (semanticSubstProc k u p) = 0 := by
  induction k, p using semanticSubstProc.induct u
    (motive_2 := fun i ps => (ps.map (nameCount [a])).sum = 0 →
      ((semanticSubstProcList i u ps).map (nameCount [a])).sum = 0) with
  | case1 i n eq => simp [semanticSubstProc, eq, hu]
  | case2 i n ne => simp [semanticSubstProc, ne, nameCount]
  | case3 => exact hp
  | case4 => simp [semanticSubstProc, hp]
  | case5 i n body hit =>
    rw [semanticSubstProc.eq_4, hit]
    rw [← semanticSubstNameMark_true_eq_replacement _ _ _ _ hit] at hu
    simpa [nameCount] using hu
  | case6 i n v b hit other =>
    rw [semanticSubstProc.eq_4, hit]
    have hn : nameCount [a] n = 0 := by simpa [nameCount] using hp
    have hv := marked i hn hu
    rw [semanticSubstName, hit] at hv
    dsimp only at hv ⊢
    split
    · exact absurd rfl (other _ rfl)
    · simpa [nameCount] using hv
  | case7 i n q ih | case8 i n q ih =>
    simp only [nameCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Nat.add_eq_zero_iff] at hp
    simp [semanticSubstProc, nameCount, marked i hp.1 hu, ih hp.2]
  | case9 _ _ _ ih | case10 _ _ _ _ ih | case12 _ _ _ _ ih =>
    rw [nameCount] at hp
    rw [semanticSubstProc, nameCount]
    exact ih hp
  | case11 _ _ _ left right =>
    rw [nameCount, Nat.add_eq_zero_iff] at hp
    rw [semanticSubstProc, nameCount, left hp.1, right hp.2]
  | case13 i q a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ =>
    rw [semanticSubstProc.eq_11 i u q a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀]
    exact hp
  | case14 => simp [semanticSubstProcList]
  | case15 _ _ _ left right =>
    rename_i hp
    simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hp
    rw [semanticSubstProcList, List.map_cons, List.sum_cons, left hp.1, right hp.2]

theorem absent_reduces {a : String} {p q : Pattern} (step : Reduces p q)
    (hp : nameCount [a] p = 0) : nameCount [a] q = 0 := by
  induction step with
  | @comm channel payload body rest =>
    simp only [nameCount, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_eq_zero_iff] at hp ⊢
    refine ⟨absent_substitution 0 ?_ hp.2.1.2, hp.2.2⟩
    simpa [nameCount] using
      (nameCount_SC [a] (semanticNormalizeProc_sound payload)).trans hp.1.2
  | equiv first _ last ih =>
    rw [← nameCount_SC [a] last]
    exact ih ((nameCount_SC [a] first).symm.trans hp)
  | par _ ih =>
    simp only [nameCount, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hp ⊢
    exact ⟨ih hp.1, hp.2⟩
  | par_any _ ih =>
    simp only [nameCount, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_eq_zero_iff] at hp ⊢
    exact ⟨⟨hp.1.1, ih hp.1.2⟩, hp.2⟩

/-- The support used by the semantic reduction ignores syntax hints and
collection pattern tails. It agrees with the action on free variables. -/
theorem counted_iff {a : String} (p : Pattern) :
    nameCount [a] p = 0 ↔ a ∉ freeVars p := by
  induction p using Pattern.inductionOn with
  | hbvar => simp [nameCount, freeVars]
  | hfvar y => simp [nameCount, freeVars, eq_comm]
  | happly _ ps ih | hcollection _ ps _ ih =>
    rw [nameCount, zero_sum, freeVars]
    simp only [List.mem_flatMap, not_exists, not_and]
    exact forall_congr' fun q => forall_congr' fun mem => ih q mem
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => rwa [nameCount, freeVars]
  | hsubst _ _ left right => simp [nameCount, freeVars, Nat.add_eq_zero_iff, left, right]

theorem authorized_initial (pub : List String) (p : Pattern) :
    Authorized (pub.toFinset ∪ p.freeFvarNames.toFinset) p := by
  intro a used
  refine Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr ?_))
  by_contra outside
  exact (Nat.ne_of_gt used) (absent_of_not_free outside)

theorem authorized_comm {held : Finset String} {p q : Pattern}
    (h : Authorized held p) (step : Reduces p q) : Authorized held q := by
  intro a used
  exact h a (Nat.pos_of_ne_zero fun eq => (Nat.ne_of_gt used) (absent_reduces step eq))

theorem authorized_open {held : Finset String} {p : Pattern}
    (h : Authorized held p) (atom : String) :
    Authorized (insert atom held) (openBVar 0 (.fvar atom) p) := by
  intro a used
  by_cases same : atom = a
  · subst same
    exact Finset.mem_insert_self _ _
  refine Finset.mem_insert_of_mem (h a (Nat.pos_of_ne_zero fun eq => ?_))
  exact (Nat.ne_of_gt used) (absent_open 0 eq (by simp [nameCount, same]))

/-- Any authorized expression for an atom requires that very atom.
The converse uses quote/drop, including after a deliberate disclosure. -/
theorem denotes_atom_iff (held : Finset String) (atom : String) :
    (∃ e, Authorized held e ∧ StructuralCongruence e (.fvar atom)) ↔ atom ∈ held := by
  constructor
  · rintro ⟨e, auth, eq⟩
    exact auth atom (by rw [nameCount_SC [atom] eq]; simp [nameCount])
  · exact fun known => ⟨_, after_disclosure known⟩

/-- A public process can build its own output on any closed quotation.
It needs no previously received free atom to communicate on that name. -/
theorem closed_quote_channel (p : Pattern) (closed : p.freeFvarNames = []) :
    let n := Pattern.apply "NQuote" [p]
    let zero := Pattern.apply "PZero" []
    let sender := Pattern.apply "POutput" [n, zero]
    let listener := Pattern.apply "PInput" [n, .lambda none (.apply "PDrop" [.bvar 0])]
    Authorized ∅ sender ∧
      Nonempty (Reduces (.collection .hashBag [sender, listener] none)
        (.collection .hashBag [zero] none)) := by
  dsimp only
  constructor
  · intro a used
    have nowhere : nameCount [a] p = 0 := absent_of_not_free (by simp [closed])
    simp [nameCount, nowhere] at used
  · have comm := @Reduces.comm (.apply "NQuote" [p]) (.apply "PZero" [])
        (.apply "PDrop" [.bvar 0]) []
    rw [semanticCommSubst_collapses_bound_drop] at comm
    simpa [semanticNormalizeProc] using Nonempty.intro comm

/-- Alternative roots act on the opened process itself, fixing all old
free atoms. The chosen spellings of binders have no role in the action. -/
theorem opened_choice {reserved : Finset String} {body : Pattern} {alt : String}
    (old : Authorized reserved body) (new : alt ∉ reserved) :
    let atom := Mettapedia.FreshString.fresh reserved
    ∃ π : Equiv.Perm String, (∀ a ∈ reserved, π a = a) ∧ π atom = alt ∧
      mapFVars π (openBVar 0 (.fvar atom) body) = openBVar 0 (.fvar alt) body := by
  obtain ⟨π, eq, fixes⟩ := choice_up_to_renaming reserved new
  have invariant : mapFVars π body = body := by
    refine (mapFVars_congr (g := fun a => a) body ?_).trans (mapFVars_id body)
    exact fun a mem => fixes a (old a (Nat.pos_of_ne_zero fun h => (counted_iff body).mp h mem))
  exact ⟨π, fixes, eq, by rw [mapFVars_openBVar, eq, invariant]⟩

/-- A world and the process executing in it. The world is stored in the
same syntax as the authored allocator. -/
structure Running where
  world : Pattern
  process : Pattern

def Reserved (s : Running) : Prop :=
  ∃ held, support? s.world = some held ∧ Authorized held s.process

/-- Communication uses semantic substitution. Restriction inserts a free
atom into the binder body by opening. Parallel opening keeps every other
occurrence in the bag. -/
inductive Move : Running → Running → Prop where
  | comm {w p q} (step : Reduces p q) : Move ⟨w, p⟩ ⟨w, q⟩
  | adjoin {w p held a} (known : support? w = some held) (new : a ∉ held) :
      Move ⟨w, restrict p⟩ ⟨reserve w a, openBVar 0 (.fvar a) p⟩
  | par {w p held a} (rest : List Pattern) (known : support? w = some held) (new : a ∉ held) :
      Move ⟨w, .collection .hashBag (restrict p :: rest) none⟩
        ⟨reserve w a, .collection .hashBag (openBVar 0 (.fvar a) p :: rest) none⟩

theorem Move.allocator_step {w p held} (known : support? w = some held) (request : Pattern) :
    ∃ a, allocator.tuples "FreshAtom" [w, request] = [[w, .fvar a]] ∧
      Move ⟨w, restrict p⟩ ⟨reserve w a, openBVar 0 (.fvar a) p⟩ := by
  obtain ⟨computed, outside, _⟩ := allocation_fresh known request
  exact ⟨_, computed, .adjoin known outside⟩

theorem Move.preserve {s t : Running} (step : Move s t) (valid : Reserved s) : Reserved t := by
  obtain ⟨held, atWorld, auth⟩ := valid
  cases step with
  | comm next => exact ⟨held, atWorld, authorized_comm auth next⟩
  | @adjoin w p before a known new =>
    have eq : held = before := Option.some.inj (atWorld.symm.trans known)
    subst before
    refine ⟨insert a held, by simp [reserve, support?, known, new], authorized_open ?_ a⟩
    simpa [Authorized, restrict, nameCount] using auth
  | @par w p before a rest known new =>
    have eq : held = before := Option.some.inj (atWorld.symm.trans known)
    subst before
    refine ⟨insert a held, by simp [reserve, support?, known, new], ?_⟩
    have body : Authorized held p := by
      intro b hb
      apply auth b
      simp only [restrict, nameCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    intro b hb
    simp only [nameCount, List.map_cons, List.sum_cons] at hb
    by_cases inside : 0 < nameCount [b] (openBVar 0 (.fvar a) p)
    · exact authorized_open body a b inside
    apply Finset.mem_insert_of_mem
    apply auth b
    simp only [restrict, nameCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- No run manufactures a generator outside its recorded world. This
says nothing about secrecy from a reader who can see that world. -/
theorem no_manufacture (pub : List String) (p : Pattern) {t : Running}
    (run : Relation.ReflTransGen Move ⟨initialWorld pub p, p⟩ t) : Reserved t := by
  induction run with
  | refl => exact ⟨_, initial_support pub p, authorized_initial pub p⟩
  | tail _ step ih => exact step.preserve ih

#print axioms absent_reduces
#print axioms denotes_atom_iff
#print axioms closed_quote_channel
#print axioms opened_choice
#print axioms no_manufacture

end Mettapedia.Languages.ProcessCalculi.RhoCalculus.FreshAllocation

