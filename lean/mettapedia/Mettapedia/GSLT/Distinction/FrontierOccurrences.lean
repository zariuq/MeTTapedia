module

public import Mettapedia.GSLT.Distinction.OrderedSimulation
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Finset.Card

/-!
# Counting shared events across an ordered search frontier

A fork copies past events and splits the supply of future identifiers.
A record read at each leaf therefore overcounts common prefixes. We
compare the actual list of emissions during execution with the union
of the records in its residual frontier, including unfinished states.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Distinction.FrontierOccurrences

variable {S I : Type*}

structure Ledger (S I : Type*) where
  past : S → List I
  future : S → Set I

namespace Ledger

variable (d : Ledger S I)

def archive (ss : List S) : List I := ss.flatMap d.past

def Apart (x y : S) : Prop := Disjoint (d.future x) (d.future y)

structure Valid (ss : List S) : Prop where
  separate : ss.Pairwise d.Apart
  old : ∀ s ∈ ss, ∀ e ∈ d.archive ss, e ∉ d.future s

/-- A single transition. Every child inherits the step's emissions.
Events local to one alternative are charged after the split. -/
structure Split (s : S) (events : List I) (children : List S) : Prop where
  live : children ≠ []
  separate : children.Pairwise d.Apart
  fresh : ∀ e ∈ events, e ∈ d.future s
  distinct : events.Nodup
  extendsPast : ∀ t ∈ children, d.past t = d.past s ++ events
  nested : ∀ t ∈ children, d.future t ⊆ d.future s
  spent : ∀ t ∈ children, ∀ e ∈ events, e ∉ d.future t

structure Stage where
  system : OrderedSystem S
  emit : S → List I
  inert : ∀ s, system.halted s = true → system.step s = []
  localLaw : ∀ s, d.Split s (emit s) (system.advance s)

variable {d} (p : Stage d)

def advance (ss : List S) := ss.flatMap p.system.advance

def issued (ss : List S) := ss.flatMap p.emit

variable {ss : List S}

theorem fresh (ok : d.Valid ss) : List.Disjoint (d.archive ss) (issued p ss) := by
  intro e mem old
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp old
  exact ok.old s hs e mem ((p.localLaw s).fresh _ he)

theorem issued_nodup (ok : d.Valid ss) : (issued p ss).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun s _ => (p.localLaw s).distinct, ok.separate.imp ?_⟩
  intro s t apart e hs ht
  exact Set.disjoint_left.mp apart ((p.localLaw s).fresh _ hs) ((p.localLaw t).fresh _ ht)

theorem mem_archive (e : I) (xs : List S) :
    e ∈ d.archive (advance p xs) ↔ e ∈ d.archive xs ∨ e ∈ issued p xs := by
  constructor
  · intro h
    obtain ⟨t, ht, mem⟩ := List.mem_flatMap.mp h
    obtain ⟨s, hs, step⟩ := List.mem_flatMap.mp ht
    rw [(p.localLaw s).extendsPast _ step, List.mem_append] at mem
    exact mem.imp (fun a => List.mem_flatMap.mpr ⟨s,hs,a⟩) (fun b => List.mem_flatMap.mpr ⟨s,hs,b⟩)
  · intro h
    obtain ⟨s, hs, mem⟩ : ∃ s ∈ xs, e ∈ d.past s ++ p.emit s := by
      rcases h with ha | hb
      · obtain ⟨s, hs, m⟩ := List.mem_flatMap.mp ha
        exact ⟨s,hs,List.mem_append_left _ m⟩
      · obtain ⟨s, hs, m⟩ := List.mem_flatMap.mp hb
        exact ⟨s,hs,List.mem_append_right _ m⟩
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ (p.localLaw s).live
    exact List.mem_flatMap.mpr ⟨t, List.mem_flatMap.mpr ⟨s, hs, ht⟩,
      by rwa [(p.localLaw s).extendsPast _ ht]⟩

theorem valid (ok : d.Valid ss) : d.Valid (advance p ss) := by
  constructor
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun s _ => (p.localLaw s).separate, ok.separate.imp ?_⟩
    intro s t apart a ha b hb
    exact Disjoint.mono ((p.localLaw s).nested _ ha) ((p.localLaw t).nested _ hb) apart
  · intro t ht e mem future
    obtain ⟨s, hs, step⟩ := List.mem_flatMap.mp ht
    have reserved := (p.localLaw s).nested t step future
    rcases (mem_archive p _ _).mp mem with old | new
    · exact ok.old s hs e old reserved
    obtain ⟨u, hu, he⟩ := List.mem_flatMap.mp new
    have split : ∀ a ∈ ss, ∀ b ∈ ss, a = b ∨ d.Apart a b := by
      have symm : ss.Pairwise (flip d.Apart) := ok.separate.imp (fun h => Disjoint.symm h)
      intro a ha b hb
      exact List.Pairwise.forall_of_forall_of_flip
        (R := fun x y => x = y ∨ d.Apart x y) (fun _ _ => Or.inl rfl)
        (ok.separate.imp Or.inr) (symm.imp Or.inr) ha hb
    rcases split s hs u hu with rfl | apart
    · exact (p.localLaw s).spent t step _ he future
    · exact Set.disjoint_left.mp apart reserved ((p.localLaw u).fresh _ he)

def resume : List (Stage d) → List S → List S
  | [], xs => xs
  | h :: tail, xs => resume tail (advance h xs)

def trace : List (Stage d) → List S → List I
  | [], _ => []
  | h :: tail, xs => issued h xs ++ trace tail (advance h xs)

theorem resume_valid (steps : List (Stage d)) (ok : d.Valid ss) :
    d.Valid (resume steps ss) := by
  induction steps generalizing ss with
  | nil => exact ok
  | cons _ _ ih => exact ih (valid _ ok)

theorem resume_append (l r : List (Stage d)) (xs : List S) :
    resume (l ++ r) xs = resume r (resume l xs) := by
  induction l generalizing xs with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem trace_append (l r : List (Stage d)) (xs : List S) :
    trace (l ++ r) xs = trace l xs ++ trace r (resume l xs) := by
  induction l generalizing xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, trace, resume, ih, List.append_assoc]

theorem resume_replicate (n : ℕ) (xs : List S) :
    resume (List.replicate n p) xs = p.system.runFrontier n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, resume, ih, p.system.runFrontier_succ p.inert]
    rfl

theorem mem_resume (steps : List (Stage d)) (e : I) (xs : List S) :
    e ∈ d.archive (resume steps xs) ↔ e ∈ d.archive xs ∨ e ∈ trace steps xs := by
  induction steps generalizing xs with
  | nil => simp only [trace, resume, List.not_mem_nil, or_false]
  | cons _ _ ih => rw [resume, ih, mem_archive, trace, List.mem_append, or_assoc]

theorem trace_fresh (steps : List (Stage d)) (ok : d.Valid ss) :
    List.Disjoint (d.archive ss) (trace steps ss) := by
  induction steps generalizing ss with
  | nil => simp [trace]
  | cons h steps ih =>
    intro i past logged
    rcases List.mem_append.mp logged with first | rest
    · exact fresh h ok past first
    · exact ih (valid h ok) ((mem_archive h _ _).mpr (.inl past)) rest

theorem trace_nodup (steps : List (Stage d)) (ok : d.Valid ss) :
    (trace steps ss).Nodup := by
  induction steps generalizing ss with
  | nil => exact List.nodup_nil
  | cons h steps ih =>
    rw [trace, List.nodup_append]
    refine ⟨issued_nodup h ok, ih (valid h ok), ?_⟩
    rintro a ha _ hb rfl
    exact trace_fresh steps (valid h ok) ((mem_archive h _ _).mpr (.inr ha)) hb

theorem count [DecidableEq I] (steps : List (Stage d)) (ok : d.Valid ss) :
    (d.archive (resume steps ss)).toFinset.card =
      (d.archive ss).toFinset.card + (trace steps ss).length := by
  have eq : (d.archive (resume steps ss)).toFinset =
      (d.archive ss).toFinset ∪ (trace steps ss).toFinset := by
    ext e
    simp only [Finset.mem_union, List.mem_toFinset, mem_resume]
  rw [eq, Finset.card_union_of_disjoint, List.toFinset_card_of_nodup (trace_nodup steps ok)]
  apply Finset.disjoint_left.mpr
  simpa only [List.mem_toFinset] using List.disjoint_left.mp (trace_fresh steps ok)

theorem no_replay (l r : List (Stage d)) (ok : d.Valid ss) :
    List.Disjoint (trace l ss) (trace r (resume l ss)) := by
  intro i left right
  exact trace_fresh r (resume_valid l ok) ((mem_resume l _ _).mpr (.inr left)) right

/-- Copying an active state verbatim is not a fork. Both copies
consume the same identifiers when that state next produces an event. -/
theorem illicit_copy (s : S) (e : I) (h : e ∈ p.emit s) :
    ¬ d.Valid [s,s] ∧ ¬ (issued p [s,s]).Nodup := by
  have collides : ¬ (issued p [s,s]).Nodup := by
    intro unique
    simp only [issued, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nodup_append] at unique
    exact unique.2.2 _ h _ h rfl
  exact ⟨fun ok => collides (issued_nodup p ok), collides⟩

end Ledger
end Mettapedia.GSLT.Distinction.FrontierOccurrences
