module

public import Mettapedia.Logic.TheoryModel.Basic

/-!
# Semantic memory under addition and named withdrawal

Fix a satisfaction relation and a set of sentences that can be
withdrawn. Ask which theories have identical model classes after
all permitted edits. The result uses ordinary set-valued theories:
cancelling one copy of a repeated premise is a different problem.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TheoryModel.Withdrawal

universe u v

variable {Str : Type u} {Sent : Type v} (Sat : Str → Sent → Prop) (K : Set Sent)

def permanent (T : Set Sent) := models Sat (T \ K)

def undetermined (T : Set Sent) :=
  (T ∩ K) \ theoryOf Sat (permanent Sat K T)

def key (T : Set Sent) := (permanent Sat K T, undetermined Sat K T)

def Same (S T : Set Sent) :=
  ∀ D ⊆ K, models Sat (S \ D) = models Sat (T \ D)

variable {K} {S T D : Set Sent}

theorem residual (ok : D ⊆ K) (S : Set Sent) :
    models Sat (S \ D) =
      permanent Sat K S ∩ models Sat (undetermined Sat K S \ D) := by
  ext m
  constructor
  · intro h
    exact ⟨fun _ a => h ⟨a.1,fun v => a.2 (ok v)⟩,
      fun _ a => h ⟨a.1.1.1,a.2⟩⟩
  rintro ⟨fixed,extra⟩ φ ⟨inS,kept⟩
  by_cases k : φ ∈ K
  · by_cases redundant : φ ∈ theoryOf Sat (permanent Sat K S)
    · exact redundant fixed
    exact extra ⟨⟨⟨inS,k⟩,redundant⟩,kept⟩
  exact fixed ⟨inS,k⟩

theorem single (S : Set Sent) (φ : Sent) :
    φ ∈ undetermined Sat K S ↔
      φ ∈ K ∧ models Sat (S \ (K \ {φ})) ≠ permanent Sat K S := by
  constructor
  · rintro ⟨⟨inS,k⟩,necessary⟩
    refine ⟨k,fun same => necessary ?_⟩
    intro m valid
    rw [← same] at valid
    exact valid ⟨inS,fun a => a.2 rfl⟩
  rintro ⟨k,ne⟩
  by_contra absent
  apply ne
  rw [residual Sat (Set.sdiff_subset (s := K))]
  ext m
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  rintro t ⟨present,kept⟩
  exact (kept ⟨present.1.2,fun e => absent (e ▸ present)⟩).elim

theorem exact_iff : key Sat K S = key Sat K T ↔ Same Sat K S T := by
  constructor
  · intro eq D ok
    obtain ⟨fixed,extra⟩ := Prod.mk.inj eq
    rw [residual Sat ok S,residual Sat ok T,fixed,extra]
  intro all
  have fixed : permanent Sat K S = permanent Sat K T := all _ (Set.Subset.refl _)
  apply Prod.ext fixed
  change undetermined Sat K S = undetermined Sat K T
  ext φ
  rw [single,single,all _ Set.sdiff_subset,fixed]

/-- The state update on retained data. No access to the prior
theory is needed. A newly permanent constraint may make a recorded
premise redundant, but cannot undo its earlier redundancy. -/
def add (K A : Set Sent) (s : Set Str × Set Sent) :=
  let fixed := s.1 ∩ models Sat (A \ K)
  (fixed,(s.2 ∪ (A ∩ K)) \ theoryOf Sat fixed)

def withdraw (D : Set Sent) (s : Set Str × Set Sent) := (s.1,s.2 \ D)

theorem key_add (K S A : Set Sent) :
    key Sat K (S ∪ A) = add Sat K A (key Sat K S) := by
  have eq : permanent Sat K (S ∪ A) = permanent Sat K S ∩ models Sat (A \ K) := by
    unfold permanent
    rw [Set.union_sdiff_distrib,models_union]
  have sub : theoryOf Sat (permanent Sat K S) ⊆
      theoryOf Sat (permanent Sat K S ∩ models Sat (A \ K)) :=
    theoryOf_anti Set.inter_subset_left
  simp only [add,key,undetermined,eq,Prod.mk.injEq,true_and]
  ext φ
  simp only [Set.mem_sdiff,Set.mem_union,Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨a|b,k⟩,ne⟩
    · exact ⟨.inl ⟨⟨a,k⟩,fun h => ne (sub h)⟩,ne⟩
    · exact ⟨.inr ⟨b,k⟩,ne⟩
  rintro ⟨⟨⟨a,k⟩,_⟩|⟨b,k⟩,ne⟩
  · exact ⟨⟨.inl a,k⟩,ne⟩
  · exact ⟨⟨.inr b,k⟩,ne⟩

theorem key_withdraw (ok : D ⊆ K) (S : Set Sent) :
    key Sat K (S \ D) = withdraw D (key Sat K S) := by
  have eq : permanent Sat K (S \ D) = permanent Sat K S := by
    unfold permanent
    have sets : (S \ D) \ K = S \ K := by
      ext t
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun v => h.2 (ok v)⟩,h.2⟩⟩
    rw [sets]
  simp only [key,withdraw,undetermined,eq,Prod.mk.injEq,true_and]
  ext φ
  simp only [Set.mem_sdiff,Set.mem_inter_iff]
  tauto

/-- The greatest theory with the same future observations. A named
premise may be added silently if the permanent part alone entails it. -/
def hull (K S : Set Sent) := S ∪ theoryOf Sat (permanent Sat K S)

theorem hull_mem (φ : Sent) : φ ∈ hull Sat K S ↔
    ∀ D ⊆ K, φ ∉ D → Entails Sat (S \ D) φ := by
  constructor
  · rintro (inS|consequence) D ok notD m h
    · exact h ⟨inS,notD⟩
    exact consequence (fun _ a => h ⟨a.1,fun v => a.2 (ok v)⟩)
  intro follows
  by_cases mem : φ ∈ S
  · exact .inl mem
  right
  intro m valid
  apply follows (K \ {φ}) Set.sdiff_subset (fun e => e.2 rfl)
  intro x hx
  exact valid ⟨hx.1,fun k => hx.2 ⟨k,fun eq => mem (eq ▸ hx.1)⟩⟩

theorem hull_eq : key Sat K S = key Sat K T ↔ hull Sat K S = hull Sat K T := by
  rw [exact_iff]
  constructor
  · intro h
    ext x
    rw [hull_mem,hull_mem]
    unfold Entails
    exact forall_congr' fun D => forall_congr' fun sub => by rw [h D sub]
  intro eq D sub
  have transfer {X Y : Set Sent} (e : hull Sat K X = hull Sat K Y) :
      models Sat (X \ D) ⊆ models Sat (Y \ D) := by
    rintro m valid φ ⟨a,notD⟩
    exact ((hull_mem Sat φ).mp (e.symm ▸ (show φ ∈ hull Sat K Y from .inl a))) D sub notD valid
  exact Set.Subset.antisymm (transfer eq) (transfer eq.symm)

theorem absorb (K S : Set Sent) : key Sat K (hull Sat K S) = key Sat K S := by
  apply (exact_iff Sat).mpr
  intro D ok
  apply Set.Subset.antisymm
  · intro m h φ mem
    exact h ⟨.inl mem.1,mem.2⟩
  rintro m h φ ⟨a,notD⟩
  exact ((hull_mem Sat φ).mp a) D ok notD h

theorem maximal (eq : key Sat K T = key Sat K S) : T ⊆ hull Sat K S := by
  rw [← (hull_eq Sat).mp eq]
  exact Set.subset_union_left

theorem hull_mono (incl : S ⊆ T) : hull Sat K S ⊆ hull Sat K T :=
  Set.union_subset_union incl (theoryOf_anti (models_anti
    (fun _ x => ⟨incl x.1,x.2⟩)))

theorem hull_idem (K S : Set Sent) : hull Sat K (hull Sat K S) = hull Sat K S :=
  (hull_eq Sat).mp (absorb Sat K S)

/-- A prospective change of permissions must not distinguish databases
the old key already merged. -/
def Transfers (K L : Set Sent) :=
  ∃ change : Set Str × Set Sent → Set Str × Set Sent,
    ∀ S, change (key Sat K S) = key Sat L S

def reconstruct (s : Set Str × Set Sent) := s.2 ∪ theoryOf Sat s.1

theorem reconstruct_key (K S : Set Sent) :
    reconstruct Sat (key Sat K S) = hull Sat K S := by
  ext x
  constructor
  · rintro (active|old)
    · exact .inl active.1.1
    · exact .inr old
  rintro (inS|old)
  · by_cases hidden : x ∈ theoryOf Sat (permanent Sat K S)
    · exact .inr hidden
    by_cases name : x ∈ K
    · exact .inl ⟨⟨inS,name⟩,hidden⟩
    exact (hidden (fun _ h => h ⟨inS,name⟩)).elim
  · exact .inr old

theorem transfers_iff (K L : Set Sent) :
    Transfers Sat K L ↔ ∀ S, hull Sat K S ⊆ hull Sat L S := by
  constructor
  · rintro ⟨change,ok⟩ S
    apply maximal Sat
    rw [← ok,← ok,absorb]
  intro preserve
  refine ⟨fun s => key Sat L (reconstruct Sat s),fun S => ?_⟩
  dsimp only
  rw [reconstruct_key,hull_eq]
  exact Set.Subset.antisymm ((hull_mono Sat (preserve S)).trans (hull_idem Sat L S).le)
    (hull_mono Sat Set.subset_union_left)

theorem shrink {K L : Set Sent} (sub : L ⊆ K) : Transfers Sat K L := by
  apply (transfers_iff ..).mpr
  intro S
  exact Set.union_subset_union (Set.Subset.refl _)
    (theoryOf_anti (models_anti fun _ m => ⟨m.1,fun v => m.2 (sub v)⟩))

theorem all_named (S T : Set Sent) :
    key Sat Set.univ S = key Sat Set.univ T ↔
      S \ theoryOf Sat Set.univ = T \ theoryOf Sat Set.univ := by
  simp only [key,permanent,undetermined,Set.sdiff_univ,models_empty,
    Set.inter_univ,Prod.mk.injEq,true_and]

theorem no_names (S T : Set Sent) :
    key Sat ∅ S = key Sat ∅ T ↔ models Sat S = models Sat T := by
  simp [key,permanent,undetermined]

/-- Granting one more withdrawal is harmless exactly when the named
premise can add no *other* consequence to a permanent context. -/
theorem grant_iff (K : Set Sent) (φ : Sent) (fresh : φ ∉ K) :
    Transfers Sat K (insert φ K) ↔
      ∀ A : Set Sent, Disjoint A K → ∀ ψ, ψ ≠ φ →
        Entails Sat (insert φ A) ψ → Entails Sat A ψ := by
  rw [transfers_iff]
  constructor
  · intro refines A disj ψ ne h
    have old : ψ ∈ hull Sat K (insert φ A) := .inr
      (fun _ m => h (fun t ht => m ⟨ht,by
        rcases ht with e|a
        · exact fun k => fresh (e ▸ k)
        exact Set.disjoint_left.mp disj a⟩))
    rcases refines _ old with mem|cons
    · exact fun _ m => m (mem.resolve_left ne)
    intro m valid
    apply cons
    rintro z ⟨e|a,out⟩
    · exact (out (.inl e)).elim
    · exact valid a
  intro test S ψ h
  rcases h with mem|consequence
  · exact .inl mem
  by_cases mem : ψ ∈ S
  · exact .inl mem
  right
  intro m valid
  by_cases active : φ ∈ S ∧ φ ∉ K
  · have disj : Disjoint (S \ insert φ K) K :=
      Set.disjoint_left.mpr fun _ l r => l.2 (.inr r)
    refine test _ disj ψ (fun e => mem (e.symm ▸ active.1)) ?_ valid
    intro w modelsNew
    apply consequence
    rintro z ⟨inS,out⟩
    by_cases eq : z = φ
    · exact modelsNew (.inl eq)
    · exact modelsNew (.inr ⟨inS,fun h => out (h.resolve_left eq)⟩)
  apply consequence
  rintro z ⟨inS,out⟩
  apply valid
  refine ⟨inS,?_⟩
  rintro (eq|k)
  · subst z
    exact active ⟨inS,out⟩
  · exact out k

namespace Controls

/-- Two sentence names ask the same present question. -/
def duplicates (m : Bool) (_ : Bool) := m = true

theorem once_enough :
    key duplicates ∅ {false} = key duplicates ∅ {true} := by
  rw [no_names]
  ext m
  simp [mem_models,duplicates]

theorem grant_fails : ¬ Transfers duplicates ∅ {false} := by
  rintro ⟨change,acts⟩
  have eq := (acts _).symm.trans ((congrArg change once_enough).trans (acts _))
  have erased := (exact_iff duplicates).mp eq {false} (Set.Subset.refl _)
  have blind : false ∈ models duplicates (({false} : Set Bool) \ {false}) := by simp
  rw [erased] at blind
  exact Bool.false_ne_true ((mem_models.mp blind) (φ := true) (by simp))

/-- With one independent question per name all authority can be
granted later: each model class already identifies its seed. -/
theorem grants (K L : Set Sent) : Transfers (fun m : Set Sent => fun p => p ∈ m) K L := by
  apply (transfers_iff ..).mpr
  intro S φ h
  rcases h with inS|implied
  · exact .inl inS
  have yes : S ∈ permanent (fun m : Set Sent => fun p => p ∈ m) K S :=
    fun _ e => e.1
  exact .inl (implied yes)

end Controls

end Mettapedia.Logic.TheoryModel.Withdrawal
