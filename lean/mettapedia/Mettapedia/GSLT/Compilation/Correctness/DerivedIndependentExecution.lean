module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentMenu

/-!
# Enumeration with checked outputs and all their receipts

Each returned pair contains the chosen index from every menu and
the entire receiving history. Different receipts may lead to exactly
the same history. Emission preserves their order and multiplicity.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Menu

variable (m : Menu f)

def play (p : History A) (is : List ℕ) : Option (History B) :=
  ((rows m (authentic p.block.val) is).bind recover).map Prod.snd

theorem play_iff (p : History A) (is : List ℕ) (q : History B) :
    play m p is = some q ↔
      ∃ rs, rows m (authentic p.block.val) is = some rs ∧ Segments p q rs := by
  constructor
  · intro step
    obtain ⟨⟨s,t⟩,got,rfl⟩ := Option.map_eq_some_iff.mp step
    obtain ⟨rs,fromChoices,seen⟩ := Option.bind_eq_some_iff.mp got
    have parts := (recover_iff ..).mp seen
    have same := same_history s p (parts.2.2.1.symm.trans (valid m fromChoices).1)
    subst s
    exact ⟨rs,fromChoices,parts⟩
  · rintro ⟨rs,found,both⟩
    exact Option.map_eq_some_iff.mpr ⟨(p,q),
      Option.bind_eq_some_iff.mpr ⟨rs,found,(recover_iff ..).mpr both⟩,rfl⟩

theorem answers (p : History A) (is : List ℕ) :
    is ∈ choices m (authentic p.block.val) ↔ ∃ q, play m p is = some q := by
  rw [rows_iff]
  constructor
  · rintro ⟨rs,matched⟩
    obtain ⟨src,ok⟩ := valid m matched
    have run : Run (permits m) (word p.block.val) (target rs) := ⟨_,src,rfl,ok⟩
    obtain ⟨b,read⟩ := Independent.read _ _ _ run
    exact ⟨⟨_,_,b⟩,(play_iff ..).mpr ⟨rs,matched,rfl,rfl,src,read.symm⟩⟩
  · rintro ⟨q,hit⟩
    obtain ⟨rs,matchAt,_⟩ := (play_iff ..).mp hit
    exact ⟨rs,matchAt⟩

def issue (p : History A) : List (List ℕ × History B) :=
  (choices m (authentic p.block.val)).filterMap fun is =>
    (play m p is).map fun q => (is,q)

theorem issued_iff (p : History A) (is : List ℕ) (q : History B) :
    (is,q) ∈ issue m p ↔ play m p is = some q := by
  rw [issue,List.mem_filterMap]
  constructor
  · rintro ⟨xs,_,found⟩
    obtain ⟨z,ok,same⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact ok
  · intro found
    exact ⟨is,(answers ..).mpr ⟨q,found⟩,by simp [found]⟩

private theorem indices_all (p : History A) (ls : List (List ℕ))
    (complete : ∀ i ∈ ls, ∃ q, play m p i = some q) :
    (ls.filterMap fun i => (play m p i).map (fun q => (i,q))).map Prod.fst = ls := by
  induction ls with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨q,hit⟩ := complete _ List.mem_cons_self
    have tail := ih (fun j mem => complete _ (List.mem_cons_of_mem _ mem))
    simp only [List.filterMap_cons,hit,Option.map_some,List.map_cons,tail]

theorem exact_addresses (p : History A) :
    (issue m p).map Prod.fst = choices m (authentic p.block.val) :=
  indices_all m p _ (fun _ mem => (answers ..).mp mem)

theorem no_duplicate (p : History A) : ((issue m p).map Prod.fst).Nodup := by
  rw [exact_addresses]
  exact unique ..

theorem size (p : History A) :
    (issue m p).length = ((authentic p.block.val).map fun e => (indices m e).length).prod := by
  rw [← count,← exact_addresses,List.length_map]

theorem exact (p : History A) (q : History B) :
    (∃ is, (is,q) ∈ issue m p) ↔ policy (permits m) p q := by
  simp only [issued_iff,play_iff,words]
  constructor
  · rintro ⟨is,rs,found,seg⟩
    exact ⟨rs,seg,(valid m found).2⟩
  · rintro ⟨rs,seg,yes⟩
    obtain ⟨is,found⟩ := complete m (es := authentic p.block.val) seg.2.2.1 yes
    exact ⟨is,rs,found,seg⟩

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)
universe u

theorem live {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Frames Tm Hom) (a : Obj) (prior : G) (p : History A) (q : History B) :
    Live.translates X a prior (lift (permits m))
        (Live.encode X a prior ⟨A⟩ p) (Live.encode X a prior ⟨B⟩ q) ↔
    ∃ is, (is,q) ∈ issue m p := by
  rw [Live.transport,exact]
  rfl

end Menu

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
