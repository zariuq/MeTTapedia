module

public import Mettapedia.GSLT.Compilation.BottomUp.ReferenceSearch
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ContextLabels

/-!
# Executable operational semantics from a fixed definition

A catalogue concerns equations only. It names each class, supplies
some spellings of a class and says when it has covered them. We compute
the transitions from the *rules* by scoped search at those spellings.
The target specification is the independently defined step of the
generated native logic. The equation reading is a parameter. The rules
use the witnessed reference relation throughout.

A rule may succeed before the catalogue or a premise search is complete.
Such a result can witness a possibility. Only a covered list can exclude
a move. For context labels each spelling is placed before the inner step
is read, so no congruence of the context is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.GSLT.Compilation.Correctness
open BottomUp.ReferenceSearch (Row Search)

universe u v
variable {K : Type u} {X : Type v} {env : RelationEnv} {L : LanguageDef.Source} {q : EquationReading}

/-- The keys distinguish the equation classes of closed object terms.
A partial class listing need only include genuine members. -/
structure Catalogue (env : RelationEnv) (L : LanguageDef.Source) (K : Type u)
    (q : EquationReading := .syntax) where
  key : Pattern → K
  showClass : K → Row Pattern
  same : ∀ {s t}, IsState s → IsState t →
    (key s = key t ↔ ObjectEquivalent env L {equations := q} s t)
  listed : ∀ i s, s ∈ (showClass i).targets → IsState s ∧ key s = i
  covers : ∀ i, (showClass i).complete = true → ∀ s, IsState s → key s = i →
    s ∈ (showClass i).targets

/-- An empty catalogue entry for a non-state is harmless. It is not
a license to begin a run at an ill-formed subject. -/
def singleton (env : RelationEnv) (L : LanguageDef.Source) (free : L.isEquationFree = true)
    (q : EquationReading := .syntax) : Catalogue env L Pattern q where
  key s := s
  showClass s := ⟨if isStateBool s then [s] else [], true⟩
  same _ _ := (objectEquivalent_iff_eq_of_isEquationFree free).symm
  listed := by
    intro i s h
    by_cases state : isStateBool i = true
    · have eq : s = i := by simpa [state] using h
      exact ⟨eq.symm ▸ isState_of_bool state,eq⟩
    · simp [state] at h
  covers := by
    intro i _ s state eq
    change s = i at eq
    subst i
    simp [isStateBool_of_isState state]

def collect (xs : Row X) (f : X → Row K) : Row K :=
  let rows := xs.targets.map f
  { targets := rows.flatMap (fun row => row.targets), complete := xs.complete && rows.all (fun row => row.complete) }

theorem mem_collect {xs : Row X} {f : X → Row K} {y : K} :
    y ∈ (collect xs f).targets ↔ ∃ x ∈ xs.targets, y ∈ (f x).targets := by
  simp [collect, List.mem_flatMap]

theorem full_collect {xs : Row X} {f : X → Row K} :
    (collect xs f).complete = true ↔
      xs.complete = true ∧ ∀ x ∈ xs.targets, (f x).complete = true := by
  simp [collect, List.all_eq_true]

namespace Catalogue

variable (C : Catalogue env L K q)

/-- The intended transition between classes, for an arbitrary native label. -/
def move (l : StepLabel) (i j : K) :=
  ∃ s t, C.key s = i ∧ C.key t = j ∧ (referenceStructure env L {equations := q}).step s l t

theorem at_source (l : StepLabel) {s : Pattern} (state : IsState s) (j : K) :
    C.move l (C.key s) j ↔ ∃ t, (referenceStructure env L {equations := q}).step s l t ∧ C.key t = j := by
  constructor
  · rintro ⟨p,t,same,key,hp,ht,r,c,w,placed,rest⟩
    have eq := (C.same state hp).mp same.symm
    exact ⟨t,⟨state,ht,r,c,w,placed.of_equivalent eq,rest⟩,key⟩
  · rintro ⟨t,h,key⟩
    exact ⟨s,t,rfl,key,h⟩

/-- Match, discharge the premises, instantiate, and retain only state
targets with the requested rule or site. -/
def fire (budget : Nat) (l : StepLabel) (s : Pattern) : Row K :=
  let found := ScopedSearch.steps env L budget s []
  { targets := (found.filter fun a => l.admits a.1 && isStateBool a.2).map (fun a => C.key a.2)
    complete := ScopedSearch.completeAt env L budget s [] }

def direct (budget : Nat) (l : StepLabel) (i : K) : Row K :=
  collect (C.showClass i) (C.fire budget l)

private theorem direct_valid (budget : Nat) (l : StepLabel) (own : l.isContext = false)
    (i : K) : (C.direct budget l i).Valid (C.move l) i := by
  constructor
  · intro j hit
    obtain ⟨s,hs,found⟩ := mem_collect.mp hit
    obtain ⟨state,source⟩ := C.listed i s hs
    obtain ⟨⟨w,t⟩,selected,key⟩ := List.mem_map.mp found
    obtain ⟨seen,test⟩ := List.mem_filter.mp selected
    obtain ⟨label,closed⟩ := Bool.and_eq_true_iff.mp test
    have valid := ScopedSearch.steps_sound env L seen
    have target := isState_of_bool closed
    exact ⟨s,t,source,key,state,target,s,t,w,placed_self label s,state,valid,
      target,.refl _,StepLabel.base_admits label⟩
  · rintro full j ⟨s,t,source,key,state,ht,r,c,w,placed,hr,valid,hc,after,admits⟩
    obtain ⟨all,done⟩ := full_collect.mp full
    have eq := (placed_iff own).mp placed
    have slot := C.covers i all r hr (((C.same state hr).mpr eq).symm.trans source)
    refine mem_collect.mpr ⟨r,slot,List.mem_map.mpr ⟨(w,c),List.mem_filter.mpr ⟨?_,?_⟩,?_⟩⟩
    · exact ScopedSearch.steps_complete env L (done _ slot) valid
    · exact Bool.and_eq_true_iff.mpr ⟨StepLabel.admits_of_base own admits,isStateBool_of_isState hc⟩
    · exact ((C.same hc ht).mpr after).trans key

def place (hole : String) (context : Pattern) (inner : K → Row K) (s : Pattern) : Row K :=
  let p := plug hole context s
  if isStateBool p then inner (C.key p) else ⟨[],true⟩

/-- Labels can inspect an authored rule, a premise path or the moves
inside arbitrarily nested contexts. -/
def next (budget : Nat) : StepLabel → K → Row K
  | .context hole context inner, i =>
      collect (C.showClass i) (C.place hole context (next budget inner))
  | .any, i => C.direct budget .any i
  | .rule index, i => C.direct budget (.rule index) i
  | .under index inner, i => C.direct budget (.under index inner) i

/-- The row precondition of reachability search, proved from scoped
execution and class enumeration. No correctness of a successor list
is assumed. -/
theorem valid (budget : Nat) (l : StepLabel) (i : K) :
    (C.next budget l i).Valid (C.move l) i := by
  induction l generalizing i with
  | any => exact C.direct_valid budget .any rfl i
  | rule index => exact C.direct_valid budget (.rule index) rfl i
  | under index inner _ => exact C.direct_valid budget (.under index inner) rfl i
  | context hole context inner ih =>
    rw [next]
    constructor
    · intro j seen
      obtain ⟨s,hs,child⟩ := mem_collect.mp seen
      obtain ⟨state,source⟩ := C.listed i s hs
      unfold place at child
      dsimp only at child
      split at child
      · next check =>
        have closed := isState_of_bool check
        obtain ⟨t,h,key⟩ := (C.at_source inner closed j).mp ((ih _).sound _ child)
        exact ⟨s,t,source,key,step_context_iff.mpr ⟨state,s,.refl _,state,h⟩⟩
      · cases child
    · rintro full j ⟨s,t,source,key,step⟩
      obtain ⟨state,r,same,hr,fire⟩ := step_context_iff.mp step
      obtain ⟨all,done⟩ := full_collect.mp full
      have slot := C.covers i all r hr (((C.same state hr).mpr same).symm.trans source)
      refine mem_collect.mpr ⟨r,slot,?_⟩
      have covered := done _ slot
      simp only [place,isStateBool_of_isState fire.1,ite_true] at covered ⊢
      exact (ih _).covers covered j ⟨_,_,rfl,key,fire⟩

theorem one_step (budget : Nat) (l : StepLabel) {s : Pattern} (state : IsState s)
    (complete : (C.next budget l (C.key s)).complete = true) (j : K) :
    j ∈ (C.next budget l (C.key s)).targets ↔
      ∃ t, (referenceStructure env L {equations := q}).step s l t ∧ C.key t = j :=
  Iff.trans ⟨(C.valid budget l _).sound j, (C.valid budget l _).covers complete j⟩
    (C.at_source l state j)

end Catalogue
end Mettapedia.GSLT.Compilation.Reachability
