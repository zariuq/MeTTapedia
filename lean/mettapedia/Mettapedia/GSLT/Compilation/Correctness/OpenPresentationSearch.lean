module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualEnumeration
public import Mettapedia.GSLT.Compilation.Correctness.ContextualSupport

/-!
# Checking open proof graphs in an interpreted presentation

The first numbers name positions in the input list. The remaining
numbers describe instances of inference rules. A hypothesis is cited
as it stands in the current caller frame. Treating a hypothesis with
unknowns as a new schematic axiom would allow unsound specializations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation

open Mettapedia.Logic (Derives)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment)
open PresentationSearch (Choice Supply Covers Code)

structure Enumeration (A : ContextualPresentation) where
  read : Supply A.rules A.frame
  covers : Covers read
  equality : DecidableEq A.Fact

namespace Enumeration

open Mettapedia.Logic.OfferedDerivations (licensed)

variable {A : ContextualPresentation} (p : Enumeration A) (Γ : List A.Fact)

abbrev Input (A : ContextualPresentation) := A.Fact ⊕ Choice A.rules A.frame

def offer (n : Nat) : Option (Input A) :=
  if h : n < Γ.length then some (.inl Γ[n])
  else (p.read (n - Γ.length)).map Sum.inr

def assumptions : Input A → List A.Fact
  | .inl _ => []
  | .inr r => r.premises

def conclusion : Input A → A.Fact
  | .inl j => j
  | .inr r => r.conclusion

abbrev rule := licensed (p.offer Γ) assumptions conclusion

def check (x : A.Fact) (code : Code) :=
  letI := p.equality
  Logic.OfferedDerivations.check (p.offer Γ) assumptions conclusion x code

theorem cite {x : A.Fact} (mem : x ∈ Γ) : Derives (p.rule Γ) x := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  exact .node [] _ ⟨i.val,.inl (Γ.get i),by simp [offer,i.isLt],rfl,rfl⟩ (by simp)

theorem apply_choice (r : Choice A.rules A.frame)
    (earlier : ∀ x ∈ r.premises, Derives (p.rule Γ) x) :
    Derives (p.rule Γ) r.conclusion := by
  obtain ⟨i,q,got,_,answer,ports⟩ := p.covers r
  exact .node r.premises _ ⟨Γ.length+i,.inr q,
    by simp [offer,got],ports,answer⟩ earlier

theorem consequences (x : A.Fact) :
    Derives (p.rule Γ) x ↔ A.stage.source.Derives (· ∈ Open.inputs A Γ) (x,()) := by
  constructor
  · intro proof
    induction proof with
    | node ps out enabled _ ih =>
      obtain ⟨n,r,seen,rfl,rfl⟩ := enabled
      cases r with
      | inl j =>
        unfold offer at seen
        split at seen
        · cases seen
          exact .hyp (List.mem_map_of_mem (List.getElem_mem _))
        · simp at seen
      | inr r =>
        exact IndCompilation.primitive A.rules r.site A.frame r.values _
          (fun q mem => ih _ (List.mem_map.mpr ⟨q,mem,rfl⟩))
  · have go : ∀ y : A.stage.source.Judgment, A.stage.source.Derives (· ∈ Open.inputs A Γ) y →
        Derives (p.rule Γ) y.1 := by
      intro y proof
      induction proof with
      | @hyp y member =>
        obtain ⟨q,mem,rfl⟩ := List.mem_map.mp member
        exact p.cite Γ mem
      | @infer y ps chosen _ ih =>
        obtain ⟨r,rfl⟩ := chosen
        let hit : A.rules.Instance (Open.label A) y.1 y.2 := r
        let c : Choice A.rules A.frame := ⟨hit.site,hit.assignment⟩
        have solved : Derives (p.rule Γ) c.conclusion := by
          apply p.apply_choice Γ c
          intro z mem
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
          obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hq
          let i : Fin hit.premises.length := ⟨k.val,hit.cites.length_eq ▸ k.isLt⟩
          rw [hit.cites.get k.isLt i.isLt]
          exact ih _ (List.get_mem hit.premises i)
        exact (show c.conclusion = y.1 from hit.concludes) ▸ solved
    exact fun yes => go _ yes

theorem certificate_iff (x : A.Fact) :
    (∃ code, p.check Γ x code = true) ↔ Open.Witness A Γ x := by
  let _ := p.equality
  exact (Logic.OfferedDerivations.certificate_iff (p.offer Γ) assumptions conclusion x).trans
    ((p.consequences Γ x).trans (Open.witness_iff A Γ x).symm)

variable (A)

def canonical [∀ t, Encodable (A.binding.Op t)] [DecidableEq A.binding.Srt]
    [Encodable A.frame.Names] [Encodable A.rules.Site] [DecidableEq A.Head]
    [∀ t, DecidableEq (A.binding.Op t)] [DecidableEq A.frame.Names]
    (order : ∀ i, ContextualEnumeration.Slots (A.rules.rule i).frame) : Enumeration A :=
  ⟨ContextualEnumeration.supply A.frame A.rules order,
    ContextualEnumeration.covers A.frame A.rules order,
    PresentationSearch.judgmentEq A.arity A.frame⟩

#print axioms certificate_iff
#print axioms canonical

end Enumeration

namespace Enumeration

open ListedRepresentatives (ranks ranks_onto)

variable {A : ContextualPresentation} (p : Enumeration A)
  {m : Nat} (premises : Fin m → List A.Fact) (goals : Fin m → A.Fact)

/-- Each request receives its own description. In particular two
judgments with equal conclusions may use different hypotheses. -/
def batch (n : Nat) : Bool :=
  (List.finRange m).all fun i =>
    (Encodable.decode (ranks m n i) : Option Code).any (p.check (premises i) (goals i))

theorem batch_ok (n : Nat) :
    p.batch premises goals n = true ↔
      ∀ i, ∃ code, Encodable.decode (ranks m n i) = some code ∧
        p.check (premises i) (goals i) code = true := by
  simp [batch]

theorem batch_iff :
    (∃ n, p.batch premises goals n = true) ↔
      ∀ i, Open.Witness A (premises i) (goals i) := by
  constructor
  · rintro ⟨n,ok⟩ i
    obtain ⟨code,_,yes⟩ := (p.batch_ok _ _ n).mp ok i
    exact (p.certificate_iff _ _).mp ⟨code,yes⟩
  · intro valid
    choose proof yes using fun i => (p.certificate_iff _ _).mpr (valid i)
    obtain ⟨n,values⟩ := ranks_onto m (fun i => Encodable.encode (proof i))
    refine ⟨n,(p.batch_ok _ _ _).mpr ?_⟩
    exact fun i => ⟨proof i,by rw [values,Encodable.encodek],yes i⟩

end Enumeration

section Network

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

universe v

variable {I : Type} [SmallCategory I] [DecidableEq I]
  (P : PresentedRoutes.Presentation I) (free : P.Free) (certs : P.Supported)
  (F : I ⥤ ContextualPresentation) (h : P.Respects F)
  (supply : ∀ i, Enumeration (F.obj i))
  (origins : List I) (ne : origins ≠ []) (gens : List Nat)
  (good : P.Inside origins.toFinset gens)
  {V : Type v} {m : Nat} (origin : V → ↥origins.toFinset)
  (facts : ∀ v, (F.obj (origin v).val).Fact)
  (ps : Fin m → List V) (x : Fin m → V)

/-- A rank first supplies the finite cone data and then the proof graphs
at its tip. Only a successful trial decides the positive question. -/
def search : Nat → Bool :=
  P.search origins ne gens fun k r => (supply k).batch
    (fun e => (ps e).map (moved F origin facts k r))
    (fun e => moved F origin facts k r (x e))

theorem search_iff :
    (∃ n, search P F supply origins ne gens origin facts ps x n = true) ↔
      P.Inside origins.toFinset gens ∧
      ∃ k w r, P.Certified origins.toFinset gens k w r ∧ Replayed F origin facts ps x k r := by
  unfold search
  refine (P.search_iff _ _ _ _).trans ?_
  exact and_congr_right (fun _ => exists_congr fun k => exists_congr fun _ =>
    exists_congr fun _ => and_congr_right (fun _ => (supply k).batch_iff _ _))

include good in
theorem colimit_iff :
    let Y := P.diagram free certs F h
    (∃ n, search P F supply origins ne gens origin facts ps x n = true) ↔
      ∀ e, Provable Y (fun v => P.project.obj (origin v).val) facts (ps e) (x e) := by
  intro Y
  exact (search_iff P F supply origins ne gens origin facts ps x).trans <|
    (and_iff_right good).trans (supported_iff P free certs F h good origin facts ps x).symm

include good in
theorem search_carried {X : IndDiagram ContextualPresentation}
    (s : V → X.I) (given : ∀ v, (X.F.obj (s v)).Fact)
    (valid : ∀ e, Provable X s given (ps e) (x e))
    (f : X.value ⟶ (P.diagram free certs F h).value)
    (a : ∀ v, X.F.obj (s v) ⟶ F.obj (origin v).val)
    (rep : ∀ v, Represents f (s v) (P.project.obj (origin v).val) (a v)) :
    ∃ n, search P F supply origins ne gens origin
      (fun v => (a v).judgment (given v)) ps x n = true :=
  (search_iff P F supply origins ne gens origin _ ps x).mpr
    ⟨good,carry_supported P free certs F h good origin ps x s given valid f a rep⟩

end Network

#print axioms search_iff
#print axioms colimit_iff
#print axioms search_carried

end Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation
