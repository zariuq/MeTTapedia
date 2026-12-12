module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpeningRuns
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveSwapCertificate

/-! # Prefix-certified runs under independently chosen contextual openings
The result forgets the private allocation tickets and the chronological
order of distinct labelled events. Both actual words run their own named
matcher. No such certificate is offered to a client observing either
allocator order or chronological guest effects. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Activation
open Mettapedia.OSLF.Binding
open ScopedEncoding (Scope)
variable {S : Signature} {L C O I : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable [DecidableEq S.Srt] [DecidableEq L] [DecidableEq C] [DecidableEq O]
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "D" => decl locals captures
variable (P : Program locals captures O I)

def observation (s : View P outer) := (s.1,(s.2 : Multiset (PublicEvent P)))

def certify (s : View P outer) (i j : I) := match direct s.1 (P.schema i),direct s.1 (P.schema j) with
  | some (a,_),some (b,_) => apart (P.schema i) (P.schema j) a b
  | _,_ => false

omit [DecidableEq L] [DecidableEq C] in
private theorem predicts (s t : View P outer) (eq : observation P s = observation P t) (i : I) :
    (readStep P s i).map (observation P) = (readStep P t i).map (observation P) := by
  obtain ⟨roots,hist⟩ := Prod.mk.inj eq
  change s.1=t.1 at roots
  change (s.2 : Multiset (PublicEvent P)) = t.2 at hist
  unfold readStep; rw [roots]
  cases d : direct t.1 (P.schema i) with
  | none => rfl
  | some p =>
    rcases p with ⟨e,after⟩
    simpa [observation] using Multiset.coe_eq_coe.mp hist

theorem square (s : View P outer) (i j : I) (ok : certify P s i j = true) :
    ∃ a b, JointRound.run (readStep P) s [i,j] = some a ∧ JointRound.run (readStep P) s [j,i] = some b ∧
      observation P a=observation P b := by
  cases h : direct s.1 (P.schema i) with
  | none => simp [certify,h] at ok
  | some left =>
    obtain ⟨ea,ra⟩ := left
    cases t : direct s.1 (P.schema j) with
    | none => simp [certify,h,t] at ok
    | some right =>
      obtain ⟨eb,rb⟩ := right
      let fresh (u : I) := choose (used (fun _ => ∅) ∅ s.1 (P.schema u)) 0
      have free (u : I) := not_mentioned (fun _ => ∅) ∅ s.1 (P.localOf u) (P.schema u) (fresh u) (choose_free _ _)
      obtain ⟨after,laterB,laterA⟩ := direct_square (key (fresh i) (P.localOf i)) (key (fresh j) (P.localOf j))
        (P.schema i) (P.schema j) (free i) (free j) h t (by simpa [certify,h,t] using ok)
      refine ⟨(after,⟨j,eb⟩::⟨i,ea⟩::s.2),(after,⟨i,ea⟩::⟨j,eb⟩::s.2),?_,?_,?_⟩
      · simp [readStep,JointRound.run,h]; exact laterB
      · simp [readStep,JointRound.run,t]; exact laterA
      · exact Prod.ext rfl (Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ _))

theorem licence : PrefixExchange.LocalLicence (certify (outer:=outer) P) (readStep P) (observation P)
    (fun s => s ∈ (Set.univ : Set (View P outer))) where
  closed := fun _ _ => Set.mem_univ _
  predicts := fun _ _ eq i => predicts P _ _ eq i
  swap := by intro s _ i j ok; exact square P s i j ok

/-- Two concrete allocators may inspect their own private history and
propose different scopes throughout. Neither one sees the other's choices.
The source and target need not even have the same initial reserved scopes. -/
theorem exchanged (s t : Machine D outer I)
    (visible : project P s = project P t) (scL scR : C → Finset Nat)
    (l r : Machine D outer I → I → Nat) {a b : List I} {swaps : List Nat}
    (ok : PrefixExchange.liveCertificate (readStep P) (certify P) (project P s) a swaps = some b) :
    (JointRound.run (next P scL l) s a).map (fun v => observation P (project P v)) =
    (JointRound.run (next P scR r) t b).map (fun v => observation P (project P v)) := by
  rw [PrefixExchange.live_certificate_eq] at ok
  have way := (PrefixExchange.certificate_exact ..).mp ⟨_,ok⟩
  have same := PrefixExchange.class_preserves (licence P) (Set.mem_univ _) way
  change (JointRound.run (next P scL l) s a).map (observation P ∘ project P) =
    (JointRound.run (next P scR r) t b).map (observation P ∘ project P)
  rw [← Option.map_map,← Option.map_map,word_exact,word_exact,← visible]
  exact same

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Activation
