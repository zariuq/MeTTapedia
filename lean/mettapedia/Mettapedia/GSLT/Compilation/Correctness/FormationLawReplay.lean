module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawGuards

/-!
# Checking a finite receipt of scoped inference calls
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ModuleGrammar.Proofs (Assembly)
open AuthoredCompilation (Family)
open LbnfDecode (Decode)
open Judgments (Declaration Inference Call Blocks)

open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)
open Mettapedia.TypeTheory.TelescopeJudgment (Var)
open Judgments.Meaning (Model Assign Judgment Instance slots)
open InferenceSearch (Goal Tests)

inductive Receipt (M : Model) where
  | localAt (index : Nat)
  | rule (index : Nat) (assignment : Assign M.Val) (tests : Nat)
      (children : List (Receipt M))

namespace Replay

variable {M : Model} [DecidableEq M.Val] (test : Tests M)
  (ds : List Declaration) (rs : List Inference)

def children (q : Goal M ds) (i : Fin rs.length) (u : Instance M ds (rs.get i) q.concl) :=
  JudgmentSearch.questions (TelescopeCalls.Authored.compiled M ds rs)
    (j := q) (.inr ⟨i,u⟩)

mutual
def verify : Receipt M → Goal M ds → Bool
  | .localAt i,q =>
    (InferenceSearch.positions (α := Judgment M ds) q.concl q.hyps).any (·.idx == i)
  | .rule i a n sub,q =>
    if h : i < rs.length then
      let k : Fin rs.length := ⟨i,h⟩
      match InferenceSearch.check test ds (rs.get k) q.concl a n with
      | none => false
      | some u => sequence sub (children ds rs q k u)
    else false
termination_by structural cert _ => cert

def sequence : List (Receipt M) → List (Goal M ds) → Bool
  | [],[] => true
  | c :: cs,q :: qs => verify c q && sequence cs qs
  | _,_ => false
termination_by structural certs _ => certs
end

variable {test ds rs}

theorem selected {q : Goal M ds} {i : Nat} {a : Assign M.Val} {n : Nat}
    {cs : List (Receipt M)} (seen : verify test ds rs (.rule i a n cs) q) :
    ∃ h : i < rs.length, ∃ u,
      InferenceSearch.check test ds (rs.get ⟨i,h⟩) q.concl a n = some u ∧
        sequence test ds rs cs (children ds rs q ⟨i,h⟩ u) := by
  rw [verify] at seen
  split at seen <;> try contradiction
  dsimp only at seen
  split at seen <;> try contradiction
  exact ⟨_,_,by assumption,seen⟩

omit [DecidableEq M.Val] in
theorem return_at (q : Goal M ds) (i : Fin rs.length)
    (u : Instance M ds (rs.get i) q.concl)
    (ok : ∀ a ∈ children ds rs q i u, Answer M ds rs a) : Fired M ds rs q i u := by
  apply (fired_iff i u).mpr
  exact fun k => ok _ (List.mem_ofFn.mpr ⟨k,rfl⟩)

mutual
theorem sound (c : Receipt M) (q : Goal M ds)
    (ok : verify test ds rs c q) : Answer M ds rs q := by
  cases c with
  | localAt i =>
    rw [verify] at ok
    obtain ⟨pos,_,_⟩ := List.any_eq_true.mp ok
    exact (TelescopeCalls.Authored.answered ..).mpr ⟨.node (.inl pos) fun k => nomatch k⟩
  | rule i a n cs =>
    obtain ⟨h,u,_,checked⟩ := selected ok
    obtain ⟨_,yes⟩ := return_at q ⟨i,h⟩ u (supported cs _ checked)
    exact ⟨_,yes⟩
termination_by sizeOf c

theorem supported (cs : List (Receipt M)) (qs : List (Goal M ds))
    (ok : sequence test ds rs cs qs) : ∀ q ∈ qs, Answer M ds rs q := by
  cases cs with
  | nil => cases qs <;> simp [sequence] at ok ⊢
  | cons c cs =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      rw [sequence] at ok
      obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
      exact List.forall_mem_cons.mpr ⟨sound c q first,supported cs qs rest⟩
termination_by sizeOf cs
end

theorem entered {q : Goal M ds} {i : Nat} {a : Assign M.Val} {n : Nat}
    {cs : List (Receipt M)} (seen : verify test ds rs (.rule i a n cs) q) :
    ∃ h : i < rs.length, ∃ u, u.assign = a ∧ Fired M ds rs q ⟨i,h⟩ u := by
  obtain ⟨h,u,checked,kids⟩ := selected seen
  refine ⟨h,u,?_,return_at _ _ _ (supported _ _ kids)⟩
  unfold InferenceSearch.check at checked
  dsimp only at checked
  split at checked
  · cases checked
    rfl
  · contradiction

theorem run_children {qs : List (Goal M ds)} (yes : ∀ q ∈ qs, ∃ c, verify test ds rs c q) :
    ∃ cs, sequence test ds rs cs qs := by
  induction qs with
  | nil => exact ⟨[],rfl⟩
  | cons q qs ih =>
    obtain ⟨c,head⟩ := yes q List.mem_cons_self
    obtain ⟨cs,tail⟩ := ih (fun x mem => yes _ (List.mem_cons_of_mem q mem))
    exact ⟨c :: cs,by rw [sequence,head,tail]; rfl⟩

private theorem accepted {q : Goal M ds} (i : Fin rs.length) (u : Instance M ds (rs.get i) q.concl)
    (n : Nat) (known : InferenceSearch.check test ds (rs.get i) q.concl u.assign n = some u)
    {cs : List (Receipt M)} (all : sequence test ds rs cs (children ds rs q i u)) :
    verify test ds rs (.rule i.val u.assign n cs) q := by
  rcases i with ⟨index,bound⟩
  simp only [verify,dite_eq_left bound,known]
  exact all

theorem complete (test : Tests M) {q : Goal M ds}
    (proof : Derivation (InferenceSearch.source M ds rs) q) : ∃ c, verify test ds rs c q := by
  refine Mettapedia.TypeTheory.JudgmentDerivation.Derivation.rec
    (motive := fun question _ => ∃ c, verify test ds rs c question) ?_ proof
  · intro q step _ ih
    rcases step with pos | ⟨i,u⟩
    · exact ⟨.localAt pos.idx,List.any_eq_true.mpr ⟨pos,InferenceSearch.position_mem (α := Judgment M ds) pos,beq_iff_eq.mpr rfl⟩⟩
    obtain ⟨n,known⟩ := InferenceSearch.eventually_checked test ds u
    have children_ok : ∀ z ∈ children ds rs q i u, ∃ t, verify test ds rs t z := by
      intro z mem
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
      exact ih j
    obtain ⟨cs,all⟩ := run_children children_ok
    exact ⟨_,accepted (rs := rs) (q := q) i u n (known n le_rfl) all⟩

theorem verify_iff (test : Tests M) (q : Goal M ds) :
    (∃ h, verify test ds rs h q) ↔ Answer M ds rs q := by
  constructor
  · rintro ⟨h,seen⟩
    exact sound h q seen
  · intro yes
    obtain ⟨d⟩ := (TelescopeCalls.Authored.answered ..).mp yes
    exact complete test d

theorem indexed {p : Program} {r : Record} {q : Goal M p.declarations}
    {i : Fin p.inferences.length} {a : Assign M.Val} {n : Nat} {cs : List (Receipt M)}
    (included : r ∈ p.conversions) (origin : p.inferences.get i = r.inference)
    (seen : verify test p.declarations p.inferences (.rule i.val a n cs) q) :
    ∃ x y is, q.concl.2 = x :: y :: is ∧ is.length = r.indices.length ∧
      (∃ c, verify test p.declarations p.inferences c ⟨q.vars,q.hyps,(q.concl.1,x :: x :: is)⟩) ∧
      (∃ c, verify test p.declarations p.inferences c ⟨q.vars,q.hyps,(q.concl.1,y :: y :: is)⟩) := by
  obtain ⟨_,_,_,ran⟩ := entered seen
  obtain ⟨x,y,is,shape,width,first,last⟩ := formed_at included origin ran
  exact ⟨x,y,is,shape,width,(verify_iff test _).mpr first,(verify_iff test _).mpr last⟩

#print axioms sound
#print axioms complete
#print axioms verify_iff
#print axioms indexed

end Replay

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
