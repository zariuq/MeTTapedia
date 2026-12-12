module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Correctness
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagMemberSearch

/-! # Direct member selection versus administrative heating
Input is one represented soup at the context of interest. Enumeration of
distinct member occurrences is computed independently of the compiler.
Comparison here is for reachable member-class multisets, not ordered target
traces, the number of administrative paths, or cost equality. -/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.DirectMemberSelection
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily hiding observe
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMembers
variable {S : Signature} (P : Presentation S)

def direct (xs : List P.MemberClass) (target : Multiset P.MemberClass) : Prop :=
  ∃ (r : Reaction S P.former.proc) (_ : r ∈ P.reactions) (h : Grounding S r.frame)
    (rest : Multiset P.MemberClass),
    (r.take.map (fun t => P.classOf (instantiate h t)),rest) ∈ (search r.take.length xs).map observe ∧
    target = P.madeSoup r h + rest

theorem direct_exact (xs : List P.MemberClass) (target : Multiset P.MemberClass) :
    direct P xs target ↔ P.Reacts (xs : Multiset P.MemberClass) target := by
  classical
  constructor
  · rintro ⟨r,member,h,rest,found,rfl⟩
    have eq := (answers_iff xs (r.take.map (fun t => P.classOf (instantiate h t))) rest).mp
      (by simpa using found)
    rw [eq]; exact .mk r member h rest
  · intro step
    generalize src : (xs : Multiset P.MemberClass) = m at step
    cases step with
    | mk r member h rest =>
      refine ⟨r,member,h,rest,?_,rfl⟩
      simpa using (answers_iff xs (r.take.map (fun t => P.classOf (instantiate h t))) rest).mpr src

def heated (s : SoupState S) (m out : Multiset P.MemberClass) :=
  ∃ (mid : SoupState S) (f : SoupFiring (compile P) mid), Relation.ReflTransGen (P.Silent m) s mid ∧
    (∃ r ∈ P.reactions, f.rule = P.former.reactionRule r) ∧ f.Admits (knowledgeOf P.similarity) mid ∧
    P.Holds (f.result (knowledgeOf P.similarity) mid) out

theorem silent_holds {s t : SoupState S} {m : Multiset P.MemberClass} (start : P.Holds s m)
    (silent : Relation.ReflTransGen (P.Silent m) s t) : P.Holds t m := by
  induction silent with
  | refl => exact start
  | tail _ step _ => exact step.2.1

theorem heated_iff_direct (ok : P.Admissible) (xs : List P.MemberClass) {s : SoupState S}
    (start : P.Holds s (xs : Multiset P.MemberClass)) (out : Multiset P.MemberClass) :
    heated P s (xs : Multiset P.MemberClass) out ↔ direct P xs out := by
  rw [direct_exact]
  constructor
  · rintro ⟨mid,f,pre,⟨r,member,code⟩,admitted,final⟩
    obtain ⟨m',step,ends⟩ := ok.reaction_reacts (silent_holds P start pre) f member code admitted
    exact (ok.holds_unique ends final) ▸ step
  · exact ok.reacts_answered start

/-- Two specified grounded reactions in disjoint subbags need no global
termination or scheduler assumption. After either one, the other still
has its original inputs. Only the *observable* final soup is equated. -/
theorem disjoint_reactions (r t : Reaction S P.former.proc) (rs : r ∈ P.reactions) (ts : t ∈ P.reactions)
    (h : Grounding S r.frame) (g : Grounding S t.frame) (rest : Multiset P.MemberClass) :
    let a := P.takenClasses r h; let b := P.takenClasses t g
    let x := P.madeSoup r h; let y := P.madeSoup t g
    P.Reacts (a+b+rest) (x+b+rest) ∧ P.Reacts (x+b+rest) (x+y+rest) ∧
    P.Reacts (a+b+rest) (a+y+rest) ∧ P.Reacts (a+y+rest) (x+y+rest) := by
  dsimp only
  exact ⟨by simpa only [add_assoc] using Presentation.Reacts.mk (P := P) r rs h (P.takenClasses t g + rest),
    by simpa [add_comm,add_assoc,add_left_comm] using Presentation.Reacts.mk (P := P) t ts g (P.madeSoup r h + rest),
    by simpa [add_comm,add_assoc,add_left_comm] using Presentation.Reacts.mk (P := P) t ts g (P.takenClasses r h + rest),
    by simpa only [add_assoc] using Presentation.Reacts.mk (P := P) r rs h (P.madeSoup t g + rest)⟩

end Mettapedia.GSLT.Compilation.Hosting.Soup.DirectMemberSelection
