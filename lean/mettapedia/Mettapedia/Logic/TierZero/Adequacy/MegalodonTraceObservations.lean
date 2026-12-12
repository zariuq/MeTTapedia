module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceCoverage

import all Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeControls
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceCoverage
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # Which live proof-store observations survive changing an order?
Two handle queries can be observed as a bag of labelled verdicts. The
verdict (including incomplete or refused) and the store are retained.
Two successful HYP issuances are different: probes of the rule at the
fresh handle distinguish their order, even with identical propositions.
Nothing here changes the proof store or the public invocation semantics. -/
namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonTraceObservations
open Mettapedia.Logic.TierZero.LiveGuestViews
open Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeStore
open Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeControls
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open TraceFrontiers TraceProjections JointRound
open Mettapedia.Languages.Megalodon MathdataKernel ProofJudgment

structure Query where
  proofId : Nat
  contextId : Nat
  claimId : Nat
  deriving DecidableEq, Hashable

def Query.verdict (q : Query) (s : Store) := s.checkHandle q.proofId q.contextId q.claimId
abbrev Answers := Multiset (Query × Result Unit)
def check (x : Store × Answers) (q : Query) : Option (Store × Answers) :=
  some (x.1,(q,q.verdict x.1) ::ₘ x.2)
def separate : Independence Query where
  swap a b := decide (a ≠ b)
  symmetric a b := by simp [ne_comm]
  diagonal _ := by simp

theorem read_licence : Licence separate check id (fun x => x.1.Valid) where
  closed := by intro x q y valid ran; cases ran; exact valid
  predicts := by rintro x y _ _ rfl q; rfl
  square := by intro s _ a b _; simp [run,check,Multiset.cons_swap]

theorem reads_keep_the_verdict :
    let good : Query := ⟨2,0,1⟩; let missing : Query := ⟨7,0,1⟩
    run check (s3,0) [good,missing] = some (s3,{(missing,.error .refused),(good,.ok ())}) ∧
    run check (s3,0) [missing,good] = some (s3,{(missing,.error .refused),(good,.ok ())}) := by
  intro good missing
  have yes : good.verdict s3 = .ok () := s3_checkHandle_ok
  have no : missing.verdict s3 = .error .refused := rfl
  simp [run,check,yes,no]
  exact Multiset.cons_swap _ _ 0

def hypRow (ctx : Context) (i : Nat) (prop : Tm) : ProofRow := ⟨.hyp i,ctx,prop,prop,[]⟩
def append (s : Store) (r : ProofRow) := {s with proofs := s.proofs.push r}
def hyp (v : View) (c i : Nat) : Call Op := ⟨v,.hyp,[⟨.context,c⟩,⟨.number,i⟩]⟩

private theorem invoke_hyp (v : View) (s : Store) (c i : Nat) (ctx : Context) (p : Tm)
    (hasC : s.contexts[c]? = some ctx) (hasI : ctx.hypotheses[i]? = some p) :
    invoke machine s v .hyp (hyp v c i).inputs = .ok (append s (hypRow ctx i p),s.proofs.size) := by
  rw [view_triangle]
  simp only [hyp,direct,machine,signature,List.map,↓reduceIte,issue,hasC,hasI]
  rfl

theorem two_handles (v w : View) (s : Store) (c i j : Nat) (ctx : Context) (p q : Tm)
    (hasC : s.contexts[c]? = some ctx) (hasI : ctx.hypotheses[i]? = some p) (hasJ : ctx.hypotheses[j]? = some q) :
    let l := hypRow ctx i p; let r := hypRow ctx j q; let n := s.proofs.size
    observe machine s [hyp v c i,hyp w c j] = ([.ok n,.ok (n+1)],append (append s l) r) ∧
    observe machine s [hyp w c j,hyp v c i] = ([.ok n,.ok (n+1)],append (append s r) l) := by
  intro l r n
  have li := invoke_hyp v s c i ctx p hasC hasI
  have rj := invoke_hyp w s c j ctx q hasC hasJ
  have lj := invoke_hyp w (append s l) c j ctx q hasC hasJ
  have ri := invoke_hyp v (append s r) c i ctx p hasC hasI
  change invoke machine s (hyp v c i).view (hyp v c i).op _ = .ok (append s l,n) at li
  change invoke machine s (hyp w c j).view (hyp w c j).op _ = .ok (append s r,n) at rj
  change invoke machine (append s l) (hyp w c j).view (hyp w c j).op _ = .ok _ at lj
  change invoke machine (append s r) (hyp v c i).view (hyp v c i).op _ = .ok _ at ri
  simp only [observe,li,rj,lj,ri]
  simp [append,n,l,r]

/-- The bare sequence of returned numbers is *the same* in both orders.
Inspecting the ports of the first new handle distinguishes them. -/
theorem first_port_distinguishes (s : Store) (ctx : Context) (i j : Nat) (p : Tm) (diff : i ≠ j) :
    let l := hypRow ctx i p; let r := hypRow ctx j p; let n := s.proofs.size
    (append (append s l) r).ports n ≠ (append (append s r) l).ports n ∧
    (append (append s l) r).proofs.toList.Perm (append (append s r) l).proofs.toList := by
  intro l r n
  have beforeLast (t u : ProofRow) : ((append (append s t) u).proofs)[n]? = some t := by
    change (s.proofs.push t |>.push u)[s.proofs.size]? = some t
    rw [Array.getElem?_push_lt (by simp)]; simp
  constructor
  · simp [Store.ports,beforeLast,l,r,hypRow,diff]
  · simpa [append,List.append_assoc] using (List.Perm.swap r l []).append_left s.proofs.toList

/-- Non-vacuity on a valid resident store: the same proposition is in
two distinct hypothesis slots. Both schedules issue proof rows in
different views; the first handle's public PORTS result changes. -/
theorem resident_discriminator :
    ∃ (s : Store) (c : Nat) (l r : Store), s.Valid ∧
      observe machine s [hyp .flat c 0,hyp .frames c 1] =
        ([.ok s.proofs.size,.ok (s.proofs.size+1)],l) ∧
      observe machine s [hyp .frames c 1,hyp .flat c 0] =
        ([.ok s.proofs.size,.ok (s.proofs.size+1)],r) ∧
      l.ports s.proofs.size ≠ r.ports s.proofs.size ∧ l.proofs.toList.Perm r.proofs.toList := by
  let ctx := ctxXH.proofBinder selfMemNorm
  let installed := pureNDFinal.internContext ctx
  have hv : pureNDFinal.Valid := pureND_valid_and_empty_support.2.2.2
  have support := hv.contextsSupported 2 ctxXH rfl
  have sound : installed.1.Valid := hv.internContext (support.cons (support selfMemNorm (by
    change selfMemNorm ∈ selfMemNorm :: _; exact .head _)))
  have get := pureNDFinal.internContext_get ctx
  have both := two_handles .flat .frames installed.1 installed.2 0 1 ctx selfMemNorm selfMemNorm get rfl rfl
  have observed := first_port_distinguishes installed.1 ctx 0 1 selfMemNorm (by decide)
  exact ⟨_,_,_,_,sound,both.1,both.2,observed⟩

end Mettapedia.Logic.TierZero.Adequacy.MegalodonTraceObservations

end
