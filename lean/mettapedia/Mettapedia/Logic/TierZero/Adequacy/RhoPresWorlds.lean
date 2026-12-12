module

public import Mettapedia.Logic.TierZero.Adequacy.RhoPresTerms
public import Mettapedia.Logic.TierZero.LogicalFramework.Examples

/-!
# Certificates of rho runs, and the test worlds of `rhoPres`

An untrusted generator of derivations: nothing here is believed, the kernel checks what it writes.

* `Cert`: a derivation as a tree, a rule applied to derivations of its premises, or a cited term;
  `toClaim` writes it as a claim of the MeTTa logical framework (nodes in order, cited terms in the
  claim's store, each once).
* `normProc`: a process, its parallel members flattened, normalized and sorted, with a derivation of
  `P ≡ members`; names drop a quote/dequote pair `@*@P ↦ @P`. Two processes with one normal form
  are congruent by the derivation through it (`scCert`).
* `commStep`: one COMM in a parallel context: the derivation brings the chosen output and input to
  the front, reads the redex, substitutes, and continues from the contractum.
* `runCert`: a run to a target residual, found by search over the choices of redex (the target is
  the residual a reference interpreter prints; branching programs need the search).

`World`s pair the admissions of `rhoPres` with claims; `runWorld` is the Lean model of the kernel's
verdict. `Controls` checks small verdicts by the kernel.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.Rho.Certificates

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.LogicalFramework.Examples (claim world)
open Mettapedia.GSLT.Contracts.PaperRho
open Mettapedia.Logic.TierZero.Adequacy.Rho

/-! ## Decidable equality, through the injective encoding -/

instance : DecidableEq Process := fun p q =>
  decidable_of_iff (procT p = procT q) ⟨procT_inj, congrArg procT⟩

instance : DecidableEq Name := fun x y =>
  decidable_of_iff (nameT x = nameT y) ⟨nameT_inj, congrArg nameT⟩

/-! ## Derivations as trees -/

/-- A derivation: a rule applied to derivations of its premises in order, or a cited term. -/
inductive Cert where
  | rule (name : String) (kids : List Cert)
  | term (t : Tm)

def scRefl (P : Tm) : Cert := .rule "rho:sc.refl" [.term P]
def scSymm (c : Cert) : Cert := .rule "rho:sc.symm" [c]
def scTrans (c d : Cert) : Cert := .rule "rho:sc.trans" [c, d]
def scUnit (P : Tm) : Cert := .rule "rho:sc.unit" [.term P]
def scSwap (P Q : Tm) : Cert := .rule "rho:sc.swap" [.term P, .term Q]
def scAssoc (P Q R : Tm) : Cert := .rule "rho:sc.assoc" [.term P, .term Q, .term R]
def scPar (c d : Cert) : Cert := .rule "rho:sc.par" [c, d]
def scSend (n c : Cert) : Cert := .rule "rho:sc.send" [n, c]
def scRecv (n c : Cert) : Cert := .rule "rho:sc.recv" [n, c]
def scDrop (n : Cert) : Cert := .rule "rho:sc.drop" [n]
def neRefl (X : Tm) : Cert := .rule "rho:ne.refl" [.term X]
def neSymm (c : Cert) : Cert := .rule "rho:ne.symm" [c]
def neTrans (c d : Cert) : Cert := .rule "rho:ne.trans" [c, d]
def neQuoteDrop (P : Tm) : Cert := .rule "rho:ne.quote-drop" [.term P]
def neQuote (c : Cert) : Cert := .rule "rho:ne.quote" [c]
def substCert (Q B : Tm) : Cert := .rule "rho:subst" [.term Q, .term (absT B)]
def commCert (sc ne sub sc' : Cert) : Cert := .rule "rho:comm" [sc, ne, sub, sc']
def runRefl (sc : Cert) : Cert := .rule "rho:run.refl" [sc]
def runStep (step run : Cert) : Cert := .rule "rho:run.step" [step, run]

/-! ## Lists of parallel members -/

/-- The parallel composition of members, right-nested: `0`, `m`, or `m | (…)`. -/
def listForm : List Process → Process
  | [] => .zero
  | [m] => m
  | m :: ms => .par m (listForm ms)

/-- `⟦listForm ms⟧`. -/
def lf (ms : List Process) : Tm := procT (listForm ms)

/-- `(a :: ms) ≡ (a :: ms')` from `ms ≡ ms'`, for lists of one length. -/
def consCert (a : Process) (ms ms' : List Process) (c : Cert) : Cert :=
  match ms, ms' with
  | [], _ => scRefl (procT a)
  | _ :: _, _ => scPar (scRefl (procT a)) c

/-- `(a :: b :: rest) ≡ (b :: a :: rest)`. -/
def swapHeadCert (a b : Process) (rest : List Process) : Cert :=
  match rest with
  | [] => scSwap (procT a) (procT b)
  | _ :: _ =>
      let R := lf rest
      scTrans (scSymm (scAssoc (procT a) (procT b) R))
        (scTrans (scPar (scSwap (procT a) (procT b)) (scRefl R)) (scAssoc (procT b) (procT a) R))

/-- `listForm as | listForm bs ≡ listForm (as ++ bs)`. -/
def appendCert : List Process → List Process → Cert
  | [], bs => scTrans (scSwap nilT (lf bs)) (scUnit (lf bs))
  | as@(_ :: _), [] => scUnit (lf as)
  | [a], b :: bs => scRefl (procT (.par a (listForm (b :: bs))))
  | a :: a₂ :: as, b :: bs =>
      scTrans (scAssoc (procT a) (lf (a₂ :: as)) (lf (b :: bs)))
        (scPar (scRefl (procT a)) (appendCert (a₂ :: as) (b :: bs)))

/-! ## A total order on processes -/

mutual

def cmpN : Name → Name → Ordering
  | .bound i, .bound j => compare i j
  | .bound _, .quote _ => .lt
  | .quote _, .bound _ => .gt
  | .quote p, .quote q => cmpP p q

def cmpP : Process → Process → Ordering
  | .zero, .zero => .eq
  | .zero, _ => .lt
  | _, .zero => .gt
  | .par a b, .par c d => (cmpP a c).then (cmpP b d)
  | .par _ _, _ => .lt
  | _, .par _ _ => .gt
  | .send x a, .send y b => (cmpN x y).then (cmpP a b)
  | .send _ _, _ => .lt
  | _, .send _ _ => .gt
  | .receive x a, .receive y b => (cmpN x y).then (cmpP a b)
  | .receive _ _, _ => .lt
  | _, .receive _ _ => .gt
  | .drop x, .drop y => cmpN x y

end

/-- Insert into a sorted list: `(x :: ys) ≡ result`. -/
def insertCert (x : Process) : List Process → List Process × Cert
  | [] => ([x], scRefl (procT x))
  | y :: ys =>
      if cmpP x y != .gt then (x :: y :: ys, scRefl (lf (x :: y :: ys)))
      else
        let r := insertCert x ys
        (y :: r.1, scTrans (swapHeadCert x y ys) (consCert y (x :: ys) r.1 r.2))

/-- Sort: `xs ≡ sorted`. -/
def sortCert : List Process → List Process × Cert
  | [] => ([], scRefl nilT)
  | x :: xs =>
      let s := sortCert xs
      let r := insertCert x s.1
      (r.1, scTrans (consCert x xs s.1 s.2) r.2)

/-! ## Normal forms with their derivations -/

mutual

/-- A name's normal form, with a derivation of `x ≡N x'`. -/
def normName : Name → Name × Cert
  | .bound i => (.bound i, neRefl (.idx i))
  | .quote c =>
      let r := normProc c
      let out : Name × Cert := match listForm r.1 with
        | .drop (.quote p) => (.quote p, neTrans (neQuote r.2) (neQuoteDrop (procT p)))
        | c' => (.quote c', neQuote r.2)
      if out.1 = .quote c then (.quote c, neRefl (nameT (.quote c))) else out

/-- A prefixed process's normal form, with a derivation of `m ≡ m'`. -/
def normMember : Process → Process × Cert
  | .send x a =>
      let nx := normName x
      let na := normProc a
      let m' : Process := .send nx.1 (listForm na.1)
      if m' = .send x a then (m', scRefl (procT m')) else (m', scSend nx.2 na.2)
  | .receive x b =>
      let nx := normName x
      let nb := normProc b
      let m' : Process := .receive nx.1 (listForm nb.1)
      if m' = .receive x b then (m', scRefl (procT m')) else (m', scRecv nx.2 nb.2)
  | .drop x =>
      let nx := normName x
      let m' : Process := .drop nx.1
      if m' = .drop x then (m', scRefl (procT m')) else (m', scDrop nx.2)
  | p => (p, scRefl (procT p))

/-- **A process's sorted normal members**, with a derivation of `P ≡ listForm members`; a process
already in normal form gets one reflexivity node. -/
def normProc : Process → List Process × Cert
  | .zero => ([], scRefl nilT)
  | .par a b =>
      let na := normProc a
      let nb := normProc b
      let s := sortCert (na.1 ++ nb.1)
      if listForm s.1 = .par a b then (s.1, scRefl (procT (.par a b)))
      else (s.1, scTrans (scPar na.2 nb.2) (scTrans (appendCert na.1 nb.1) s.2))
  | .send x a =>
      let m := normMember (.send x a)
      ([m.1], m.2)
  | .receive x b =>
      let m := normMember (.receive x b)
      ([m.1], m.2)
  | .drop x =>
      let m := normMember (.drop x)
      ([m.1], m.2)

end

/-- **A derivation of `P ≡ Q`** through the common normal form, when they have one. -/
def scCert (P Q : Process) : Option Cert :=
  if P = Q then some (scRefl (procT P)) else
  let np := normProc P
  let nq := normProc Q
  if np.1 = nq.1 then some (scTrans np.2 (scSymm nq.2)) else none

/-! ## COMM in a parallel context -/

/-- A process's parallel members in order, each normalized, with a derivation of
`P ≡ listForm members`: what a COMM needs, without sorting. -/
def flatProc : Process → List Process × Cert
  | .zero => ([], scRefl nilT)
  | .par a b =>
      let na := flatProc a
      let nb := flatProc b
      if listForm (na.1 ++ nb.1) = .par a b then (na.1 ++ nb.1, scRefl (procT (.par a b)))
      else (na.1 ++ nb.1, scTrans (scPar na.2 nb.2) (appendCert na.1 nb.1))
  | p =>
      let m := normMember p
      ([m.1], m.2)

/-- Bring member `k` to the front: `ms ≡ (ms[k] :: rest)`. -/
def bubbleCert : List Process → ℕ → Option (Process × List Process × Cert)
  | [], _ => none
  | m :: ms, 0 => some (m, ms, scRefl (lf (m :: ms)))
  | m :: ms, k + 1 =>
      match bubbleCert ms k with
      | some (t, rest, c) =>
          some (t, m :: rest, scTrans (consCert m ms (t :: rest) c) (swapHeadCert m t rest))
      | none => none

/-- The redex form `(s | r) | Rest` of `s :: r :: rest`, and the derivation. -/
def redexCert (s r : Process) (rest : List Process) : Process × Cert :=
  match rest with
  | [] => (.par (.par s r) .zero, scSymm (scUnit (procT (.par s r))))
  | _ :: _ =>
      (.par (.par s r) (listForm rest),
        scSymm (scAssoc (procT s) (procT r) (lf rest)))

/-- **One COMM** between the output at member `i` and the input at member `j` of the normal form:
the next state and the derivation of the step. -/
def commStep (σ : Process) (i j : ℕ) : Option (Process × Cert) := do
  let n := flatProc σ
  let (s, ms₁, c₁) ← bubbleCert n.1 i
  let j' := if j < i then j else j - 1
  let (r, ms₂, c₂) ← bubbleCert ms₁ j'
  match s, r with
  | .send x Q, .receive y B =>
      if x = y then
        let (redex, c₃) := redexCert s r ms₂
        let rest : Process := match ms₂ with
          | [] => .zero
          | _ :: _ => listForm ms₂
        let next : Process := .par (substitute Q 0 B) rest
        let sc := scTrans n.2 (scTrans c₁ (scTrans (consCert s ms₁ (r :: ms₂) c₂) c₃))
        let _ := redex
        some (next, commCert sc (neRefl (nameT x)) (substCert (procT Q) (procT B)) (scRefl (procT next)))
      else none
  | _, _ => none

/-- The COMM redexes of a state: pairs of an output and an input on one normal channel. -/
def redexes (σ : Process) : List (ℕ × ℕ) :=
  let ms := (flatProc σ).1
  let idx := List.range ms.length
  idx.flatMap fun i => idx.filterMap fun j =>
    match (ms[i]? : Option Process), (ms[j]? : Option Process) with
    | some (.send x _), some (.receive y _) => if x = y then some (i, j) else none
    | _, _ => none

/-- **A run to the target**, found by search: `exact` asks for exactly `fuel` steps; otherwise any
number up to `fuel`. -/
def runCert (target : Process) (exact : Bool) : ℕ → Process → Option Cert
  | 0, σ => if exact then (scCert σ target).map runRefl else (scCert σ target).map runRefl
  | fuel + 1, σ =>
      let here := if exact then none else (scCert σ target).map runRefl
      match here with
      | some c => some c
      | none =>
          (redexes σ).firstM fun (i, j) => do
            let (next, step) ← commStep σ i j
            let rest ← runCert target exact fuel next
            pure (runStep step rest)

/-! ## Claims -/

mutual

def tmToPat : Tm → Pat
  | .idx n => .idx n
  | .node h fs => .node h (fieldsToPat fs)

def fieldsToPat : Fields Head → TreePatFields Head ℕ
  | .nil => .nil
  | .cons d t rest => .cons d (tmToPat t) (fieldsToPat rest)

end

/-- What `toClaim` has written so far: its nodes, and the cited terms with their ids. -/
structure Emitted where
  nodes : List (ℕ × String × List CKid)
  terms : List (ℕ × Tm)

/-- The id of a cited term, storing it once. -/
def Emitted.cite (e : Emitted) (t : Tm) : CKid × Emitted :=
  match e.terms.find? (fun x => decide (x.2 = t)) with
  | some (tid, _) => (.term tid, e)
  | none =>
      let tid := e.terms.length + 1
      (.term tid, { e with terms := e.terms ++ [(tid, t)] })

mutual

def emitCert : Cert → Emitted → CKid × Emitted
  | .term t, e => e.cite t
  | .rule name kids, e =>
      let r := emitCerts kids e
      let n := r.2.nodes.length + 1
      (.node n, { r.2 with nodes := r.2.nodes ++ [(n, name, r.1)] })

def emitCerts : List Cert → Emitted → List CKid × Emitted
  | [], e => ([], e)
  | c :: cs, e =>
      let r := emitCert c e
      let rs := emitCerts cs r.2
      (r.1 :: rs.1, rs.2)

end

/-- **A derivation of `goal` as a claim** named `id`: no formals, its cited terms in its store. -/
def toClaim (id : String) (goal : Tm) (c : Cert) : Claim String :=
  let r := emitCert c ⟨[], []⟩
  claim id 0 [] (tmToPat goal) (r.2.terms.map fun x => (x.1, tmToPat x.2)) r.2.nodes r.1

/-- A run certificate as a claim: `(rho.run ⟦P⟧ ⟦R⟧)`. -/
def runClaim (id : String) (P R : Process) (c : Cert) : Claim String :=
  toClaim id (runT (procT P) (procT R)) c

/-- The size of a derivation: its rule nodes, and among them the congruence and name nodes. -/
def Cert.nodes : Cert → ℕ × ℕ
  | .term _ => (0, 0)
  | .rule name kids =>
      let below := kids.attach.map fun ⟨k, _⟩ => k.nodes
      let total := (below.map Prod.fst).sum + 1
      let cong := (below.map Prod.snd).sum +
        (if name.startsWith "rho:sc." || name.startsWith "rho:ne." then 1 else 0)
      (total, cong)

/-- The world of a list of claims over the presentation. -/
def rhoWorld (claims : List (Claim String)) : World String := world admissions claims

/-! ## Small programs -/

/-- `@0`. -/
def at0 : Name := .quote .zero
/-- `@(@0!(0))`. -/
def at1 : Name := .quote (.send at0 .zero)

/-- `@0!(0) | for (y <- @0) *y`, which runs to `0`. -/
def coreComm : Process := .par (.send at0 .zero) (.receive at0 (.drop (.bound 0)))

/-- `for (y <- @0) *y | @0!(0)`: the same redex with the input first. -/
def coreCommSwapped : Process := .par (.receive at0 (.drop (.bound 0))) (.send at0 .zero)

/-- `@0!(0) | for (y <- @(@0!(0))) *y`: the channels differ, so it is stuck. -/
def mismatched : Process := .par (.send at0 .zero) (.receive at1 (.drop (.bound 0)))

/-- The derivation of one COMM of `coreComm`, written by hand: the redex is read with an empty
context, `@0 ≡N @0`, `*y` receives `0` and runs it, and `0 | 0 ≡ 0`. -/
def coreCommStep : Cert :=
  commCert (scSymm (scUnit (procT coreComm))) (neRefl (nameT at0))
    (substCert nilT (procT (.drop (.bound 0)))) (scUnit nilT)

/-- The same step from `coreCommSwapped`: a swap first, then the same COMM. -/
def swappedStep : Cert :=
  commCert (scTrans (scSwap (procT (.receive at0 (.drop (.bound 0)))) (procT (.send at0 .zero)))
      (scSymm (scUnit (procT coreComm))))
    (neRefl (nameT at0)) (substCert nilT (procT (.drop (.bound 0)))) (scUnit nilT)

/-- The same step from `coreCommSwapped` without the swap: the redex is not read up to congruence. -/
def swappedNoSwap : Cert :=
  commCert (scSymm (scUnit (procT coreCommSwapped))) (neRefl (nameT at0))
    (substCert nilT (procT (.drop (.bound 0)))) (scUnit nilT)

/-- A forged step of `mismatched`: name equivalence by reflexivity on the output's channel. -/
def forgedMismatch : Cert :=
  commCert (scSymm (scUnit (procT mismatched))) (neRefl (nameT at0))
    (substCert nilT (procT (.drop (.bound 0)))) (scUnit nilT)


/-! ## Mutations of a certificate -/

/-- The claim with a residual that is not the run's: its root does not prove it. -/
def wrongResidual (P R : Process) (c : Claim String) : Claim String :=
  { c with id := c.id ++ "-wrong-residual",
           concl := tmToPat (runT (procT P) (procT (.par R (.drop at0)))) }

/-- The claim with the children of its first COMM node reversed, if it has one. -/
def reversedKids (c : Claim String) : Option (Claim String) :=
  let step (acc : List (CProofNode String) × Bool) (nd : CProofNode String) :
      List (CProofNode String) × Bool :=
    if !acc.2 && nd.rule == "rho:comm" then (acc.1 ++ [{ nd with kids := nd.kids.reverse }], true)
    else (acc.1 ++ [nd], acc.2)
  let r := c.proof.foldl step ([], false)
  if r.2 then some { c with id := c.id ++ "-reversed-kids", proof := r.1 } else none

/-- The claim without its last node, which its root names. -/
def truncated (c : Claim String) : Claim String :=
  { c with id := c.id ++ "-truncated", proof := c.proof.dropLast }

/-! ## Forged and mutated claims written by hand -/

/-- A step claim. -/
def stepClaim (id : String) (P Q : Process) (c : Cert) : Claim String :=
  toClaim id (stepT (procT P) (procT Q)) c

/-- `for (y <- @0) (@0!(0) | for (z <- @0) 0)`: a redex under a receive. -/
def underReceive : Process :=
  .receive at0 (.par (.send at0 .zero) (.receive at0 .zero))

/-- **The hand-written world**: the COMM of `coreComm` and its swapped twin are accepted; the rest are
refused: the swapped redex without the swap, a COMM on different channels, a name equality by
reflexivity, a free drop of a quotation run as a step, a reduction under a receive, a substitution
that does not run the received process at the drop, a substitution that leaves the bound name, and a
bound name spelled as the quotation of its drop. -/
def handClaims : List (Claim String) :=
  [ stepClaim "core-comm" coreComm .zero coreCommStep,
    stepClaim "swapped-redex" coreCommSwapped .zero swappedStep,
    stepClaim "swapped-redex-no-swap" coreCommSwapped .zero swappedNoSwap,
    stepClaim "forged-channels" mismatched .zero forgedMismatch,
    toClaim "forged-name-equality" (neT (nameT at0) (nameT at1)) (neRefl (nameT at0)),
    stepClaim "free-drop-runs" (.drop at1) (.send at0 .zero)
      (commCert (scRefl (procT (.drop at1))) (neRefl (nameT at0))
        (substCert nilT (procT (.drop (.bound 0)))) (scRefl (procT (.send at0 .zero)))),
    stepClaim "reduction-under-receive" underReceive (.receive at0 .zero)
      (commCert (scRefl (procT underReceive)) (neRefl (nameT at0))
        (substCert nilT nilT) (scRefl (procT (.receive at0 .zero)))),
    toClaim "subst-no-dequotation"
      (subT nilT (absT (procT (.drop (.bound 0)))) (procT (.drop at0)))
      (substCert nilT (procT (.drop (.bound 0)))),
    toClaim "subst-keeps-bound-name"
      (subT nilT (absT (procT (.send (.bound 0) .zero))) (procT (.send (.bound 0) .zero)))
      (substCert nilT (procT (.send (.bound 0) .zero))),
    toClaim "bound-name-alias"
      (neT (.idx 0) (quoteT (dropT (.idx 0))))
      (neSymm (neQuoteDrop (.idx 0))) ]

end Mettapedia.Logic.TierZero.Adequacy.Rho.Certificates
