module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiNativePrimitives

/-! Addressed evidence for β, definition unfolding, instantiated rewrite
rules, congruence, symmetry and transitivity. Search can supply such steps;
only declarations in the receiving world license delta or rewriting. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiNative
open Mettapedia.GSLT.LanguageDef LF LFTyping
open Mettapedia.GSLT.Dedukti (Theory Conv Step RootStep)

inductive EqOp where
  | refl (term : Nat)
  | beta (redex : Nat)
  | delta (name : String)
  | rewrite (slot : Nat) (args : List Nat)
  | symm | trans
  | congr (head : Head)
  deriving Repr, DecidableEq

def issueBeta (w : World) (g : Arena) (i : Nat) : Option (Issued g (w.source g)) := do
  let ⟨entry,atI⟩ ← observed g.rows[i]?
  match shape : entry with
  | .bin .app fn arg =>
    have app := atI.trans (congrArg some shape)
    let ⟨op,atF⟩ ← observed g.rows[fn]?
    match form : op with
    | .bin .lam dom body =>
      let ⟨b,ran⟩ ← observed (substitute g 0 arg body g)
      have lam := atF.trans (congrArg some form)
      let root := binRead g app
      let abs := binRead g lam
      have validArg := lt_trans (g.earlier i _ app arg (by simp [Node.children])) root.live
      have validBody := lt_trans (g.earlier fn _ lam body (by simp [Node.children])) abs.live
      have actual := substituted (den_reads g body validBody) (den_reads g arg validArg) ran
      return ⟨b.arena,b.grows,.equal i b.addr,⟨⟨b.grows.live root.live,b.live⟩,by
        simp only [Judgment.Holds,(root.later b.grows).den_eq,Head.join,abs.den_eq,actual.den_eq]
        exact Conv.beta ..⟩⟩
    | _ => none
  | _ => none

def issueDelta (w : World) (g : Arena) (live : w.Live g) (name : String) : Option (Issued g (w.source g)) := do
  let ⟨e,found⟩ ← observed (w.find name)
  let ⟨b,body⟩ ← observed e.body?
  let ⟨r,ran⟩ ← observed (make g (.con name))
  have lhs := Reads.con (made_row _ _ ran)
  have bu := (live.decl e (find_mem w name found)).2 b body
  return ⟨r.arena,r.grows,.equal r.addr b,⟨⟨r.live,r.grows.live bu⟩,by
    simp only [Judgment.Holds,lhs.den_eq,r.grows.den_eq bu]
    apply Relation.EqvGen.rel
    apply Step.root
    apply RootStep.delta
    simp [World.source,found,body]⟩⟩

def issueRewrite (w : World) (g : Arena) (live : w.Live g) (k : Nat) (args : List Nat) :
    Option (Issued g (w.source g)) := do
  let ⟨law,read⟩ ← observed w.laws[k]?
  if valid : args.length = law.arity ∧ known g args = true then
    let ⟨l,lr⟩ ← observed (applySchema g args law.lhs g)
    let ⟨r,rr⟩ ← observed (applySchema g args law.rhs l.arena)
    have mem := Array.mem_of_getElem? read
    have ids := live.rule law mem
    have validArgs := (known_iff ..).mp valid.2
    have left := applySchema_ok (den_reads g law.lhs ids.1) (.refl _) validArgs
    have right := applySchema_ok (den_reads g law.rhs ids.2) l.grows validArgs
    have lRead : Reads l.arena l.addr (Mettapedia.GSLT.Dedukti.inst (assigned g args) (den g law.lhs)) := by
      obtain ⟨out,run,ok⟩ := left; cases Option.some.inj (lr.symm.trans run); exact ok
    have rRead : Reads r.arena r.addr (Mettapedia.GSLT.Dedukti.inst (assigned g args) (den g law.rhs)) := by
      obtain ⟨out,run,ok⟩ := right; cases Option.some.inj (rr.symm.trans run); exact ok
    return ⟨r.arena,l.grows.trans r.grows,.equal l.addr r.addr,⟨⟨r.grows.live l.live,r.live⟩,by
      simp only [Judgment.Holds,(lRead.later r.grows).den_eq,rRead.den_eq]
      exact Conv.rule (theory := w.source g) (rule := law.read g) ⟨law,mem,rfl⟩ (assigned g args)⟩⟩
  else none

def issueCongr (θ : Theory) (g : Arena) (h : Head) {a b c d : Nat}
    (l : Valid θ g (.equal a b)) (r : Valid θ g (.equal c d)) : Option (Issued g θ) := do
  let ⟨first,left⟩ ← observed (make g (.bin h a c))
  let ⟨last,right⟩ ← observed (make first.arena (.bin h b d))
  let e := first.grows.trans last.grows
  have v := Reads.bin (last.grows.row (made_row _ _ left)) ((den_reads g a l.live.1).later e) ((den_reads g c r.live.1).later e)
  have t := Reads.bin (made_row _ _ right) ((den_reads g b l.live.2).later e) ((den_reads g d r.live.2).later e)
  return ⟨last.arena,e,.equal first.addr last.addr,⟨⟨v.live,t.live⟩,by
    simp only [Judgment.Holds,v.den_eq,t.den_eq]
    cases h with
    | app => exact Conv.app l.holds r.holds
    | pi => exact Conv.pi l.holds r.holds
    | lam => exact Conv.lam l.holds r.holds⟩⟩

def equality (w : World) (g : Arena) (live : w.Live g) (op : EqOp) (ps : List (Signed (w.source g) g)) :
    Option (Issued g (w.source g)) :=
  match op,ps with
  | .refl i,[] =>
    if valid : i < g.rows.size then some (unchanged g (.equal i i) ⟨⟨valid,valid⟩,.refl _⟩) else none
  | .beta t,[] => issueBeta w g t
  | .delta c,[] => issueDelta w g live c
  | .rewrite i xs,[] => issueRewrite w g live i xs
  | .symm,[⟨.equal l r,eq⟩] => some (unchanged g (.equal r l) ⟨⟨eq.live.2,eq.live.1⟩,.symm _ _ eq.holds⟩)
  | .trans,[⟨.equal l mid,a⟩,⟨.equal other r,b⟩] =>
    if same : mid = other then some (unchanged g (.equal l r) ⟨⟨a.live.1,b.live.2⟩,by
      exact Relation.EqvGen.trans _ _ _ a.holds (same ▸ b.holds)⟩)
    else none
  | .congr h,[⟨.equal _ _,a⟩,⟨.equal _ _,b⟩] => issueCongr _ g h a b
  | _,_ => none

end Mettapedia.Logic.TierZero.Adequacy.DeduktiNative
