module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContextHosting
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RulePositions

/-! # Resuming left-to-right, innermost equation search

Inspect authorized children before asking whether the node itself may
contract. The observer is the first eligible path, counting one check per
considered port and one per tested node. The counts do not price building
the replacement term, finding a matching equation inside a node test,
validating live declarations, or representing a path. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.EquationRefocus
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open KolmogorovComplexity (BinString)
open RulePositions (Policy probe ContextStep)

structure Search where
  checks : Nat
  found : Option Path
  deriving DecidableEq, Repr

def extra (n : Nat) (r : Search) : Search := ⟨n+r.checks,r.found⟩
def down (i : Nat) (r : Search) : Search := ⟨r.checks,r.found.map (i::·)⟩
def next (r : Search) (fallback : Unit → Search) : Search :=
  match r.found with | some _ => r | none => extra r.checks (fallback ())
def atRoot (test : Tree → Bool) (t : Tree) : Search := ⟨1,if test t then some [] else none⟩

mutual
def seek (m : Policy) (test : Tree → Bool) : Tree → Search
  | .leaf h => atRoot test (.leaf h)
  | .node h xs => next (ports m test (m h xs) 0 xs) (fun _ => atRoot test (.node h xs))
def ports (m : Policy) (test : Tree → Bool) (allow : Nat → Bool) (i : Nat) : List Tree → Search
  | [] => ⟨0,none⟩
  | t::ts => extra 1 (if allow i then next (down i (seek m test t)) (fun _ => ports m test allow (i+1) ts)
                      else ports m test allow (i+1) ts)
end

private theorem extra_add (a b : Nat) (r : Search) : extra a (extra b r) = extra (a+b) r := by
  simp [extra,Nat.add_assoc]
private theorem next_extra (n : Nat) (s : Search) (k : Unit → Search) :
    next (extra n s) k = extra n (next s k) := by
  cases s with | mk c v => cases v <;> simp [next,extra,Nat.add_assoc]
private theorem next_assoc (a : Search) (b c : Unit → Search) :
    next (next a b) c = next a (fun _ => next (b ()) c) := by
  cases a with | mk n v => cases v <;> cases h : (b ()).found <;> simp [next,extra,h,Nat.add_assoc]

theorem ports_append (m : Policy) (test : Tree → Bool) (allow : Nat → Bool)
    (i : Nat) (xs ys : List Tree) :
    ports m test allow i (xs++ys) =
      next (ports m test allow i xs) (fun _ => ports m test allow (i+xs.length) ys) := by
  induction xs generalizing i with
  | nil => simp [ports,next,extra]
  | cons t ts ih =>
    cases h : allow i <;>
      simp [ports,h,ih,next_extra,next_assoc,Nat.add_assoc,Nat.add_comm 1]

/-- Already visited siblings were normal (or held), and each selected port
was authorized. This concerns only the skipped prefix, not the redex or
the answer the resumed search will return. -/
def Clean (m : Policy) (test : Tree → Bool) : Shell → Tree → Prop
  | .hole,_ => True
  | .underLink h l c r,t => let a := m h (l++c.fill t::r)
    (ports m test a 0 l).found = none ∧ a l.length = true ∧ Clean m test c t

def skipped (m : Policy) (test : Tree → Bool) : Shell → Tree → Nat
  | .hole,_ => 0
  | .underLink h l c r,t => (ports m test (m h (l++c.fill t::r)) 0 l).checks + 1 + skipped m test c t

/-- Resume from the hole. Only if it and the unvisited suffix contain no
redex is the parent itself tested. No test is made on a skipped sibling. -/
def resume (m : Policy) (test : Tree → Bool) : Shell → Tree → Search
  | .hole,t => seek m test t
  | .underLink h l c r,t =>
    let xs := l++c.fill t::r
    next (down l.length (resume m test c t)) (fun _ =>
      next (ports m test (m h xs) (l.length+1) r) (fun _ => atRoot test (.node h xs)))

/-- Both the returned address (including a complete miss) and the precise
number of skipped predicate/port checks agree with an independent restart. -/
theorem resume_exact (m : Policy) (test : Tree → Bool) (c : Shell) (t : Tree) (clean : Clean m test c t) :
    seek m test (c.fill t) = extra (skipped m test c t) (resume m test c t) := by
  induction c with
  | hole => simp [Shell.fill,skipped,resume,extra]
  | underLink h l c r ih =>
    obtain ⟨quiet,open_,inner⟩ := clean
    change (ports m test (m h (l++c.fill t::r)) 0 l).found=none at quiet
    change m h (l++c.fill t::r) l.length=true at open_
    simp only [Shell.fill,seek,skipped,resume]
    rw [ports_append]
    simp only [Nat.zero_add,ports,open_,ite_true,next,quiet] at *
    rw [ih inner]
    cases f : (resume m test c t).found <;>
      cases g : (ports m test (m h (l++c.fill t::r)) (l.length+1) r).found <;>
      simp [down,extra,f,g,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Every successful sibling scan returns a real port in the searched interval. -/
theorem ports_range (m : Policy) (test : Tree → Bool) (allow : Nat → Bool) (i : Nat)
    (xs : List Tree) {p : Path} (hit : (ports m test allow i xs).found=some p) :
    ∃ j tail, p=j::tail ∧ i ≤ j ∧ j < i + xs.length := by
  induction xs generalizing i p with
  | nil => simp [ports] at hit
  | cons t ts ih =>
    have later (h : (ports m test allow (i+1) ts).found=some p) :
        ∃ j tail, p=j::tail ∧ i ≤ j ∧ j < i + (t::ts).length := by
      obtain ⟨j,tail,rfl,lo,hi⟩ := ih _ h
      exact ⟨_,_,rfl,by omega,by simp; omega⟩
    cases a : allow i with
    | false => exact later (by simpa [ports,a,extra] using hit)
    | true =>
      cases f : (seek m test t).found with
      | none => exact later (by simpa [ports,a,extra,next,down,f] using hit)
      | some q =>
        have eq : i::q=p := by simpa [ports,a,extra,next,down,f] using hit
        exact ⟨_,_,eq.symm,le_rfl,by simp⟩

/-- The first address returned by the independent root search certifies the
skipped prefix. Neither an arbitrary address nor mere reachability does. -/
theorem selected_inside (m : Policy) (test : Tree → Bool) (c : Shell) (t : Tree) (p : Path)
    (hit : (seek m test (c.fill t)).found = some (c.path++p)) :
    Clean m test c t ∧ (seek m test t).found = some p := by
  induction c with
  | hole => exact ⟨trivial,hit⟩
  | underLink h l c r ih =>
    let xs := l++c.fill t::r
    let allow := m h xs
    let tail := c.path++p
    have atChild : (ports m test allow 0 xs).found = some (l.length::tail) := by
      change (next (ports m test allow 0 xs) (fun _ => atRoot test (.node h xs))).found =
        some (l.length::tail) at hit
      cases selected : (ports m test allow 0 xs).found with
      | none => cases a : test (.node h xs) <;> simp [next,selected,atRoot,extra,a] at hit
      | some path => simpa [next,selected] using hit
    change (ports m test allow 0 (l++_)).found = _ at atChild
    rw [ports_append] at atChild
    cases pre : (ports m test allow 0 l).found with
    | some path =>
      have wrong : path=l.length::tail := by simpa [next,pre] using atChild
      obtain ⟨j,rest,word,_,lt⟩ := ports_range _ _ _ _ _ pre
      have eq := List.cons.inj (word.symm.trans wrong)
      omega
    | none =>
      have selected : (ports m test allow l.length (c.fill t::r)).found=some (l.length::tail) := by
        simpa [next,pre,extra] using atChild
      have outside : (ports m test allow (l.length+1) r).found ≠ some (l.length::tail) := by
        intro wrong
        obtain ⟨j,_,eq,lo,_⟩ := ports_range _ _ _ _ _ wrong
        have first := (List.cons.inj eq).1; omega
      cases a : allow l.length with
      | false => exact False.elim (outside (by simpa [ports,a,extra] using selected))
      | true =>
        cases f : (seek m test (c.fill t)).found with
        | none => exact False.elim (outside (by simpa [ports,a,next,extra,down,f] using selected))
        | some q =>
          have eq : q=tail := by simpa [ports,a,next,extra,down,f] using selected
          obtain ⟨ok,found⟩ := ih (f.trans (congrArg some eq))
          exact ⟨⟨pre,a,ok⟩,found⟩

theorem clean_of_selected (m : Policy) (test : Tree → Bool) (c : Shell) (t : Tree) (p : Path)
    (hit : (seek m test (c.fill t)).found = some (c.path++p)) : Clean m test c t :=
  (selected_inside m test c t p hit).1

theorem accessible (m : Policy) (test : Tree → Bool) (c : Shell) (t : Tree) (ok : Clean m test c t) :
    probe m (c.fill t) c.path = some t := by
  induction c with
  | hole => rfl
  | underLink h l c r ih =>
    obtain ⟨_,allow,inner⟩ := ok
    change m h (l++c.fill t::r) l.length=true at allow
    simp [Shell.fill,Shell.path,probe,allow,ih inner]

private theorem ports_congr (m : Policy) (test : Tree → Bool) (a b : Nat → Bool)
    (i : Nat) (xs : List Tree) (stable : ∀ j, i ≤ j → j < i + xs.length → a j=b j) :
    ports m test a i xs = ports m test b i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons t ts ih =>
    have yes := stable i le_rfl (by simp)
    have rest := ih (i+1) (fun j lo hi => stable j (by omega) (by simp; omega))
    simp only [ports,yes,rest]

/-- Previously skipped tests remain valid if the parent's permission on
every earlier sibling and the selected port agrees. Later permissions may
change: resume will query them live. The node-test function is unchanged. -/
def PrefixStable (m : Policy) : Shell → Tree → Tree → Prop
  | .hole,_,_ => True
  | .underLink h l c r,t,u =>
    (∀ i ≤ l.length, m h (l++c.fill t::r) i = m h (l++c.fill u::r) i) ∧ PrefixStable m c t u

theorem stable_reuse (m : Policy) (test : Tree → Bool) (c : Shell) (t u : Tree)
    (prior : Clean m test c t) (stable : PrefixStable m c t u) : Clean m test c u := by
  induction c with
  | hole => trivial
  | underLink h l c r ih =>
    obtain ⟨portsAgree,nested⟩ := stable
    obtain ⟨none_,allow,inner⟩ := prior
    have eq := ports_congr m test (m h (l++c.fill t::r)) (m h (l++c.fill u::r)) 0 l (fun i _ hi => portsAgree i (by omega))
    exact ⟨(congrArg Search.found eq).symm.trans none_,(portsAgree _ le_rfl).symm.trans allow,ih inner nested⟩

theorem static_stable (mu : BinString → Nat → Bool) (c : Shell) (t u : Tree) :
    PrefixStable (RulePositions.replacementMap mu) c t u := by
  induction c with
  | hole => trivial
  | underLink _ _ _ _ ih => exact ⟨fun _ _ => rfl,ih⟩

/-- A completed contraction has a resume licence from its actual prior
selection and the policy's locality, not from already knowing its next answer. -/
theorem after_edit (m : Policy) (test : Tree → Bool) (c : Shell) (t u : Tree)
    (before : (seek m test (c.fill t)).found = some c.path) (stable : PrefixStable m c t u) :
    seek m test (c.fill u) = extra (skipped m test c u) (resume m test c u) := by
  exact resume_exact _ _ _ _ (stable_reuse _ _ _ _ _ (clean_of_selected m test c t [] (by simpa using before)) stable)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.EquationRefocus
