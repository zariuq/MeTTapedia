module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RulePositions
public import Mettapedia.Computability.RegularLanguages.Regex
public import Mettapedia.Computability.RegularLanguages.Search

/-! # Regular queries at occurrences
A path letter is the constructor and the port, not just the value reached
there. The least consequence relation below has a base clause and a linear
recursive clause. Symbol capture is a separate word operation on a leaf
which the host actually classifies as a symbol. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RegularParts
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open KolmogorovComplexity (BinString)
open Mettapedia.Computability.RegularLanguages
open RulePositions
abbrev Letter := BinString × Nat

def trace (m : Policy) (t : Tree) : Path → Option (List Letter × Tree)
  | [] => some ([],t)
  | i::p => match t with
    | .leaf _ => none
    | .node tag xs => if m tag xs i then do
        let child ← xs[i]?
        let (w,v) ← trace m child p
        return ((tag,i)::w,v)
      else none

theorem trace_probe (m : Policy) (s : Tree) (p : Path) :
    (trace m s p).map Prod.snd = probe m s p := by
  induction p generalizing s with
  | nil => rfl
  | cons i p ih =>
    cases s with
    | leaf => rfl
    | node tag xs =>
      cases ok : m tag xs i <;> cases hit : xs[i]? <;> simp [trace,probe,ok,hit]
      rw [← ih]; cases trace m _ p <;> rfl

inductive Hit (m : Policy) : Regex Letter → Tree → Path → Tree → Prop where
  | here : r.matchEpsilon = true → Hit m r t [] t
  | down : m tag xs i = true → xs[i]? = some child →
      Hit m (derivative (tag,i) r) child p v → Hit m r (.node tag xs) (i::p) v

def Closed (m : Policy) (facts : Regex Letter → Tree → Path → Tree → Prop) : Prop :=
  (∀ r t, r.matchEpsilon = true → facts r t [] t) ∧
  ∀ r tag xs i child p v, m tag xs i = true → xs[i]? = some child →
    facts (derivative (tag,i) r) child p v → facts r (.node tag xs) (i::p) v

theorem least (m : Policy) (r : Regex Letter) (t : Tree) (p : Path) (v : Tree) :
    Hit m r t p v ↔ ∀ facts, Closed m facts → facts r t p v := by
  constructor
  · intro hit facts cl
    induction hit with
    | here h => exact cl.1 _ _ h
    | down ok get _ ih => exact cl.2 _ _ _ _ _ _ _ ok get ih
  · intro h; exact h (Hit m) ⟨fun _ _ => .here,fun _ _ _ _ _ _ _ => .down⟩

theorem trace_exact (m : Policy) (r : Regex Letter) (t : Tree) (p : Path) (v : Tree) :
    Hit m r t p v ↔ ∃ w, trace m t p = some (w,v) ∧ w ∈ language r := by
  induction p generalizing r t with
  | nil =>
    constructor
    · intro h; cases h with | here yes => exact ⟨[],rfl,(nullable_correct ..).mp yes⟩
    · rintro ⟨w,eq,mem⟩; cases eq; exact .here ((nullable_correct ..).mpr mem)
  | cons i p ih =>
    constructor
    · intro h
      cases h with
      | down ok get sub =>
        rename_i tag xs child
        obtain ⟨w,found,belongs⟩ := (ih ..).mp sub
        exact ⟨(tag,i)::w,by simp [trace,ok,get,found],by simpa [derivative_language] using belongs⟩
    · rintro ⟨w,hit,mem⟩
      cases t with
      | leaf => cases hit
      | node tag xs =>
        cases ok : m tag xs i <;> cases get : xs[i]? <;> simp [trace,ok,get] at hit
        rename_i child
        cases seen : trace m child p with
        | none => simp [seen] at hit
        | some z =>
          rcases z with ⟨tail,a⟩
          simp [seen] at hit; obtain ⟨rfl,rfl⟩ := hit
          exact .down ok get ((ih ..).mpr ⟨tail,seen,by simpa [derivative_language] using mem⟩)

def find (m : Policy) (r : Regex Letter) (t : Tree) : Finset Path :=
  (addresses m t).filter fun p => (trace m t p).any (fun hit => fullMatch r hit.1)

theorem find_exact (m : Policy) (r : Regex Letter) (t : Tree) (p : Path) :
    p ∈ find m r t ↔ ∃ v, Hit m r t p v := by
  simp only [find,Finset.mem_filter,address_exact]
  rw [← trace_probe]
  simp_rw [trace_exact]
  cases hit : trace m t p with
  | none => simp
  | some z => rcases z with ⟨w,v⟩; simp [fullMatch_correct]

/-- Every admissible span, not an implicit first/longest submatch policy.
Captures at different paths stay distinct even if their text is identical. -/
structure Group where
  before : Regex Char
  group : Regex Char
  after : Regex Char

def Group.spans (g : Group) (word : List Char) : Finset (Nat × Nat) :=
  ((Finset.range (word.length+1)).product (Finset.range (word.length+1))).filter fun (i,n) =>
    i+n ≤ word.length ∧ fullMatch g.before (word.take i) = true ∧
      fullMatch g.group ((word.drop i).take n) = true ∧ fullMatch g.after (word.drop (i+n)) = true

theorem Group.span_exact (g : Group) (xs : List Char) (i n : Nat) :
    (i,n) ∈ g.spans xs ↔ ∃ l mid r, xs = l ++ mid ++ r ∧ l.length = i ∧ mid.length = n ∧
      l ∈ language g.before ∧ mid ∈ language g.group ∧ r ∈ language g.after := by
  simp only [Group.spans,Finset.mem_filter,fullMatch_correct]
  constructor
  · rintro ⟨_,bound,a,b,c⟩
    refine ⟨xs.take i,(xs.drop i).take n,xs.drop (i+n),?_,?_,?_,a,b,c⟩
    · rw [List.append_assoc,← List.drop_drop,List.take_append_drop,List.take_append_drop]
    · simp [Nat.min_eq_left (show i ≤ xs.length by omega)]
    · simp [Nat.min_eq_left (show n ≤ xs.length-i by omega)]
  · rintro ⟨l,mid,r,rfl,rfl,rfl,a,b,c⟩
    simp [List.append_assoc,a,b,c]; omega

def captures (m : Policy) (route : Regex Letter) (symbol? : BinString → Option (List Char))
    (g : Group) (t : Tree) : Finset (Path × (Nat × Nat)) :=
  (find m route t).biUnion fun p => match probe m t p with
    | some (.leaf bs) => ((symbol? bs).map g.spans).getD ∅ |>.image (p,·)
    | _ => ∅

theorem captures_exact (m : Policy) (route : Regex Letter) (symbol? : BinString → Option (List Char))
    (g : Group) (t : Tree) (p : Path) (i n : Nat) :
    (p,i,n) ∈ captures m route symbol? g t ↔
      ∃ bs word, Hit m route t p (.leaf bs) ∧ symbol? bs = some word ∧ (i,n) ∈ g.spans word := by
  have one (q : Path) (v : Tree) (h : Hit m route t q v) : probe m t q = some v := by
    obtain ⟨_,hit,_⟩ := (trace_exact ..).mp h
    simp [← trace_probe,hit]
  constructor
  · intro hit
    obtain ⟨q,mem,sub⟩ := Finset.mem_biUnion.mp hit
    obtain ⟨v,h⟩ := (find_exact ..).mp mem
    rw [one q v h] at sub
    cases v with
    | node => simp at sub
    | leaf bs =>
      cases word : symbol? bs with
      | none => simp [word] at sub
      | some w =>
        simp [word] at sub
        obtain ⟨atSpan,rfl⟩ := sub
        exact ⟨bs,w,h,word,atSpan⟩
  · rintro ⟨bs,w,h,word,span⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨p,(find_exact ..).mpr ⟨_,h⟩,by simp [one p _ h,word,span]⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RegularParts
