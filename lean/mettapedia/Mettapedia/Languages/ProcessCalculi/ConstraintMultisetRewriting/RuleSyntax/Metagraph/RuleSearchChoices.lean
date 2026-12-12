module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundLiveDispatcher

/-! # The finite choices for addressed ground-rule search
Products are bags of ordered selections: equal-valued input occurrences
are never deduplicated. A capture enumerates its regex's actual spans.
In-place replacements have determined addresses; fresh roots alone use
the explicitly supplied finite set of output identities. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleSearch
open RuleDomains RulePositions RuleDomains.ClosedValues
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

def choices (pick : A → Multiset B) : List A → Multiset (List B)
  | [] => {[]}
  | x::xs => (pick x).bind fun b => (choices pick xs).map (b::·)

theorem choices_exact (pick : A → Multiset B) (xs : List A) (ys : List B) :
    ys ∈ choices pick xs ↔ List.Forall₂ (fun a b => b ∈ pick a) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [choices]
  | cons x xs ih =>
    cases ys with
    | nil => simp [choices]
    | cons y ys =>
      simp only [choices,Multiset.mem_bind,Multiset.mem_map,List.forall₂_cons]
      constructor
      · rintro ⟨b,hb,r,hr,eq⟩; cases eq; exact ⟨hb,(ih _).mp hr⟩
      · rintro ⟨hy,tail⟩; exact ⟨y,hy,ys,(ih _).mpr tail,rfl⟩

variable {O : Type} [DecidableEq O]
def spans (codec : SymbolCodec) (g : RegularParts.Group) (word : List Char) : Multiset Captured :=
  (g.spans word).val.map fun (i,n) => ⟨i,n,.leaf (codec.literal ((word.drop i).take n))⟩

theorem spans_exact (codec : SymbolCodec) (g : RegularParts.Group) (word : List Char) (v : Captured) :
    v ∈ spans codec g word ↔ (v.start,v.length) ∈ g.spans word ∧
      v.value = .leaf (codec.literal ((word.drop v.start).take v.length)) := by
  constructor
  · intro h; obtain ⟨⟨i,n⟩,inside,rfl⟩ := Multiset.mem_map.mp h; exact ⟨inside,rfl⟩
  · rintro ⟨inside,eq⟩; obtain ⟨i,n,t⟩ := v; change t = Tree.leaf (codec.literal ((word.drop i).take n)) at eq; subst t
    exact Multiset.mem_map.mpr ⟨(i,n),inside,rfl⟩

def captures (m : Policy) (sym : Option SymbolCodec) (s : State T O) (sel : Selection (Slot O)) (k : Capture) : Multiset Captured :=
  match sym,k.input.slot sel with
  | some codec,some (.site (o,p)) =>
    if o ∈ s.present then
      match probe m (s.label o) p with
      | some (.leaf bs) => match codec.spell bs with
        | some word => spans codec k.group word | none => 0
      | _ => 0
    else 0
  | _,_ => 0

theorem captures_exact (m : Policy) (sym : Option SymbolCodec) (s : State T O) (sel : Selection (Slot O))
    (k : Capture) (v : Captured) :
    v ∈ captures m sym s sel k ↔ RuleRouteAdmission.matchesCapture m sym s sel k v := by
  cases sym with
  | none => simp [captures,RuleRouteAdmission.matchesCapture]
  | some codec =>
    cases h : k.input.slot sel with
    | none => simp [captures,RuleRouteAdmission.matchesCapture,h]
    | some slot => cases slot with
      | output _ => simp [captures,RuleRouteAdmission.matchesCapture,h]
      | site addr =>
        obtain ⟨o,p⟩ := addr
        by_cases inside : o ∈ s.present
        · cases pr : probe m (s.label o) p with
          | none => simp [captures,RuleRouteAdmission.matchesCapture,h,inside,pr]
          | some term => cases term with
            | node _ _ => simp [captures,RuleRouteAdmission.matchesCapture,h,inside,pr]
            | leaf bs => cases sp : codec.spell bs <;> simp [captures,RuleRouteAdmission.matchesCapture,h,inside,pr,sp,spans_exact]
        · simp [captures,RuleRouteAdmission.matchesCapture,h,inside]

def sitesFor (fresh : Finset O) (takes : List (Slot O)) : Placement → Multiset (Slot O)
  | .fresh => fresh.val.map fun o => .site (o,[])
  | .atTake i => match takes[i]? with | some (.site a) => {.output a} | _ => 0

def Within (fresh : Finset O) (outs : List (Slot O)) := ∀ o, Slot.site (o,[]) ∈ outs → o ∈ fresh

omit [DecidableEq O] in
private theorem within_cons (fresh : Finset O) (x : Slot O) (xs : List (Slot O)) :
    Within fresh (x::xs) ↔ (∀ o, x = .site (o,[]) → o ∈ fresh) ∧ Within fresh xs := by
  constructor
  · intro h; exact ⟨fun o e => h o (e ▸ .head _),fun o m => h o (.tail _ m)⟩
  · rintro ⟨head,tail⟩ o m; rcases List.mem_cons.mp m with e|h; exact head o e.symm; exact tail o h

theorem placements_exact (fresh : Finset O) (takes : List (Slot O)) (pl : List Placement) (out : List (Slot O)) :
    out ∈ choices (sitesFor fresh takes) pl ↔ placed takes pl out = true ∧ Within fresh out := by
  rw [choices_exact]
  induction pl generalizing out with
  | nil => cases out <;> simp [placed,Within]
  | cons p ps ih =>
    cases out with
    | nil => cases p <;> simp [placed]
    | cons x xs =>
      rw [List.forall₂_cons,ih,within_cons]
      cases p with
      | fresh => cases x with
        | output a => simp [sitesFor,placed]
        | site a => rcases a with ⟨o,path⟩; cases path <;> simp [sitesFor,placed]; tauto
      | atTake i =>
        cases x with
        | site a =>
          cases h : takes[i]? with
          | none => rcases a with ⟨o,p⟩; cases p <;> simp [placed,sitesFor,h]
          | some z => rcases a with ⟨o,p⟩; cases p <;> cases z <;> simp [placed,sitesFor,h]
        | output a =>
          cases h : takes[i]? with
          | none => simp [placed,sitesFor,h]
          | some z => cases z <;> simp [placed,sitesFor,h]; tauto

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleSearch
