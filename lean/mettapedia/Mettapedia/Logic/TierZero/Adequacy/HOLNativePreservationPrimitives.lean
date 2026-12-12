module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceRefinement
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservationCache

/-! # Append traces for the actual native HOL primitive constructors -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservation
open HOLNativeTermGraph HOLNativeInference

theorem intern_abstract (ok : HOLNativeTermGraph.abstract g name ty body = some (h,i)) : Interns g h := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,_,last⟩ := Option.bind_eq_some_iff.mp rest
  exact v.interned.trans (intern_lambdaCode last)

private theorem rewrittenNode (ok : rewriteNode source old typeId es ids i row = some (h,j)) :
    Interns old h := by
  obtain ⟨k,ty,sz⟩ := row
  cases k with
  | free name dom =>
    obtain ⟨t,_,tail⟩ := Option.bind_eq_some_iff.mp ok
    cases found : firstTerm source es name dom with
    | some v =>
      have eq : (old,v) = (h,j) := by simpa [found] using tail
      cases eq; exact .refl
    | none =>
      by_cases same : t = dom
      · have eq : (old,i) = (h,j) := by simpa [found,same] using tail
        cases eq; exact .refl
      · exact intern_mkFree (by simpa [found,same] using tail : mkFree old name t = some (h,j))
  | const c dom =>
    obtain ⟨t,_,tail⟩ := Option.bind_eq_some_iff.mp ok
    by_cases same : t = dom
    · have eq : (old,i) = (h,j) := by simpa [same] using tail
      cases eq; exact .refl
    · exact intern_mkConst (by simpa [same] using tail : mkConst old c t = some (h,j))
  | bound pos dom =>
    obtain ⟨t,_,tail⟩ := Option.bind_eq_some_iff.mp ok
    by_cases same : t = dom
    · have eq : (old,i) = (h,j) := by simpa [same] using tail
      cases eq; exact .refl
    · have eq : putNode old ⟨.bound pos t,t,pos+1⟩ = (h,j) := by simpa [same] using tail
      have growth := Interns.termRow (Interns.refl (start := old)) (⟨.bound pos t,t,pos+1⟩ : TermNode)
      simpa [eq] using growth
  | app f x =>
    obtain ⟨a,_,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,_,tail⟩ := Option.bind_eq_some_iff.mp tail
    by_cases same : f = a ∧ x = b
    · have eq : (old,i) = (h,j) := by simpa [same] using tail
      cases eq; exact .refl
    · exact intern_appCode (by simpa [same] using tail : appCode old a b = some (h,j))
  | lam d b =>
    obtain ⟨t,_,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b',_,tail⟩ := Option.bind_eq_some_iff.mp tail
    by_cases same : t = d ∧ b' = b
    · have eq : (old,i) = (h,j) := by simpa [same] using tail
      cases eq; exact .refl
    · exact intern_lambdaCode (by simpa [same] using tail : lambdaCode old t b' = some (h,j))

private theorem rewritten (ok : rewriteTerms source initial typeId es live = some (h,output)) :
    Interns initial h := by
  apply rewriteTerms_induct (fun _ g _ => Interns initial g) .refl _ ok
  intro i g ids row next ids' _ grows done
  simp only [rewriteRow] at done
  split at done
  · have eq := Option.some.inj done
    cases eq; exact grows
  · obtain ⟨⟨graph,r⟩,built,ret⟩ := Option.bind_eq_some_iff.mp done
    cases Option.some.inj ret
    exact grows.trans (rewrittenNode built)

theorem intern_substitute {types : Bool} (ok : substitute types g es roots = some (out,rs)) :
    Interns g out := by
  cases types with
  | false =>
    change substituteTerms g es roots = some (out,rs) at ok
    obtain ⟨_,_,guard2⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp guard2
    by_cases empty : es = []
    · subst es; have eq : (g,roots) = (out,rs) := by simpa using rest
      cases eq; exact .refl
    · simp only [List.isEmpty_eq_false_iff.mpr empty,Bool.false_eq_true,↓reduceIte] at rest
      obtain ⟨mask,_,tail⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨graph,ids⟩,built,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨result,_,done⟩ := Option.bind_eq_some_iff.mp tail
      cases Option.some.inj done
      exact rewritten built
  | true =>
    change TypeInstantiation.substituteTypes g es roots = some (out,rs) at ok
    obtain ⟨_,_,guard2⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp guard2
    by_cases empty : es = []
    · subst es; have eq : (g,roots) = (out,rs) := by simpa using rest
      cases eq; exact .refl
    · simp only [List.isEmpty_eq_false_iff.mpr empty,Bool.false_eq_true,↓reduceIte] at rest
      obtain ⟨mask,_,tail⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨selected,_,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨memo,_,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨⟨graph,ids⟩,built,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨results,_,done⟩ := Option.bind_eq_some_iff.mp tail
      cases Option.some.inj done
      exact memo.interned.trans (rewritten built)

private theorem instantiated_interns {p : Parts} (ok : (do
    let (h,ps) ← substitute types g es (p.conclusion :: p.hypotheses)
    let c :: hs := ps | none
    return (h, (⟨hs,c,p.grants⟩ : Parts))) = some (out,q)) : Interns g out := by
  obtain ⟨⟨h,ps⟩,sub,done⟩ := Option.bind_eq_some_iff.mp ok
  cases ps <;> try contradiction
  cases Option.some.inj done; exact intern_substitute sub

/-- Only MK_COMB and ABS have additional stage obligations in the source
refinement; every other instruction certifies its input and final banks. -/
def Simple : Primitive → Prop
  | .mkComb | .abs .. => False
  | _ => True

theorem simpleStage (single : Simple op) (s : Stage g op ps h) : h = g := by
  cases s <;> simp_all [Simple]

theorem simpleGrowth (single : Simple op)
    (ok : fireWith graphBinding grants g op ps = some (out,q)) : Interns g out := by
  cases op with
  | mkComb | abs => contradiction
  | refl i =>
    cases ps <;> try contradiction
    obtain ⟨⟨h,j⟩,built,rest⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj rest; exact intern_mkEq built
  | assume i =>
    cases ps <;> try contradiction
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj rest; exact .refl
  | «axiom» i =>
    cases ps <;> try contradiction
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj rest; exact .refl
  | beta i =>
    cases ps <;> try contradiction
    obtain ⟨⟨h,red,body⟩,got,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨a,b⟩,_,eq⟩ := Option.bind_eq_some_iff.mp got
    cases Option.some.inj eq
    obtain ⟨⟨outG,j⟩,built,ret⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj ret; exact intern_mkEq built
  | inst es | instType es =>
    cases ps <;> try contradiction
    rename_i input rest
    cases rest <;> try contradiction
    first | exact instantiated_interns (types := false) (p := input) ok | exact instantiated_interns (types := true) (p := input) ok
  | trans | eqMp | deductAntisym =>
    cases ps <;> try contradiction
    rename_i l rest
    cases rest <;> try contradiction
    rename_i r more
    cases more <;> try contradiction
    first
      | obtain ⟨⟨a,b⟩,_,x⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨⟨c,d⟩,_,x⟩ := Option.bind_eq_some_iff.mp x
        obtain ⟨_,_,x⟩ := Option.bind_eq_some_iff.mp x
        obtain ⟨⟨h,id⟩,built,ret⟩ := Option.bind_eq_some_iff.mp x
        cases Option.some.inj ret; exact intern_mkEq built
      | obtain ⟨⟨a,b⟩,_,x⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨_,_,x⟩ := Option.bind_eq_some_iff.mp x
        cases Option.some.inj x; exact Interns.refl
      | obtain ⟨⟨h,id⟩,built,ret⟩ := Option.bind_eq_some_iff.mp ok
        cases Option.some.inj ret; exact intern_mkEq built

theorem fire_interns (issued : fireWith graphBinding grants g op ps = some (out,q)) : Interns g out := by
  cases op <;> try exact simpleGrowth (by trivial) issued
  case abs =>
    cases ps <;> try contradiction
    rename_i input rest
    cases rest <;> try contradiction
    obtain ⟨_,_,p1⟩ := Option.bind_eq_some_iff.mp issued
    obtain ⟨⟨_,_⟩,_,p2⟩ := Option.bind_eq_some_iff.mp p1
    obtain ⟨⟨_,_⟩,l,p3⟩ := Option.bind_eq_some_iff.mp p2
    obtain ⟨⟨_,_⟩,r,p4⟩ := Option.bind_eq_some_iff.mp p3
    obtain ⟨⟨_,_⟩,eq,p5⟩ := Option.bind_eq_some_iff.mp p4
    cases Option.some.inj p5
    exact ((intern_abstract l).trans (intern_abstract r)).trans (intern_mkEq eq)
  case mkComb =>
    cases ps <;> try contradiction
    rename_i input rest
    cases rest <;> try contradiction
    rename_i arg more
    cases more <;> try contradiction
    obtain ⟨⟨_,_⟩,_,p1⟩ := Option.bind_eq_some_iff.mp issued
    obtain ⟨⟨_,_⟩,_,p2⟩ := Option.bind_eq_some_iff.mp p1
    obtain ⟨⟨_,_⟩,l,p3⟩ := Option.bind_eq_some_iff.mp p2
    obtain ⟨⟨_,_⟩,r,p4⟩ := Option.bind_eq_some_iff.mp p3
    obtain ⟨⟨_,_⟩,eq,p5⟩ := Option.bind_eq_some_iff.mp p4
    cases Option.some.inj p5
    exact ((intern_mkApp l).trans (intern_mkApp r)).trans (intern_mkEq eq)

theorem fire_typeKeys (clean : Canonical g) (keys : checkTypeKeys g = true)
    (issued : fireWith graphBinding grants g op ps = some (out,q)) : checkTypeKeys out = true :=
  (fire_interns issued).typeKeys clean keys

end Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservation
