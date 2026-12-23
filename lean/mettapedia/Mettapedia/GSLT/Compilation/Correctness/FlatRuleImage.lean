module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedLibrary
public import Mettapedia.GSLT.Compilation.Correctness.FormationLawModels

/-!
# An interpretation can fail at a premise of a premise

The object action taking B to the bag of A and Done can be checked
independently of a judgment block. In Flat the same action has to send
the nullary proof OkB to a proof of ok(Items({A, Done})). Invert the
actual telescope derivation in the pattern model. No interpretation of
the primitive guards can supply its missing child.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FlatRuleImage

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource Judgments Meaning
open Mettapedia.TypeTheory.TelescopeJudgment
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)

def T : TypeExpr := .base "T"
def ds : List Declaration := [⟨"ok",[T],[],.ordinary⟩, ⟨"pair_ok",[T,T],[],.ordinary⟩]
def con (s : String) : Pattern := .apply s []
def pack (a b : Pattern) : Pattern := .apply "Items" [.collection .hashBag [a,b] none]
def fact (s : String) : Inference := ⟨"Ok" ++ s, [], [], ⟨"ok",[con s]⟩⟩
def binary (name : String) (out : Call) : Inference :=
  ⟨name,[("x",T),("y",T)],
    [.call ⟨"ok",[.fvar "x"]⟩,.call ⟨"ok",[.fvar "y"]⟩],out⟩
def pairRule := binary "OkPair" ⟨"ok",[pack (.fvar "x") (.fvar "y")]⟩
def bothRule := binary "Both" ⟨"pair_ok",[.fvar "x",.fvar "y"]⟩
def rules := [fact "A", fact "B", fact "Unit", pairRule, bothRule]

def fits (s : ModuleGrammar.Proofs.Assembly) : Bool :=
  decide (FormationLaws.declarations s = ds ∧ s.inferences = rules)

variable (g : FormationLaws.Patterns.Guards)

abbrev M := FormationLaws.Patterns.model g
def ok (v : Pattern) : Judgment (M g) ds := (⟨0,by decide⟩,[v])

abbrev Proof (v : Pattern) : Type :=
  Derivation ((signature (M g) ds rules).signature weakening.wk)
    ⟨(0 : ℕ), [], ok g v⟩

private theorem read_fact (a : Assign Pattern) (x : String)
    (legal : FormationLaws.Patterns.build x [] = some (con x)) :
    readCall (M g) ds [] a (fact x).conclusion = some (ok g (con x)) := by
  simp [readCall, fact, ds, declIndex, places, readArgs, M, FormationLaws.Patterns.model,
    FormationLaws.Patterns.read, con, ok]
  change ((FormationLaws.Patterns.build x []).bind fun t => some (0, [t])) = _
  rw [legal]
  rfl

private theorem read_pair (a : Assign Pattern) :
    readCall (M g) ds [] a pairRule.conclusion =
      ((FormationLaws.Patterns.use 0 a "x").bind fun x =>
        ((FormationLaws.Patterns.use 0 a "y").map fun y => ok g (pack x y))) := by
  simp [readCall, pairRule, binary, ds, declIndex, places, readArgs, M,
    FormationLaws.Patterns.model, FormationLaws.Patterns.read, pack, ok]
  change ((FormationLaws.Patterns.term 0 a (pack (.fvar "x") (.fvar "y"))).bind fun t =>
    some (0, [t])) = _
  simp only [pack, FormationLaws.Patterns.term, FormationLaws.Patterns.terms]
  cases FormationLaws.Patterns.use 0 a "x" <;> cases FormationLaws.Patterns.use 0 a "y" <;> rfl

private theorem from_pair {v : Pattern} (i : Instance (M g) ds pairRule (ok g v)) :
    ∃ x y, FormationLaws.Patterns.use 0 i.assign "x" = some x ∧
      FormationLaws.Patterns.use 0 i.assign "y" = some y ∧ pack x y = v := by
  have h := i.concl
  rw [read_pair g i.assign] at h
  obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y,hy,eq⟩ := Option.map_eq_some_iff.mp rest
  exact ⟨x,y,hx,hy,List.cons.inj (congrArg Prod.snd eq) |>.1⟩

theorem okA : Nonempty (Proof g (con "A")) := by
  let inst : Instance (M g) ds (fact "A") (ok g (con "A")) :=
    ⟨fun _ => none, read_fact g _ _ rfl, fun _ h => (List.not_mem_nil h).elim,
     fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  exact ⟨.node (.inr ⟨⟨0,by decide⟩,inst⟩) (fun s => Fin.elim0 s)⟩

private theorem read_input (a : Assign Pattern) (x : String) :
    readCall (M g) ds [] a ⟨"ok",[.fvar x]⟩ =
      (FormationLaws.Patterns.use 0 a x).map (ok g) := by
  simp [readCall, ds, declIndex, places, readArgs, M,
    FormationLaws.Patterns.model, FormationLaws.Patterns.read]
  change ((FormationLaws.Patterns.use 0 a x).bind fun t => some (0, [t])) = _
  cases FormationLaws.Patterns.use 0 a x <;> rfl

private theorem fact_concl {v : Pattern} {x : String}
    (i : Instance (M g) ds (fact x) (ok g v))
    (legal : FormationLaws.Patterns.build x [] = some (con x)) : v = con x := by
  have eq := Option.some.inj (i.concl.symm.trans (read_fact g i.assign x legal))
  exact (List.cons.inj (congrArg Prod.snd eq)).1

private theorem both_not_ok {v : Pattern} (i : Instance (M g) ds bothRule (ok g v)) : False := by
  have h := i.concl
  unfold readCall at h
  obtain ⟨d,hd,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vs,_,eq⟩ := Option.map_eq_some_iff.mp rest
  have ne : declIndex ds bothRule.conclusion.head ≠ some (ok g v).1 := by
    change declIndex ds "pair_ok" ≠ some ⟨0, by decide⟩
    decide +kernel
  exact ne (hd.trans (congrArg (fun z => some z.1) eq))

theorem invert {v : Pattern} (d : Proof g v) :
    v = con "A" ∨ v = con "B" ∨ v = con "Unit" ∨
    ∃ x y, v = pack x y ∧ Nonempty (Proof g x) ∧ Nonempty (Proof g y) := by
  match d with
  | .node r kids =>
    rcases r with hyp | ⟨⟨o, ho⟩, i⟩
    · nomatch hyp
    · match o, ho, i, kids with
      | 0, _, i, _ => exact .inl (fact_concl g (x := "A") i rfl)
      | 1, _, i, _ => exact .inr (.inl (fact_concl g (x := "B") i rfl))
      | 2, _, i, _ => exact .inr (.inr (.inl (fact_concl g (x := "Unit") i rfl)))
      | 3, ho, i, kids =>
        obtain ⟨x,y,hx,hy,e⟩ := from_pair g i
        refine .inr (.inr (.inr ⟨x,y,e.symm,⟨?_⟩,⟨?_⟩⟩))
        · have first : (signature (M g) ds rules).premise (Γ := (0 : ℕ))
              (o := ⟨3,ho⟩) i ⟨0,by change 0 < 2; decide⟩ = ok g x := by
            apply Option.some.inj
            refine (Option.some_get _).trans ?_
            exact (read_input g i.assign "x").trans (by rw [hx]; rfl)
          have child := kids ⟨0,by change 0 < 2; decide⟩
          unfold Proof
          rw [← first]
          exact child
        · have last : (signature (M g) ds rules).premise (Γ := (0 : ℕ))
              (o := ⟨3,ho⟩) i ⟨1,by change 1 < 2; decide⟩ = ok g y := by
            apply Option.some.inj
            refine (Option.some_get _).trans ?_
            exact (read_input g i.assign "y").trans (by rw [hy]; rfl)
          have child := kids ⟨1,by change 1 < 2; decide⟩
          unfold Proof
          rw [← last]
          exact child
      | 4, _, i, _ => exact (both_not_ok g i).elim
      | _ + 5, h, _, _ => exact absurd h (by simp [rules])

theorem no_done : IsEmpty (Proof g (con "Done")) := by
  refine ⟨fun d => ?_⟩
  rcases invert g d with e | e | e | ⟨x,y,e,_⟩ <;> simp [con,pack] at e

theorem no_expansion (x : Pattern) : IsEmpty (Proof g (pack x (con "Done"))) := by
  refine ⟨fun d => ?_⟩
  rcases invert g d with e | e | e | ⟨a,b,e,_,⟨db⟩⟩
  · simp [con,pack] at e
  · simp [con,pack] at e
  · simp [con,pack] at e
  · simp [pack] at e
    obtain ⟨rfl,rfl⟩ := e
    exact (no_done g).false db

theorem okB : Nonempty (Proof g (con "B")) := by
  let inst : Instance (M g) ds (fact "B") (ok g (con "B")) :=
    ⟨fun _ => none, read_fact g _ _ rfl, fun _ h => (List.not_mem_nil h).elim,
     fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  exact ⟨.node (.inr ⟨⟨1,by decide⟩,inst⟩) (fun s => Fin.elim0 s)⟩

/-- Keep the source declarations as data. The numerical head is the first
declared judgment, checked to be ok by fits. -/
def Proves (headers : List Declaration) (rows : List Inference) (v : Pattern) : Prop :=
  ∃ h : 0 < headers.length, Nonempty
    (Derivation ((signature (M g) headers rows).signature weakening.wk)
      ⟨(0 : ℕ), [], (⟨0,h⟩,[v])⟩)

theorem proves_iff (v : Pattern) : Proves g ds rules v ↔ Nonempty (Proof g v) :=
  ⟨fun ⟨_,d⟩ => d, fun d => ⟨by decide,d⟩⟩

/-- In every matching assembly the identification meets this judgment
obligation, whereas expansion would need a proof of ok(Done). -/
theorem obstruction (s : ModuleGrammar.Proofs.Assembly) (checked : fits s = true) :
    let proves := Proves g (FormationLaws.declarations s) s.inferences
    proves (con "B") ∧ proves (con "A") ∧ ¬ proves (pack (con "A") (con "Done")) := by
  obtain ⟨hd,hr⟩ := of_decide_eq_true checked
  dsimp only
  rw [hd,hr,proves_iff,proves_iff,proves_iff]
  exact ⟨okB g, okA g, fun ⟨p⟩ => (no_expansion g _).false p⟩

#print axioms invert
#print axioms obstruction

end Mettapedia.GSLT.Compilation.Correctness.FlatRuleImage
