import Mettapedia.GSLT.Compilation.Correctness.FlatCertified
import Mettapedia.GSLT.Compilation.Correctness.CertifiedSites

/-!
# An executable provider for the two judgments of Frames

The two judgments are tested at supplied arguments. Each returned tuple
has a derivation in the selected pattern model. Inversion also gives the
converse for this query mode. The inductive tree for ok uses precisely
the binary constructor spelling of the selected inference OkPair.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FlatRuleImage.Provider

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource Judgments Meaning
open Mettapedia.TypeTheory.TelescopeJudgment
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)
open FormationLaws.Patterns (Guards use)
open CertifiedStages CertifiedStages.Partitions

variable (g : Guards)

def pair (x y : Pattern) : Judgment (M g) ds := (⟨1,by decide⟩,[x,y])

abbrev Both (x y : Pattern) : Type :=
  Derivation ((signature (M g) ds rules).signature weakening.wk)
    ⟨(0 : ℕ), [], pair g x y⟩

def bind (x y : Pattern) : Assign Pattern := fun s =>
  if s = "x" then some (0,x) else if s = "y" then some (0,y) else none

theorem take_x (x y : Pattern) : use 0 (bind x y) "x" = some x :=
  congrArg some (FormationLaws.Patterns.ren_id x)

theorem take_y (x y : Pattern) : use 0 (bind x y) "y" = some y :=
  congrArg some (FormationLaws.Patterns.ren_id y)

theorem input (a : Assign Pattern) (x : String) :
    readCall (M g) ds [] a ⟨"ok",[.fvar x]⟩ = (use 0 a x).map (ok g) := by
  simp [readCall,ds,declIndex,places,readArgs,M,FormationLaws.Patterns.model,FormationLaws.Patterns.read]
  change ((use 0 a x).bind fun t => some (0, [t])) = _
  cases use 0 a x <;> rfl

theorem readBoth (a : Assign Pattern) :
    readCall (M g) ds [] a bothRule.conclusion =
      ((use 0 a "x").bind fun x => (use 0 a "y").map fun y => pair g x y) := by
  simp [readCall,bothRule,binary,ds,declIndex,places,readArgs,M,FormationLaws.Patterns.model,
    FormationLaws.Patterns.read,pair]
  change ((use 0 a "x").bind fun u => (use 0 a "y").bind fun v => some (1,[u,v])) = _
  cases use 0 a "x" <;> cases use 0 a "y" <;> rfl

theorem readPack (a : Assign Pattern) :
    readCall (M g) ds [] a pairRule.conclusion =
      ((use 0 a "x").bind fun x => (use 0 a "y").map fun y => ok g (pack x y)) := by
  simp [readCall,pairRule,binary,ds,declIndex,places,readArgs,M,FormationLaws.Patterns.model,
    FormationLaws.Patterns.read,pack,ok]
  change ((FormationLaws.Patterns.term 0 a (pack (.fvar "x") (.fvar "y"))).bind fun t =>
    some (0, [t])) = _
  simp only [pack, FormationLaws.Patterns.term, FormationLaws.Patterns.terms]
  cases use 0 a "x" <;> cases use 0 a "y" <;> rfl

def instanceAt (x y : Pattern) (label : String) (out : Call) (target : Judgment (M g) ds)
    (concl : readCall (M g) ds [] (bind x y) out = some target) :
    Instance (M g) ds (binary label out) target where
  assign := bind x y
  concl := concl
  premises := by
    intro l h
    change l ∈ [Leaf.mk [] [] ⟨"ok",[.fvar "x"]⟩,Leaf.mk [] [] ⟨"ok",[.fvar "y"]⟩] at h
    rcases List.mem_cons.mp h with rfl | h
    · change (readCall (M g) ds [] (bind x y) ⟨"ok",[.fvar "x"]⟩).isSome
      rw [input,take_x]
      rfl
    · obtain rfl := List.mem_singleton.mp h
      change (readCall (M g) ds [] (bind x y) ⟨"ok",[.fvar "y"]⟩).isSome
      rw [input,take_y]
      rfl
  facts := by
    intro l h
    change l ∈ [Leaf.mk [] [] ⟨"ok",[.fvar "x"]⟩,Leaf.mk [] [] ⟨"ok",[.fvar "y"]⟩] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> rfl
  conditions := by intro c h; exact (List.not_mem_nil h).elim

theorem okUnit : Nonempty (Proof g (con "Unit")) := by
  let inst : Instance (M g) ds (fact "Unit") (ok g (con "Unit")) :=
    ⟨fun _ => none,rfl,fun _ h => (List.not_mem_nil h).elim,
     fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  exact ⟨.node (.inr ⟨⟨2,by decide⟩,inst⟩) (fun s => Fin.elim0 s)⟩

theorem introduce (x y : Pattern) (hx : Nonempty (Proof g x)) (hy : Nonempty (Proof g y)) :
    Nonempty (Both g x y) ∧ Nonempty (Proof g (pack x y)) := by
  obtain ⟨dx⟩ := hx
  obtain ⟨dy⟩ := hy
  constructor
  · have c := readBoth g (bind x y)
    rw [take_x,take_y] at c
    let i := instanceAt g x y "Both" bothRule.conclusion (pair g x y) c
    refine ⟨.node (.inr ⟨⟨4,by decide⟩,i⟩) ?_⟩
    rintro ⟨k,hk⟩
    change k < 2 at hk
    match k, hk with
    | 0, _ =>
      have e : (signature (M g) ds rules).premise (Γ := (0 : ℕ))
          (o := ⟨4,by decide⟩) i ⟨0,by decide⟩ = ok g x := by
        apply Option.some.inj
        simp only [signature]
        exact (input g (bind x y) "x").trans (by rw [take_x]; rfl)
      unfold Proof at dx
      rw [← e] at dx
      exact dx
    | 1, _ =>
      have e : (signature (M g) ds rules).premise (Γ := (0 : ℕ))
          (o := ⟨4,by decide⟩) i ⟨1,by decide⟩ = ok g y := by
        apply Option.some.inj
        simp only [signature]
        exact (input g (bind x y) "y").trans (by rw [take_y]; rfl)
      unfold Proof at dy
      rw [← e] at dy
      exact dy
    | _+2, h => omega
  · have c := readPack g (bind x y)
    rw [take_x,take_y] at c
    let i := instanceAt g x y "OkPair" pairRule.conclusion (ok g (pack x y)) c
    refine ⟨.node (.inr ⟨⟨3,by decide⟩,i⟩) ?_⟩
    rintro ⟨k,hk⟩
    change k < 2 at hk
    match k, hk with
    | 0, _ =>
      have e : (signature (M g) ds rules).premise (Γ := (0 : ℕ))
          (o := ⟨3,by decide⟩) i ⟨0,by decide⟩ = ok g x := by
        apply Option.some.inj
        simp only [signature]
        exact (input g (bind x y) "x").trans (by rw [take_x]; rfl)
      unfold Proof at dx
      rw [← e] at dx
      exact dx
    | 1, _ =>
      have e : (signature (M g) ds rules).premise (Γ := (0 : ℕ))
          (o := ⟨3,by decide⟩) i ⟨1,by decide⟩ = ok g y := by
        apply Option.some.inj
        simp only [signature]
        exact (input g (bind x y) "y").trans (by rw [take_y]; rfl)
      unfold Proof at dy
      rw [← e] at dy
      exact dy
    | _+2, h => omega


private theorem notPair {name : String} {x y : Pattern} {r : Inference}
    (i : Instance (M g) ds r (pair g x y))
    (nameOk : r.conclusion.head = name) (same : name = "ok") : False := by
  have h := i.concl
  unfold readCall at h
  obtain ⟨d,hd,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vs,_,eq⟩ := Option.map_eq_some_iff.mp rest
  have wrong := hd.trans (congrArg (fun z => some z.1) eq)
  rw [nameOk,same] at wrong
  change declIndex ds "ok" = some ⟨1,by decide⟩ at wrong
  exact absurd wrong (by decide +kernel)

theorem invertBoth (x y : Pattern) (d : Both g x y) :
    Nonempty (Proof g x) ∧ Nonempty (Proof g y) := by
  match d with
  | .node r kids =>
    rcases r with hyp | ⟨⟨o, ho⟩, i⟩
    · nomatch hyp
    · match o, ho, i, kids with
      | 0, _, i, _ | 1, _, i, _ | 2, _, i, _ | 3, _, i, _ =>
        exact (notPair g i rfl rfl).elim
      | 4, ho, i, kids =>
        have h : readCall (M g) ds [] i.assign bothRule.conclusion = some (pair g x y) := i.concl
        rw [readBoth g i.assign] at h
        obtain ⟨u,hx,rest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨v,hy,eq⟩ := Option.map_eq_some_iff.mp rest
        have uv : [u,v] = [x,y] := congrArg Prod.snd eq
        obtain ⟨rfl,yEqual⟩ := List.cons.inj uv
        obtain ⟨rfl,_⟩ := List.cons.inj yEqual
        constructor
        · have e : (signature (M g) ds rules).premise (Γ := (0 : ℕ))
              (o := ⟨4,ho⟩) i ⟨0,by change 0 < 2; decide⟩ = ok g u := by
            apply Option.some.inj
            refine (Option.some_get _).trans ?_
            exact (input g i.assign "x").trans (by rw [hx]; rfl)
          have child := kids ⟨0,by change 0 < 2; decide⟩
          unfold Proof
          rw [← e]
          exact ⟨child⟩
        · have e : (signature (M g) ds rules).premise (Γ := (0 : ℕ))
              (o := ⟨4,ho⟩) i ⟨1,by change 1 < 2; decide⟩ = ok g v := by
            apply Option.some.inj
            refine (Option.some_get _).trans ?_
            exact (input g i.assign "y").trans (by rw [hy]; rfl)
          have child := kids ⟨1,by change 1 < 2; decide⟩
          unfold Proof
          rw [← e]
          exact ⟨child⟩
      | _ + 5, h, _, _ => exact absurd h (by simp [rules])

def accepts : Pattern → Bool
  | .apply "A" [] | .apply "B" [] | .apply "Unit" [] => true
  | .apply "Items" [.collection .hashBag [x,y] none] => accepts x && accepts y
  | _ => false
termination_by structural v => v

theorem accepts_sound (v : Pattern) (h : accepts v) : Nonempty (Proof g v) := by
  induction v using accepts.induct with
  | case1 => exact okA g
  | case2 => exact okB g
  | case3 => exact okUnit g
  | case4 x y left right =>
    have pair := Bool.and_eq_true_iff.mp h
    exact (introduce g x y (left pair.1) (right pair.2)).2
  | case5 => simp_all [accepts]

theorem accepts_complete (v : Pattern) (h : Nonempty (Proof g v)) : accepts v := by
  obtain ⟨p⟩ := h
  rcases invert g p with rfl | rfl | rfl | ⟨x,y,rfl,hx,hy⟩
  · rfl
  · rfl
  · rfl
  · exact Bool.and_eq_true_iff.mpr ⟨accepts_complete x hx,accepts_complete y hy⟩
termination_by sizeOf v
decreasing_by all_goals subst v; simp [pack]; omega


/-- Fully supplied relation queries. A tuple is returned unchanged exactly
when its proof tree can be built in the selected vocabulary. -/
def env : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv where
  tuples
    | "ok", [x] => if accepts x then [[x]] else []
    | "pair_ok", [x,y] => if accepts x && accepts y then [[x,y]] else []
    | _,_ => []

def Holds (headers : List Declaration) (rows : List Inference) (label : String)
    (args : List Pattern) : Prop :=
  ∃ i : Fin headers.length, declIndex headers label = some i ∧
    Nonempty (Derivation ((signature (M g) headers rows).signature weakening.wk)
      ⟨(0 : ℕ), [], (i,args)⟩)

theorem one_iff (x : Pattern) :
    Holds g ds rules "ok" [x] ↔ Nonempty (Proof g x) := by
  constructor
  · rintro ⟨i,name,d⟩
    change some ⟨0,by decide⟩ = some i at name
    obtain rfl := Option.some.inj name
    exact d
  · exact fun h => ⟨⟨0,by decide⟩,rfl,h⟩

theorem two_iff (x y : Pattern) :
    Holds g ds rules "pair_ok" [x,y] ↔ Nonempty (Both g x y) := by
  constructor
  · rintro ⟨i,name,d⟩
    change some ⟨1,by decide⟩ = some i at name
    obtain rfl := Option.some.inj name
    exact d
  · exact fun h => ⟨⟨1,by decide⟩,rfl,h⟩

theorem lookup (s : ModuleGrammar.Proofs.Assembly) (good : fits s)
    (x y : Pattern) (row : List Pattern) :
    (row ∈ env.tuples "ok" [x] ↔ row = [x] ∧
      Holds g (FormationLaws.declarations s) s.inferences "ok" [x]) ∧
    (row ∈ env.tuples "pair_ok" [x,y] ↔ row = [x,y] ∧
      Holds g (FormationLaws.declarations s) s.inferences "pair_ok" [x,y]) := by
  obtain ⟨headers,inferences⟩ := of_decide_eq_true good
  rw [headers,inferences,one_iff,two_iff]
  have yes (v : Pattern) : accepts v ↔ Nonempty (Proof g v) :=
    ⟨accepts_sound g v,accepts_complete g v⟩
  have two : Nonempty (Both g x y) ↔ Nonempty (Proof g x) ∧ Nonempty (Proof g y) :=
    ⟨fun ⟨d⟩ => invertBoth g x y d, fun h => (introduce g x y h.1 h.2).1⟩
  rw [two,← yes x,← yes y]
  cases hx : accepts x <;> cases hy : accepts y <;> simp [env,hx,hy]

theorem from_flat (a : ModuleAt files (request "Flat")) (hit : first "Flat" = some a)
    (x y : Pattern) (row : List Pattern) :
    row ∈ env.tuples "pair_ok" [x,y] ↔ row = [x,y] ∧
      Holds g (FormationLaws.declarations a.family) a.family.inferences "pair_ok" [x,y] :=
  (lookup g a.family (selected_fits a hit) x y row).2

end Mettapedia.GSLT.Compilation.Correctness.FlatRuleImage.Provider
