import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralPhaseModulo
import Mettapedia.GSLT.LanguageDef.DependentSignatures.GroundReachability

/-! # Deciding runs of the installed phase program at a fixed finite supply

Equation loops may have unbounded length. Finite saturation enumerates all
of their endpoints before and after a single rewrite. Iterating the resulting
finite relation decides every finite reaction path under the same evidence.
A pure equation prefix does not by itself cross a reaction boundary.
-/

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralPhaseSearch

open Relation (ReflTransGen)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open GroundReachability (checked saturate mem_saturate)
open StructuralModuloPrograms (equations Pool fire)
open StructuralConvertedPrograms (wire)
open StructuralPhaseModulo (Crosses)

section Graph
variable {X : Type} [DecidableEq X]

/-- One labelled reaction modulo the offered equation edges. -/
def successors (e r : Finset (X × X)) (start : X) : Finset X :=
  (saturate e start).biUnion fun u =>
    ((r.filter fun pair => pair.1 = u).image Prod.snd).biUnion (saturate e)

private theorem targets (r : Finset (X × X)) (u v : X) :
    v ∈ (r.filter fun p => p.1 = u).image Prod.snd ↔ (u,v) ∈ r := by
  constructor
  · rintro mem
    obtain ⟨⟨x,y⟩,inside,rfl⟩ := Finset.mem_image.mp mem
    rcases Finset.mem_filter.mp inside with ⟨known,rfl⟩
    exact known
  · exact fun mem => Finset.mem_image.mpr ⟨(u,v),Finset.mem_filter.mpr ⟨mem,rfl⟩,rfl⟩

theorem mem_successors (e r : Finset (X × X)) (x y : X) :
    y ∈ successors e r x ↔ ∃ a b, ReflTransGen (fun u v => (u,v) ∈ e) x a ∧
      (a,b) ∈ r ∧ ReflTransGen (fun u v => (u,v) ∈ e) b y := by
  simp only [successors,Finset.mem_biUnion,mem_saturate,targets]
  constructor
  · rintro ⟨a,first,b,step,last⟩; exact ⟨a,b,first,step,last⟩
  · rintro ⟨a,b,first,step,last⟩; exact ⟨a,first,b,step,last⟩

private theorem sources {e r : Finset (X × X)} {x y : X} (hit : y ∈ successors e r x) :
    x ∈ (e ∪ r).image Prod.fst := by
  obtain ⟨a,b,eqs,move,_⟩ := (mem_successors ..).mp hit
  rcases eqs.cases_head with same | ⟨u,first,_⟩
  · subst a; exact Finset.mem_image_of_mem Prod.fst (Finset.mem_union_right _ move)
  · exact Finset.mem_image_of_mem Prod.fst (Finset.mem_union_left _ first)

def pairs (e r : Finset (X × X)) : Finset (X × X) :=
  ((e ∪ r).image Prod.fst).biUnion fun x => (successors e r x).image (x,·)

theorem mem_pairs (e r : Finset (X × X)) (x y : X) : (x,y) ∈ pairs e r ↔ y ∈ successors e r x := by
  constructor
  · rintro h
    obtain ⟨_,_,hit⟩ := Finset.mem_biUnion.mp h
    obtain ⟨_,edge,eq⟩ := Finset.mem_image.mp hit
    cases eq; exact edge
  · exact fun hit => Finset.mem_biUnion.mpr ⟨x,sources hit,Finset.mem_image_of_mem (x,·) hit⟩

theorem grows {e r e' r' : Finset (X × X)} (eqs : e ⊆ e') (rewrites : r ⊆ r') {s t}
    (move : t ∈ successors e r s) : t ∈ successors e' r' s := by
  obtain ⟨a,b,pre,edge,post⟩ := (mem_successors ..).mp move
  exact (mem_successors ..).mpr ⟨a,b,ReflTransGen.mono (fun _ _ h => eqs h) _ _ pre,rewrites edge,
    ReflTransGen.mono (fun _ _ h => eqs h) _ _ post⟩

end Graph

section Installed
variable {H : Type} {n : Nat} {R : Rules H} (codec : KernelAuthority.Checker.PartialCodec H Pattern)
variable (scalars : PatternCodec.ScalarCodecs) (D : StructuralConversionCode.RootDecoder R.computation)
variable (E P : List (Schema H)) (Γ : Ctx H n) (A : Tm H n)
variable [DecidableEq H] [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
variable [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq]

abbrev edges (rows : List (Schema H)) (pool : Pool D Γ rows) := checked (Receipts.Instance.endpoints D A) pool

private theorem fire_from (rows : List (Schema H)) (pool : Pool D Γ rows) (s : Tm H n) (out : Expr) :
    out ∈ fire codec scalars D Γ rows pool ((wire codec scalars).store (A,s)) ↔
      ∃ t, (s,t) ∈ edges D Γ A rows pool ∧ (wire codec scalars).store (A,t) = out := by
  refine (StructuralConvertedPrograms.program_exact codec scalars D rows Γ (fun _ _ => pool) A s out).trans ?_
  constructor
  · rintro ⟨_,c,listed,_,t,ok,made⟩
    exact ⟨t,(GroundReachability.mem_checked ..).mpr ⟨c,listed,ok⟩,made⟩
  · rintro ⟨t,edge,made⟩
    obtain ⟨c,listed,ok⟩ := (GroundReachability.mem_checked ..).mp edge
    exact ⟨c.index,c,listed,rfl,t,ok,made⟩

private theorem fire_path (rows : List (Schema H)) (pool : Pool D Γ rows) (s : Tm H n) (out : Expr) :
    ReflTransGen (fun a b => b ∈ fire codec scalars D Γ rows pool a) ((wire codec scalars).store (A,s)) out ↔
      ∃ t, ReflTransGen (fun a b => (a,b) ∈ edges D Γ A rows pool) s t ∧ (wire codec scalars).store (A,t) = out := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨_,.refl,rfl⟩
    | tail _ edge ih =>
      obtain ⟨u,first,rfl⟩ := ih
      obtain ⟨v,move,rfl⟩ := (fire_from codec scalars D Γ A rows pool u _).mp edge
      exact ⟨_,first.tail move,rfl⟩
  · rintro ⟨t,path,rfl⟩
    induction path with
    | refl => exact .refl
    | tail _ edge ih => exact ih.tail ((fire_from codec scalars D Γ A rows pool _ _).mpr ⟨_,edge,rfl⟩)

def stepSet (eqPool : Pool D Γ (equations E)) (rulePool : Pool D Γ P) (s : Tm H n) : Finset (Tm H n) :=
  successors (edges D Γ A (equations E) eqPool) (edges D Γ A P rulePool) s

/-- Exact even at arbitrary raw exit rows; decoded answers retain the input
type at every phase. -/
theorem crossing (eqPool : Pool D Γ (equations E)) (rulePool : Pool D Γ P) (s : Tm H n) (out : Expr) :
    Crosses codec scalars D E P Γ eqPool rulePool ((wire codec scalars).store (A,s)) out ↔
      ∃ t ∈ stepSet D E P Γ A eqPool rulePool s, (wire codec scalars).store (A,t) = out := by
  rw [StructuralPhaseModulo.crossing_iff]
  constructor
  · rintro ⟨a,b,pre,move,post⟩
    obtain ⟨u,first,rfl⟩ := (fire_path codec scalars D Γ A _ eqPool s a).mp pre
    obtain ⟨v,edge,rfl⟩ := (fire_from codec scalars D Γ A _ rulePool u b).mp move
    obtain ⟨w,last,rfl⟩ := (fire_path codec scalars D Γ A _ eqPool v out).mp post
    exact ⟨_,(mem_successors ..).mpr ⟨_,_,first,edge,last⟩,rfl⟩
  · rintro ⟨t,listed,rfl⟩
    obtain ⟨u,v,first,edge,last⟩ := (mem_successors ..).mp listed
    exact ⟨_,_,(fire_path codec scalars D Γ A _ eqPool s _).mpr ⟨u,first,rfl⟩,
      (fire_from codec scalars D Γ A _ rulePool u _).mpr ⟨v,edge,rfl⟩,
      (fire_path codec scalars D Γ A _ eqPool v _).mpr ⟨_,last,rfl⟩⟩

def reached (eqPool : Pool D Γ (equations E)) (rulePool : Pool D Γ P) (s : Tm H n) : Finset (Tm H n) :=
  saturate (pairs (edges D Γ A (equations E) eqPool) (edges D Γ A P rulePool)) s

theorem reached_iff (eqPool : Pool D Γ (equations E)) (rulePool : Pool D Γ P) (s t : Tm H n) :
    t ∈ reached D E P Γ A eqPool rulePool s ↔
      ReflTransGen (fun x y => y ∈ stepSet D E P Γ A eqPool rulePool x) s t := by
  rw [reached,mem_saturate]
  have eq : (fun x y => (x,y) ∈ pairs (edges D Γ A (equations E) eqPool) (edges D Γ A P rulePool)) =
      fun x y => y ∈ stepSet D E P Γ A eqPool rulePool x := funext fun x => funext fun y => propext (mem_pairs ..)
  rw [eq]

private theorem more_edges (rows : List (Schema H)) {a b : Pool D Γ rows} (more : a ⊆ b) :
    edges D Γ A rows a ⊆ edges D Γ A rows b := by
  rintro ⟨u,v⟩ found
  obtain ⟨c,member,valid⟩ := (GroundReachability.mem_checked ..).mp found
  exact (GroundReachability.mem_checked ..).mpr ⟨c,more member,valid⟩

theorem stepSet_mono {e₁ e₂ : Pool D Γ (equations E)} {r₁ r₂ : Pool D Γ P}
    (eqs : e₁ ⊆ e₂) (rules : r₁ ⊆ r₂) (s : Tm H n) :
    stepSet D E P Γ A e₁ r₁ s ⊆ stepSet D E P Γ A e₂ r₂ s :=
  fun _ move => grows (more_edges D Γ A _ eqs) (more_edges D Γ A _ rules) move

theorem reached_mono {e₁ e₂ : Pool D Γ (equations E)} {r₁ r₂ : Pool D Γ P}
    (eqs : e₁ ⊆ e₂) (rules : r₁ ⊆ r₂) (s : Tm H n) :
    reached D E P Γ A e₁ r₁ s ⊆ reached D E P Γ A e₂ r₂ s := by
  intro t found
  rw [reached_iff] at found ⊢
  exact ReflTransGen.mono (fun x _ edge => stepSet_mono D E P Γ A eqs rules x edge) _ _ found

private theorem equation_pool (formed : FormationSensitive.ContextFormation R Γ)
    (good : ∀ e ∈ E, e.Qualified R) (x y : Tm H n) :
    Equated R (fun e => e ∈ E) Γ A x y ↔ ∃ pool : Pool D Γ (equations E),
      ReflTransGen (fun u v => (u,v) ∈ edges D Γ A (equations E) pool) x y := by
  let logical := Relation.SymmGen (InstanceAt R (fun e => e ∈ E) Γ A)
  have one (u v) : logical u v ↔ ∃ c : Receipts.Instance D (equations E) Γ, c.endpoints D A = some (u,v) :=
    (StructuralModuloPrograms.instances_equations E good Γ A u v).symm.trans
      (Receipts.instance_iff D (equations E) formed A u v)
  change Relation.EqvGen _ x y ↔ _
  rw [← Relation.EqvGen.reflTransGen_symmGen]
  constructor
  · intro path
    induction path with
    | refl => exact ⟨[],.refl⟩
    | @tail y z _ edge ih =>
      obtain ⟨p,previous⟩ := ih
      obtain ⟨c,ok⟩ := (one y z).mp edge
      refine ⟨c::p, (ReflTransGen.mono (fun _ _ h => more_edges D Γ A _ (List.subset_cons_self c p) h)
        _ _ previous).tail ?_⟩
      exact (GroundReachability.mem_checked ..).mpr ⟨c,.head _,ok⟩
  · rintro ⟨p,path⟩
    apply ReflTransGen.mono _ _ _ path
    intro u v h
    obtain ⟨c,_,ok⟩ := (GroundReachability.mem_checked ..).mp h
    exact (one u v).mpr ⟨c,ok⟩

theorem source_step_iff (formed : FormationSensitive.ContextFormation R Γ) (good : ∀ e ∈ E, e.Qualified R)
    (s t : Tm H n) : (modulo R (fun e => e ∈ E) (fun r => r ∈ P) Γ A).Step s t ↔
      ∃ eqPool rulePool, t ∈ stepSet D E P Γ A eqPool rulePool s := by
  constructor
  · rintro ⟨u,v,first,move,last⟩
    obtain ⟨pa,pre⟩ := (equation_pool D E Γ A formed good s u).mp first
    obtain ⟨pb,post⟩ := (equation_pool D E Γ A formed good v t).mp last
    obtain ⟨c,ok⟩ := (Receipts.instance_iff D P formed A u v).mp move
    refine ⟨pa++pb,[c],(mem_successors ..).mpr ⟨u,v,?_,?_,?_⟩⟩
    · exact ReflTransGen.mono (fun _ _ h => more_edges D Γ A _ (List.subset_append_left ..) h) _ _ pre
    · exact (GroundReachability.mem_checked ..).mpr ⟨c,.head _,ok⟩
    · exact ReflTransGen.mono (fun _ _ h => more_edges D Γ A _ (List.subset_append_right ..) h) _ _ post
  · rintro ⟨ep,rp,hit⟩
    obtain ⟨u,v,pre,edge,post⟩ := (mem_successors ..).mp hit
    obtain ⟨c,_,ok⟩ := (GroundReachability.mem_checked ..).mp edge
    exact ⟨u,v,(equation_pool D E Γ A formed good s u).mpr ⟨ep,pre⟩,
      (Receipts.instance_iff D P formed A u v).mpr ⟨c,ok⟩,(equation_pool D E Γ A formed good v t).mpr ⟨ep,post⟩⟩

theorem fiber_iff (formed : Formed R Γ A) (eg : ∀ e ∈ E, e.Qualified R) (pg : ∀ r ∈ P, r.Qualified R)
    (s t : (fiber R (fun e => e ∈ E) (fun r => r ∈ P) Γ A).Term) :
    (fiber R (fun e => e ∈ E) (fun r => r ∈ P) Γ A).MultiStep s t ↔
      ∃ eqPool rulePool, t.val ∈ reached D E P Γ A eqPool rulePool s.val := by
  refine (DependentSignatures.fiber_reach_iff R _ _ Γ A eg pg formed s t).trans ?_
  obtain ⟨_,_,typed⟩ := formed
  let S := modulo R (fun e => e ∈ E) (fun r => r ∈ P) Γ A
  have liftAll {u v : Tm H n} (path : S.MultiStep u v) :
      ∃ ep rp, v ∈ reached D E P Γ A ep rp u := by
    refine @GSLT.MultiStep.rec S (fun a b _ => ∃ ep rp, b ∈ reached D E P Γ A ep rp a)
      (fun _ => ⟨[],[],(reached_iff ..).mpr .refl⟩) ?_ u v path
    intro x y z edge _ ih
    obtain ⟨ep,rp,move⟩ := (source_step_iff D E P Γ A typed.context eg x y).mp edge
    obtain ⟨moreEq,moreR,tail⟩ := ih
    refine ⟨ep++moreEq,rp++moreR,(reached_iff ..).mpr ?_⟩
    have rest := reached_mono D E P Γ A (List.subset_append_right ep moreEq)
      (List.subset_append_right rp moreR) y tail
    apply ((reached_iff ..).mp rest).head
    exact stepSet_mono D E P Γ A (List.subset_append_left ep moreEq)
      (List.subset_append_left rp moreR) x move
  refine ⟨liftAll,?_⟩
  rintro ⟨ep,rp,found⟩
  have walk {x y : Tm H n} (path : ReflTransGen (fun a b => b ∈ stepSet D E P Γ A ep rp a) x y) :
      S.MultiStep x y := by
    induction path using ReflTransGen.head_induction_on with
    | refl => exact .refl _
    | head edge _ ih =>
      exact .step ((source_step_iff D E P Γ A typed.context eg _ _).mpr ⟨ep,rp,edge⟩) ih
  exact walk ((reached_iff ..).mp found)

end Installed
end Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralPhaseSearch
