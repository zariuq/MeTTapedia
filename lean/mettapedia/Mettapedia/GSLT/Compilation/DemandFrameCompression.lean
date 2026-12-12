module

public import Mettapedia.GSLT.Compilation.Hosting.DemandSaturation

/-! # Storing each bound register once in a demand continuation

The reference transformation carries one slot per variable occurrence in
the input and discharged goals. A native continuation carries one per
distinct register. Conversion in each direction commutes with every
ground rule instance and therefore preserves and reflects set closure.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DemandFrameCompression
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax RuleSyntax.Presentation.Schematic
open RuleSyntax.ComputedConditions (Relations RuleWithCondition)
open Uniform.DemandTransformation
open Mettapedia.GSLT.OpenEnded

def atSlot : Nat → Expr → Expr
  | 0, .app x _ => x
  | i+1, .app _ xs => atSlot i xs
  | _,_ => .sym 0

private theorem slot {xs : List Nat} {x i} (θ : Nat → Expr) (found : xs[i]? = some x) :
    atSlot i (inst θ (valuesTerm xs)) = θ x := by
  induction xs generalizing i with
  | nil => simp at found
  | cons y ys ih =>
    cases i with
    | zero => obtain rfl : y = x := Option.some.inj found; rfl
    | succ i => exact ih found

def repack (before after_ : List Nat) (stored : Expr) : Expr :=
  (after_.map (fun x => atSlot (before.idxOf x) stored)).foldr Expr.app (.sym 0)

private theorem repack_values (src dst : List Nat) (θ : Nat → Expr) (incl : ∀ x ∈ dst, x ∈ src) :
    repack src dst (inst θ (valuesTerm src)) = inst θ (valuesTerm dst) := by
  induction dst with
  | nil => rfl
  | cons x xs ih =>
    have inside := incl x List.mem_cons_self
    have index : src[src.idxOf x]? = some x := by simp [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr inside),List.getElem_idxOf]
    change Expr.app (atSlot _ _) (repack src xs _) = Expr.app (θ x) _
    rw [slot θ index,ih (fun y hy => incl y (List.mem_cons_of_mem _ hy))]
    rfl

def fields (compact : Bool) (c : Clause) (j : Nat) :=
  if compact then (boundAt c j).eraseDups else boundAt c j

private theorem fields_mem (a b : Bool) (c : Clause) (j x : Nat) :
    x ∈ fields a c j ↔ x ∈ fields b c j := by cases a <;> cases b <;> simp [fields]

/-- At stage rows the clause number and cursor identify both layouts.
Other store rows, including demands and answers, pass through directly. -/
def convert (program : List Clause) (src dst : Bool) : Expr → Expr
  | row@(.app (.sym 10) (.app (.sym k) env)) =>
    let (i,j) := k.unpair
    match program[i]? with
    | some c => supplementary k (repack (fields src c j) (fields dst c j) env)
    | none => row
  | row => row

def stage (compact : Bool) (c : Clause) (i j : Nat) := supplementaryRow i j (valuesTerm (fields compact c j))

private theorem convert_stage {program : List Clause} {i c} (present : program[i]? = some c)
    (j : Nat) (src dst : Bool) (θ : Nat → Expr) :
    convert program src dst (inst θ (stage src c i j)) = inst θ (stage dst c i j) := by
  simp only [stage,inst_supplementaryRow,supplementary,convert,Nat.unpair_pair,present]
  exact congrArg (fun z => Expr.app (.sym 10) (.app (.sym (Nat.pair i j)) z))
    (repack_values _ _ θ (fun x => (fields_mem dst src c j x).mp))

/-- Rewrite the actual stage template of a demand rule, retaining the tags
and templates of its other ports. Issued names never occur as literals in
the outer tag or address of a stage. -/
def compactTemplate (program : List Clause) (t : Tm) : Tm :=
  match inst .name t with
  | .app (.sym 10) (.app (.sym k) _) =>
    let (i,j) := k.unpair
    match program[i]? with
    | some c => stage true c i j
    | none => t
  | _ => t

private inductive Port (p : List Clause) : Tm → Prop where
  | demand (r x) : Port p (demandRow r x)
  | answer (r x y) : Port p (answerRow r x y)
  | saved {i c} (found : p[i]? = some c) (j) : Port p (stage false c i j)

private theorem port_of_rule {p : List Clause} {r : RuleWithCondition ℕ Tm} (mem : r ∈ demandRules p)
    {t} (used : t ∈ r.rule.body.read ++ r.rule.body.produce) : Port p t := by
  obtain ⟨i,c,at_,entry | exit_ | ⟨j,g,_,member⟩⟩ := mem_demandRules mem
  · subst r
    simp only [entryRule, readRule,List.cons_append,List.nil_append,List.mem_cons,List.mem_nil_iff,or_false] at used
    rcases used with rfl | rfl
    · exact .demand ..
    · exact .saved at_ _
  · subst r
    simp only [exitRule, readRule,List.cons_append,List.nil_append,List.mem_cons,List.mem_nil_iff,or_false] at used
    rcases used with rfl | rfl
    · exact .saved at_ _
    · exact .answer ..
  · cases g with
    | query check =>
      obtain rfl := List.mem_singleton.mp member
      rcases (by simpa [readRule] using used : t = _ ∨ t = _) with rfl | rfl <;> exact .saved at_ _
    | ask rel x y =>
      obtain rfl | rfl := (by simpa [goalRules] using member : r = _ ∨ r = _)
      · rcases (by simpa [readRule] using used : t = _ ∨ t = _) with rfl | rfl
        · exact .saved at_ _
        · exact .demand ..
      · rcases (by simpa [readRule] using used : t = _ ∨ t = _ ∨ t = _) with rfl | rfl | rfl
        · exact .saved at_ _
        · exact .answer ..
        · exact .saved at_ _

private theorem port_convert {p t} (ok : Port p t) (θ : Nat → Expr) :
    convert p false true (inst θ t) = inst θ (compactTemplate p t) ∧
      convert p true false (inst θ (compactTemplate p t)) = inst θ t := by
  cases ok with
  | demand | answer => exact ⟨rfl,rfl⟩
  | @saved i c at_ j =>
    have shrunk : compactTemplate p (stage false c i j) = stage true c i j := by
      simp only [compactTemplate,stage,inst_supplementaryRow,supplementary,Nat.unpair_pair,at_]
    rw [shrunk]
    exact ⟨convert_stage at_ j false true θ,convert_stage at_ j true false θ⟩

/-- Translate an individual installed read or write in both directions
between the compact and the unrestricted register tuple. -/
theorem port_images {p : List Clause} {r : RuleWithCondition ℕ Tm}
    (mem : r ∈ demandRules p) {t : Tm} (used : t ∈ r.rule.body.read ++ r.rule.body.produce) (θ : Nat → Expr) :
    convert p false true (inst θ t) = inst θ (compactTemplate p t) ∧
    convert p true false (inst θ (compactTemplate p t)) = inst θ t :=
  port_convert (port_of_rule mem used) θ

def compactConsequence {R : Relations} {p : List Clause} (g : Hosting.DemandSaturation.Ground R (demandRules p)) :
    SetStoreClosure.Instance Expr :=
  let ground := fun (t : Tm) => inst g.assignment (compactTemplate p t)
  { read := (g.rule.rule.body.read.map ground).toFinset
    made := (g.rule.rule.body.produce.map ground).toFinset }

private theorem images {p : List Clause} {r : RuleWithCondition ℕ Tm}
    (mem : r ∈ demandRules p) (θ : Nat → Expr) (ports : List Tm)
    (inside : ∀ t ∈ ports, t ∈ r.rule.body.read ++ r.rule.body.produce) :
    (ports.map (inst θ)).toFinset.image (convert p false true) =
        (ports.map (fun t => inst θ (compactTemplate p t))).toFinset ∧
      (ports.map (fun t => inst θ (compactTemplate p t))).toFinset.image (convert p true false) =
        (ports.map (inst θ)).toFinset := by
  induction ports with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨one,two⟩ := port_convert (port_of_rule mem (inside t List.mem_cons_self)) θ
    obtain ⟨rest,back⟩ := ih (fun x hx => inside x (List.mem_cons_of_mem _ hx))
    simp [one,two,rest,back]

private theorem transport_closure {I : Type} (src dst : I → SetStoreClosure.Instance Expr)
    (f : Expr → Expr) (seed target : Finset Expr) (seeded : ∀ x ∈ seed, f x ∈ target)
    (ports : ∀ i, (src i).read.image f = (dst i).read ∧ (src i).made.image f = (dst i).made) :
    ∀ x ∈ SetStoreClosure.closure src seed, f x ∈ SetStoreClosure.closure dst target := by
  let S := f ⁻¹' SetStoreClosure.closure dst target
  have above : (seed : Set Expr) ⊆ S := by
    intro x hx
    exact SetStoreClosure.seed_subset_closure dst target (seeded x hx)
  have closed (i : I) : SetStoreClosure.action (src i) S ⊆ S := by
    rintro x ⟨ready,made⟩
    apply SetStoreClosure.closure_closed dst target i
    constructor
    · intro _ h
      rw [←(ports i).1] at h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      exact ready hv
    · rw [←(ports i).2]
      exact Finset.mem_image_of_mem f made
  exact fun _ hx => (ChaoticIteration.isLeast_target (fun i => SetStoreClosure.action (src i)) (seed : Set Expr)).2
    ⟨above,closed⟩ hx

private theorem instance_images {R p} (g : Hosting.DemandSaturation.Ground R (demandRules p)) :
    let full := Hosting.DemandSaturation.consequence R (demandRules p) g
    let small := compactConsequence g
    (full.read.image (convert p false true) = small.read ∧ full.made.image (convert p false true) = small.made) ∧
      (small.read.image (convert p true false) = full.read ∧ small.made.image (convert p true false) = full.made) := by
  have read := images g.member g.assignment g.rule.rule.body.read (fun _ hx => List.mem_append_left _ hx)
  have made := images g.member g.assignment g.rule.rule.body.produce (fun _ hx => List.mem_append_right _ hx)
  exact ⟨⟨read.1,made.1⟩,⟨read.2,made.2⟩⟩

/-- Answers agree in both set closures. Seeded demands can be supplied
independently during an execution; no unverified answers are seeded. -/
theorem answers_iff (R : Relations) (p : List Clause) (requests : Multiset (Nat × Expr)) (r : Nat) (x y : Expr)
    (requested : (r,x) ∈ requests) :
    answer r x y ∈ SetStoreClosure.closure (compactConsequence (R := R) (p := p))
      (requests.map (fun q => demand q.1 q.2)).toFinset ↔ Derives R p r x y := by
  let seeds := requests.map (fun q => demand q.1 q.2)
  have clean : ∀ v ∈ seeds, RowSound R p v := by
    intro v h
    obtain ⟨q,_,rfl⟩ := Multiset.mem_map.mp h
    exact rowSound_demand ..
  have asked : demand r x ∈ seeds := Multiset.mem_map.mpr ⟨(r,x),requested,rfl⟩
  rw [←Hosting.DemandSaturation.answer_mem_closure_iff clean asked]
  have same (a b : Bool) : ∀ u ∈ seeds.toFinset, convert p a b u ∈ seeds.toFinset := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hu)
    exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨q,hq,rfl⟩)
  constructor
  · exact transport_closure _ _ (convert p true false) seeds.toFinset seeds.toFinset (same true false)
      (fun i => (instance_images i).2) (answer r x y)
  · exact transport_closure _ _ (convert p false true) seeds.toFinset seeds.toFinset (same false true)
      (fun i => (instance_images i).1) (answer r x y)

end Mettapedia.GSLT.Compilation.DemandFrameCompression
