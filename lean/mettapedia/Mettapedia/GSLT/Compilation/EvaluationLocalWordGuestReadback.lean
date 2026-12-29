module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordGuestExecution
public import Mettapedia.Logic.LP.TermEquality
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfTree

/-! # Reading the compact substitution program from installed Transform rules

Decoding uses the relation and continuation names in the installed text.
Joint canonicalization of every read and write of a transfer preserves
its ground instances. This permits rule-local register renaming.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Guest.Readback
open Mettapedia.GSLT.OpenEnded
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Relations)
open RuleSyntax RuleSyntax.Presentation.Schematic RuleSyntax.Machines
open Uniform.DemandTransformation
open RootRewritesOnTheStep (symTerm appTerm labelCode)

structure Transfer where
  reads : List Tm
  made : List Tm
  deriving DecidableEq

def rename (f : Nat → Nat) : Tm → Tm
  | .var x => .var (f x)
  | .const c => .const c
  | .app fn ts => .app fn (fun i => rename f (ts i))

private theorem inst_rename (σ : Nat → Expr) (f : Nat → Nat) : ∀ t : Tm, inst σ (rename f t) = inst (σ ∘ f) t
  | .var _ => rfl
  | .const (.name _) => rfl
  | .const (.sym _) => rfl
  | .app .app ts => congrArg₂ Expr.app (inst_rename σ f (ts head)) (inst_rename σ f (ts tail))
  | .app .code ts => congrArg Expr.code (inst_rename σ f (ts body))

def Transfer.vars (a : Transfer) := (a.reads ++ a.made).flatMap unknowns

def Transfer.canonical (a : Transfer) : Transfer :=
  let f := rename (fun x => a.vars.idxOf x)
  { reads := a.reads.map f, made := a.made.map f }

def Transfer.ground (a : Transfer) (σ : Nat → Expr) :=
  (a.reads.map (inst σ),a.made.map (inst σ))

private theorem canonical_ground (a : Transfer) (σ : Nat → Expr) :
    a.canonical.ground σ = a.ground (fun x => σ (a.vars.idxOf x)) := by
  simp [Transfer.canonical,Transfer.ground,List.map_map,Function.comp_def,inst_rename]

private theorem canonical_instances (a : Transfer) :
    Set.range a.canonical.ground = Set.range a.ground := by
  apply Set.Subset.antisymm
  · rintro _ ⟨σ,rfl⟩; exact ⟨_,(canonical_ground a σ).symm⟩
  · rintro _ ⟨σ,rfl⟩
    refine ⟨fun i => σ (a.vars.getD i 0),?_⟩
    rw [canonical_ground]
    have same {ts : List Tm} (includes : ∀ t ∈ ts, t ∈ a.reads ++ a.made) :
        ts.map (inst (fun x => σ (a.vars.getD (a.vars.idxOf x) 0))) = ts.map (inst σ) := by
      apply List.map_congr_left
      intro t member
      apply inst_congr
      intro x free
      have inside : x ∈ a.vars := List.mem_flatMap.mpr ⟨t,includes t member,mem_unknowns t free⟩
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr inside),List.getElem_idxOf]
    exact Prod.ext (same (fun _ hx => List.mem_append_left _ hx)) (same (fun _ hx => List.mem_append_right _ hx))

def dataForm : String → List Tm → Option Tm
  | "s",[n] => some (appTerm (symTerm 1) n)
  | "cell",[x,xs] | ",",[x,xs] => some (appTerm x xs)
  | ",",[x,y,z] => some (appTerm (appTerm x y) z)
  | "bv",[i] => some (appTerm (symTerm 0) i)
  | "fv",[x] => some (appTerm (symTerm 1) x)
  | "ap",[h,xs] => some (appTerm (symTerm 2) (appTerm h xs))
  | "lam",[d,b] => some (appTerm (symTerm 3) (appTerm d b))
  | "mlam",[k,ds,b] => some (appTerm (symTerm 4) (appTerm k (appTerm ds b)))
  | "sub",[b,a] => some (appTerm (symTerm 5) (appTerm b a))
  | "coll",[k,xs,r] => some (appTerm (symTerm 6) (appTerm k (appTerm xs r)))
  | "some",[x] => some (.app .code (args1 x))
  | _,_ => none

@[simp] def symbolValue : String → Option Nat
  | "z" | "nil" | "none" | "unit" | "vec" => some 0
  | "bag" => some 1
  | "set" => some 2
  | _ => none

def dataTerm : Atom → Option Tm
  | .var name => some (.var (labelCode name))
  | .grounded (.string s) => some (symTerm (labelCode s))
  | .symbol s => (symbolValue s).map symTerm
  | .expression (.symbol h :: xs) => do
    let fields ← xs.attach.mapM fun x => dataTerm x.val
    dataForm h fields
  | _ => none
termination_by a => sizeOf a
decreasing_by have := List.sizeOf_lt_of_mem x.property; simp_wf; omega

def relationId : String → Option Nat
  | "w-guest" => some relation
  | "atMost" => some Uniform.ScopeClauses.atMostRelation
  | "add" => some Uniform.ScopeClauses.addRelation
  | "lift" => some Uniform.ScopeClauses.liftRelation
  | "liftList" => some Uniform.ScopeClauses.liftListRelation
  | "instantiate" => some Uniform.ScopeClauses.instantiateRelation
  | "instantiateList" => some Uniform.ScopeClauses.instantiateListRelation
  | _ => none

inductive PortKind where
  | request
  | reply
  | stage (clause cursor : Nat)

def portKind (p : List Clause) (label : String) : Option PortKind := do
  if label = "demand" then return .request
  if label = "answer" then return .reply
  let [base,count] := label.splitOn "/" | none
  let [r,k] := base.splitOn "." | none
  let i ← k.toNat?
  let j ← count.toNat?
  let c ← p[i]?
  guard (c.relation == (← relationId r) && j ≤ c.body.length)
  return .stage i j

def PortKind.decode (value : Atom → Option Tm) : PortKind → List Atom → Option Tm
  | .request,[.symbol r,x] => return demandRow (← relationId r) (← value x)
  | .reply,[.symbol r,x,y] => return answerRow (← relationId r) (← value x) (← value y)
  | .stage i j,xs => return supplementaryRow i j (Uniform.EquationRules.listTerm (← xs.mapM value))
  | _,_ => none

def portWith (value : Atom → Option Tm) (p : List Clause) : Atom → Option Tm
  | .expression (.symbol label :: xs) => do (← portKind p label).decode value xs
  | _ => none

def decoder (p : List Clause) : Atom → Option Transfer
  | .expression [.symbol "transform",.symbol _,.expression (.symbol "read" :: reads),.expression [.symbol "make",out]] =>
    return ⟨← reads.mapM (portWith dataTerm p),[← portWith dataTerm p out]⟩
  | _ => none

def helper : Atom → Bool
  | .expression (.symbol "transform" :: .symbol label :: _) => !label.startsWith "words."
  | _ => false

def read (n : Beta.Names) (rows : List Atom) : Option (List Transfer) :=
  (rows.filter helper).mapM (decoder (program n))

def reference (p : List Clause) : List Transfer := (demandRules p).map (fun r =>
  ⟨r.rule.body.read.map (DemandFrameCompression.compactTemplate p),r.rule.body.produce.map (DemandFrameCompression.compactTemplate p)⟩)

def check (n : Beta.Names) (rows : List Atom) : Bool :=
  (read n rows).any fun t => decide ((t.map Transfer.canonical).Perm ((reference (program n)).map Transfer.canonical))

theorem check_iff (n : Beta.Names) (rows : List Atom) : check n rows = true ↔
    ∃ t, read n rows = some t ∧ (t.map Transfer.canonical).Perm ((reference (program n)).map Transfer.canonical) := by
  cases h : read n rows <;> simp [check,h]

private theorem instances_of_perm {a b : List Transfer} (perm : (a.map Transfer.canonical).Perm (b.map Transfer.canonical)) {z} :
    (∃ t ∈ a, z ∈ Set.range t.ground) → ∃ t ∈ b, z ∈ Set.range t.ground := by
  rintro ⟨t,mem,hit⟩
  obtain ⟨u,inside,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map_of_mem mem))
  rw [←canonical_instances t,←eq,canonical_instances u] at hit
  exact ⟨u,inside,hit⟩

theorem instances {n rows t} (ok : check n rows = true) (parsed : read n rows = some t) (z : List Expr × List Expr) :
    (∃ r ∈ t, z ∈ Set.range r.ground) ↔ ∃ r ∈ reference (program n), z ∈ Set.range r.ground := by
  obtain ⟨_,found,perm⟩ := (check_iff ..).mp ok
  obtain rfl := Option.some.inj (parsed.symm.trans found)
  exact ⟨instances_of_perm perm,instances_of_perm perm.symm⟩

private def isCall : Goal → Bool
  | .ask .. => true
  | .query .. => false

private theorem calls {n : Beta.Names} {c g} (member : c ∈ program n) (inBody : g ∈ c.body) : isCall g = true := by
  obtain rfl | library := List.mem_cons.mp member
  · obtain rfl := List.mem_singleton.mp inBody; rfl
  · have allCalls : Uniform.ScopeClauses.scopeClauses.all (fun r => r.body.all isCall) = true := by decide
    exact List.all_eq_true.mp (List.all_eq_true.mp allCalls c library) g inBody

private theorem unconditional {n : Beta.Names} {rule} (inCode : rule ∈ demandRules (program n)) :
    rule.conditions = [] := by
  obtain ⟨i,c,found,rfl | rfl | ⟨j,g,hit,member⟩⟩ := mem_demandRules inCode
  · rfl
  · rfl
  · have positive := calls (List.mem_of_getElem? found) (List.mem_of_getElem? hit)
    cases g with
    | query => contradiction
    | ask r x y =>
      obtain rfl | rfl := (by simpa [goalRules] using member : rule = _ ∨ rule = _) <;> rfl

/-- An instance of an independently decoded helper transfer. All helper rules
are unconditional and contain only persistent reads and positive outputs. -/
structure Firing (table : List Transfer) where
  read : List Expr
  write : List Expr
  instanceOf : ∃ t ∈ table, (read,write) ∈ Set.range t.ground

def consequence {table : List Transfer} (f : Firing table) : SetStoreClosure.Instance Expr :=
  { read := f.read.toFinset, made := f.write.toFinset }

private theorem closure_congr {I J : Type} (src : I → SetStoreClosure.Instance Expr)
    (dst : J → SetStoreClosure.Instance Expr) (cover : ∀ i, ∃ j, src i = dst j) (seed : Finset Expr) :
    SetStoreClosure.closure src seed ⊆ SetStoreClosure.closure dst seed := by
  apply (ChaoticIteration.isLeast_target (fun i => SetStoreClosure.action (src i)) (seed : Set Expr)).2
  refine ⟨SetStoreClosure.seed_subset_closure dst seed,fun i => ?_⟩
  obtain ⟨j,eq⟩ := cover i
  rw [eq]
  exact SetStoreClosure.closure_closed dst seed j

/-- The least set of facts from the decompiled transfers is the compact demand
closure, on every seed store. Both directions use all the installed rules. -/
theorem closure_eq {n rows t} (ok : check n rows = true) (parsed : read n rows = some t)
    (R : Relations) (seed : Finset Expr) :
    SetStoreClosure.closure (consequence (table := t)) seed =
      SetStoreClosure.closure (DemandFrameCompression.compactConsequence (R := R) (p := program n)) seed := by
  apply Set.Subset.antisymm
  · apply closure_congr
    intro f
    obtain ⟨r,member,σ,eq⟩ := (instances ok parsed _).mp f.instanceOf
    obtain ⟨raw,hit,rfl⟩ := List.mem_map.mp member
    have noCheck := unconditional hit
    obtain ⟨input,output,checks,repr⟩ := demandRules_read hit
    let g : Hosting.DemandSaturation.Ground R (demandRules (program n)) :=
      ⟨raw,hit,repr ▸ rfl,σ,by rw [repr]; simp [readRule,equationsOf],
        fun c inside => False.elim (List.not_mem_nil (noCheck ▸ inside))⟩
    refine ⟨g,?_⟩
    obtain ⟨reads,writes⟩ := Prod.mk.inj eq
    simp only [consequence,DemandFrameCompression.compactConsequence,g,←reads,←writes,List.map_map,Function.comp_def]
  · apply closure_congr
    intro g
    let r : Transfer := ⟨g.rule.rule.body.read.map (DemandFrameCompression.compactTemplate (program n)),
      g.rule.rule.body.produce.map (DemandFrameCompression.compactTemplate (program n))⟩
    have hit : r ∈ reference (program n) := List.mem_map_of_mem g.member
    let z := r.ground g.assignment
    let f : Firing t := ⟨z.1,z.2,(instances ok parsed z).mpr ⟨r,hit,g.assignment,rfl⟩⟩
    refine ⟨f,?_⟩
    simp [DemandFrameCompression.compactConsequence,consequence,f,z,r,Transfer.ground,List.map_map,Function.comp_def]

/-- Endpoints of the beta helper in a fully read-back table, after applying
the same display erasure as the public reader. -/
theorem root_iff {n rows t} (ok : check n rows = true) (parsed : read n rows = some t)
    (p : Program) {rule} (table : p.presentation.rewrites = [rule]) (recognized : Beta.read rule = some n)
    (requests : Multiset (Nat × Expr)) (input : Mettapedia.OSLF.MeTTaIL.Syntax.Pattern) (output : Expr)
    (asked : (relation,RootRewritesOnTheStep.encode input.eraseBinderMetadata) ∈ requests) :
    answer relation (RootRewritesOnTheStep.encode input.eraseBinderMetadata) output ∈
      SetStoreClosure.closure (consequence (table := t)) (requests.map (fun q => demand q.1 q.2)).toFinset ↔
      ∃ w v, (w,v) ∈ p.interface.roots input ∧ output = RootRewritesOnTheStep.encode v.eraseBinderMetadata := by
  let R : Relations := fun _ _ _ => False
  rw [closure_eq ok parsed R]
  exact compact_root_iff p table recognized R requests input asked output

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Guest.Readback
