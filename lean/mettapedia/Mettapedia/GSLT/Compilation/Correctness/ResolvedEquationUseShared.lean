module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUseJoint
public import Mettapedia.GSLT.Compilation.Correctness.SharedEvidence

/-! # A dependent caller of an equation

One selected law is replayed with the typed substitutions recorded at
its two endpoints and its guard return. Both complete object receipts
are checked at the same dependent type. A body stored under local
binders has to inhabit the category of its formal in a corresponding
extension of this caller's telescope.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading.ObjectProgram

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open ModuleGrammar (Files Reader)
open DependentJudgments
open ScopedEquationExecution (Orientation)
open ResolvedEquations (Tables)

variable {files : Files Atom} {r : Reading files} {γ : r.Caller}
  {a : Term γ.depth} (p : r.ObjectProgram) (q : r.Boundary γ a a)

abbrev LawTable := Tables r.entry.literals p.reading

variable (B : p.LawTable) (i : Fin B.language.equations.length)
  (side : Orientation) (env : Engine.RelationEnv) (domain : Objects.Domain)
  (s t : Pattern) (d : ResolvedEquations.Use.Receipt)

namespace Law

open ResolvedEquations.Use (Instance receipt endpoint Formed)

def UseAt (provider : Engine.RelationEnv) :=
  Instance (B.visit i) side (Objects.typing r.language.entry γ.context domain p.signature)
    q.context.reverse s t d provider B.language (equivalentSetoid provider B.language)

/-- The selected formation, caller, endpoint receipts and returned
substitution must all belong to this particular occurrence. -/
structure Event where
  supply : r.Supply γ
  left : Objects.Formed r.language.entry γ.context s a
  right : Objects.Formed r.language.entry γ.context t a
  category : (endpoint (B.visit i)).toOption = some q.input
  valid : UseAt p q B i side domain s t d (supply.provider env)

variable (h : Objects.Advice)

/-- Enumerate the finite evidence at a fixed offer and assignment.
The rank simultaneously supplies the caller, queries, both endpoint
checks and the level of the conditional interpreter. -/
def explore (rank : Nat) : Option (Event p q B i side env domain s t d) := do
  let (e,answers,k,j,n) ← (r.choices γ).atRank rank
  let supply ← r.submit γ e answers
  let left ← Objects.search r.language.entry γ.context s a k
  let right ← Objects.search r.language.entry γ.context t a j
  if sort : (endpoint (B.visit i)).toOption = some q.input then
    let test := ResolvedEquations.Use.replay (B.visit i) side
      (Objects.inspect r.language.entry γ.context domain p.signature h)
      q.context.reverse s t d (supply.provider env) B.language
    if ok : test.run n then return ⟨supply,left,right,sort,test.sound n ok⟩
    else none
  else none

theorem Event.discovered (z : Event p q B i side env domain s t d) :
    ∃ n, explore p q B i side env domain s t d h n = some z := by
  obtain ⟨f,x,y,sort,valid⟩ := z
  obtain ⟨k,start⟩ := Objects.eventually _ _ _ _ x
  obtain ⟨j,finish⟩ := Objects.eventually _ _ _ _ y
  let test := ResolvedEquations.Use.replay (B.visit i) side
    (Objects.inspect r.language.entry γ.context domain p.signature h)
    q.context.reverse s t d (f.provider env) B.language
  obtain ⟨n,accepted⟩ := test.complete valid
  obtain ⟨level,seen⟩ := (r.choices γ).reaches (f.context,f.answers,k,j,n)
  refine ⟨level,?_⟩
  have success := accepted n le_rfl
  unfold test at success
  simp only [explore,seen,bind,Option.bind_some,(f.supplied env).1,start,finish,
    dite_eq_left sort,dite_eq_left success]
  rfl

def Source :=
  r.Ready γ ∧
  Objects.Admissible r.language.entry γ.context s a ∧
  Objects.Admissible r.language.entry γ.context t a ∧
  (endpoint (B.visit i)).toOption = some q.input ∧
  ∃ batch : (r.supply γ env B.language).Batch, UseAt p q B i side domain s t d batch.provider

theorem event_iff :
    Nonempty (Event p q B i side env domain s t d) ↔ Source p q B i side env domain s t d := by
  constructor
  · rintro ⟨z⟩
    let batch : (r.supply γ env B.language).Batch :=
      ⟨_,(r.batch γ _).mp ⟨z.supply.answers,rfl,z.supply.approved⟩⟩
    exact ⟨z.supply.ready,(Objects.formed_iff ..).mp ⟨z.left⟩,(Objects.formed_iff ..).mp ⟨z.right⟩,
      z.category,batch,z.valid⟩
  · rintro ⟨ready,start,finish,sort,⟨rows,approved⟩,valid⟩
    obtain ⟨e,good⟩ := (r.submitted_iff γ).mpr ready
    obtain ⟨ps,rfl,answers⟩ := (r.batch γ rows).mpr approved
    obtain ⟨x⟩ := (Objects.formed_iff ..).mpr start
    obtain ⟨y⟩ := (Objects.formed_iff ..).mpr finish
    exact ⟨⟨⟨e,good,ps,answers⟩,x,y,sort,valid⟩⟩

theorem from_source (R : Reader) (input : Files String) :
    (∃ n tree, (tree,⟨files,r⟩) ∈ R.enumerate input choose n ∧
      r.objects = .ok p ∧ r.boundary γ a a = some q ∧
      ∃ k z, explore p q B i side env domain s t d h k = some z) ↔
      R.Parses input files ∧ Source p q B i side env domain s t d := by
  rw [← event_iff,← r.issued]
  constructor
  · rintro ⟨n,tree,parsed,_,_,_,z,_⟩
    exact ⟨⟨n,tree,parsed⟩,⟨z⟩⟩
  · rintro ⟨⟨n,tree,parsed⟩,⟨z⟩⟩
    exact ⟨n,tree,parsed,r.objects_issued p,r.boundary_read γ a a q,_,
      z,(Event.discovered p q B i side env domain s t d h z).choose_spec⟩

theorem Event.operand (z : Event p q B i side env domain s t d)
    {x : String} {u : Pattern} (used : (x,u) ∈ d.initial ++ d.final ++ d.output) :
    ∃ ctx Δ ty, ∃ D : Objects.Telescope,
      ResolvedEquations.Use.locals (B.visit i) side = .ok ctx ∧ (x,Δ,ty) ∈ ctx ∧
      Objects.Opens r.language.entry γ.context domain Δ D ∧
      HasType p.signature .empty (Δ ++ q.context.reverse) u ty ∧
      Objects.Inhabits r.language.entry D.2 u ty := by
  obtain ⟨f,computed,typed,_⟩ := z.valid
  obtain ⟨ctx,Δ,ty,localRead,site,ordinary,D,framed,term⟩ :=
    Formed.value (B.visit i) side (Objects.typing r.language.entry γ.context domain p.signature)
      q.context.reverse s t d ⟨f,computed,typed⟩ used
  obtain ⟨outer,xs,read,shape,extension⟩ := (Objects.frame_iff ..).mp framed
  cases Option.some.inj (read.symm.trans q.given)
  cases List.append_cancel_right shape
  exact ⟨ctx,Δ,ty,D,localRead,site,extension,ordinary,term⟩

/-- Each physical query occurrence uses an ambient answer or an
approved proof of this same caller. Even repeated queries are retained. -/
theorem Event.citations (z : Event p q B i side env domain s t d) :
    ∃ (ports : ConversionReads.Ports)
      (fire : ConversionReads.Firing B.language q.context.reverse.length s t
        ((B.visit i).compiled.atSide side) ports),
      receipt fire = d ∧
      (∀ j : Fin ports.queries.length, let u := ports.queries.get j
        RelationReads.Available B.language env u ∨
          ∃ c ∈ z.supply.answers, c.use = u ∧ r.approved γ c) ∧
      ∀ ab ∈ ports.equalities,
        (equivalentSetoid (z.supply.provider env) B.language).r ab.1 ab.2 := by
  obtain ⟨ports,fire,same,⟨queries,pairs⟩,_⟩ := (ResolvedEquations.Use.instance_iff ..).mp z.valid
  refine ⟨_,fire,same,?_,pairs⟩
  intro j
  have seen := queries _ (List.get_mem _ j)
  rcases (RelationReads.extend_iff _ _).mp seen with localAnswer | cited
  · exact .inl localAnswer
  · obtain ⟨c,member,read⟩ := List.mem_map.mp cited
    exact .inr ⟨c,member,read,List.all_eq_true.mp z.supply.approved _ member⟩

#print axioms from_source
#print axioms Event.operand
#print axioms Event.citations

end Law
end Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading.ObjectProgram
