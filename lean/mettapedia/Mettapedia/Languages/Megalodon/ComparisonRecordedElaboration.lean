module

public import Mettapedia.Languages.Megalodon.ComparisonRecordedEvents
public import Mettapedia.Languages.Megalodon.ComparisonRecordedSearch

@[expose] public section

/-! # From recorded wire occurrences to object-level proof steps

Each frame of a physical occurrence determines a direction in the guest term.
Reading the original parent fixes the other field and any binder annotation.
Replacing the child and writing the result rebuilds the exact physical parent.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.RecordedPaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.Compilation
open EvaluationLocalWords.Payload (raw raw_injective)
open ConversionEvidence (MegDir MegPos)
open Explanation (replaceAt)

def Frame.direction : Frame → MegDir
  | .function _ => .appL | .argument _ => .appR | .typeFunction _ => .typeApp
  | .lambdaBody _ => .lam | .typeLambdaBody => .typeLam | .antecedent _ => .impL
  | .consequent _ => .impR | .forallBody _ => .all | .typeForallBody => .typeAll

def position (frames : List Frame) : MegPos := frames.reverse.map Frame.direction

private theorem parent_read (f : Frame) {a : Atom} {t : Pattern} (eq : f.fill a = raw t) :
    ∃ (inner : Pattern) (build : Pattern → Pattern), a = raw inner ∧
      (∀ p, f.fill (raw p) = raw (build p)) ∧ ∀ x y ds z, replaceAt x y ds inner = some z →
        replaceAt x y (f.direction :: ds) t = some (build z) := by
  cases f <;> simp only [Frame.fill,app,typeApp,lam,typeLam,imp,all,typeAll,con,ap,
    EvaluationLocalWords.PortRules.cells,List.foldr_cons,List.foldr_nil,ap_raw,cell_args,nil_args,lam_raw,
    none_opt,str_eq] at eq
  · obtain ⟨_,_,rfl,rfl,x,_,rfl,rfl,y,_,rfl,rfl,rfl⟩ := eq
    refine ⟨x,fun z => .apply "App" [z,y],rfl,fun _ => rfl,?_⟩
    intro old new ds z hit
    change (replaceAt old new ds x).bind (fun z => some (Pattern.apply "App" [z,y])) = _
    rw [hit]; rfl
  · obtain ⟨_,_,rfl,rfl,x,_,rfl,rfl,y,_,rfl,rfl,rfl⟩ := eq
    refine ⟨y,fun z => .apply "App" [x,z],rfl,fun _ => rfl,?_⟩
    intro old new ds z hit
    change (replaceAt old new ds y).bind (fun z => some (Pattern.apply "App" [x,z])) = _
    rw [hit]; rfl
  · obtain ⟨_,_,rfl,rfl,x,_,rfl,rfl,y,_,rfl,rfl,rfl⟩ := eq
    refine ⟨x,fun z => .apply "TypeApp" [z,y],rfl,fun _ => rfl,?_⟩
    intro old new ds z hit
    change (replaceAt old new ds x).bind (fun z => some (Pattern.apply "TypeApp" [z,y])) = _
    rw [hit]; rfl
  · obtain ⟨_,_,rfl,rfl,x,_,rfl,rfl,_,_,rfl,⟨_,y,rfl,rfl,rfl⟩,rfl⟩ := eq
    refine ⟨y,fun z => .apply "Lam" [x,.lambda none z],rfl,fun _ => rfl,?_⟩
    intro old new ds z hit
    change (replaceAt old new ds y).bind (fun z => some (Pattern.apply "Lam" [x,.lambda none z])) = _
    rw [hit]; rfl
  · obtain ⟨_,_,rfl,rfl,_,_,rfl,⟨_,y,rfl,rfl,rfl⟩,rfl⟩ := eq
    refine ⟨y,fun z => .apply "TypeLam" [.lambda none z],rfl,fun _ => rfl,?_⟩
    intro old new ds z hit
    change (replaceAt old new ds y).bind (fun z => some (Pattern.apply "TypeLam" [.lambda none z])) = _
    rw [hit]; rfl
  · obtain ⟨_,_,rfl,rfl,x,_,rfl,rfl,y,_,rfl,rfl,rfl⟩ := eq
    refine ⟨x,fun z => .apply "Imp" [z,y],rfl,fun _ => rfl,?_⟩
    intro old new ds z hit
    change (replaceAt old new ds x).bind (fun z => some (Pattern.apply "Imp" [z,y])) = _
    rw [hit]; rfl
  · obtain ⟨_,_,rfl,rfl,x,_,rfl,rfl,y,_,rfl,rfl,rfl⟩ := eq
    refine ⟨y,fun z => .apply "Imp" [x,z],rfl,fun _ => rfl,?_⟩
    intro old new ds z hit
    change (replaceAt old new ds y).bind (fun z => some (Pattern.apply "Imp" [x,z])) = _
    rw [hit]; rfl
  · obtain ⟨_,_,rfl,rfl,x,_,rfl,rfl,_,_,rfl,⟨_,y,rfl,rfl,rfl⟩,rfl⟩ := eq
    refine ⟨y,fun z => .apply "All" [x,.lambda none z],rfl,fun _ => rfl,?_⟩
    intro old new ds z hit
    change (replaceAt old new ds y).bind (fun z => some (Pattern.apply "All" [x,.lambda none z])) = _
    rw [hit]; rfl
  · obtain ⟨_,_,rfl,rfl,_,_,rfl,⟨_,y,rfl,rfl,rfl⟩,rfl⟩ := eq
    refine ⟨y,fun z => .apply "TypeAll" [.lambda none z],rfl,fun _ => rfl,?_⟩
    intro old new ds z hit
    change (replaceAt old new ds y).bind (fun z => some (Pattern.apply "TypeAll" [.lambda none z])) = _
    rw [hit]; rfl

/-- Replacing a recorded object below any sequence of the nine physical
frames gives exactly the independent replacement in the guest term. -/
theorem replace_inside (c : List Frame) {a b t : Pattern} (source : fill c (raw a) = raw t) :
    ∃ z, fill c (raw b) = raw z ∧ replaceAt a b (position c) t = some z := by
  induction c using List.reverseRecOn generalizing t with
  | nil =>
    have eq : a = t := raw_injective source
    subst t; exact ⟨b,rfl,by simp [position,replaceAt]⟩
  | append_singleton c f ih =>
    have outer : f.fill (fill c (raw a)) = raw t := by simpa [fill] using source
    obtain ⟨inner,build,shape,encode,update⟩ := parent_read f outer
    obtain ⟨z,wire,changed⟩ := ih shape
    refine ⟨build z,?_,?_⟩
    · simpa only [fill,List.foldl_append,List.foldl_cons,List.foldl_nil] using (congrArg f.fill wire).trans (encode z)
    · simpa [position] using update a b (position c) z changed

open RecordedMeaning (sides)

def readMove (rows : List Atom) (m : Move) : Option Explanation.Use := do
  return ⟨← Recording.readEvent rows m.record,m.backwards,position m.context⟩

private theorem sides_tag {q x y} (eq : sides q = some (x,y)) : ProgramText.Recording.head q = some Recording.tag := by
  unfold sides at eq
  split at eq <;> first | rfl | contradiction

/-- The wire occurrence and the guest use have identical input and output
objects whenever the row and its address pass their readers. -/
theorem move_on_objects {rows : List Atom} {m : Move} {u : Explanation.Use} {a b : Pattern}
    (parsed : readMove rows m = some u) (ends_ : m.ends = some (raw a,raw b)) : u.apply a = some b := by
  obtain ⟨e,decoded,exact_⟩ := Option.bind_eq_some_iff.mp parsed
  obtain rfl : (⟨e,m.backwards,position m.context⟩ : Explanation.Use) = u := Option.some.inj exact_
  have wire := Recording.readEvent_endpoints decoded
  cases flag : m.backwards
  all_goals
    simp [Move.ends,wire,flag] at ends_
    obtain ⟨start,finish⟩ := ends_
    obtain ⟨z,after_,changed⟩ := replace_inside m.context start (b := _)
    have eq := raw_injective (after_.symm.trans finish)
    simpa [Explanation.Use.apply,flag,eq] using changed

/-- A whole replay lifts through the physical object encoding. Each
referenced record is read at the same store as the original verdict. -/
private theorem lift_replay (rows : List Atom)
    (readable : ∀ rec_ ∈ rows, ProgramText.Recording.head rec_ = some Recording.tag →
      ∃ e, Recording.readEvent rows rec_ = some e ∧ sides rec_ = some (raw e.source,raw e.target))
    {t : Pattern} {wire moves} (ok : replay rows (raw t) moves = some wire) :
    ∃ uses z, moves.mapM (readMove rows) = some uses ∧ wire = raw z ∧ Explanation.follows t uses = some z := by
  induction moves generalizing t with
  | nil => exact ⟨[],t,rfl,(Option.some.inj ok).symm,rfl⟩
  | cons m rest ih =>
    classical
    by_cases inside : m.record ∈ rows
    · cases parts_ : sides m.record with
      | none => simp [replay,inside,Move.ends,parts_] at ok
      | some ab =>
        obtain ⟨e,decoded,ends_⟩ := readable m.record inside (sides_tag parts_)
        let use_ : Explanation.Use := ⟨e,m.backwards,position m.context⟩
        let src := if m.backwards then e.target else e.source
        let dst := if m.backwards then e.source else e.target
        have read_ : readMove rows m = some use_ := by simp [readMove,use_,decoded]
        have end_ : m.ends = some (fill m.context (raw src),fill m.context (raw dst)) := by
          cases flag : m.backwards <;> simp [Move.ends,ends_,src,dst,flag]
        by_cases align : fill m.context (raw src) = raw t
        · obtain ⟨z,wire_,one⟩ := replace_inside m.context (b := dst) align
          have applies : use_.apply t = some z := by
            cases flag : m.backwards <;> simpa [use_,Explanation.Use.apply,flag,src,dst] using one
          have tail_ : replay rows (raw z) rest = some wire := by simpa [replay,inside,end_,align,wire_] using ok
          obtain ⟨uses,out,parsed,result,follow⟩ := ih tail_
          refine ⟨use_ :: uses,out,by simp [List.mapM_cons,read_,parsed],result,?_⟩
          simpa [Explanation.follows,applies] using follow
        · simp [replay,inside,end_,align] at ok
    · simp [replay,inside] at ok

open AuthoredTerms (Spelling)
open AuthoredConversion (Places)
open RuleModuleBindings (Tm)
open RuleModuleLazyConv (TermTrie)
open EvaluationLocalWords.FiniteRounds (Meter)

/-- Every wire transcript for a delivered question can be read as a guest
transcript with the same directions, positions and exact object endpoints. -/
theorem uses_of_replay {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q limit rows ms}
    (qualified : Recording.read (asked s tt w a b) script = some q)
    (finished : (Recording.run limit q.initial).outcome = some rows)
    (ok : replay rows (raw (w.write s a)) ms = some (raw (w.write s b))) :
    ∃ uses, ms.mapM (readMove rows) = some uses ∧ Explanation.follows (w.write s a) uses = some (w.write s b) := by
  obtain ⟨n,_,_,_,snapshot⟩ := EvaluationLocalWords.FiniteRounds.Observer.outcome_iff.mp finished
  have readable rec_ (inside : rec_ ∈ rows) (tagged : ProgramText.Recording.head rec_ = some Recording.tag) :=
    snapshot.symm ▸ Recording.readable_record qualified n tagged (snapshot ▸ inside)
  obtain ⟨uses,z,parsed,eq,follow⟩ := lift_replay rows readable ok
  exact ⟨uses,parsed,raw_injective eq ▸ follow⟩

/-- The verified reference recovery produces actual object moves without a
caller-supplied bound. The proof of positivity is erased from the program. -/
def objectTranscript {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q limit rows}
    (qualified : Recording.read (asked s tt w a b) script = some q)
    (finished : (Recording.run limit q.initial).outcome = some rows)
    (positive : Query.readout (Recording.run limit q.initial) = .answer true) : List Explanation.Use :=
  let ms := recover qualified finished positive
  let valid := (recover_spec qualified finished positive).1
  let exists_ := uses_of_replay qualified finished valid
  (ms.mapM (readMove rows)).get (Option.isSome_iff_exists.mpr ⟨exists_.choose,exists_.choose_spec.1⟩)

theorem objectTranscript_spec {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q limit rows}
    (qualified : Recording.read (asked s tt w a b) script = some q)
    (finished : (Recording.run limit q.initial).outcome = some rows)
    (positive : Query.readout (Recording.run limit q.initial) = .answer true) :
    Explanation.follows (w.write s a) (objectTranscript qualified finished positive) = some (w.write s b) := by
  obtain ⟨us,read_,path⟩ := uses_of_replay qualified finished (recover_spec qualified finished positive).1
  simpa [objectTranscript,read_] using path

end Mettapedia.Languages.Megalodon.ComparisonText.RecordedPaths
