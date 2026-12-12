module

public import Mettapedia.Languages.Megalodon.ComparisonTypedSearch

@[expose] public section

/-! # Transporting a recorded source derivation through an evaluation context

The same nine frames have separate source term/type fields and physical atom
fields. Entering a binder extends one source namespace and shifts the other.
A path valid in that child context lifts through the parent with exactly the
same number of primitive uses and exactly the same recorded authorities.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.TypedSearch
open Mettapedia.GSLT.Compilation.EvaluationLocalWords.Payload (raw)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open RecordedPaths (ContextFrame Frame Move fill position readMove)
open TermDecoder (Vocabulary coversTerm coversType)
open AuthoredTerms (Spelling typeOf)
open AuthoredConversion (Places)
open RuleModuleBindings (Tm Tp)
open RuleModuleLazyConv (TermTrie erase)
open ConversionEvidence (MegRule MegPos fireAt)
open PlainConversion (defsOfTermTrie)

abbrev SourceFrame := ContextFrame Tm Tp

def SourceFrame.plug (f : SourceFrame) (x : Tm) : Tm := match f with
  | .function a => .app x a | .argument fn => .app fn x | .typeFunction a => .typeApp x a
  | .lambdaBody a => .lam a x | .typeLambdaBody => .typeLam x
  | .antecedent q => .imp x q | .consequent p => .imp p x
  | .forallBody a => .all a x | .typeForallBody => .typeAll x

def SourceFrame.inside (f : SourceFrame) (w : Places) : Places := match f with
  | .lambdaBody _ | .forallBody _ => w.underTerm
  | .typeLambdaBody | .typeForallBody => w.underType
  | _ => w

def SourceFrame.dictionary (f : SourceFrame) (v : Vocabulary) : Vocabulary := match f with
  | .lambdaBody _ | .forallBody _ | .typeLambdaBody | .typeForallBody => {v with bound := v.bound+1}
  | _ => v

def SourceFrame.wire (f : SourceFrame) (s : Spelling) (w : Places) : Frame := match f with
  | .function a => .function (raw (w.write s a)) | .argument fn => .argument (raw (w.write s fn))
  | .typeFunction a => .typeFunction (raw (typeOf s w.types a))
  | .lambdaBody a => .lambdaBody (raw (typeOf s w.types a)) | .typeLambdaBody => .typeLambdaBody
  | .antecedent q => .antecedent (raw (w.write s q)) | .consequent p => .consequent (raw (w.write s p))
  | .forallBody a => .forallBody (raw (typeOf s w.types a)) | .typeForallBody => .typeForallBody

theorem SourceFrame.write_plug (f : SourceFrame) (s : Spelling) (w : Places) (x : Tm) :
    raw (w.write s (f.plug x)) = (f.wire s w).fill (raw ((f.inside w).write s x)) := by cases f <;> rfl

/-- The excluded field or binder annotation also has to fit the dictionary. -/
def SourceFrame.support (f : SourceFrame) (v : Vocabulary) : Prop := match f with
  | .function a | .argument a | .antecedent a | .consequent a => coversTerm v v.bound a
  | .lambdaBody a | .typeFunction a | .forallBody a => coversType v v.bound a
  | .typeLambdaBody | .typeForallBody => True

theorem SourceFrame.covers_plug (f : SourceFrame) (v : Vocabulary) (x : Tm) :
    coversTerm v v.bound (f.plug x) ↔ f.support v ∧ coversTerm (f.dictionary v) (f.dictionary v).bound x := by
  cases f <;> simp [SourceFrame.plug,SourceFrame.support,SourceFrame.dictionary,coversTerm,TermDecoder.coversTerm_withBound,and_comm]

def Hop.under (h : Hop) (f : SourceFrame) (s : Spelling) (w : Places) : Hop :=
  let wire := f.wire s w
  let m := h.occurrence
  let u := h.use_
  { occurrence := {m with context := m.context ++ [wire]}
    use_ := {u with position := wire.direction :: u.position}
    target := f.plug h.target }

private theorem under_ends {m : Move} {a b : Tm} (f : SourceFrame) (s : Spelling) (w : Places)
    (eq : m.ends = some (raw ((f.inside w).write s a),raw ((f.inside w).write s b))) :
    ({m with context := m.context ++ [f.wire s w]} : Move).ends = some (raw (w.write s (f.plug a)),raw (w.write s (f.plug b))) := by
  rw [SourceFrame.write_plug,SourceFrame.write_plug]
  cases h : RecordedMeaning.sides m.record with
  | none => simp [Move.ends,h] at eq
  | some e =>
    obtain ⟨x,y⟩ := e
    cases back : m.backwards <;> simp [Move.ends,h,back] at eq ⊢ <;>
      exact ⟨by simpa [fill] using congrArg (f.wire s w).fill eq.1,by simpa [fill] using congrArg (f.wire s w).fill eq.2⟩

private theorem under_read {s w rows} (h : Hop) (f : SourceFrame)
    (parsed : readMove rows h.occurrence = some h.use_) :
    readMove rows (h.under f s w).occurrence = some (h.under f s w).use_ := by
  obtain ⟨event,read_,eq⟩ := Option.bind_eq_some_iff.mp parsed
  have actual : (⟨event,h.occurrence.backwards,position h.occurrence.context⟩ : Explanation.Use) = h.use_ := Option.some.inj eq
  simp [Hop.under,readMove,read_,←actual,position]

private theorem under_fire {tt : TermTrie} {rule : MegRule} {pos : MegPos} {x y : Tm}
    (step : fireAt (defsOfTermTrie tt) rule pos (erase x) = some (erase y)) (f : SourceFrame) (s : Spelling) (w : Places) :
    fireAt (defsOfTermTrie tt) rule ((f.wire s w).direction :: pos) (erase (f.plug x)) = some (erase (f.plug y)) := by
  cases f <;> simp [SourceFrame.wire,Frame.direction,SourceFrame.plug,erase,fireAt,step]

theorem Permitted.under {s tt w v rows a h b} (f : SourceFrame) (covered : f.support v)
    (step : Permitted s tt (f.inside w) (f.dictionary v) rows a h b) :
    Permitted s tt w v rows (f.plug a) (h.under f s w) (f.plug b) := by
  obtain ⟨rfl,mem,ends_,read_,fits,fired⟩ := step
  refine ⟨rfl,mem,under_ends f s w ends_,under_read h f read_,(f.covers_plug ..).mpr ⟨covered,fits⟩,?_⟩
  cases direction : h.use_.backwards <;> simp [Fires,direction] at fired <;>
    simpa [Fires,Hop.under,direction] using under_fire fired f s w

theorem Lifts.under {s tt w v rows a hs b} (f : SourceFrame) (covered : f.support v)
    (path : Lifts s tt (f.inside w) (f.dictionary v) rows a hs b) :
    Lifts s tt w v rows (f.plug a) (hs.map (fun h => h.under f s w)) (f.plug b) := by
  induction path with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (step.under f covered) ih

/-- Reversal uses the same physical record. Its destination is the
original source, which must itself be readable in this context. -/
def Hop.reverseTo (h : Hop) (source : Tm) : Hop :=
  let m := h.occurrence
  let u := h.use_
  { occurrence := {m with backwards := !m.backwards}
    use_ := {u with backwards := !u.backwards}
    target := source }

theorem Permitted.reverse {s tt w v rows a h b} (atSource : coversTerm v v.bound a)
    (step : Permitted s tt w v rows a h b) : Permitted s tt w v rows b (h.reverseTo a) a := by
  obtain ⟨rfl,mem,ends_,parsed,_,fired⟩ := step
  refine ⟨rfl,mem,?_,?_,atSource,?_⟩
  · cases e : RecordedMeaning.sides h.occurrence.record with
    | none => simp [Move.ends,e] at ends_
    | some sides_ =>
      obtain ⟨p,q⟩ := sides_
      cases back : h.occurrence.backwards <;> simp [Move.ends,e,back] at ends_ <;>
        simp [Hop.reverseTo,Move.ends,e,back,ends_.1,ends_.2]
  · obtain ⟨event,read_,eq⟩ := Option.bind_eq_some_iff.mp parsed
    have actual : (⟨event,h.occurrence.backwards,position h.occurrence.context⟩ : Explanation.Use) = h.use_ := Option.some.inj eq
    simp [Hop.reverseTo,readMove,read_,←actual]
  · cases back : h.use_.backwards <;> simpa [Hop.reverseTo,Fires,back] using fired

theorem Lifts.trans {s tt w v rows a b c hs ks} (p : Lifts s tt w v rows a hs b) (q : Lifts s tt w v rows b ks c) :
    Lifts s tt w v rows a (hs ++ ks) c := by
  induction p with | nil => exact q | cons step _ ih => exact .cons step (ih q)

def reversePath (a : Tm) : List Hop → List Hop
  | [] => []
  | h :: hs => reversePath h.target hs ++ [h.reverseTo a]

theorem Lifts.reverse {s tt w v rows a b hs} (path : Lifts s tt w v rows a hs b) (start : coversTerm v v.bound a) :
    Lifts s tt w v rows b (reversePath a hs) a := by
  induction path with
  | nil => exact .nil _
  | @cons x h y z rest step _ ih =>
    have target := step.1
    have readable := step.2.2.2.2.1
    subst y
    exact (ih readable).trans (.cons (step.reverse start) (.nil _))

theorem reversePath_length (a : Tm) (hs : List Hop) : (reversePath a hs).length = hs.length := by
  induction hs generalizing a with
  | nil => rfl
  | cons h hs ih => simp [reversePath,ih]

/-- Two evaluations that meet in a common source term give an article
under their combined primitive budgets, for any external proposal. -/
theorem meeting_article {s tt w v rows a b mid hs ks} (covered : coversTerm v v.bound b)
    (first : Lifts s tt w v rows a hs mid) (second : Lifts s tt w v rows b ks mid)
    (dictionary : v = TermDecoder.vocabulary tt a b) (hints : List Explanation.Use) :
    (withProposal hints s tt w a b rows (hs.length+ks.length)).isSome := by
  subst v
  exact withProposal_iff.mpr ⟨_,by simp [reversePath_length],first.trans (second.reverse covered)⟩

/-- Source equivalence here entails conversion in the original environment. -/
theorem Lifts.converts {s tt w v rows a b hs} (path : Lifts s tt w v rows a hs b) :
    PlainConversion.BetaEtaDeltaConv (defsOfTermTrie tt) (erase a) (erase b) := by
  obtain ⟨article,checked,_⟩ := path.linked.article
  have run := (Mettapedia.Logic.TierZero.ComputedConversion.checkedChain_iff (C := ConversionEvidence.megalodonComp (defsOfTermTrie tt)) |>.mp checked).2
  apply (ConversionEvidence.megalodonComp_eqvGen_iff ..).mp
  exact (Mettapedia.Logic.TierZero.ComputedConversion.check_iff_eqvGen (C := ConversionEvidence.megalodonComp (defsOfTermTrie tt)) ..).mp ⟨article.1,article.2,run⟩

theorem Lifts.recorded_replay {s tt w v rows a b hs} (path : Lifts s tt w v rows a hs b) :
    RecordedPaths.replay rows (raw (w.write s a)) (hs.map (·.occurrence)) = some (raw (w.write s b)) ∧
      Explanation.follows (w.write s a) (hs.map (·.use_)) = some (w.write s b) := by
  induction path with
  | nil => exact ⟨rfl,rfl⟩
  | @cons x h y z rest step _ ih =>
    obtain ⟨_,inside,ends_,parsed,_,_⟩ := step
    have applies := RecordedPaths.move_on_objects parsed ends_
    exact ⟨by simpa [RecordedPaths.replay,inside,ends_] using ih.1,
      by simpa [Explanation.follows,applies] using ih.2⟩

theorem Lifts.translates {s tt w v rows a b hs} (path : Lifts s tt w v rows a hs b) :
    Recording.translate s w v tt (w.write s a) (hs.map (·.use_)) = some (hs.map (Hop.edge tt)) := by
  induction path with
  | nil => rfl
  | @cons x h y z rest step _ ih =>
    obtain ⟨rfl,_,ends_,parsed,covered,_⟩ := step
    have applies := RecordedPaths.move_on_objects parsed ends_
    simp [Recording.translate,Hop.edge,applies,TermDecoder.read_written s w v h.target covered,ih]

abbrev ReadableTerm (v : Vocabulary) := {t : Tm // coversTerm v v.bound t}

def Retains (original compact : List Mettapedia.Languages.MeTTa.OSLFCore.Atom) : Prop :=
  ∀ record ∈ original, ∀ e, Recording.readEvent original record = some e →
    record ∈ compact ∧ Recording.readEvent compact record = some e

/-- Only records and their supporting reads need to survive publication. -/
theorem Lifts.retain {s tt w v rows compact a hs b} (keep : Retains rows compact)
    (path : Lifts s tt w v rows a hs b) : Lifts s tt w v compact a hs b := by
  induction path with
  | nil => exact .nil _
  | @cons x h y z rest step _ ih =>
    obtain ⟨target,member,ends_,parsed,covered,fired⟩ := step
    obtain ⟨e,read_,same⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨present,again_⟩ := keep _ member e read_
    apply Lifts.cons _ ih
    refine ⟨target,present,ends_,?_,covered,fired⟩
    simp [readMove,again_] at same ⊢
    exact same

theorem Lifts.moreRows {s tt w v rows more a hs b} (inc : rows ⊆ more) (path : Lifts s tt w v rows a hs b) :
    Lifts s tt w v more a hs b := path.retain fun _ mem _ read_ => ⟨inc mem,Recording.readEvent_mono inc read_⟩

/-- The existential answer persists after adding observations or increasing
the allowance, even when the two callers supply different advice. -/
theorem more_evidence {s tt w a b rows more n m} (inc : rows ⊆ more) (allowance : n ≤ m)
    (first second : List Explanation.Use) (accepted : (withProposal first s tt w a b rows n).isSome) :
    (withProposal second s tt w a b more m).isSome := by
  obtain ⟨hs,bound,path⟩ := withProposal_iff.mp accepted
  exact withProposal_iff.mpr ⟨hs,bound.trans allowance,path.moreRows inc⟩

/-- The equivalence of source terms generated by the recorded, locally
permitted paths at one binder placement and one dictionary. -/
def sourceSetoid (s : Spelling) (tt : TermTrie) (w : Places) (v : Vocabulary) (rows : List Mettapedia.Languages.MeTTa.OSLFCore.Atom) :
    Setoid (ReadableTerm v) where
  r a b := ∃ hs, Lifts s tt w v rows a.val hs b.val
  iseqv := ⟨fun a => ⟨[],.nil a.val⟩,
    fun {a _} ⟨hs,h⟩ => ⟨reversePath a.val hs,h.reverse a.property⟩,
    fun ⟨_,p⟩ ⟨_,q⟩ => ⟨_,p.trans q⟩⟩

abbrev Classes (s : Spelling) (tt : TermTrie) (w : Places) (v : Vocabulary) (rows) :=
  Quotient (sourceSetoid s tt w v rows)

/-- Placing a term in the hole induces a map on the two scope-indexed
quotients. The discarded field or annotation has its own support premise. -/
def SourceFrame.mapClass {s tt w v rows} (f : SourceFrame) (ok : f.support v) :
    Classes s tt (f.inside w) (f.dictionary v) rows → Classes s tt w v rows :=
  Quotient.map (fun x => (⟨f.plug x.val,(f.covers_plug ..).mpr ⟨ok,x.property⟩⟩ : ReadableTerm v))
    (fun {_ _} ⟨_,path⟩ => ⟨_,path.under f ok⟩)

theorem Lifts.physical {s tt w v rows a hs b} (p : Lifts s tt w v rows a hs b) :
    RecordedPaths.Path {x | x ∈ rows} (raw (w.write s a)) (raw (w.write s b)) := by
  induction p with
  | nil => exact .refl _
  | @cons x h y z rest step _ ih =>
    obtain ⟨_,mem,ends_,_,_,_⟩ := step
    apply Relation.EqvGen.trans _ _ _ _ ih
    cases e : RecordedMeaning.sides h.occurrence.record with
    | none => simp [Move.ends,e] at ends_
    | some pair_ =>
      obtain ⟨l,r⟩ := pair_
      cases dir : h.occurrence.backwards <;> simp [Move.ends,e,dir] at ends_
      · exact .rel _ _ ⟨_,mem,l,r,e,h.occurrence.context,ends_.1.symm,ends_.2.symm⟩
      · exact .symm _ _ (.rel _ _ ⟨_,mem,l,r,e,h.occurrence.context,ends_.2.symm,ends_.1.symm⟩)

/-- Forgetting scope preserves every authorized source path. -/
def encodeClass {s tt w v rows} : Classes s tt w v rows → RecordedPaths.Classes {x | x ∈ rows} :=
  Quotient.map (fun x => raw (w.write s x.val)) (fun {_ _} ⟨_,path⟩ => path.physical)

/-- Source placement and physical placement commute with encoding on
classes. This expresses only transport of admissible paths. -/
theorem encode_under {s tt w v rows} (f : SourceFrame) (ok : f.support v)
    (x : Classes s tt (f.inside w) (f.dictionary v) rows) :
    encodeClass (f.mapClass ok x) = RecordedPaths.frameMap (f.wire s w) (encodeClass x) := by
  induction x using Quotient.inductionOn with
  | _ t => exact congrArg (Quotient.mk _) (f.write_plug s w t.val)

end Mettapedia.Languages.Megalodon.ComparisonText.TypedSearch
