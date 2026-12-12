module

public import Mettapedia.Languages.Megalodon.ComparisonTypedContexts
public import Mettapedia.Languages.Megalodon.ComparisonSourceScope
public import Mettapedia.Languages.Megalodon.ComparisonEtaQualification

@[expose] public section

/-! # Lifting the recorded primitive operations into a source placement

A record supplies its source law and its physical endpoints. For beta the
lift computes the source substitution, for eta it builds the expansion in
the correct namespace, and for unfolding it consults the original trie.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.SourceFirings
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Substitution (instantiateBVar liftBVars)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.Compilation.EvaluationLocalWords.Payload (raw)
open RuleModuleBindings (Name Tm Tp UNat)
open RuleModuleLazyConv
open ConversionEvidence (MegRule fireAt fireRoot)
open AuthoredTerms (Spelling termOf typeOf)
open AuthoredConversion (Places)
open TermDecoder (Vocabulary inScope coversTerm coversType)
open TypedSearch (Hop Permitted Lifts)

/-- The two independent source index bounds and the kernel's condition on
term variables in type abstractions. -/
def Ready (v : Vocabulary) (t : Tm) : Prop := inScope v v.bound v.bound t ∧ tmBindClosed t = true

theorem Ready.readable {v t} (ok : Ready v t) : coversTerm v v.bound t :=
  TermDecoder.inScope_covers le_rfl le_rfl ok.1

/-- Every available body fits in the local reading dictionary. -/
def Globals (tt : TermTrie) (v : Vocabulary) := ∀ name rank ty body,
  ttGetRankedFn tt name = .defn rank ty body → inScope v v.bound v.bound body

theorem Globals.initial (tt : TermTrie) (a b : Tm) : Globals tt (TermDecoder.vocabulary tt a b) := by
  intro name rank ty body defined
  have found : DerivedComparison.unfolding (ttGetRankedFn tt name) = some (rank.toNat,body) := by rw [defined]; rfl
  rw [← AuthoredConversion.entries_find] at found
  obtain ⟨⟨n,e⟩,inside,selected⟩ := List.exists_of_findSome?_eq_some found
  by_cases same : n = name
  · subst n; simp only [ite_true] at selected
    exact (TermDecoder.definition_inScope tt a b inside selected).2
  · simp [same] at selected

theorem Globals.under {tt v} (base : Globals tt v) (f : TypedSearch.SourceFrame) : Globals tt (f.dictionary v) := by
  intro name rank ty body found
  have ok := base name rank ty body found
  cases f <;> first | exact ok | exact (TermDecoder.inScope_withBound ..).mpr (TermDecoder.inScope_mono (Nat.le_succ _) (Nat.le_succ _) ok)

/-- A physical record passes the rule, guard and object checker at both
named endpoints with the stated primitive label. -/
def Offered (rows : List Atom) (k : MegRule) (p q : Pattern) : Prop :=
  ∃ rec_ ∈ rows, Recording.readEvent rows rec_ = some ⟨k,p,q⟩

abbrev Path (s : Spelling) (tt : TermTrie) (w : Places) (v : Vocabulary) (rows : List Atom) (a b : Tm) :=
  ∃ hs, Lifts s tt w v rows a hs b

theorem root {s tt w v rows a b k} (issued : Offered rows k (w.write s a) (w.write s b))
    (readable : coversTerm v v.bound b) (fired : fireRoot (PlainConversion.defsOfTermTrie tt) k (erase a) = some (erase b)) :
    ∃ h, Permitted s tt w v rows a h b := by
  obtain ⟨rec_,stored,parsed⟩ := issued
  let move : RecordedPaths.Move := ⟨rec_,false,[]⟩
  let use_ : Explanation.Use := ⟨⟨k,w.write s a,w.write s b⟩,false,[]⟩
  refine ⟨⟨move,use_,b⟩,rfl,stored,?_,?_,readable,fired⟩
  · simp [move,RecordedPaths.Move.ends,Recording.readEvent_endpoints parsed,RecordedPaths.fill]
  · simp [move,use_,RecordedPaths.readMove,parsed,RecordedPaths.position]

theorem term_beta {s tt w v rows dom body arg}
    (ready : Ready v (.app (.lam dom body) arg))
    (issued : Offered rows .beta (w.write s (.app (.lam dom body) arg))
      (instantiateBVar (w.write s arg) (w.underTerm.write s body))) :
    Ready v (tmInst 0 arg body) ∧ ∃ h, Permitted s tt w v rows (.app (.lam dom body) arg) h (tmInst 0 arg body) := by
  obtain ⟨⟨⟨_,bb⟩,ax⟩,good⟩ := ready
  simp only [tmBindClosed,Bool.and_eq_true] at good
  have result : Ready v (tmInst 0 arg body) := ⟨TermDecoder.substitute_term (d := 0) bb ax,tmBindClosed_inst good.2 good.1⟩
  have equation := AuthoredTerms.instantiate_term (s := s) (ρ := w.terms) (τ := w.types) (x := arg) good.1
  refine ⟨result,root (equation ▸ issued) result.readable ?_⟩
  simp [fireRoot,erase,erase_inst_of_bindClosed good.1]

theorem type_beta {s tt w v rows body arg}
    (ready : Ready v (.typeApp (.typeLam body) arg))
    (issued : Offered rows .tbeta (w.write s (.typeApp (.typeLam body) arg))
      (instantiateBVar (typeOf s w.types arg) (w.underType.write s body))) :
    Ready v (tmTInst 0 arg body) ∧ ∃ h, Permitted s tt w v rows (.typeApp (.typeLam body) arg) h (tmTInst 0 arg body) := by
  obtain ⟨⟨bb,ax⟩,good⟩ := ready
  simp only [tmBindClosed,Bool.and_eq_true] at good
  have result : Ready v (tmTInst 0 arg body) := ⟨TermDecoder.substitute_types_in_term (d := 0) bb ax,by simpa using good.2⟩
  have equation := AuthoredTerms.instantiate_type (s := s) (ρ := w.terms) (τ := w.types) arg body
  refine ⟨result,root (equation ▸ issued) result.readable ?_⟩
  simp [fireRoot,erase,erase_tinst]

theorem unfold_name {s tt w v rows name rank ty body} (closed : ClosedProtDefs tt) (globals : Globals tt v)
    (found : ttGetRankedFn tt name = .defn rank ty body)
    (issued : Offered rows .unfold (w.write s (.named name)) (termOf s id id body)) :
    Ready v body ∧ ∃ h, Permitted s tt w v rows (.named name) h body := by
  have entry := ttGetRankedFn_def_imp_ttGetFn found
  obtain ⟨terms,types,prot⟩ := closed name ty body entry
  have result : Ready v body := ⟨globals _ _ _ _ found,tmBindClosed_of_prot prot⟩
  have body_ : termOf s id id body = w.write s body := AuthoredTerms.termOf_closed terms types
  exact ⟨result,root (body_ ▸ issued) result.readable (by simp [fireRoot,erase,PlainConversion.defsOfTermTrie,entry])⟩

/-- Source bodies compared at eta. Both use a fresh index zero in their
own namespace. -/
def termEtaBody (t : Tm) := Tm.app (tmShift 0 1 t) (.db .z)
def typeEtaBody (t : Tm) := Tm.typeApp (tmTShift 0 1 t) (.var .z)

theorem term_eta {s tt w v rows dom t} (ready : Ready v t) (domain_ : coversType v v.bound dom)
    (issued : Offered rows .eta (.apply "Lam" [typeOf s w.types dom,.lambda none (AuthoredConversion.EtaQualification.expand .term (w.write s t))]) (w.write s t)) :
    Ready ({v with bound := v.bound+1}) (termEtaBody t) ∧ coversTerm v v.bound (.lam dom (termEtaBody t)) ∧ ∃ h, Permitted s tt w v rows (.lam dom (termEtaBody t)) h t := by
  have fits := TermDecoder.shift_term ready.1 0 1
  have inner : Ready {v with bound := v.bound+1} (termEtaBody t) := by
    refine ⟨(TermDecoder.inScope_withBound ..).mpr ⟨TermDecoder.inScope_mono le_rfl (Nat.le_succ _) fits,by simp [inScope]⟩,?_⟩
    simpa [termEtaBody,tmBindClosed] using tmBindClosed_shift (c := 0) (k := 1) ready.2
  have equation : w.write s (.lam dom (termEtaBody t)) = .apply "Lam" [typeOf s w.types dom,.lambda none (AuthoredConversion.EtaQualification.expand .term (w.write s t))] := by
    simp [Places.write,termEtaBody,termOf,AuthoredConversion.EtaQualification.expand,AuthoredConversion.EtaQualification.Family.application,←AuthoredTerms.lift_term,AuthoredTerms.under]
  refine ⟨inner,⟨domain_,(TermDecoder.coversTerm_withBound ..).mp inner.readable⟩,root (equation ▸ issued) ready.readable ?_⟩
  change ConversionEvidence.eUnshift 0 (erase (tmShift 0 1 t)) = some (erase t)
  exact (ConversionEvidence.eUnshift_eq_some_iff ..).mpr (erase_shift ..)

theorem type_eta {s tt w v rows t} (ready : Ready v t)
    (issued : Offered rows .teta (.apply "TypeLam" [.lambda none (AuthoredConversion.EtaQualification.expand .type (w.write s t))]) (w.write s t)) :
    Ready ({v with bound := v.bound+1}) (typeEtaBody t) ∧ coversTerm v v.bound (.typeLam (typeEtaBody t)) ∧ ∃ h, Permitted s tt w v rows (.typeLam (typeEtaBody t)) h t := by
  have fits := TermDecoder.shift_types_in_term ready.1 0 1
  have inner : Ready {v with bound := v.bound+1} (typeEtaBody t) := by
    refine ⟨(TermDecoder.inScope_withBound ..).mpr ⟨TermDecoder.inScope_mono (Nat.le_succ _) le_rfl fits,by simp [coversType]⟩,?_⟩
    simpa [typeEtaBody,tmBindClosed] using (tmBindClosed_tshift 0 1 t).trans ready.2
  have equation : w.write s (.typeLam (typeEtaBody t)) = .apply "TypeLam" [.lambda none (AuthoredConversion.EtaQualification.expand .type (w.write s t))] := by
    simp [Places.write,typeEtaBody,termOf,AuthoredConversion.EtaQualification.expand,AuthoredConversion.EtaQualification.Family.application,←AuthoredTerms.lift_type,typeOf,AuthoredTerms.under]
  refine ⟨inner,(TermDecoder.coversTerm_withBound ..).mp inner.readable,root (equation ▸ issued) ready.readable ?_⟩
  change ConversionEvidence.etUnshift 0 (erase (tmTShift 0 1 t)) = some (erase t)
  exact (ConversionEvidence.etUnshift_eq_some_iff ..).mpr (erase_tshift ..)

end Mettapedia.Languages.Megalodon.ComparisonText.SourceFirings
