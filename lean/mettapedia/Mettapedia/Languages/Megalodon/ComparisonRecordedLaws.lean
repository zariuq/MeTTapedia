module

public import Mettapedia.Languages.Megalodon.ComparisonRecordedEvents
import all Mettapedia.Languages.Megalodon.ComparisonRecordedMeaning
import all Init.Data.ToString.Basic
import all Init.Data.Repr

@[expose] public section

/-! # The law named by each physical contraction

A real record gives both particular terms and the operation relating them.
The scope library supplies substitution and lifting. A definition body
comes from the original kernel trie. This characterization holds in the
snapshot in which the firing is observed.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.Recording
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Substitution (instantiateBVar instantiateBVarAt liftBVars)
open Mettapedia.GSLT.Compilation
open EvaluationLocalWords.Publication (form)
open EvaluationLocalWords.PortRules (str cells)
open EvaluationLocalWords.Payload (raw)
open EvaluationLocalWords.Frames (substitute)
open EvaluationLocalWords.FiniteRounds (begin_)
open EvaluationLocalWords.SetExecution (rounds finite_round_iff)
open ProgramText (Rule)
open ProgramText.Scope (zero succ three)
open Mettapedia.GSLT.Control.Comparison (Language)
open EvaluationComparison (Key)
open ConversionEvidence (MegRule)
open AuthoredTerms (Spelling termOf)
open AuthoredConversion (Places)
open RuleModuleBindings (Name Tm Tp)
open RuleModuleLazyConv (TermTrie ttGetRankedFn)
open Schema

inductive Instance (s : Spelling) (tt : TermTrie) : MegRule → Atom → Atom → Prop
  | beta (d b x : Pattern) : Instance s tt .beta (app (lam (raw d) (raw b)) (raw x)) (raw (instantiateBVar x b))
  | typeBeta (b x : Pattern) : Instance s tt .tbeta (typeApp (typeLam (raw b)) (raw x)) (raw (instantiateBVar x b))
  | eta (d t : Pattern) : Instance s tt .eta (lam (raw d) (app (raw (liftBVars 0 1 t)) (bv zero))) (raw t)
  | typeEta (t : Pattern) : Instance s tt .teta (typeLam (typeApp (raw (liftBVars 0 1 t)) (bv zero))) (raw t)
  | unfold (n : Name) (i : Nat) (body : Tm) (defined : DerivedComparison.unfolding (ttGetRankedFn tt n) = some (i,body)) :
      Instance s tt .unfold (raw (.apply "Named" [.fvar (s.name n)])) (raw (termOf s id id body))

variable {s : Spelling} {tt : TermTrie} {L : Language Pattern Key} {l r : Pattern}
private abbrev TrueRow (L : Language Pattern Key) (s : Spelling) (tt : TermTrie) (l r : Pattern) := Fact L (declared s tt) l r

private theorem beta_record {z a b x k y} (state_ : TrueRow L s tt l r (form "at" [z,reduce (app (lam a b) x) k]))
    (answer : TrueRow L s tt l r (form "answer" [.symbol "instantiate",form "," [.symbol "z",x,b],y])) :
    Instance s tt .beta (app (lam a b) x) y := by
  obtain ⟨obj,enc⟩ := RecordedMeaning.reduce_arg state_
  simp only [app,lam,con,ap,cells,List.foldr_cons,List.foldr_nil,ap_raw,cell_args,nil_args,lam_raw,none_opt,str_eq] at enc
  obtain ⟨_,_,_,_,_,_,_,⟨_,_,_,_,d,_,_,rfl,_,_,_,⟨_,body,_,_,rfl⟩,_⟩,arg,_,_,rfl,_⟩ := enc
  rw [instance_eq (fact_reply answer)]; exact .beta d body arg

private theorem type_beta_record {z b x k y} (state_ : TrueRow L s tt l r (form "at" [z,reduce (typeApp (typeLam b) x) k]))
    (answer : TrueRow L s tt l r (form "answer" [.symbol "instantiate",form "," [.symbol "z",x,b],y])) :
    Instance s tt .tbeta (typeApp (typeLam b) x) y := by
  obtain ⟨obj,enc⟩ := RecordedMeaning.reduce_arg state_
  simp only [typeApp,typeLam,con,ap,cells,List.foldr_cons,List.foldr_nil,ap_raw,cell_args,nil_args,lam_raw,none_opt,str_eq] at enc
  obtain ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,⟨_,body,_,_,rfl⟩,_⟩,arg,_,_,rfl,_⟩ := enc
  rw [instance_eq (fact_reply answer)]; exact .typeBeta body arg

private theorem unfolded {h i t} (laws : Laws L (declared s tt)) (seen : TrueRow L s tt l r (form "entry" [h,form "body" [i,t]])) :
    Instance s tt .unfold h t := by
  rcases fact_entry seen with ⟨_,_,eq,_⟩ | ⟨u,v,j,rfl,slot,waits⟩
  · cases eq
  · have exists_ : ∃ x rank target, u = .apply "Named" [x] ∧ (rank,x,target) ∈ declared s tt := by
      by_contra absent
      have folded := laws.folded (h := u) fun x e rank target found => absent ⟨x,rank,target,e,found⟩
      rw [folded] at waits; contradiction
    obtain ⟨x,rank,target,rfl,decl⟩ := exists_
    have same := Option.some.inj (waits.symm.trans (laws.defined decl))
    obtain ⟨n,e,b,member,defines,rfl,rfl⟩ := mem_declared s decl
    have body_ := congrArg Prod.snd same
    have wire := (List.cons.inj (List.cons.inj (form_eq.mp slot).2).2).1
    change v = termOf s id id b at body_
    rw [wire,body_]
    exact .unfold n rank b (entry_get member defines)

private theorem term_view {dom h k f b g} (domain_ : RecordedMeaning.Object dom)
    (rebuilt : TrueRow L s tt l r (form "whole" [h,k,f,b]))
    (answer : TrueRow L s tt l r (form "answer" [.symbol "lift",form "," [.symbol "z",form "s" [.symbol "z"],f],g])) :
    Instance s tt .eta (lam dom (app g (form "bv" [.symbol "z"]))) f := by
  obtain ⟨a,rfl⟩ := domain_
  obtain ⟨t,rfl⟩ := RecordedMeaning.whole_arg rebuilt
  rw [lifted_eq (fact_reply answer)]; exact .eta a t

private theorem type_view {h k f b g} (rebuilt : TrueRow L s tt l r (form "whole" [h,k,f,b]))
    (answer : TrueRow L s tt l r (form "answer" [.symbol "lift",form "," [.symbol "z",form "s" [.symbol "z"],f],g])) :
    Instance s tt .teta (typeLam (typeApp g (form "bv" [.symbol "z"]))) f := by
  obtain ⟨t,rfl⟩ := RecordedMeaning.whole_arg rebuilt
  rw [lifted_eq (fact_reply answer)]; exact .typeEta t

private def Sound (L : Language Pattern Key) (s : Spelling) (tt : TermTrie) (l r : Pattern)
    (p : Rule × Option Primitive) := ∀ σ : String → Atom,
    (∀ x ∈ p.1.reads, TrueRow L s tt l r (substitute σ x)) →
    match p.2 with | none => True | some (k,a,b) => Instance s tt k (substitute σ a) (substitute σ b)

set_option maxHeartbeats 2400000 in
private theorem group_sound (s : Spelling) (tt : TermTrie) (l r) (laws : Laws L (declared s tt)) :
    (∀ p ∈ steps, Sound L s tt l r p) ∧ (∀ p ∈ unfoldings, Sound L s tt l r p) ∧ (∀ p ∈ expansions, Sound L s tt l r p) := by
  refine ⟨?_,?_,?_⟩ <;> split_comparison_schemas
  all_goals simplify_comparison_ports
  all_goals grind [beta_record,type_beta_record,unfolded,term_view,type_view,RecordedMeaning.domain_left,RecordedMeaning.domain_right]

private theorem firing_law {rule : Rule} {template} (selected : note rule = some template) (σ : String → Atom)
    (laws : Laws L (declared s tt)) (reads : ∀ x ∈ rule.reads, TrueRow L s tt l r (substitute σ x)) :
    ∃ k a b, primitive template = some (k,a,b) ∧ Instance s tt k (substitute σ a) (substitute σ b) := by
  have cert : observations.all (fun (d,t) => comparison.contains d && (primitive t).isSome) = true := by decide +kernel
  have valid := List.all_eq_true.mp cert _ (note_registered selected)
  simp only [Bool.and_eq_true,List.contains_iff_mem,Option.isSome_iff_exists] at valid
  obtain ⟨member,⟨⟨k,a,b⟩,printed⟩⟩ := valid
  have inside := List.mem_map_of_mem (f := annotatedRule) member
  rw [registry] at inside
  have sound : Sound L s tt l r (annotatedRule rule) := by
    obtain ⟨m,u,e⟩ := group_sound s tt l r laws
    simp only [List.mem_append] at inside
    rcases inside with (((h | h) | h) | h) | h
    · exact m _ h
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp h; rw [←eq]; exact fun _ _ => trivial
    · exact u _ h
    · exact e _ h
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp h; rw [←eq]; exact fun _ _ => trivial
  have law := sound σ reads
  exact ⟨k,a,b,printed,by simpa [annotatedRule,selected,printed] using law⟩

/-- The encoded rule really computes the stored substitution, expansion or
definition at every finite public snapshot. -/
theorem snapshot_law {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q}
    (qualified : read (asked s tt w a b) script = some q) (n : Nat) {rec_ k x y}
    (present : rec_ ∈ (ProgramText.Execution.stage rules (begin_ q.initial) n).rows)
    (tagged : primitive rec_ = some (k,x,y)) : Instance s tt k x y := by
  have head_ : ProgramText.Recording.head rec_ = some tag := by
    have ok := RecordedMeaning.primitive_sides tagged
    unfold RecordedMeaning.sides at ok; split at ok <;> first | rfl | contradiction
  cases n with
  | zero =>
    obtain ⟨eq,_⟩ := loaded qualified
    have member : rec_ ∈ q.initial := by simpa [ProgramText.Execution.stage,begin_] using present
    exact False.elim (seed_clean s tt w a b _ (eq ▸ List.mem_toFinset.mpr member) head_)
  | succ n =>
    obtain ⟨rule,_,σ,ready,_,template,selected,rfl⟩ := (snapshot_record_iff qualified n head_).mp present
    have laws := laws_of_reads (AuthoredConversion.authored_reads (AuthoredConversion.definitions s tt))
      (atoms_declared s tt) (declared_once s tt)
    have fact := store_true laws (stays_apart (s := s) (tt := tt) a b) (left := w.write s a) (right := w.write s b)
    obtain ⟨i,p,z,read_,instance_⟩ := firing_law selected σ laws (fun t h => fact _ (ordinary_mem qualified (ready t h)))
    have same := Option.some.inj ((primitive_substitute read_ σ).symm.trans tagged)
    cases same; exact instance_

end Mettapedia.Languages.Megalodon.ComparisonText.Recording
