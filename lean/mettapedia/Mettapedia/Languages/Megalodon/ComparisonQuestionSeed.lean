module

public import Mettapedia.Languages.Megalodon.ComparisonQuestion
public import Mettapedia.GSLT.Compilation.EvaluationComparisonEntryStore

@[expose] public section

/-! # Discovering the names of a physical comparison question

The loader visits constructor arguments and binder bodies in the input
and in the definitions. The kernel instead traverses two-sorted Megalodon
terms and its definition trie. These traversals discover precisely the same
named constants. Selecting the first definition for each discovered key
then produces the exact initial store required by the emitted-text theorem.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.Query
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.Compilation
open EvaluationComparison.Tables
open EvaluationLocalWords.Payload (raw)
open EvaluationLocalWords.PortRules (str cells)
open EvaluationLocalWords.Publication (form)
open RuleModuleBindings (Name Tm Tp)
open RuleModuleLazyConv
open ConvLazyDefAcyclic (tmMentionedNames)
open AuthoredTerms (Spelling typeOf termOf)
open AuthoredConversion (Places)
open DerivedComparison (unfolding)

mutual
  def mentions : Pattern → List Pattern
    | .apply h xs => (if h = "Named" then (match xs with | [x] => [x] | _ => []) else []) ++ mentionFields xs
    | .lambda _ b => mentions b
    | _ => []
  def mentionFields : List Pattern → List Pattern
    | [] => []
    | x :: xs => mentions x ++ mentionFields xs
end

theorem type_mentions (s : Spelling) (ix : Nat → Nat) (t : Tp) : mentions (typeOf s ix t) = [] := by
  induction t generalizing ix <;> simp_all [typeOf,mentions,mentionFields]

theorem term_mentions (s : Spelling) (ρ τ : Nat → Nat) (t : Tm) :
    mentions (termOf s ρ τ t) = (tmMentionedNames t).map fun n => .fvar (s.name n) := by
  induction t generalizing ρ τ <;> simp_all [termOf,tmMentionedNames,mentions,mentionFields,type_mentions]

def namedRule : LookupRule := ⟨"Named","defined",1⟩
def held (ds : List (Nat × Pattern × Pattern)) := ds.map fun d =>
  Row.mk "defined" d.1 [d.2.1,d.2.2]

def keys (ds : List (Nat × Pattern × Pattern)) (left right : Pattern) :=
  mentions left ++ mentions right ++ ds.flatMap fun d => d.2.1 :: (mentions d.2.1 ++ mentions d.2.2)

def factAtom : EvaluationComparison.Tables.Fact Pattern → Atom
  | .folded (h,k) => entry (con h (k.map raw)) none_
  | .holds id rank xs =>
    let rel := match id with | .plain r => str r | .scoped h r => form "for-head" [str h,str r]
    holds rel (place rank) (cells (xs.map raw))

/-- The selected table facts followed by the two copies of the question
that start comparison and identify which result to publish. -/
def requestFacts (ds : List (Nat × Pattern × Pattern)) (left right : Pattern) : List Atom :=
  let names := (keys ds left right).eraseDups.map (fun k => ("Named",[k]))
  (install [namedRule] (held ds) names).map factAtom ++
    [question tm (raw left) (raw right),ComparisonText.compare tm (raw left) (raw right)]

def prepare (ds : List (Nat × Pattern × Pattern)) (left right : Pattern) :=
  text.facts ++ requestFacts ds left right

private theorem hit_one {ds : List (Nat × Pattern × Pattern)} (once : (ds.map (·.2.1)).Nodup)
    {i k body} (found : (i,k,body) ∈ ds) :
    lookup "Named" [k] [namedRule] (held ds) = some ⟨"defined",i,[k,body]⟩ := by
  simp only [lookup,namedRule,List.findSome?_singleton,ite_true]
  induction ds with
  | nil => contradiction
  | cons d ds ih =>
    obtain ⟨n,x,y⟩ := d
    rcases List.mem_cons.mp found with eq | later
    · cases eq; simp [firstRow,held,rowKey]
    · have ne : x ≠ k := by
        intro same; subst x
        exact (List.nodup_cons.mp once).1 (List.mem_map.mpr ⟨_,later,rfl⟩)
      simpa [firstRow,held,rowKey,ne] using ih (List.nodup_cons.mp once).2 later

private theorem miss_one {ds : List (Nat × Pattern × Pattern)} {k} (absent : ∀ i t, (i,k,t) ∉ ds) :
    lookup "Named" [k] [namedRule] (held ds) = none := by
  simp only [lookup,namedRule,List.findSome?_singleton,ite_true]
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨n,x,y⟩ := d
    have ne : x ≠ k := by rintro rfl; exact absent n y List.mem_cons_self
    simpa [firstRow,held,rowKey,ne] using ih (fun i t mem => absent i t (List.mem_cons_of_mem _ mem))

private theorem folded_fact {ds : List (Nat × Pattern × Pattern)} {k : Pattern} (absent : ∀ i t, (i,k,t) ∉ ds) :
    factAtom (installOne [namedRule] (held ds) ("Named",[k])) = entry (raw (.apply "Named" [k])) none_ := by
  simp only [installOne,miss_one absent]; rfl

private theorem defined_fact {ds : List (Nat × Pattern × Pattern)} (once : (ds.map (·.2.1)).Nodup)
    {i k body} (found : (i,k,body) ∈ ds) :
    factAtom (installOne [namedRule] (held ds) ("Named",[k])) =
      holds (str "defined") (place i) (cell (raw k) (cell (raw body) nil)) := by
  simp only [installOne,hit_one once found]; rfl

private theorem keys_of_kernel (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) (k : Pattern) :
    k ∈ keys (declared s tt) (w.write s a) (w.write s b) ↔
      (∃ i body, (i,k,body) ∈ declared s tt) ∨ ∃ n, k = .fvar (s.name n) ∧
        (n ∈ tmMentionedNames a ∨ n ∈ tmMentionedNames b ∨
          ∃ m e i u, (m,e) ∈ AuthoredConversion.entries tt ∧ unfolding e = some (i,u) ∧ n ∈ tmMentionedNames u) := by
  simp only [keys,Places.write,term_mentions,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_cons,Prod.exists]
  constructor
  · rintro ((⟨n,m,rfl⟩ | ⟨n,m,rfl⟩) | ⟨i,x,t,decl,eq | extra | body⟩)
    · exact .inr ⟨n,rfl,.inl m⟩
    · exact .inr ⟨n,rfl,.inr (.inl m)⟩
    · exact .inl ⟨i,t,eq.symm ▸ decl⟩
    · obtain ⟨_,_,_,_,_,rfl,_⟩ := mem_declared s decl; contradiction
    · obtain ⟨m,e,u,memb,defn,_,rfl⟩ := mem_declared s decl
      rw [term_mentions] at body
      obtain ⟨n,here,rfl⟩ := List.mem_map.mp body
      exact .inr ⟨n,rfl,.inr (.inr ⟨m,e,i,u,memb,defn,here⟩)⟩
  · rintro (⟨i,body,inside⟩ | ⟨n,rfl,here|here|⟨m,e,i,u,inside,known,used⟩⟩)
    · exact .inr ⟨i,k,body,inside,.inl rfl⟩
    · exact .inl (.inl ⟨n,here,rfl⟩)
    · exact .inl (.inr ⟨n,here,rfl⟩)
    · refine .inr ⟨i,.fvar (s.name m),termOf s id id u,?_,.inr (.inr ?_)⟩
      · exact List.mem_filterMap.mpr ⟨(m,e),inside,by simp [known]⟩
      · rw [term_mentions]; exact List.mem_map_of_mem used

/-- The term traversal and ordered entry installation generate the complete
kernel seed. Equality is on the physical atoms of the set store. -/
theorem prepare_asked (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) :
    (prepare (declared s tt) (w.write s a) (w.write s b)).toFinset = asked s tt w a b := by
  let ds := declared s tt
  let ks := keys ds (w.write s a) (w.write s b)
  let installAt := fun (k : Pattern) => factAtom (installOne [namedRule] (held ds) ("Named",[k]))
  have selected (z : Atom) : (∃ k ∈ ks, installAt k = z) ↔
      (∃ i x body, (i,x,body) ∈ ds ∧ holds (str "defined") (place i) (cell (raw x) (cell (raw body) nil)) = z) ∨
      ∃ x ∈ stays s tt a b, entry (raw (.apply "Named" [x])) none_ = z := by
    constructor
    · rintro ⟨k,inside,rfl⟩
      by_cases exists_ : ∃ i body, (i,k,body) ∈ ds
      · obtain ⟨i,t,mem⟩ := exists_; exact .inl ⟨i,k,t,mem,(defined_fact (declared_once s tt) mem).symm⟩
      · push Not at exists_
        obtain fromDef | ⟨n,rfl,mentioned⟩ := (keys_of_kernel ..).mp inside
        · exact False.elim (exists_ _ _ fromDef.choose_spec.choose_spec)
        · rcases known_of_mentioned (s := s) mentioned with folded | ⟨i,u,defined⟩
          · exact .inr ⟨_,folded,(folded_fact exists_).symm⟩
          · exact False.elim (exists_ i u defined)
    · rintro (⟨i,x,t,mem,rfl⟩ | ⟨x,folded,rfl⟩)
      · exact ⟨x,(keys_of_kernel ..).mpr (.inl ⟨i,t,mem⟩),defined_fact (declared_once s tt) mem⟩
      · obtain ⟨n,inside,rfl⟩ := List.mem_map.mp folded
        have mentioned := (List.mem_filter.mp inside).1
        simp only [List.mem_append,List.mem_flatMap,List.mem_filterMap,Prod.exists] at mentioned
        have lives : Pattern.fvar (s.name n) ∈ ks := by
          apply (keys_of_kernel ..).mpr; apply Or.inr; refine ⟨n,rfl,?_⟩
          rcases mentioned with (l|r) | ⟨i,u,⟨m,e,mem,defn⟩,used⟩
          · exact .inl l
          · exact .inr (.inl r)
          · exact .inr (.inr ⟨m,e,i,u,mem,defn,used⟩)
        exact ⟨_,lives,folded_fact (stays_apart a b _ folded)⟩
  ext z
  simp only [prepare,requestFacts,install,List.map_map,Function.comp_apply,asked,seed,List.mem_toFinset,List.mem_append,
    List.mem_map,List.mem_eraseDups,Prod.exists]
  rw [show (∃ k ∈ ks, installAt k = z) ↔ _ from selected z]
  simp only [or_assoc,ds]

private theorem input_safe {ds : List (Nat × Pattern × Pattern)} (once : (ds.map (·.2.1)).Nodup)
    (ranks : ∀ i k b, (i,k,b) ∈ ds → i < 2^63) (left right : Pattern) :
    ∀ x ∈ requestFacts ds left right, inputRow x = true ∧
      Mettapedia.Languages.ProcessCalculi.MORK.isGroundAtom x = true := by
  intro x mem
  simp only [requestFacts,install,List.map_map,Function.comp_apply,List.mem_append,List.mem_map,List.mem_eraseDups,
    List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with ⟨k,_,rfl⟩ | rfl | rfl
  · by_cases present : ∃ i b, (i,k,b) ∈ ds
    · obtain ⟨i,b,member⟩ := present
      rw [defined_fact once member]
      refine ⟨decide_eq_true (ranks i k b member),?_⟩
      simp [holds,place,cell,nil,Mettapedia.Languages.ProcessCalculi.MORK.isGroundAtom]
    · push Not at present
      rw [folded_fact present]
      exact ⟨rfl,by simp [entry,none_]⟩
  · exact ⟨rfl,by simp [question,tm]⟩
  · exact ⟨rfl,by simp [ComparisonText.compare,tm]⟩

/-- Every such ranked source environment and valid work limit has accepted
question rows. Qualification also accepts other orders of the same initial
facts, as characterized by `suffix_iff`. -/
theorem qualifies (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) (limit : Nat)
    (positive : 0 < limit) (fits : limit < 2^63)
    (ranks : ∀ i k t, (i,k,t) ∈ declared s tt → i < 2^63) :
    let data := requestFacts (declared s tt) (w.write s a) (w.write s b)
    checkRows (asked s tt w a b) (source.program.facts ++ (directives limit ++ data)) =
      some ⟨limit,text.facts ++ data⟩ := by
  intro data
  have ok := input_safe (declared_once s tt) ranks (w.write s a) (w.write s b)
  refine checkRows_iff.mpr ⟨_,rfl,suffix_iff.mpr ⟨limit,data,rfl,positive,fits,
    List.all_eq_true.mpr (fun x mem => (ok x mem).1),?_,prepare_asked s tt w a b,rfl⟩⟩
  apply List.all_eq_true.mpr
  intro x mem
  rcases List.mem_append.mp mem with base | selected
  · rw [text_facts] at base
    simp only [List.mem_cons,List.not_mem_nil,or_false] at base
    rcases base with rfl | rfl | rfl <;> simp [plain]
  · exact (ok x selected).2

end Mettapedia.Languages.Megalodon.ComparisonText.Query
