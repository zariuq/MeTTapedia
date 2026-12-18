module

public import Mettapedia.GSLT.Compilation.Correctness.EffectivePaths
public import Mettapedia.GSLT.Compilation.Correctness.CallFirings
public import Mettapedia.GSLT.Compilation.Correctness.ContextualCompilation
public import Mettapedia.GSLT.Contexts.TermsAlone
public import Mettapedia.GSLT.Core.ComputabilityClasses
public import Mettapedia.Computability.UniversalEffectiveEvidence

/-!
# Relational hosting of a small context theory

A rule consumes a request, reads one available row, and writes its value.
The request supplies the entire context and occupant. The key is the
equation class obtained by plugging. The table supplies primitive edges
on classes and can be infinite in the specification. Every firing uses a
finite part.

This is the extensional observation of a theory. The table is a relation
and no decision on its complement or effective presentation is implicit.
Separate rows can be equal, so membership alone forgets multiplicity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RelationalHosting

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax (State Firing)
open CallFirings (Space Family Reindex point families extend)
open IndexedOperational (SemanticTerm SemanticStep semanticStep_mk_iff_step)

section Lookup

variable {Q K V : Type} (key : Q → K)

inductive Atom (Q K V : Type) where
  | request (q : Q)
  | row (pair : K × V)
  | answer (v : V)

def locals (Q V : Type) : Space := ⟨Option (Q × V), ⟨none⟩⟩

def take (p : Q × V) : Atom Q K V := .request p.1
def read (p : Q × V) : Atom Q K V := .row (key p.1,p.2)
def make (p : Q × V) : Atom Q K V := .answer p.2

/-- Neither a rule site nor its local assignment contains evidence that
the query succeeds. Only the read can establish that. -/
def program (V : Type) : RuleSyntax.Program (Family (Atom Q K V)) where
  Site := Unit
  rule _ :=
    { locals := locals Q V
      body := ⟨[Option.map take], [Option.map (read key)], [], [], [Option.map make]⟩
      collect := [] }

def state (q : Q) (rows : List (K × V)) : State (Family (Atom Q K V)) ℕ where
  frame := point
  knowledge := []
  present := insert 0 ((List.range rows.length).map (· + 2)).toFinset
  label
    | 0 => fun _ => some (.request q)
    | 1 => fun _ => none
    | n+2 => fun _ => rows[n]?.map Atom.row

variable (q : Q) (rows : List (K × V))

abbrev Action := Firing ℕ extend (program key V) (state q rows).frame

def openAt (i : ℕ) : Action key q rows where
  rule := (program key V).rule ()
  occurrence := (program key V).occurrence ()
  ext := locals Q V
  opening := Prod.snd
  selection := ⟨[0],[i+2],[1]⟩
  seen := []

/-- A published answer with a specified read address. The opening, the
other addresses and the solution are recovered from the firing. -/
def Observed (i : ℕ) (v : V) : Prop :=
  ∃ (f : Action key q rows) (σ : Reindex (extend.target f.ext) point) (made : ℕ),
    f.selection.read = [i+2] ∧
    (RuleSyntax.step (families _) ℕ extend (program key V)).Admits (s := state q rows) f ∧
    (families _).Models σ (f.information (families _) (state q rows)) ∧
    made ∈ f.selection.made ∧ (f.result (families _) (state q rows)).label made (σ ()) = some (.answer v)

variable {key q rows} {i : ℕ} {v : V}

theorem select (entry : rows[i]? = some (key q,v)) : Observed key q rows i v := by
  let f := openAt key q rows i
  let σ : Reindex (extend.target f.ext) point := fun _ => ((),some (q,v))
  have ok : (families _).Models σ (f.information (families _) (state q rows)) := by
    intro e mem
    change e ∈ [(fun a => a.2.map take,fun _ => some (.request q)),
      (fun a => a.2.map (read key), fun _ => rows[i]?.map Atom.row)] at mem
    rcases List.mem_cons.mp mem with rfl | rest
    · rfl
    · obtain rfl := List.mem_singleton.mp rest
      rw [entry]
      rfl
  refine ⟨f,σ,1,rfl,?_,ok,List.mem_singleton_self _,rfl⟩
  rw [RuleSyntax.admits_iff]
  refine ⟨?_,?_,?_,⟨point, σ, ok⟩,?_,?_⟩
  · intro b g h
    exact ⟨fun z => (g z, h z),fun _ _ => rfl,fun _ _ => rfl⟩
  · simp [f,openAt,program]
    exact ⟨rfl,rfl,rfl⟩
  · have lt := (List.getElem?_eq_some_iff.mp entry).choose
    constructor <;> simp [f,openAt,state,Selection.commit,lt]
  · intro c member
    cases member
  · intro c member
    cases member

/-- Every solution uses an actual table address, even when the caller
has not asked for one. The request itself cannot be used as evidence. -/
theorem read_exists {f : Action key q rows} {σ : Reindex (extend.target f.ext) point}
    (admitted : (RuleSyntax.step (families _) ℕ extend (program key V)).Admits (s := state q rows) f)
    (solved : (families _).Models σ (f.information (families _) (state q rows)))
    {made : ℕ} (present : made ∈ f.selection.made)
    (out : (f.result (families _) (state q rows)).label made (σ ()) = some (.answer v)) :
    ∃ i, f.selection.read = [i+2] ∧ rows[i]? = some (key q,v) := by
  change f.Admits (families _) (state q rows) at admitted
  have oneRead : f.selection.read.length = 1 := by
    rw [← admitted.1.2.2.2.2.1, ← f.rule_site]
    rfl
  obtain ⟨index,readAt⟩ := List.length_eq_one_iff.mp oneRead
  have oneTake : f.selection.taken.length = 1 := by
    rw [← admitted.1.2.2.2.1, ← f.rule_site]
    rfl
  have oneMade : f.selection.made.length = 1 := by
    rw [← admitted.1.2.2.2.2.2.1, ← f.rule_site]
    rfl
  obtain ⟨old, taken⟩ := List.length_eq_one_iff.mp oneTake
  obtain ⟨new, written⟩ := List.length_eq_one_iff.mp oneMade
  rw [written, List.mem_singleton] at present
  subst new
  rcases f with ⟨r,⟨site,rfl⟩,ext,opening,selection,seen⟩
  let f : Action key q rows := ⟨(program key V).rule site,(program key V).occurrence site,
    ext, opening, selection, seen⟩
  have input := f.take_solved solved (p := (families _).act opening (Option.map take)) (o := old)
    (by change _ ∈ [_].zip selection.taken; change selection.taken = [old] at taken
        rw [taken]; exact .head _)
  have fact := f.read_solved solved (p := (families _).act opening (Option.map (read key))) (o := index)
    (by change _ ∈ [_].zip selection.read; change selection.read = [index] at readAt
        rw [readAt]; exact .head _)
  have wrote := f.result_label_made admitted.1 (o := made)
    (t := (families _).act opening (Option.map make))
    (by change _ ∈ selection.made.zip [_]; change selection.made = [made] at written
        rw [written]; exact .head _)
  change (f.result (families _) (state q rows)).label made (σ ()) = some (.answer v) at out
  rw [wrote] at out
  change Option.map (make (K := K)) (opening (σ ())) = some (.answer v) at out
  obtain ⟨⟨p,w⟩,value,prod⟩ := Option.map_eq_some_iff.mp out
  change Atom.answer w = Atom.answer v at prod
  cases prod
  have asked : Option.map (take (K := K)) (opening (σ ())) =
      (state q rows).label old () := congrFun (show _ = _ from input) ()
  have used : Option.map (read key) (opening (σ ())) =
      (state q rows).label index () := congrFun (show _ = _ from fact) ()
  rw [value,Option.map_some] at asked used
  have same : p = q := by
    cases old with
    | zero => exact Atom.request.inj (Option.some.inj asked)
    | succ o =>
      cases o with
      | zero => cases asked
      | succ k =>
        change some (.request p) = rows[k]?.map Atom.row at asked
        obtain ⟨_,_,bad⟩ := Option.map_eq_some_iff.mp asked.symm
        cases bad
  subst p
  cases index with
  | zero => cases (Option.some.inj used : read key (q,v) = Atom.request q)
  | succ k =>
    cases k with
    | zero => cases used
    | succ i =>
      change some (Atom.row (Q := Q) (key q,v)) = rows[i]?.map Atom.row at used
      obtain ⟨_,entry,e⟩ := Option.map_eq_some_iff.mp used.symm
      exact ⟨i,readAt,(Atom.row.inj e) ▸ entry⟩

theorem recover (hit : Observed key q rows i v) : rows[i]? = some (key q,v) := by
  obtain ⟨f, σ, made, readAt, adm, ok, written, out⟩ := hit
  obtain ⟨n,h,row⟩ := read_exists adm ok written out
  have same : n = i := by simpa using h.symm.trans readAt
  exact same ▸ row

theorem observed_iff : Observed key q rows i v ↔ rows[i]? = some (key q,v) :=
  ⟨recover,select⟩

end Lookup

#print axioms observed_iff

variable (S : ContextTheory.{0})

/-- The caller supplies the observation and the operand separately.
The value read from the table has to fit the result interface. -/
structure Request (j : S.Interface) where
  input : S.Interface
  label : S.Label input j
  operand : S.Term input

abbrev Value (j : S.Interface) := SemanticTerm (S.gslt j)
abbrev Table (j : S.Interface) := List (Value S j × Value S j)
def value {j : S.Interface} (x : S.Term j) : Value S j := Quotient.mk _ x
def query {j : S.Interface} (p : Request S j) := value S (S.apply p.label p.operand)

/-- A finite fragment contains only primitive rows of the given theory.
Neither reachability nor the responses to contextual requests are stored. -/
def Fragment {j : S.Interface} (rows : Table S j) :=
  ∀ r ∈ rows, SemanticStep (S.gslt j) r.1 r.2

def Answers {j : S.Interface} (rows : Table S j) (p : Request S j) (y : S.Term j) :=
  ∃ i, Observed (query S) p rows i (value S y)

theorem answers_iff {j : S.Interface} (rows : Table S j) (p : Request S j) (y : S.Term j) :
    Answers S rows p y ↔ (query S p, value S y) ∈ rows := by
  simp only [Answers, observed_iff,List.mem_iff_getElem?]

theorem sound {j : S.Interface} {rows : Table S j} (valid : Fragment S rows)
    {p : Request S j} {y : S.Term j} (h : Answers S rows p y) :
    S.Transition p.operand p.label y :=
  (semanticStep_mk_iff_step (S.gslt j) _ _).mp (valid _ ((answers_iff S rows p y).mp h))

/-- The same finite table supports any finite family of valid questions
at one result interface. The input interfaces and labels may all differ. -/
theorem simultaneous {j : S.Interface} {I : Type*} [Finite I]
    (ask : I → Request S j) (y : I → S.Term j) :
    (∀ i, S.Transition (ask i).operand (ask i).label (y i)) ↔
      ∃ rows : Table S j, Fragment S rows ∧ ∀ i, Answers S rows (ask i) (y i) := by
  classical
  constructor
  · intro step
    let inst := Fintype.ofFinite I
    let items := (Finset.univ : Finset I).toList
    let row : I → Value S j × Value S j := fun i => (query S (ask i),value S (y i))
    refine ⟨items.map row,?_,?_⟩
    · intro r mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      exact (semanticStep_mk_iff_step (S.gslt j) _ _).mpr (step i)
    · intro i
      exact (answers_iff S _ _ _).mpr (List.mem_map.mpr ⟨i,by simp [items],rfl⟩)
  · rintro ⟨rows,valid,h⟩ i
    exact sound S valid (h i)

theorem transition_iff {i j : S.Interface} (c : S.Label i j) (x : S.Term i) (y : S.Term j) :
    S.Transition x c y ↔ ∃ rows : Table S j, Fragment S rows ∧ Answers S rows ⟨i,c,x⟩ y := by
  constructor
  · intro p
    refine ⟨[(query S ⟨i,c,x⟩,value S y)],?_,⟨0,select rfl⟩⟩
    intro r mem
    obtain rfl := List.mem_singleton.mp mem
    exact (semanticStep_mk_iff_step (S.gslt j) _ _).mpr p
  · rintro ⟨_,valid,yes⟩
    exact sound S valid yes

/-- Absence from the current fragment does not refute an observation. -/
theorem missing {i j : S.Interface} {c : S.Label i j} {x : S.Term i} {y : S.Term j}
    (h : S.Transition x c y) :
    ¬ Answers S [] ⟨i,c,x⟩ y ∧
      ∃ rows : Table S j, Fragment S rows ∧ Answers S rows ⟨i,c,x⟩ y := by
  refine ⟨?_,(transition_iff S c x y).mp h⟩
  rw [answers_iff]
  exact List.not_mem_nil

variable {S} {T U : ContextTheory.{0}} (f : ContextMorphism S T)

def command {j : S.Interface} (p : Request S j) : Request T (f.interface j) :=
  ⟨_, f.context p.label, f.term p.operand⟩

def onValues (j : S.Interface) : IndexedOperational.OperationalTranslation
    (S.gslt j) (T.gslt (f.interface j)) :=
  ⟨f.term,f.term_resp,fun step => f.preservesRewrites_of_transitions f.transitions step⟩

def send {j : S.Interface} (rows : Table S j) : Table T (f.interface j) :=
  rows.map (Prod.map (onValues f j).mapSemantic (onValues f j).mapSemantic)

theorem send_valid {j : S.Interface} {rows : Table S j} (valid : Fragment S rows) :
    Fragment T (send f rows) := by
  intro r mem
  obtain ⟨pair,h,rfl⟩ := List.mem_map.mp mem
  exact (onValues f j).mapSemanticStep (valid _ h)

theorem plugging {j : S.Interface} (p : Request S j) :
    (onValues f j).mapSemantic (query S p) = query T (command f p) :=
  Quotient.sound (f.apply_equivariant p.label p.operand)

/-- A particular occurrence travels through the square, even if other
rows become equal to it. The conclusion mentions the very same index. -/
theorem carry {j : S.Interface} {p : Request S j} {y : S.Term j} {rows : Table S j} {i : ℕ}
    (hit : Observed (query S) p rows i (value S y)) :
    Observed (query T) (command f p) (send f rows) i (value T (f.term y)) := by
  rw [observed_iff] at hit ⊢
  rw [send,List.getElem?_map,hit,Option.map_some,Prod.map_apply,plugging]
  rfl

theorem send_comp {j : S.Interface} (g : ContextMorphism T U) (rows : Table S j) :
    send (ContextMorphism.comp g f) rows = send g (send f rows) := by
  simp only [send,List.map_map]
  apply List.map_congr_left
  rintro ⟨a,b⟩ _
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rfl

theorem send_id {j : S.Interface} (rows : Table S j) :
    send (ContextMorphism.id S) rows = rows := by
  refine (List.map_congr_left ?_).trans (List.map_id _)
  rintro ⟨a,b⟩ _
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rfl

#print axioms transition_iff
#print axioms simultaneous
#print axioms carry
#print axioms send_comp
#print axioms send_id

/-- The order on the rows is observable. This packet describes a
particular firing and records the selected occurrence. -/
structure Packet (S : ContextTheory.{0}) where
  result : S.Interface
  request : Request S result
  output : S.Term result
  rows : Table S result
  index : ℕ

namespace Packet

def Admitted (a : Packet S) :=
  Fragment S a.rows ∧ Observed (query S) a.request a.rows a.index (value S a.output)

def map (a : Packet S) (f : ContextMorphism S T) : Packet T :=
  ⟨_,command f a.request,f.term a.output,send f a.rows,a.index⟩

theorem Admitted.map {a : Packet S} (ha : a.Admitted) (f : ContextMorphism S T) :
    (a.map f).Admitted := ⟨send_valid f ha.1, carry f ha.2⟩

theorem map_comp (a : Packet S) (f : ContextMorphism S T) (g : ContextMorphism T U) :
    a.map (ContextMorphism.comp g f) = (a.map f).map g := by
  unfold Packet.map
  rw [send_comp]
  rfl

theorem map_id (a : Packet S) : a.map (ContextMorphism.id S) = a := by
  unfold Packet.map
  rw [send_id]
  rfl

end Packet

/-- The compiled observation. Queries at the identity context define
unlabelled firing. A general label can be run directly on the same table. -/
def fires (S : ContextTheory.{0}) {j : S.Interface} (x y : S.Term j) :=
  ∃ rows : Table S j, Fragment S rows ∧ Answers S rows ⟨j,S.identity j,x⟩ y

theorem fires_iff {j : S.Interface} {x y : S.Term j} : fires S x y ↔ S.rewrites x y :=
  (transition_iff S (S.identity j) x y).symm.trans (S.transition_identity_iff)

/-- Only the observation provided by firing changes. The syntax of
open terms and the operation of plugging stay native to the theory. -/
def target (S : ContextTheory.{0}) : ContextTheory :=
  S.withRewrites (fires S)
    (by
      intro i x x' y e step
      obtain ⟨y',p,q⟩ := S.rewrites_resp_left e (fires_iff.mp step)
      exact ⟨y',fires_iff.mpr p,q⟩)
    (by
      intro i x y y' p e
      exact fires_iff.mpr (S.rewrites_resp_right (fires_iff.mp p) e))

def encode (S : ContextTheory.{0}) : ContextMap S (target S) where
  interface := id
  term x := x
  context c := c
  term_resp e := e
  equivariant _ _ := (S.equations _).iseqv.refl _

def decode (S : ContextTheory.{0}) : ContextMap (target S) S where
  interface := id
  term x := x
  context c := c
  term_resp e := e
  equivariant _ _ := (S.equations _).iseqv.refl _

theorem hosting (S : ContextTheory.{0}) : (encode S).Hosting := by
  apply (encode S).hosting_iff.mpr
  refine ⟨fun h => h, ?_, ?_⟩
  · intro _ _ c x y step
    exact fires_iff.mpr step
  · intro _ _ c x y step
    exact ⟨y,fires_iff.mp step,(S.equations _).iseqv.refl _⟩

theorem direct {i j : S.Interface} (c : S.Label i j) (x : S.Term i) (y : S.Term j) :
    (target S).Transition x c y ↔ ∃ rows : Table S j, Fragment S rows ∧ Answers S rows ⟨i,c,x⟩ y :=
  fires_iff.trans (transition_iff S c x y)

def comparison (S : ContextTheory.{0}) : S ≅ target S where
  hom := ContextMorphism.ofTransitions (encode S) (hosting S).preserves (hosting S).reflects
  inv := ContextMorphism.ofTransitions (decode S)
    (by intro _ _ c x y step; exact fires_iff.mp step)
    (by intro _ _ c x y step; exact ⟨y,fires_iff.mpr step,(S.equations _).iseqv.refl _⟩)
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Primitive observations travel by mapping the selected input,
context and actual table. Bisimilarity is relative to the pushed probe. -/
def compile : ContextTheory.{0} ⥤ ContextTheory.{0} where
  obj := target
  map {S T} f :=
    { interface := f.interface
      term := f.term
      context := f.context
      term_resp := f.term_resp
      equivariant := f.equivariant
      transitions := by
        intro i j c x y step
        obtain ⟨rows, valid, k, hit⟩ := (direct (S := S) c x y).mp step
        exact (direct (S := T) (f.context c) (f.term x) (f.term y)).mpr
          ⟨send f rows,send_valid f valid,k,carry f hit⟩
      preserves := ((comparison S).inv ≫ f ≫ (comparison T).hom).preserves }
  map_id _ := rfl
  map_comp _ _ := rfl

def square : 𝟭 ContextTheory.{0} ≅ compile :=
  NatIso.ofComponents (fun S => comparison S) (fun _ => rfl)

noncomputable section

open Mettapedia.CategoryTheory.IndDiagram (Represents mapHom mapNat)

/-- Applies to arbitrary small theories and all morphisms of their
filtered presentations. No effectivity condition is used. -/
def comparisonInd : 𝟭 (Ind ContextTheory.{0}) ≅ IndDiagram.lift compile :=
  (IndDiagram.liftIdentity _).symm ≪≫ IndDiagram.liftFunctor.mapIso square

theorem natural {X Y : IndDiagram ContextTheory.{0}} (f : X.value ⟶ Y.value) :
    mapHom (𝟭 ContextTheory.{0}) f ≫ mapNat square.hom Y =
      mapNat square.hom X ≫ mapHom compile f :=
  IndDiagram.mapNat_naturality square.hom f

end

/-- Restrictions of the same ind-morphism agree eventually on the
*particular* request, chosen table, address and result. The target need
not be directed by the same category, and its maps can identify rows. -/
theorem same_packet {X Y : IndDiagram ContextTheory.{0}} {f : X.value ⟶ Y.value}
    {i : X.I} {j k : Y.I} {a : X.F.obj i ⟶ Y.F.obj j} {b : X.F.obj i ⟶ Y.F.obj k}
    (first : IndDiagram.Represents f i j a) (second : IndDiagram.Represents f i k b)
    (d : Packet (X.F.obj i)) (ok : d.Admitted) :
    ∃ (l : Y.I) (p : j ⟶ l) (q : k ⟶ l),
      (d.map a).map (Y.F.map p) = (d.map b).map (Y.F.map q) ∧
        ((d.map a).map (Y.F.map p)).Admitted := by
  obtain ⟨l,p,q,e⟩ := (second.iff a).mp first
  refine ⟨l,p,q,?_,(ok.map a).map _⟩
  exact (d.map_comp a (Y.F.map p)).symm.trans
    ((congrArg (fun t => d.map t) e).trans (d.map_comp b (Y.F.map q)))

/-- When a language also has an authored reading, the finite table
semantics agrees at every label with its actual emitted instruction
sequence. The executable compiler can construct the supporting firing
directly from the clauses of that reading. -/
theorem authored (A : AuthoredStages.Stage) {i j : LanguageDef.Contexts.Interface}
    (c : AuthoredStages.Contextual.Context A (fun _ : Unit => i) j)
    (x : AuthoredStages.Contextual.Operand A i) (y : AuthoredStages.Contextual.Operand A j) :
    let S := AuthoredStages.Contextual.source A
    (∃ rows : Table S j, Fragment S rows ∧ Answers S rows ⟨i,c,x⟩ y) ↔
      Nonempty (A.Edge A.result (AuthoredStages.Contextual.fill c (fun _ => x)).val y.val) :=
  (transition_iff (AuthoredStages.Contextual.source A) c x y).symm.trans
    (AuthoredStages.Contextual.transition_iff A c x y)

section Growth

variable {X Y : IndDiagram ContextTheory.{0}} {i : X.I} {j : Y.I}

/-- A later realization may permit a previously unsupported table.
Keep the whole observation fixed while moving through the diagram. -/
def Later (X : IndDiagram ContextTheory.{0}) {i : X.I} (d : Packet (X.F.obj i)) : Prop :=
  ∃ (k : X.I) (p : i ⟶ k), (d.map (X.F.map p)).Admitted

theorem later_map {f : X.value ⟶ Y.value} {a : X.F.obj i ⟶ Y.F.obj j}
    (leg : IndDiagram.Represents f i j a) {d : Packet (X.F.obj i)}
    (ok : Later X d) : Later Y (d.map a) := by
  obtain ⟨k,p,h⟩ := ok
  obtain ⟨l,b,rep⟩ := IndDiagram.exists_rep f k
  have also : IndDiagram.Represents f i l (X.F.map p ≫ b) := by
    unfold IndDiagram.Represents
    rw [Functor.map_comp,Category.assoc,rep,IndDiagram.ι_naturality_assoc]
  obtain ⟨m,u,v,eq⟩ := (also.iff a).mp leg
  refine ⟨m,u,?_⟩
  have same := congrArg (fun z => d.map z) eq
  have step : (d.map ((X.F.map p ≫ b) ≫ Y.F.map v)).Admitted := by
    change (d.map (ContextMorphism.comp (Y.F.map v) (ContextMorphism.comp b (X.F.map p)))).Admitted
    rw [Packet.map_comp, Packet.map_comp]
    exact (h.map b).map _
  have arrived : (d.map (a ≫ Y.F.map u)).Admitted := same.symm ▸ step
  exact (d.map_comp a (Y.F.map u)) ▸ arrived

theorem later_iff_iso (e : X.value ≅ Y.value) {a : X.F.obj i ⟶ Y.F.obj j}
    (leg : IndDiagram.Represents e.hom i j a) (d : Packet (X.F.obj i)) :
    Later X d ↔ Later Y (d.map a) := by
  refine ⟨later_map leg,fun yes => ?_⟩
  obtain ⟨k,b,inv⟩ := IndDiagram.exists_rep e.inv j
  have both := leg.comp inv
  rw [e.hom_inv_id] at both
  have roundtrip := later_map inv yes
  obtain ⟨l,c,h⟩ := roundtrip
  have one : IndDiagram.Represents (𝟙 X.value) i l ((a ≫ b) ≫ X.F.map c) := by
    unfold IndDiagram.Represents
    rw [Functor.map_comp,Category.assoc,IndDiagram.ι_naturality]
    exact both
  obtain ⟨m,u,v,eq⟩ := ((IndDiagram.represents_id X i).iff _).mp one
  rw [Category.id_comp] at eq
  refine ⟨m,v,?_⟩
  rw [← eq]
  change (d.map (ContextMorphism.comp (X.F.map u)
    (ContextMorphism.comp (X.F.map c) (ContextMorphism.comp b a)))).Admitted
  rw [Packet.map_comp,Packet.map_comp,Packet.map_comp]
  exact h.map _

theorem cofinal (X : IndDiagram ContextTheory.{0}) {J : Type 1} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ X.I) [p.Final] (i : J) (d : Packet (X.F.obj (p.obj i))) :
    Later (X.reindex p) (i := i) d ↔ Later X d := by
  have eq := later_iff_iso (X.reindexIso p) (X.reindex_rep p i) d
  exact eq.trans (iff_of_eq (congrArg (Later X (i := p.obj i)) d.map_id))

end Growth

#print axioms later_map
#print axioms later_iff_iso
#print axioms cofinal

/-! ## Effective presentations -/

open OpenTypingSearch (Test)
open EffectivePaths (Visit Covers diagonal)
open Control.ListedStageRoutes (StageArrow listed routeProbes_cofinal_of_generates)

/-- A positive presentation can offer representatives in any order.
Even comparison of representatives can be a semidecision. -/
structure Listing (S : ContextTheory.{0}) (j : S.Interface) where
  rows : ℕ → List (S.Term j × S.Term j)
  sound : ∀ n r, r ∈ rows n → S.rewrites r.1 r.2
  covers : ∀ x y : S.Term j, S.rewrites x y →
    ∃ n r, r ∈ rows n ∧ (S.equations j).r x r.1 ∧ (S.equations j).r y r.2
  equal : ∀ x y, Test ((S.equations j).r x y)

namespace Listing

variable {j : S.Interface} (L : Listing S j) (p : Request S j) (y : S.Term j)

def compareRow (row : S.Term j × S.Term j) :=
  (L.equal (S.apply p.label p.operand) row.1).both (L.equal y row.2)

/-- A successful comparison determines a firing of the original
program at the actual position offered by the enumeration. -/
theorem fired {n i : ℕ} {row : S.Term j × S.Term j} (pos : (L.rows n)[i]? = some row)
    {k : ℕ} (hit : (L.compareRow p y row).run k = true) :
    let table := (L.rows n).map fun r => (value S r.1,value S r.2)
    Fragment S table ∧ Observed (query S) p table i (value S y) := by
  obtain ⟨first,last⟩ := (L.compareRow p y row).sound k hit
  constructor
  · intro a mem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    exact (semanticStep_mk_iff_step (S.gslt j) _ _).mpr (L.sound _ b hb)
  · rw [observed_iff,List.getElem?_map,pos]
    exact congrArg some (Prod.ext (Quotient.sound first).symm (Quotient.sound last).symm)

def run : Test (S.Transition p.operand p.label y) :=
  (diagonal L.rows (L.compareRow p y)).via (by
    constructor
    · rintro ⟨n,r,h,first,last⟩
      have right := S.rewrites_resp_right (L.sound n r h) ((S.equations j).iseqv.symm last)
      exact S.rewrites_of_equations_left ((S.equations j).iseqv.symm first) right
    · exact L.covers _ _)

end Listing

variable {X Y : IndDiagram ContextTheory.{0}} {i : X.I}
  (localTest : ∀ k (j : (X.F.obj k).Interface) (p : Request (X.F.obj k) j)
    (y : (X.F.obj k).Term j), Test ((X.F.obj k).Transition p.operand p.label y))
  {j : (X.F.obj i).Interface} (p : Request (X.F.obj i) j) (y : (X.F.obj i).Term j)

/-- A request can acquire an answer under an extension. Even a complete
negative result at one stage does not settle this question. -/
def Possible (X : IndDiagram ContextTheory.{0}) {i : X.I} {j : (X.F.obj i).Interface}
    (p : Request (X.F.obj i) j) (y : (X.F.obj i).Term j) :=
  ∃ (l : X.I) (a : i ⟶ l),
    let f := X.F.map a
    ∃ rows : Table (X.F.obj l) (f.interface j),
      Fragment (X.F.obj l) rows ∧ Answers (X.F.obj l) rows (command f p) (f.term y)

/-- One diagonal schedule combines any local positive procedure
with any cofinal set of visits. Empty batches and repeated visits are
allowed. A positive hit refers to the same context at both ends. -/
def search {visits : ℕ → List (Visit i)} (h : Covers visits) : Test (Possible X p y) :=
  (diagonal visits (fun v =>
    let f := X.F.map v.route
    localTest v.stage _ (command f p) (f.term y))).via (by
      constructor
      · rintro ⟨_,v,_,hit⟩
        exact ⟨v.stage,v.route,(transition_iff _ _ _ _).mp hit⟩
      · rintro ⟨l,a,rows,valid,fired⟩
        obtain ⟨n,v,seen,g,eq⟩ := h l a
        refine ⟨n,v,seen,?_⟩
        have step := sound _ valid fired
        rw [← eq, X.F.map_comp]
        exact (X.F.map g).transitions _ step)

def generated [DecidableEq X.I] {arrows : ℕ → Option (StageArrow X.I)}
    (generates : ∀ {i j : X.I} (f : i ⟶ j), (listed arrows).multiplicativeClosure f)
    (L : ∀ k (j : (X.F.obj k).Interface), Listing (X.F.obj k) j) :
    Test (Possible X p y) :=
  search (fun k j => (L k j).run) p y
    (EffectivePaths.covers_of_common (EffectivePaths.common_of_cofinal
      (routeProbes_cofinal_of_generates generates i i)))

/-- Reindexing the syntax of a question uses one common representative
for its label, operand and proposed answer. No reflection of future moves
is needed for this implication. -/
theorem possible_map {f : X.value ⟶ Y.value} {l : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj l} (leg : IndDiagram.Represents f i l a)
    (yes : Possible X p y) : Possible Y (command a p) (a.term y) := by
  obtain ⟨k,u,rows,valid,hit⟩ := yes
  obtain ⟨m,b,rep⟩ := IndDiagram.exists_rep f k
  have other : IndDiagram.Represents f i m (X.F.map u ≫ b) := by
    unfold IndDiagram.Represents
    rw [Functor.map_comp,Category.assoc,rep,IndDiagram.ι_naturality_assoc]
  obtain ⟨n,g,h,eq⟩ := (other.iff a).mp leg
  refine ⟨n,g,?_⟩
  have step := sound _ valid hit
  have sent := (b ≫ Y.F.map h).transitions _ step
  let arrive (z : X.F.obj i ⟶ Y.F.obj n) :=
    (Y.F.obj n).Transition (z.term p.operand) (z.context p.label) (z.term y)
  have both : arrive (a ≫ Y.F.map g) := eq.symm ▸ (show arrive ((X.F.map u ≫ b) ≫ Y.F.map h) from sent)
  exact (transition_iff _ _ _ _).mp both

/-- For a file-backed theory the ordinary enumerator of rule instances,
premises, frames and conditional conversions supplies the local test.
No table of semantic edges is an input to this procedure. -/
def authoredTest (A : AuthoredStages.Stage) (guide : A.Guide)
    (j : LanguageDef.Contexts.Interface) (p : Request (AuthoredStages.Contextual.source A) j)
    (y : AuthoredStages.Contextual.Operand A j) :
    Test ((AuthoredStages.Contextual.source A).Transition p.operand p.label y) :=
  let x := ((AuthoredStages.Contextual.source A).apply p.label p.operand).val
  { run := fun k => decide (y.val ∈ guide.steps k x)
    sound := fun k h => (guide.steps_exact x).sound k y.val (of_decide_eq_true h)
    complete := fun h => by
      obtain ⟨n,g⟩ := (guide.steps_exact x).complete y.val h
      exact ⟨n,fun k le => decide_eq_true (g k le)⟩ }

/-- The effective procedure for the contextual Ind-extension of
authored stages. The shape can be infinite. -/
def authoredSearch (D : IndDiagram AuthoredStages.Contextual.Observation.step.Language)
    (guide : ∀ i, (show AuthoredStages.Stage from D.F.obj i).Guide) {i : D.I}
    {j : LanguageDef.Contexts.Interface} (p : Request (AuthoredStages.Contextual.source (D.F.obj i)) j)
    (y : AuthoredStages.Contextual.Operand (D.F.obj i) j)
    {visits : ℕ → List (Visit i)} (h : Covers visits) :
    Test (Possible (IndDiagram.mapDiagram AuthoredStages.Contextual.Observation.step.original D)
      (i := i) (j := j) p y) :=
  search (X := IndDiagram.mapDiagram AuthoredStages.Contextual.Observation.step.original D)
    (fun k => authoredTest (D.F.obj k) (guide k)) p y h

#print axioms possible_map
#print axioms authoredSearch

#print axioms Listing.fired
#print axioms Listing.run
#print axioms search
#print axioms generated

/-- Any small reduction theory can be observed through the hole. This
statement is objectwise. A function preserving pairs of bisimilar terms
need not carry the row for a particular reduction. -/
theorem at_hole (G : GSLT.{0}) (x y : G.Term) :
    G.Step x y ↔
      ∃ rows : Table G.termsAlone PUnit.unit, Fragment G.termsAlone rows ∧
        Answers G.termsAlone rows ⟨PUnit.unit, G.termsAlone.identity PUnit.unit, x⟩ y :=
  (G.termsAlone_transition_iff _).symm.trans (transition_iff G.termsAlone _ x y)

/-! The older behavioral category has a different arrow law. At its
objects the same machine is used on the hole. On its morphisms the
natural comparison concerns bisimilarity. -/
namespace Behavioral

def machine (G : GSLT.{0}) := (target G.termsAlone).gslt PUnit.unit

theorem step (G : GSLT.{0}) (x y : G.Term) :
    G.Step x y ↔ (machine G).Step x y := at_hole G x y

theorem bisimilar (G : GSLT.{0}) {x y : G.Term} :
    (machine G).Bisimilar x y ↔ G.Bisimilar x y :=
  ⟨GSLT.bisimilar_map_of_step_iff (source := machine G) (target := G)
    (Equiv.refl G.Term) (fun a b => (step G a b).symm),
   GSLT.bisimilar_map_of_step_iff (source := G) (target := machine G)
    (Equiv.refl G.Term) (step G)⟩

def compile : GSLT.{0} ⥤ GSLT.{0} where
  obj := machine
  map {G H} f :=
    { toFun := f.toFun
      preserves_bisim := fun h => (bisimilar H).mpr (f.preserves_bisim ((bisimilar G).mp h)) }
  map_id _ := GSLT.Morphism.ext rfl
  map_comp _ _ := GSLT.Morphism.ext rfl

def square : 𝟭 GSLT.{0} ≅ compile :=
  NatIso.ofComponents (fun G =>
    { hom := ⟨fun x => x,fun h => (bisimilar G).mpr h⟩
      inv := ⟨fun x => x,fun h => (bisimilar G).mp h⟩
      hom_inv_id := GSLT.Morphism.ext rfl
      inv_hom_id := GSLT.Morphism.ext rfl }) (fun _ => GSLT.Morphism.ext rfl)

noncomputable def comparisonInd : 𝟭 (Ind GSLT.{0}) ≅ IndDiagram.lift compile :=
  (IndDiagram.liftIdentity _).symm ≪≫ IndDiagram.liftFunctor.mapIso square

#print axioms comparisonInd

end Behavioral

namespace Examples

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)

def edge := equalityGSLT Bool (fun a b => a = false ∧ b = true)
def quiet := GSLT.stepFree Bool

/-- The two states in the source are distinguished by a move. A
behavioral arrow can send them to different inert states. -/
def erase : GSLT.Morphism edge quiet where
  toFun x := x
  preserves_bisim := by
    intro x y _
    refine ⟨fun a b => a = x ∧ b = y,⟨?_,?_⟩,rfl,rfl⟩
    · intro a b _ c fire
      cases fire
    · intro a b _ c fire
      cases fire

theorem no_path :
    edge.Step (false : Bool) (true : Bool) ∧
    ¬ quiet.MultiStep (erase.toFun false) (erase.toFun true) := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  have same {x y : quiet.Term} (p : quiet.MultiStep x y) : x = y := by
    cases p with
    | refl => rfl
    | step h _ => cases h
  exact fun p => Bool.noConfusion (show false = true from same p)

def delayed : Listing edge.termsAlone PUnit.unit where
  rows n := if n = 3 then [((false : Bool), (true : Bool))] else []
  sound n r mem := by
    split at mem
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨rfl,rfl⟩
    · cases mem
  covers x y h := by
    obtain ⟨rfl,rfl⟩ := (show x = (false : Bool) ∧ y = (true : Bool) from h)
    exact ⟨3,_, List.mem_singleton_self _, rfl, rfl⟩
  equal := fun (x y : Bool) => Test.exactTest (x = y)

/-- The first enabling batch is at rank three. Repeated positions
remain distinguishable, and a wrong address cannot read either copy. -/
theorem delayed_with_two_occurrences :
    let S := edge.termsAlone
    let ask : Request S PUnit.unit := ⟨PUnit.unit, S.identity PUnit.unit, (false : Bool)⟩
    let table : Table S PUnit.unit := List.replicate 2
      (value S (j := PUnit.unit) (false : Bool),value S (j := PUnit.unit) (true : Bool))
    (delayed.run ask (true : Bool)).run 2 = false ∧
    (delayed.run ask (true : Bool)).run 3 = true ∧
    Observed (query S) ask table 0 (value S (j := PUnit.unit) (true : Bool)) ∧
    Observed (query S) ask table 1 (value S (j := PUnit.unit) (true : Bool)) ∧
    ¬ Observed (query S) ask table 2 (value S (j := PUnit.unit) (true : Bool)) := by
  intro S ask table
  exact ⟨rfl,rfl,select rfl,select rfl,fun hit => by cases recover hit⟩

#print axioms no_path
#print axioms delayed_with_two_occurrences

end Examples

#print axioms at_hole
#print axioms hosting
#print axioms comparisonInd
#print axioms same_packet
#print axioms natural
#print axioms authored

/-! ## Exactly which primitive observations have an effective supply

A natural number describes a pair of terms and finite computation
evidence. The supply decodes it and offers at most one pair. The
native rule still takes the context with its occupant, reads the
filled term, and returns a term at the result interface. The search
index and computation bound are external to all three operations.
-/

namespace Effective

open Nat.Partrec (Code)
open Mettapedia.Computability.UniversalEffectiveEvidence (check graph_iff_evidence check_sound)

variable {α : Type} [Primcodable α]

def rows (c : Code) (n : ℕ) : List (α × α) :=
  let (input,more) := Nat.unpair n
  let (output,bound) := Nat.unpair more
  match Encodable.decode (α := α × α) input with
  | none => []
  | some pair =>
    if check c (Encodable.encode pair) output bound then [pair] else []

theorem available (c : Code) (p : α × α) :
    (∃ n, p ∈ rows c n) ↔ (c.eval (Encodable.encode p)).Dom := by
  constructor
  · rintro ⟨n,here⟩
    unfold rows at here
    simp only at here
    split at here
    · contradiction
    · split at here
      · rename_i ok
        obtain rfl := List.mem_singleton.mp here
        exact (check_sound _ _ _ _ ok).1
      · contradiction
  · intro yes
    obtain ⟨y,hit⟩ := Part.dom_iff_mem.mp yes
    obtain ⟨b,found⟩ := (graph_iff_evidence ..).mp hit
    exact ⟨Nat.pair (Encodable.encode p) (Nat.pair y b),
      by simp [rows,Nat.unpair_pair,Encodable.encodek,found]⟩

theorem enumerable (c : Code) : REPred fun p : α × α => ∃ n, p ∈ rows c n := by
  have runs : Partrec fun p : α × α => c.eval (Encodable.encode p) :=
    (Partrec.nat_iff.mpr (Code.exists_code.mpr ⟨c,rfl⟩)).comp Computable.encode
  exact (Partrec.dom_re runs).of_eq fun p => (available c p).symm

theorem implement {P : α × α → Prop} (h : REPred P) :
    ∃ c : Code, ∀ p : α × α, P p ↔ ∃ n, p ∈ rows c n := by
  obtain ⟨c,runs⟩ := Code.exists_code.mp h
  refine ⟨c,fun p => ?_⟩
  rw [available,runs]
  simp [Encodable.encodek,Part.assert]

def receives (c : Code) {Q : Type} (key : Q → α) (q : Q) (y : α) :=
  ∃ n i, Observed key q (rows c n) i y

theorem receives_iff (c : Code) {Q : Type} (key : Q → α) (q : Q) (y : α) :
    receives c key q y ↔ ∃ n, (key q,y) ∈ rows c n := by
  simp only [receives,observed_iff,List.mem_iff_getElem?]

variable (S : ContextTheory.{0}) (j : S.Interface) [Primcodable (S.Term j)]

def plug (p : Request S j) := S.apply p.label p.operand

/-- At one result interface a single code suffices for all input
interfaces, all contexts and all operands. The converse already
follows by asking through the identity context. -/
theorem effective_iff :
    REPred (fun p : S.Term j × S.Term j => S.rewrites p.1 p.2) ↔
      ∃ c : Code, ∀ (p : Request S j) (y : S.Term j),
        S.Transition p.operand p.label y ↔ receives c (plug S j) p y := by
  constructor
  · intro h
    obtain ⟨c,works⟩ := implement h
    exact ⟨c,fun p y => (works (plug S j p,y)).trans (receives_iff ..).symm⟩
  · rintro ⟨c,works⟩
    apply (enumerable (α := S.Term j) c).of_eq
    rintro ⟨x,y⟩
    have same := works ⟨j,S.identity j,x⟩ y
    rw [receives_iff] at same
    simpa only [plug,ContextTheory.transition_identity_iff,ContextTheory.apply_identity] using same.symm

/-- The same executable test works for any primitive supply code. A
positive comparison comes with a genuine admission of the lookup rule. -/
def test (c : Code) (key : α) (y : α) :
    OpenTypingSearch.Test (∃ n, (key,y) ∈ rows c n) where
  run b := (c.evaln b (Encodable.encode (key,y))).isSome
  sound b hit := by
    obtain ⟨z,h⟩ := Option.isSome_iff_exists.mp hit
    exact (available ..).mpr (Code.evaln_sound (x := z) h).1
  complete yes := by
    obtain ⟨z,h⟩ := Part.dom_iff_mem.mp ((available ..).mp yes)
    obtain ⟨k,done⟩ := Code.evaln_complete.mp h
    exact ⟨k,fun n le => Option.isSome_iff_exists.mpr ⟨z,Code.evaln_mono le done⟩⟩

/-- Only the primitive step predicate is supplied. The caller can ask
about any label and occupant without a new code. -/
structure Supply (S : ContextTheory.{0}) (j : S.Interface) [Primcodable (S.Term j)] where
  evaluator : Code
  represents : ∀ x y, S.rewrites (interface := j) x y ↔
    (evaluator.eval (Encodable.encode (x,y))).Dom

theorem has_supply_iff : Nonempty (Supply S j) ↔
    REPred (fun p : S.Term j × S.Term j => S.rewrites p.1 p.2) := by
  constructor
  · rintro ⟨a⟩
    exact (enumerable a.evaluator).of_eq fun p =>
      (available ..).trans (a.represents p.1 p.2).symm
  · intro h
    obtain ⟨c,eq⟩ := implement h
    exact ⟨⟨c,fun x y => (eq (x,y)).trans (available ..)⟩⟩

def observe (s : Supply S j) (p : Request S j) (y : S.Term j) :
    OpenTypingSearch.Test (S.Transition p.operand p.label y) :=
  (test s.evaluator (plug S j p) y).via
    ((available ..).trans (s.represents (plug S j p) y).symm)

theorem admission (s : Supply S j) (p : Request S j) (y : S.Term j) :
    (∃ n, (observe S j s p y).run n) ↔ receives s.evaluator (plug S j) p y := by
  rw [receives_iff]
  let t := test s.evaluator (plug S j p) y
  constructor
  · rintro ⟨n,h⟩
    exact t.sound n h
  · intro hit
    obtain ⟨n,ready⟩ := t.complete hit
    exact ⟨n,ready n le_rfl⟩

open Mettapedia.CategoryTheory (IndDiagram)
open Control.ListedStageRoutes (StageArrow routeProbes_cofinal_of_generates)

section Diagram

variable {X : IndDiagram ContextTheory.{0}}
    [∀ (k : X.I) (j : (X.F.obj k).Interface), Primcodable ((X.F.obj k).Term j)]

/-- A listing of generating arrows and the primitive evaluator at each
interface suffice. The caller supplies the presentation and its actions
on terms and contexts. No equality oracle on the realization is used. -/
def atStages [DecidableEq X.I] {arrows : ℕ → Option (StageArrow X.I)}
    (generates : ∀ {i j : X.I} (f : i ⟶ j),
      (Control.ListedStageRoutes.listed arrows).multiplicativeClosure f)
    (supply : ∀ k j, Supply (X.F.obj k) j)
    {i : X.I} {j : (X.F.obj i).Interface} (p : Request (X.F.obj i) j) (y : (X.F.obj i).Term j) :
    OpenTypingSearch.Test (Possible X p y) :=
  search (X := X) (fun k j => observe (X.F.obj k) j (supply k j)) p y
    (EffectivePaths.covers_of_common (EffectivePaths.common_of_cofinal
      (routeProbes_cofinal_of_generates generates i i)))

end Diagram

open ComputabilityClasses (haltingTheory haltingTheory_enumerable haltingTheory_not_decidable)
open Mettapedia.Computability (enumerableOnCodes_iff)

theorem enumerable_without_decision :
    (∃ c : Code, ∀ x y : haltingTheory.Term,
      haltingTheory.Step x y ↔ receives c id x y) ∧
    ¬ ComputabilityClasses.DecidableSteps haltingTheory := by
  have re : REPred (fun p : haltingTheory.Term × haltingTheory.Term =>
      haltingTheory.Step p.1 p.2) :=
    (enumerableOnCodes_iff (fun _ => rfl) (fun _ => rfl) _).mp haltingTheory_enumerable
  obtain ⟨c,h⟩ := implement re
  exact ⟨⟨c,fun x y => (h (x,y)).trans (receives_iff c id x y).symm⟩,haltingTheory_not_decidable⟩

/-- Even a one-stage theory can put nonhalting in a primitive edge.
No enumerable native supply can realize exactly those requests. -/
theorem obstruction :
    ¬ ∃ c : Code, ∀ x y : Code × Bool,
      ComputabilityExamples.operationalTheory.Step x y ↔ receives c id x y := by
  rintro ⟨c,correct⟩
  let q := fun p : Code => ((p,false),(p,true))
  have eff : Computable q := (Computable.id.pair (Computable.const false)).pair
    (Computable.id.pair (Computable.const true))
  have impossible : REPred (fun p : Code => ∃ n, q p ∈ rows c n) :=
    Partrec.comp (enumerable c) eff
  apply ComputablePred.halting_problem_not_re 0
  apply impossible.of_eq
  intro p
  have step := correct (p,false) (p,true)
  rw [receives_iff] at step
  exact step.symm.trans ⟨fun h => h.2.2.2,fun h => ⟨rfl,rfl,rfl,h⟩⟩

#print axioms effective_iff
#print axioms has_supply_iff
#print axioms admission
#print axioms atStages
#print axioms enumerable_without_decision
#print axioms obstruction
end Effective

end Mettapedia.GSLT.Compilation.Correctness.RelationalHosting
