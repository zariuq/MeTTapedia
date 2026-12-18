module

public import Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition

/-!
# Interpreting sorted source layers

Each extension chooses typed declarations over its enlarged alphabet.
An import contributes the actual signature of the selected theory.
Distinctness is required for sort, constructor and judgment names.
Rule occurrences remain ordered and can repeat their labels.

These are conditions on the source. They suffice to construct the
typed module and a finite stage offering a formation at each position.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Block Scope
open ParametricDecode (Declarations Context Family heads)
open ParametricDeclarations (Written Block Batch)
open ParametricAssembly (Layer Entry Dependency Contribution Link assemble provide)
open ParametricJoins (Scope contents issue append publish rename combine Compatible block)
open ParametricImports (link vocabulary labels)
open SortReadback (bind_ok)
open LbnfDecode (Decode)

def Distinct (c : Context) : Prop :=
  (c.signature.constructors.map (·.body.label)).Nodup ∧
  (c.signature.judgments.map (·.body.form.label)).Nodup

inductive ExtendsBy (base : Context) : Block → Context → Prop where
  | sorted (fs : List Family) (ok : (labels (vocabulary [base] fs)).Nodup)
      (own : Declarations (heads (vocabulary [base] fs)))
      (unique : Distinct (link [base] fs ok own)) :
      ExtendsBy base (block fs own) (link [base] fs ok own)

theorem extends_iff (base : Context) (b : Block) (out : Context) :
    ParametricDeclarations.extend base b = .ok out ↔ ExtendsBy base b out := by
  constructor
  · intro read
    unfold ParametricDeclarations.extend at read
    dsimp only at read
    split at read
    · rename_i ok
      obtain ⟨cs,hc,h⟩ := bind_ok read
      obtain ⟨js,hj,h⟩ := bind_ok h
      obtain ⟨rs,hr,seen⟩ := bind_ok h
      obtain ⟨rfl,unique⟩ := (FamilyImports.valid_names ..).mp seen
      have typed := ExtendsBy.sorted (base := base) b.sorts ok ⟨cs,js,rs⟩ unique
      simp only [block,(SortReadback.terms _).list hc,(SortReadback.judgments _).list hj,
        (SortReadback.rules _).list hr] at typed
      exact typed
    · contradiction
  · intro witness
    cases witness with
    | sorted fs ok own unique =>
      have names := (FamilyImports.valid_names _ _).mpr ⟨rfl,unique⟩
      unfold ParametricDeclarations.extend
      dsimp only [block]
      rw [dite_eq_left ok]
      simp only [(SortReadback.constructors_read (heads (vocabulary [base] fs))).list own.constructors,
        (SortReadback.judgments_read (heads (vocabulary [base] fs))).list own.judgments,
        (SortReadback.rules_read (heads (vocabulary [base] fs))).list own.rules]
      exact names

/-- Selection of an export. An ordinary provider supplies its
elaborated theory with the given name. A typed export already carries
both its target and its sorted declaration context. -/
def Supplies (name : String) (out : Context) : Dependency → Prop
  | .ordinary source lib =>
    ∃ l, elaborateTheoryAuthored lib source [name] = .ok l ∧
      ParametricImports.ordinary l = .ok out
  | .typed supplied => supplied.target = [name] ∧ supplied.declarations = out

theorem selects_iff (dep : Dependency) (name : String) (out : Context) :
    ParametricAssembly.select dep name = .ok out ↔ Supplies name out dep := by
  cases dep with
  | ordinary source lib =>
    cases h : elaborateTheoryAuthored lib source [name] <;>
      simp [ParametricAssembly.select,Supplies,h,Except.mapError,bind,Except.bind]
  | typed supplied =>
    by_cases same : supplied.target = [name] <;>
      simp [ParametricAssembly.select,Supplies,same,bind,Except.bind,pure,Except.pure]

inductive Imports (base dep : Context) : Context → Prop where
  | signature (ok : (labels (vocabulary [base,dep] [])).Nodup)
      (unique : Distinct (link [base,dep] [] ok {})) :
      Imports base dep (link [base,dep] [] ok {})

theorem imports_iff (base dep out : Context) :
    ParametricAssembly.merge [base,dep] [] = .ok out ↔ Imports base dep out := by
  rw [FamilyImports.assembly_iff]
  constructor
  · rintro ⟨fs,ok,d,types,rows,rfl,unique⟩
    have empty : fs = [] := (Except.ok.inj types).symm
    subst fs
    have noRows : d = {} := (Except.ok.inj rows).symm
    subst d
    exact .signature ok unique
  · rintro ⟨ok,unique⟩
    exact ⟨[],ok,{},rfl,rfl,rfl,unique⟩

inductive Layers {A B : Type} (step : B → A → B → Prop) :
    B → List A → B → Prop where
  | nil {c} : Layers step c [] c
  | cons {c b d bs r} : step c b d → Layers step d bs r → Layers step c (b :: bs) r

theorem layers_iff {A B : Type} (action : B → A → Decode B)
    (step : B → A → B → Prop)
    (read : ∀ c a d, action c a = .ok d ↔ step c a d)
    (c : B) (xs : List A) (d : B) :
    xs.foldlM action c = .ok d ↔ Layers step c xs d := by
  induction xs generalizing c with
  | nil => exact ⟨by intro h; cases h; exact .nil,by intro h; cases h; rfl⟩
  | cons x xs ih =>
    rw [List.foldlM_cons]
    constructor
    · intro ok
      obtain ⟨mid,hm,tail⟩ := bind_ok ok
      exact .cons ((read ..).mp hm) ((ih _).mp tail)
    · intro ok
      cases ok with
      | cons h t =>
        rw [(read ..).mpr h]
        exact (ih _).mpr t

/-- A parametric constructor can be replaced inside the ordinary
signature if the parameters are preserved and its presentation carries
no extra algebra or evaluation policy. The old and new profiles and the
permutation of named fields are determined in the current lexical scope. -/
def Plain (row : Replacement) : Prop :=
  (row.rule.algebra?.isNone && row.rule.evalPolicy?.isNone) ∧
  ((collectionParameterKind row.rule).isSome && row.rule.collectionRepresentation == .wrapped) = false

open ParametricReplacements in
theorem planned {b : Block} {row : Replacement} (p : ParametricReplacements.Checked b row) :
    prepare b row = .ok p ↔ Plain row := by
  constructor
  · intro h
    unfold prepare at h
    dsimp only at h
    split at h
    · rename_i plain
      split at h
      · contradiction
      · exact ⟨plain,Bool.eq_false_iff.mpr (by assumption)⟩
    · contradiction
  · rintro ⟨noPolicy,repr⟩
    obtain ⟨src,a,out,z,select,fresh,before,issued,after,plan,named,arities,positions⟩ := p
    simp only [prepare,noPolicy,repr,↓reduceIte,Bool.false_eq_true]
    split <;> rename_i eq
    · obtain rfl := List.singleton_inj.mp (select.symm.trans eq)
      rw [dite_eq_left fresh]
      split <;> rename_i h
      · rw [before] at h; contradiction
      obtain rfl := Option.some.inj (before.symm.trans h)
      split <;> rename_i j
      · rw [issued] at j; contradiction
      obtain rfl := Option.some.inj (issued.symm.trans j)
      split <;> rename_i k
      · rw [after] at k; contradiction
      obtain rfl := Option.some.inj (after.symm.trans k)
      simp only [named,↓reduceDIte,SignatureInterpretation.buildReplacementPlan_complete plan,
        arities,positions,pure,Except.pure]
    · exact (eq _ select).elim

/-- A lexical extension acts on exactly its inherited declarations.
Global sort occurrences are checked in the resulting joint signature. -/
inductive Acts (base : Block) : Batch → Block → (Written ParametricDecode.Rule → Written ParametricDecode.Rule) → Prop where
  | extend (b : Block) : Acts base (.extend b) (append base b) id
  | existing (x : String) (seen : (heads base.sorts x).isSome) :
      Acts base (.expose ⟨x,none⟩) base id
  | introduce (x : String) (fresh : (heads base.sorts x).isSome = false) :
      Acts base (.expose ⟨x,none⟩) (append base ⟨[⟨.plain x,[]⟩],[],[],[]⟩) id
  | rename (x y : String) (seen : (heads base.sorts x).isSome) :
      Acts base (.expose ⟨x,some y⟩) (ParametricJoins.rename x y base) (ParametricJoins.relabelRule x y)
  | replace {row} (p : ParametricReplacements.Checked base row) (ok : Plain row) :
      Acts base (.replace row) p.result (ParametricReplacements.transport p.plan)

def Receives (base : Block) (b : Batch) (out : Block) := ∃ f, Acts base b out f

theorem receives_iff (base : Block) (b : Batch) (out : Block) :
    ParametricAssembly.grow base b = .ok out ↔ Receives base b out := by
  constructor
  · intro read
    cases b with
    | extend block => cases read; exact ⟨_,.extend _⟩
    | replace row =>
      obtain ⟨p,h,rfl⟩ := ParametricReplacements.accepted.mp read
      exact ⟨_,.replace p ((planned p).mp h)⟩
    | expose row =>
      obtain ⟨x,_ | y⟩ := row <;> simp only [ParametricAssembly.grow,publish] at read
      · split at read
        · rename_i h; cases read; exact ⟨_,.existing _ h⟩
        · rename_i h; cases read; exact ⟨_,.introduce _ (Bool.eq_false_iff.mpr h)⟩
      · split at read
        · rename_i h; cases read; exact ⟨_,.rename _ _ h⟩
        · contradiction
  · rintro ⟨_,reading⟩
    cases reading with
    | extend => rfl
    | replace p ok => exact ParametricReplacements.accepted.mpr ⟨p,(planned p).mpr ok,rfl⟩
    | existing x seen => simp [ParametricAssembly.grow,publish,seen]
    | introduce x fresh => simp [ParametricAssembly.grow,publish,fresh]
    | rename x y seen => simp [ParametricAssembly.grow,publish,seen]

inductive Contributes (lib : Sources) : Layer Batch → Contribution → Prop where
  | own (bs) : Contributes lib (.own bs) (.own bs)
  | imported {file name dep c} :
    lib.lookup file = some (.ok dep) → Supplies name c dep →
    Contributes lib (.imported file name) (.closed (contents c))

theorem supplies_iff (lib : Sources) (l : Layer Batch) (b : Contribution) :
    supplied lib l = .ok b ↔ Contributes lib l b := by
  constructor
  · intro ok
    cases l with
    | own bs => cases ok; exact .own _
    | imported file t =>
      unfold supplied at ok
      rw [provide] at ok
      cases find : lib.lookup file with
      | none => rw [find] at ok; contradiction
      | some supply =>
        rw [find] at ok
        cases supply with
        | error msg => contradiction
        | ok dep =>
          change ((ParametricAssembly.select dep t) >>= _) = _ at ok
          obtain ⟨c,select,eq⟩ := bind_ok ok
          obtain rfl := Except.ok.inj eq
          exact .imported find ((selects_iff ..).mp select)
  · intro ok
    cases ok with
    | own => rfl
    | imported find select =>
      simp only [supplied,provide,find,bind,Except.bind,(selects_iff ..).mpr select]
      rfl

theorem contributions_iff (lib : Sources) (ls : List (Layer Batch)) (bs : List Contribution) :
    ls.mapM (supplied lib) = .ok bs ↔ List.Forall₂ (Contributes lib) ls bs := by
  induction ls generalizing bs with
  | nil => cases bs <;> simp [pure,Except.pure]
  | cons l ls ih =>
    rw [List.mapM_cons]
    constructor
    · intro read
      obtain ⟨b,hb,h⟩ := bind_ok read
      obtain ⟨tail,ht,eq⟩ := bind_ok h
      obtain rfl := Except.ok.inj eq
      exact .cons ((supplies_iff ..).mp hb) ((ih _).mp ht)
    · intro ok
      cases ok with
      | cons h t =>
        rw [(supplies_iff ..).mpr h]
        simp only [bind,Except.bind,(ih _).mpr t]
        rfl

/-- Only the immediate parents of the selected application determine
its inherited declarations. A shared origin has one label and body
throughout the join. The first occurrence fixes its order. -/
inductive Visible (seen : List (Nat × Scope)) : List Nat → Scope → Prop where
  | empty : Visible seen [] {}
  | single {i s} : seen.lookup i = some s → Visible seen [i] s
  | more {i j js l r} : seen.lookup i = some l → Visible seen (j :: js) r →
      Compatible l r → Visible seen (i :: j :: js) (combine l r)

theorem parent_iff (seen : List (Nat × Scope)) (i : Nat) (s : Scope) :
    ParametricAssembly.parent seen i = .ok s ↔ seen.lookup i = some s := by
  unfold ParametricAssembly.parent
  cases seen.lookup i <;> simp

theorem visible_iff (seen : List (Nat × Scope)) (is : List Nat) (s : Scope) :
    ParametricAssembly.visible seen is = .ok s ↔ Visible seen is s := by
  induction is generalizing s with
  | nil =>
    constructor
    · intro h; cases h; exact .empty
    · intro h; cases h; rfl
  | cons i rest ih =>
    cases rest with
    | nil =>
      rw [ParametricAssembly.visible,parent_iff]
      exact ⟨.single,by intro h; cases h; assumption⟩
    | cons j js =>
      rw [ParametricAssembly.visible]
      constructor
      · intro read
        obtain ⟨l,hl,read⟩ := bind_ok read
        obtain ⟨r,hr,joined⟩ := bind_ok read
        obtain ⟨compatible,rfl⟩ := (ParametricJoins.join_iff ..).mp joined
        exact .more ((parent_iff ..).mp hl) ((ih _).mp hr) compatible
      · intro ok
        cases ok with
        | more hl hr comp =>
          rw [(parent_iff ..).mpr hl]
          simp only [bind,Except.bind,(ih _).mpr hr]
          exact (ParametricJoins.join_iff ..).mpr ⟨comp,rfl⟩

inductive Installed (i : Nat) (base : Scope) : Contribution → Scope → Prop where
  | closed (b : Block) : Installed i base (.closed b) (issue i true base (append base.spelling b))
  | own {bs b} : Layers Receives base.spelling bs b →
      ParametricJoins.Agrees (issue i false base b) →
      Installed i base (.own bs) (ParametricJoins.distinct (issue i false base b))

theorem installed_iff (i : Nat) (base : Scope) (b : Contribution) (next : Scope) :
    ParametricAssembly.receive i base b = .ok next ↔ Installed i base b next := by
  constructor
  · intro read
    cases b with
    | closed => cases read; exact .closed _
    | own bs =>
      rw [ParametricAssembly.receive] at read
      obtain ⟨typed,h,eq⟩ := bind_ok read
      unfold ParametricJoins.identify at eq
      split at eq
      · rename_i valid
        obtain rfl := Except.ok.inj eq
        exact .own ((layers_iff _ _ receives_iff ..).mp h) valid
      · contradiction
  · intro ok
    cases ok with
    | closed => rfl
    | own hs valid =>
      rw [ParametricAssembly.receive,(layers_iff _ _ receives_iff ..).mpr hs]
      simp only [bind,Except.bind,ParametricJoins.identify,valid,↓reduceIte]

def AdmissibleAt (seen : List (Nat × Scope)) (checks : List (List Nat)) :=
  ∀ ps ∈ checks, ∃ s, Visible seen ps s

theorem admissibleAt_iff (seen : List (Nat × Scope)) (checks : List (List Nat)) :
    (∃ ss, checks.mapM (ParametricAssembly.visible seen) = .ok ss) ↔ AdmissibleAt seen checks := by
  induction checks with
  | nil => exact ⟨(fun _ _ h => nomatch h),fun _ => ⟨[],rfl⟩⟩
  | cons ps tail ih =>
    rw [List.mapM_cons]
    constructor
    · rintro ⟨out,h⟩
      obtain ⟨x,hx,h⟩ := bind_ok h
      obtain ⟨xs,hs,_⟩ := bind_ok h
      intro q mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact ⟨x,(visible_iff ..).mp hx⟩
      exact ih.mp ⟨xs,hs⟩ _ m
    · intro ok
      obtain ⟨x,hx⟩ := ok ps List.mem_cons_self
      obtain ⟨xs,hs⟩ := ih.mpr fun q member => ok q (List.mem_cons_of_mem _ member)
      exact ⟨x :: xs, by simp only [(visible_iff ..).mpr hx,hs,bind,Except.bind]; rfl⟩

inductive Selection (checks : List (List Nat)) : List (Nat × Scope) → List Link → List Contribution → Scope → Prop where
  | selected {seen : List (Nat × Scope)} {i s} : seen.getLast? = some (i,s) →
      AdmissibleAt seen checks → Selection checks seen [] [] s
  | enter {seen : List (Nat × Scope)} {site : Link} {links b bs base next s} :
      seen.lookup site.id = none → Visible seen site.parents base →
      Installed site.id base b next →
      Selection checks (seen ++ [(site.id,next)]) links bs s →
      Selection checks seen (site :: links) (b :: bs) s

theorem selection_iff (checks : List (List Nat)) (seen : List (Nat × Scope)) (links : List Link)
    (bs : List Contribution) (s : Scope) :
    assemble checks seen links bs = .ok s ↔ Selection checks seen links bs s := by
  induction links generalizing seen bs with
  | nil =>
    cases bs with
    | nil =>
      rw [assemble]
      constructor
      · cases h : seen.getLast? with
        | none => intro false; contradiction
        | some pair =>
          obtain ⟨i,v⟩ := pair
          intro h'
          obtain ⟨xs,hx,eq⟩ := bind_ok h'
          obtain rfl := Except.ok.inj eq
          exact .selected h ((admissibleAt_iff ..).mp ⟨xs,hx⟩)
      · intro ok
        cases ok with
        | selected h valid =>
          obtain ⟨xs,hx⟩ := (admissibleAt_iff ..).mpr valid
          rw [h]
          simp [hx,bind,Except.bind,pure,Except.pure]
    | cons => exact ⟨(by intro h; cases h),(by intro h; cases h)⟩
  | cons site links ih =>
    cases bs with
    | nil => exact ⟨(by intro h; cases h),(by intro h; cases h)⟩
    | cons b bs =>
      rw [assemble]
      constructor
      · intro read
        cases fresh : seen.lookup site.id with
        | some prior => simp [fresh,bind,Except.bind] at read
        | none =>
          simp only [fresh,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at read
          obtain ⟨base,hb,read⟩ := bind_ok read
          obtain ⟨next,hn,tail⟩ := bind_ok read
          exact .enter fresh ((visible_iff ..).mp hb) ((installed_iff ..).mp hn) ((ih _ _).mp tail)
      · intro ok
        cases ok with
        | enter fresh h k tail =>
          simp only [fresh,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
            (visible_iff ..).mpr h,bind,Except.bind,(installed_iff ..).mpr k]
          exact (ih _ _).mpr tail

def Interpreted (lib : Sources) (e : Entry Batch) (c : Context) : Prop :=
  ∃ bs s, List.Forall₂ (Contributes lib) e.inputs bs ∧ Selection e.checks [] e.links bs s ∧
    ExtendsBy ⟨[],{}⟩ s.reading c

theorem interpreted_iff (lib : Sources) (e : Entry Batch) (c : Context) :
    ParametricDeclarations.read lib e = .ok ⟨e.target,c⟩ ↔ Interpreted lib e c := by
  unfold ParametricDeclarations.read ParametricAssembly.assembleWith Interpreted
  constructor
  · intro ok
    obtain ⟨bs,b,ok⟩ := bind_ok ok
    obtain ⟨s,h,ok⟩ := bind_ok ok
    obtain ⟨d,a,eq⟩ := bind_ok ok
    obtain rfl := (ParametricAssembly.Export.mk.inj (Except.ok.inj eq)).2
    exact ⟨bs,s,(contributions_iff ..).mp b,(selection_iff ..).mp h,(extends_iff ..).mp a⟩
  · rintro ⟨bs,s,b,h,a⟩
    rw [show provide (fun file => lib.lookup file) (Except.ok : List Batch → Decode (List Batch)) =
          supplied lib from rfl, (contributions_iff ..).mpr b]
    simp only [bind,Except.bind,(selection_iff ..).mpr h,(extends_iff ..).mpr a]
    rfl

/-- A sorted interpretation fixes the operators and rule positions.
Their local typing witnesses may make different choices at repeated uses. -/
def WellFormed (lib : Sources) (e : Entry Batch) : Prop :=
  ∃ c, Interpreted lib e c ∧ FamilyFormation.Admissible c.signature

def availableAt (lib : Sources) (e : Entry Batch) (n : Nat) : Bool :=
  match ParametricDeclarations.read lib e with
  | .error _ => false
  | .ok c => SortEnumeration.complete c.declarations.families c.declarations.signature n

theorem well_formed_iff (lib : Sources) (e : Entry Batch) :
    WellFormed lib e ↔ ∃ n, availableAt lib e n := by
  constructor
  · rintro ⟨c,formed,admitted⟩
    obtain ⟨n,ready⟩ := (SortEnumeration.admissible_iff _ _).mp admitted
    refine ⟨n,?_⟩
    rw [availableAt,(interpreted_iff _ _ _).mpr formed]
    exact ready
  · rintro ⟨n,h⟩
    unfold availableAt at h
    split at h
    · contradiction
    · rename_i out read
      obtain ⟨target,c⟩ := out
      have same : target = e.target := (command read).1
      subst target
      exact ⟨c,(interpreted_iff _ _ _).mp read,
        (SortEnumeration.admissible_iff _ _).mpr ⟨n,h⟩⟩

/-- A single level suffices at every original position in the
assembled declarations. The resulting observations retain the entire
typed spelling, including every explicit sort argument. -/
theorem availability {lib : Sources} {e : Entry Batch} (formed : WellFormed lib e) :
    ∃ c bs view n, ParametricDeclarations.read lib e = .ok ⟨e.target,c⟩ ∧
      e.inputs.mapM (supplied lib) = .ok bs ∧ assemble e.checks [] e.links bs = .ok view ∧
      ∀ i : Fin view.reading.rules.length,
        ∃ j ∈ List.finRange c.signature.rules.length,
          ∃ s ∈ SortEnumeration.sites c.families c.signature j n,
            s.position = j ∧ j.val = i.val ∧ view.reading.rules.get i =
              SortReadback.quoteScheme ParametricImports.moveRule (c.signature.rules.get s.position) := by
  obtain ⟨c,layers,typed⟩ := formed
  have read := (interpreted_iff _ _ _).mpr layers
  obtain ⟨bs,view,n,select,joined,recover⟩ := available read typed
  exact ⟨c,bs,view,n,read,select,joined,recover⟩

/-- The selected context is determined by the spelling. Derivations
within a context remain free to choose a formation independently. -/
theorem unique {lib : Sources} {e : Entry Batch} {c d}
    (left : Interpreted lib e c) (right : Interpreted lib e d) : c = d := by
  have eq := ((interpreted_iff _ _ _).mpr left).symm.trans ((interpreted_iff _ _ _).mpr right)
  exact (ParametricAssembly.Export.mk.inj (Except.ok.inj eq)).2

end Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition

#print axioms Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition.interpreted_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition.well_formed_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition.availability
#print axioms Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition.unique
