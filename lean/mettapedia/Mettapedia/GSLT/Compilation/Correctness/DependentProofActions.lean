module

public import Mettapedia.GSLT.Compilation.Correctness.DependentRuleExpansion

/-!
# Composition of chosen dependent proof interpretations

An open rule image can copy a premise several times. Translating the
result can make independent choices at those copies. To obtain a
compositional action, fix the open proof for each applied ticket.
`Plan.fusion` proves that interpreting twice is then equal to applying
the composite, on the full submitted log. The proof passes through
substitution for arbitrary ordered lists of premise proofs.

Every public interpretation has a lift to this category. A diagram
of such lifts must respect its equations on records as well as facts.
An empty route retains the input. All other actions on an input occur
in the checked enumeration of local expansions. The lifting existence
proof uses choice. Computing an entire choice function in advance is
unnecessary for enumerating finite results.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Graft

open Hosting.Premises
open Hosting.Premises.ReturnReplay (Move)
open Direct (Instruction)
open Public (inputs)

variable {L K J : Language} {f : Templates L.judgments K.judgments}
    {g : Templates K.judgments J.judgments}

structure Plan (L K : Language) (f : Templates L.judgments K.judgments) where
  use : Ticket L → Record K
  legal : ∀ t, Direct.Passed t → Local f t (use t)

theorem has_plan (h : Realizes (L := L) (K := K) f) : Nonempty (Plan L K f) := by
  have choose (t : Ticket L) : ∃ p, Direct.Passed t → Local f t p := by
    by_cases ok : Direct.Passed t
    · obtain ⟨p,hp⟩ := at_use f h t ok
      exact ⟨p,fun _ => hp⟩
    · exact ⟨[],fun bad => (ok bad).elim⟩
  choose use valid using choose
  exact ⟨⟨use,valid⟩⟩

namespace Plan

variable (d : Plan L K f) (e : Plan K J g)
    {q : Request L.judgments} {book : Book L} {xs : Record L}

/-- A fixed reading of a local use. All copies receive this same
interpretation when the surrounding proof is expanded. -/
def body : Instruction L → Record K
  | .enter t => d.use t
  | _ => []

def fold (xs : Record L) (rest : List (Record K)) :=
  xs.foldr (fun m => combine f m (d.body m)) rest

def result (xs : Record L) := (d.fold xs []).headD []

theorem assembly (xs : Record L) : assemble f xs (xs.map d.body) = d.fold xs [] := by
  induction xs with
  | nil => rfl
  | cons m xs ih =>
    simpa only [fold,assemble,List.map_cons,List.zip_cons_cons,List.foldr_cons] using
      congrArg (combine f m (d.body m)) ih

theorem permissible (checked : review L book q xs) :
    List.Forall₂ (Allowed f) xs (xs.map d.body) := by
  suffices ∀ ms : Record L, ms ⊆ xs → List.Forall₂ (Allowed f) ms (ms.map d.body) from
    this xs (fun {_} ok => ok)
  intro ms
  induction ms with
  | nil => exact fun _ => .nil
  | cons m ms ih =>
    intro yes
    refine .cons ?_ (ih fun {_} ok => yes (List.mem_cons_of_mem _ ok))
    cases m with
    | enter t => exact d.legal t (Direct.used checked (yes List.mem_cons_self))
    | _ => rfl

theorem image (checked : review L book q xs) :
    Image f book q xs (xs.map d.body) (d.result xs) := by
  obtain ⟨ys,h,_⟩ := complete f checked (d.permissible checked)
  have eq : d.result xs = ys := by
    rw [result,← d.assembly,h.2.2]
    rfl
  exact eq.symm ▸ h

theorem accepted (checked : review L book q xs) :
    review K (transportBook f book) (f.request q) (d.result xs) :=
  sound f (d.image checked)

theorem available (checked : review L book q xs) :
    ∃ k, ∀ n ≥ k, (xs.map d.body,d.result xs) ∈ translate f book q xs n :=
  (translate_iff ..).mp (d.image checked)

theorem length {s : Direct.State L}
    (calls : List.Forall₂ (Allowed f) xs (xs.map d.body))
    (ok : Runs book s xs ⟨.returned (),[]⟩) :
    (d.fold xs []).length = (pending s).length := by
  have good := assembled f calls ok
  have eq := List.Forall₂.length_eq good
  rw [d.assembly,List.length_map] at eq
  exact eq.symm

private theorem restore {s : Direct.State L}
    (calls : List.Forall₂ (Allowed f) xs (xs.map d.body))
    (ok : Runs book s xs ⟨.returned (),[]⟩) (rest : List (Record K)) :
    d.fold xs rest = d.fold xs [] ++ rest := by
  induction xs generalizing s with
  | nil => rfl
  | cons m tail ih =>
    obtain ⟨_,h⟩ := ok
    rw [ReturnReplay.replay] at h
    obtain ⟨middle,seen,next⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_,cost⟩,done,endEq⟩ := Option.bind_eq_some_iff.mp next
    cases endEq
    have later := (List.forall₂_cons.mp calls).2
    have good : Runs book middle tail ⟨.returned (),[]⟩ := ⟨_,done⟩
    have commute := ih later good
    change combine f m (d.body m) (d.fold tail rest) = combine f m (d.body m) (d.fold tail []) ++ rest
    rw [commute]
    cases m with
    | enter ticket =>
      have enough : (activate L ticket.citation).obligations.children.length ≤ (d.fold tail []).length := by
        rw [d.length later good]
        obtain ⟨act,stack⟩ := s
        cases act with
        | call req =>
          simp only [ReturnReplay.step,reader] at seen
          split at seen <;> try contradiction
          cases seen
          simp [pending,instructions,todo,todo_children]
        | _ => simp [ReturnReplay.step] at seen
      simp only [combine,List.take_append_of_le_length enough,List.drop_append_of_le_length enough,
        List.cons_append]
    | _ => rfl

theorem suffix (checked : review L book q xs) (rest : List (Record K)) :
    d.fold xs rest = d.result xs :: rest := by
  rw [d.restore (d.permissible checked) (review_iff.mp checked),← d.assembly,(d.image checked).2.2]
  rfl

#print axioms suffix

theorem fold_append (x y : Record L) (rest : List (Record K)) :
    d.fold (x ++ y) rest = d.fold x (d.fold y rest) := List.foldr_append

theorem plug_twice (ps qs : List (Record L)) (log : Record L) :
    plug qs (plug ps log) = plug (ps.map (plug qs)) log := by
  induction log with
  | nil => rfl
  | cons m log ih =>
    unfold plug at ih ⊢
    rw [List.flatMap_cons,List.flatMap_append,ih,List.flatMap_cons]
    congr 1
    cases m with
    | cite i _ _ =>
      change plug qs (ps[i]?.getD []) = (ps.map (plug qs))[i]?.getD []
      rw [List.getElem?_map]
      cases ps[i]? <;> rfl
    | _ => rfl

variable {req : List (Request L.judgments)} {ps : List (Record L)}

private theorem distribute {s : Direct.State L}
    (children : Proves book req ps)
    (ok : Runs (inputs L req) s xs ⟨.returned (),[]⟩) :
    d.fold (plug ps xs) [] = (d.fold xs []).map (plug (ps.map d.result)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons m tail ih =>
    obtain ⟨_,h⟩ := ok
    rw [ReturnReplay.replay] at h
    obtain ⟨middle,seen,next⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_,cost⟩,done,endEq⟩ := Option.bind_eq_some_iff.mp next
    cases endEq
    have later := ih (s := middle) ⟨_,done⟩
    change d.fold _ [] = (combine f m (d.body m) (d.fold tail [])).map _
    cases m with
    | cite i q v =>
      cases v
      obtain ⟨act,stack⟩ := s
      cases act with
      | call src =>
        simp only [ReturnReplay.step,reader,decide_eq_true_eq] at seen
        split at seen <;> try contradiction
        rename_i witness
        obtain ⟨_,present⟩ := witness
        obtain ⟨p,hp,correct⟩ := children.at_index present
        change d.fold (ps[i]?.getD [] ++ plug ps tail) [] = _
        rw [hp,Option.getD_some,d.fold_append,d.suffix correct,later]
        change _ = plug (ps.map d.result) [.cite i (f.request q) ()] :: _
        simp only [plug,List.flatMap_cons,List.getElem?_map,hp,Option.map_some,Option.getD_some,
          List.flatMap_nil,List.append_nil]
      | _ => simp [ReturnReplay.step] at seen
    | enter t =>
      change combine f (.enter t) _ (d.fold (plug ps tail) []) = _
      rw [later]
      simp only [combine,List.map_cons,← List.map_take,← List.map_drop,plug_twice]
    | _ => exact later

/-- Translating after substituting particular children gives exactly
the log obtained by substituting those translated children. -/
theorem substitute (children : Proves book req ps) (ok : review L (inputs L req) q xs) :
    d.result (plug ps xs) = plug (ps.map d.result) (d.result xs) := by
  have eq := d.distribute children (review_iff.mp ok)
  rw [d.suffix (graft children ok),d.suffix ok] at eq
  exact (List.cons.inj eq).1

def compose : Plan L J (f.thenMap g) where
  use t := e.result (d.use t)
  legal t valid := by
    have ok := e.accepted (show review _ (inputs K (premises f t))
      (f.request (activate L t.citation).result) _ from d.legal t valid)
    have books : transportBook g (inputs K (premises f t)) = inputs J (premises (f.thenMap g) t) := by
      apply Array.toList_inj.mp
      simp [transportBook,inputs,premises,List.map_map,Function.comp_def,Templates.composite_request]
    rw [books] at ok
    unfold Local
    rw [Templates.composite_request]
    exact ok

#print axioms substitute
#print axioms compose

private theorem fold_comp {s : Direct.State L}
    (calls : ∀ t, Move.enter t ∈ xs → Direct.Passed t)
    (ok : Runs book s xs ⟨.returned (),[]⟩) :
    (d.compose e).fold xs [] = (d.fold xs []).map e.result := by
  induction xs generalizing s with
  | nil => rfl
  | cons m tail ih =>
    obtain ⟨_,h⟩ := ok
    rw [ReturnReplay.replay] at h
    obtain ⟨middle,seen,next⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_,cost⟩,done,endEq⟩ := Option.bind_eq_some_iff.mp next
    cases endEq
    have later (t) (used : Move.enter t ∈ tail) := calls t (List.mem_cons_of_mem _ used)
    have run : Runs book middle tail ⟨.returned (),[]⟩ := ⟨_,done⟩
    change combine (f.thenMap g) m _ ((d.compose e).fold tail []) =
      (combine f m _ (d.fold tail [])).map e.result
    rw [ih later run]
    cases m with
    | enter t =>
      have valid := d.legal t (calls _ List.mem_cons_self)
      have permitted : List.Forall₂ (Allowed f) tail (tail.map d.body) := by
        apply List.forall₂_map_right_iff.mpr
        exact List.forall₂_same.mpr fun m hm => by
          cases m with
          | enter t => exact d.legal _ (later t hm)
          | _ => rfl
      have ready := assembled f permitted run
      rw [d.assembly] at ready
      obtain ⟨act,stack⟩ := s
      cases act with
      | call src =>
        simp only [ReturnReplay.step,reader] at seen
        split at seen <;> try contradiction
        cases seen
        simp only [pending,instructions,todo,todo_children,List.map_append] at ready
        have parts := (Graft.split ready).1
        rw [List.length_map] at parts
        have eq := e.substitute parts valid
        simp only [combine,List.map_cons,List.map_drop,List.map_take,eq,body,compose]
      | _ => simp [ReturnReplay.step] at seen
    | cite i r u =>
      simp only [combine,List.map_cons,Templates.composite_request]
      rfl
    | _ => rfl

/-- Composition of two chosen interpretations can be evaluated in
one pass on a submitted execution. A child used twice receives the
same expansion at both positions. -/
theorem fusion (checked : review L book q xs) :
    (d.compose e).result xs = e.result (d.result xs) := by
  have eq := d.fold_comp e (fun t mem => Direct.used checked mem) (review_iff.mp checked)
  rw [(d.compose e).suffix checked,d.suffix checked] at eq
  exact (List.cons.inj eq).1

#print axioms fusion

end Plan

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

/-- Objects are the ordinary checked public languages. A map also
chooses how actual proof occurrences travel. -/
structure Stage where
  source : Public.Stage

abbrev Stage.lang (X : Stage) := X.source.language

def RecordAt (X : Stage) :=
  {x : Request X.lang.judgments × Record X.lang // review X.lang #[] x.1 x.2}

variable {A B C : Stage}

def applyPlan {a : A.source ⟶ B.source} (d : Plan A.lang B.lang a.val) (x : RecordAt A) : RecordAt B :=
  ⟨(a.val.request x.val.1,d.result x.val.2),by simpa [transportBook] using d.accepted x.property⟩

/-- An empty route passes a submitted record through unchanged. All
other actions are realized by one choice of open proofs. -/
inductive Realized : ∀ {A B : Stage}, (A.source ⟶ B.source) → (RecordAt A → RecordAt B) → Prop
  | empty (A : Stage) : Realized (A := A) (B := A) (𝟙 A.source) id
  | expand {A B : Stage} {a : A.source ⟶ B.source} (d : Plan A.lang B.lang a.val) :
      Realized (A := A) (B := B) a (applyPlan (a := a) d)

structure Arrow (A B : Stage) where
  base : A.source ⟶ B.source
  send : RecordAt A → RecordAt B
  legal : Realized base send

theorem Realized.comp {a : A.source ⟶ B.source} {b : B.source ⟶ C.source}
    {d : RecordAt A → RecordAt B} {e : RecordAt B → RecordAt C}
    (hd : Realized a d) (he : Realized b e) : Realized (a ≫ b) (e ∘ d) := by
  cases hd with
  | empty => rw [Category.id_comp]; exact he
  | @expand B a one =>
    cases he with
    | empty => rw [Category.comp_id]; exact .expand one
    | @expand C b two =>
      have eq : applyPlan (A := A) (B := C) (a := a ≫ b) (one.compose two) =
          applyPlan (A := B) (B := C) (a := b) two ∘ applyPlan (A := A) (B := B) (a := a) one := by
        funext x
        exact Subtype.ext (Prod.ext (a.val.composite_request b.val x.val.1) (one.fusion two x.property))
      rw [← eq]
      exact Realized.expand (A := A) (B := C) (a := a ≫ b) (one.compose two)

theorem Arrow.ext {a b : Arrow A B} (base : a.base = b.base) (send : a.send = b.send) : a = b := by
  cases a; cases b
  cases base; cases send; rfl

instance : Category Stage where
  Hom := Arrow
  id A := ⟨𝟙 _,id,.empty A⟩
  comp a b := ⟨a.base ≫ b.base,b.send ∘ a.send,a.legal.comp b.legal⟩
  id_comp a := Arrow.ext (Category.id_comp a.base) rfl
  comp_id a := Arrow.ext (Category.comp_id a.base) rfl
  assoc a b c := Arrow.ext (Category.assoc a.base b.base c.base) rfl

def forget : Stage ⥤ Public.Stage where
  obj := Stage.source
  map a := a.base
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every public interpretation has a lift. Constructing a lift
effectively requires choosing checked local proofs. The enumeration
covers any such choice on a submitted execution. -/
theorem lifts (A B : Stage) (a : A.source ⟶ B.source) : ∃ d : A ⟶ B, forget.map d = a := by
  obtain ⟨p⟩ := has_plan a.property
  exact ⟨⟨a,_,.expand p⟩,rfl⟩

def logs : Stage ⥤ Type where
  obj := RecordAt
  map a := TypeCat.ofHom a.send
  map_id _ := rfl
  map_comp _ _ := rfl

def statement (x : RecordAt A) : Public.Fact A.lang := by
  have empty : Hosting.Premises.ReturnReplay.Results.Valid (machine A.lang) #[] := by
    intro i r v h
    simp at h
  exact ⟨x.val.1,((DependentJudgments.review_iff _ empty _).mp ⟨_,x.property⟩).root⟩

theorem statement_map (a : A ⟶ B) (x : RecordAt A) :
    statement (a.send x) = Public.interpret a.base (statement x) := by
  obtain ⟨a,t,h⟩ := a
  cases h with
  | empty => exact Subtype.ext (Templates.identity_request _).symm
  | expand => exact Subtype.ext rfl

abbrev theory := forget ⋙ Public.systems

def conclusion : logs ⟶ theory ⋙ InferenceTheory.judgments where
  app X := TypeCat.ofHom (statement (A := X))
  naturality := by
    intro X Y a
    apply ConcreteCategory.hom_ext
    exact fun x => statement_map a x

#print axioms logs
#print axioms lifts
#print axioms conclusion

/-- The arrow can expose every nonempty expansion as a finite list
of locally verifiable choices. A bare identity can simply retain the
input, including its original formation proofs. -/
theorem realizable (a : A ⟶ B) (x : RecordAt A) :
    (∃ h : A = B, h ▸ x = a.send x) ∨
      ∃ ps k, ∀ n ≥ k, (ps,(a.send x).val.2) ∈ translate a.base.val #[] x.val.1 x.val.2 n := by
  obtain ⟨a,t,h⟩ := a
  cases h with
  | empty => exact .inl ⟨rfl,rfl⟩
  | expand plan => exact .inr ⟨_,plan.available x.property⟩

noncomputable section

abbrev extension : Ind Stage ⥤ Type := IndDiagram.extend logs (IndDiagram.canonical _)

variable {D E F : IndDiagram Stage}

abbrev Evidence (D : IndDiagram Stage) := colimit (D.F ⋙ logs)
abbrev meaning (D : IndDiagram Stage) := InferenceTheory.ambient (D.F ⋙ theory)

def observe (D : IndDiagram Stage) : Evidence D → (meaning D).Judgment :=
  colimMap (Functor.whiskerLeft D.F conclusion)

def put (D : IndDiagram Stage) (i : D.I) (x : RecordAt (D.F.obj i)) : Evidence D :=
  colimit.ι (D.F ⋙ logs) i x

theorem observe_at (i : D.I) (x : RecordAt (D.F.obj i)) :
    observe D (put D i x) = InferenceTheory.inject (D.F ⋙ theory) i (statement x) :=
  ConcreteCategory.congr_hom (ι_colimMap (Functor.whiskerLeft D.F conclusion) i) x

theorem coincide {i j : D.I} (x : RecordAt (D.F.obj i)) (y : RecordAt (D.F.obj j)) :
    put D i x = put D j y ↔
      ∃ (k : D.I) (u : i ⟶ k) (v : j ⟶ k), (D.F.map u).send x = (D.F.map v).send y :=
  Types.FilteredColimit.colimit_eq_iff (D.F ⋙ logs)

def transport (f : D.value ⟶ E.value) : Evidence D → Evidence E :=
  IndDiagram.descend logs (IndDiagram.canonical _ D) (IndDiagram.canonical _ E) f

theorem from_leg {f : D.value ⟶ E.value} {i : D.I} {j : E.I} {a : D.F.obj i ⟶ E.F.obj j}
    (leg : Represents f i j a) (x : RecordAt (D.F.obj i)) :
    transport f (put D i x) = put E j (a.send x) :=
  ConcreteCategory.congr_hom (IndDiagram.ι_descend logs
    (IndDiagram.canonical _ D) (IndDiagram.canonical _ E) leg) x

theorem natural (f : D.value ⟶ E.value) (p : Evidence D) :
    observe E (transport f p) =
      (InferenceTheory.transport (IndDiagram.mapHom theory f)).map (observe D p) := by
  obtain ⟨i,x,rfl⟩ := Types.jointly_surjective _ (colimit.isColimit (D.F ⋙ logs)) p
  obtain ⟨j,a,h⟩ := IndDiagram.exists_rep f i
  change observe E (transport f (put D i x)) = _
  erw [from_leg h x,observe_at j (a.send x),statement_map]
  exact (InferenceTheory.transport_inject (h.map theory) (statement x)).symm.trans
      (congrArg (InferenceTheory.transport (IndDiagram.mapHom theory f)).map (observe_at i x).symm)

theorem transport_id (x : Evidence D) : transport (𝟙 D.value) x = x :=
  ConcreteCategory.congr_hom (IndDiagram.descend_id logs (IndDiagram.canonical _ D)) x

theorem transport_comp (f : D.value ⟶ E.value) (g : E.value ⟶ F.value)
    (x : Evidence D) : transport (f ≫ g) x = transport g (transport f x) :=
  ConcreteCategory.congr_hom (IndDiagram.descend_comp logs (IndDiagram.canonical _ D)
    (IndDiagram.canonical _ E) (IndDiagram.canonical _ F) f g) x

theorem conclusions (D : IndDiagram Stage) (x : (meaning D).Judgment) :
    (meaning D).Holds x ↔ ∃ z, observe D z = x := by
  constructor
  · intro h
    obtain ⟨i,a,rfl⟩ := Types.jointly_surjective _ (colimit.isColimit
      ((D.F ⋙ theory) ⋙ InferenceTheory.judgments)) x
    obtain ⟨j,u,proved⟩ := (InferenceTheory.holds_iff (D.F ⋙ theory) (i := i) a).mp h
    let y : Public.Fact (D.F.obj j).lang := ((D.F ⋙ theory).map u).map a
    obtain ⟨_,log,ok⟩ := (Public.accepted (D.F.obj j).source y).mp proved
    let z : RecordAt (D.F.obj j) := ⟨(y.val,log),(Bool.and_eq_true_iff.mp ok).2⟩
    exact ⟨put D j z,(observe_at j z).trans (InferenceTheory.along (D.F ⋙ theory) u a)⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨i,p,rfl⟩ := Types.jointly_surjective _ (colimit.isColimit (D.F ⋙ logs)) z
    change (meaning D).Holds (observe D (put D i p))
    erw [observe_at i p]
    apply (InferenceTheory.holds_iff (D.F ⋙ theory) (i := i) _).mpr
    refine ⟨i,𝟙 _,?_⟩
    erw [(D.F ⋙ theory).map_id]
    obtain ⟨declarations,ready⟩ := (verified _).mpr (D.F.obj i).source.checked
    exact (Public.accepted (D.F.obj i).source (statement p)).mpr
      ⟨declarations,p.val.2,Bool.and_eq_true_iff.mpr ⟨ready,p.property⟩⟩

#print axioms conclusions

#print axioms natural
#print axioms transport_comp
#print axioms coincide
end

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Graft
