module

public import Mettapedia.GSLT.Compilation.Correctness.Families.QuestionStages

/-!
# Common caller slots

Two declarations of the same caller slot have to agree when they
meet. Thus in a successfully assembled telescope of caller slots no
two positions have the same label. The property is independent of
the interpretation of the types of those slots.

Rigid objects follow another rule. Equal spellings at different sorts
can denote distinct objects, which a later interpretation can identify.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.QuestionContexts

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConstantExpansion (expand expandCtx expandCtx_lookup expand_rename)
open IndCompiler.Contextual DependentJudgments
open Receiving (ActionOf)
open SortReadback (bind_ok)

def Label.isSlot : Label → Bool
  | .caller _ => true
  | .rigid _ => false

variable {s t : Frame}

theorem append_unique {j : Join t s} {a : Term s.size} {x : Label} {v : Join t (s.snoc a x)}
    (prior : Function.Injective j.frame.names) (slot : x.isSlot) (ok : append s a x j = .ok v) :
    Function.Injective v.frame.names := by
  cases x with
  | rigid => contradiction
  | caller name =>
    cases found : (List.finRange j.frame.size).find? fun i =>
        decide (j.frame.names i = .caller name ∧ j.frame.context.lookup i = rename j.right.map a) with
    | some i =>
      obtain ⟨_,_,old⟩ := append_old found
      cases Except.ok.inj (old.symm.trans ok)
      exact prior
    | none =>
      obtain ⟨rfl,unused⟩ := (append_new found).mp ok
      have fresh (i : Fin j.frame.size) : j.frame.names i ≠ .caller name := by
        intro same
        have used : (List.finRange j.frame.size).any (fun i =>
            decide (j.frame.names i = .caller name)) :=
          List.any_eq_true.mpr ⟨i,List.mem_finRange i,decide_eq_true same⟩
        rw [unused name rfl] at used
        contradiction
      intro i k
      cases i using Fin.cases <;> cases k using Fin.cases
      · exact fun _ => rfl
      · exact fun eq => (fresh _ eq.symm).elim
      · exact fun eq => (fresh _ eq).elim
      · exact fun eq => congrArg Fin.succ (prior eq)

theorem joinInto_unique (prior : Function.Injective t.names) {n : Nat} (Γ : Context n) :
    ∀ (xs : Fin n → Label) {v : Join t ⟨n,Γ,xs⟩}, (∀ i, (xs i).isSlot) →
      joinInto t Γ xs = .ok v → Function.Injective v.frame.names := by
  induction Γ with
  | nil => rintro xs v _ ok; cases ok; exact prior
  | snoc Γ a ih =>
    intro xs v slots ok
    rw [joinInto] at ok
    obtain ⟨j,read,ok⟩ := bind_ok ok
    obtain ⟨joined,extended,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    have injective := append_unique (ih _ (fun i => slots i.succ) read) (slots 0) extended
    have keep : ∀ {u : Frame} (same : Frame.snoc ⟨_,Γ,fun i => xs i.succ⟩ a (xs 0) = u),
        Function.Injective (same ▸ joined : Join t u).frame.names := by
      rintro u rfl
      exact injective
    exact keep _

variable {P : Program}

theorem gathered_unique {ps : List (Statement P)}
    {v : Σ s : Frame, List (Motion.Goal P.root.judgments s.size)}
    (slots : ∀ x ∈ ps, x.tags.all Label.isSlot) (ok : gathered ps = .ok v) :
    Function.Injective v.1.names := by
  induction ps generalizing v with
  | nil =>
    cases ok
    exact fun i => i.elim0
  | cons x xs ih =>
    obtain ⟨rest,read,ok⟩ := bind_ok ok
    obtain ⟨j,joined,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    have before := ih (fun y mem => slots y (List.mem_cons_of_mem _ mem)) read
    exact joinInto_unique before x.frame.context x.frame.names
      (fun i => List.all_eq_true.mp (slots x List.mem_cons_self) _ (List.get_mem x.tags _)) joined

/-- A batch with explicit caller slots can be assembled before or
after any further interpretation. -/
theorem Combined.caller_image {A B : Program} {f : ActionOf A B} {ps : List (Statement A)}
    {q : Motion.Query A.root} (formed : Combined ps q)
    (slots : ∀ x ∈ ps, x.tags.all Label.isSlot) :
    Combined (ps.map (Statement.image f)) (f.val.sequent q) :=
  formed.image_of_keepsApart fun _ ok => .of_injective (gathered_unique slots ok)

/-- Two rigid objects start at distinct sorts. When an interpretation
identifies their sorts, forming their joined context commutes with
that interpretation exactly when their labels differ. -/
theorem rigid_pair {A B : Program} (f : ActionOf A B) (a b : Term 0)
    (different : a ≠ b) (merged : expand f.val.symbols a = expand f.val.symbols b)
    (x y : Atom) :
    let s := Frame.empty.snoc a (.rigid x)
    let t := Frame.empty.snoc b (.rigid y)
    ∃ v : Join s t, join s t = .ok v ∧ v.frame.size = 2 ∧
      (join (s.image f) (t.image f) = .ok (v.image f) ↔ x ≠ y) := by
  intro s t
  have hwk : wk (n := 0) = Fin.elim0 := funext fun i => i.elim0
  have hne_ren : rename (wk (n := 0)) a ≠ rename Fin.elim0 b := by
    rw [← hwk]
    intro eq
    exact different (by simpa only [inst0_rename_wk] using congrArg (inst0 a) eq)
  have hfind : (List.finRange 1).find? (fun i : Fin 1 =>
      decide ((s.names i) = .rigid y ∧ s.context.lookup i = rename Fin.elim0 b)) = none := by
    simp [s, Frame.snoc, Frame.empty, List.finRange, Ctx.lookup_snoc_zero, hne_ren]
  let j0 : Join s Frame.empty :=
    ⟨s, .identity s, ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩⟩
  have hjoin : join s t = .ok (j0.grow b (.rigid y) _ rfl) := by
    have hstep := (append_new (s := Frame.empty) (t := s) (a := b) (x := .rigid y)
      (j := j0) hfind).mpr ⟨rfl, nofun⟩
    change joinInto s (Ctx.snoc .nil b) (Fin.cases (.rigid y) Fin.elim0) = _
    rw [joinInto]
    simp only [bind, Except.bind, pure, Except.pure, joinInto]
    erw [hstep]
    rfl
  refine ⟨_,hjoin,rfl,?_,?_⟩
  · intro hok same
    subst y
    have hfindImg : (List.finRange 1).find? (fun i : Fin 1 =>
        decide (((s.image f).names i) = .rigid x ∧
          (s.image f).context.lookup i = rename Fin.elim0 (expand f.val.symbols b))) = some (0 : Fin 1) := by
      simp [s, Frame.image, Frame.snoc, Frame.empty, List.finRange, expandCtx_lookup,
        Ctx.lookup_snoc_zero, expand_rename, merged, hwk]
    let j0Img : Join (s.image f) (Frame.empty.image f) :=
      ⟨s.image f, .identity (s.image f),
        ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩⟩
    obtain ⟨hn, hf', hstepImg⟩ := append_old (s := Frame.empty.image f) (t := s.image f)
      (a := expand f.val.symbols b) (x := .rigid x) (j := j0Img) hfindImg
    have hjoinImg : join (s.image f) (t.image f) =
        .ok ⟨s.image f, .identity (s.image f),
          j0Img.right.extend (expand f.val.symbols b) (.rigid x) (0 : Fin 1) hn hf'⟩ := by
      change joinInto (s.image f) (Ctx.snoc .nil (expand f.val.symbols b))
        (Fin.cases (.rigid x) Fin.elim0) = _
      rw [joinInto]
      simp only [bind, Except.bind, pure, Except.pure, joinInto]
      erw [hstepImg]
      rfl
    have hEq := Except.ok.inj (hjoinImg.symm.trans hok)
    have hSize : (s.image f).size = (j0.grow b (.rigid x) _ rfl).frame.size :=
      congrArg (fun j => j.frame.size) hEq
    change 1 = 2 at hSize
    omega
  · intro distinct
    apply join_image_of_injective _ hjoin
    intro i j eq
    have ne : Label.rigid x ≠ Label.rigid y := fun h => distinct (Label.rigid.inj h)
    fin_cases i <;> fin_cases j <;> simp [j0,Join.grow,s,Frame.snoc,Frame.empty] at eq ⊢
    · exact (ne eq.symm).elim
    · exact (ne eq).elim

#print axioms rigid_pair
#print axioms Combined.caller_image

end Mettapedia.GSLT.FamilyInterpretation.QuestionContexts

namespace Mettapedia.GSLT.FamilyInterpretation.Positive.Family.Origins

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Label
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open PresentedRoutes IndCompiler IndCompiler.Contextual
open QuestionContexts (Label Statement Combined)
open TypedDiagram (Part InquiryForm questions)
open SortReadback (bind_ok)
open LbnfDecode (Decode)

variable (E : Origins)

/-- Labels depend on a part's origin, independently of its eventual
landing place and interpretation. -/
def labels {n : Nat} (name : Fin n → Vertex) (stage : Fin n → Submission)
    (p : Part) : Decode (List Label) := do
  let v ← vertex p.site
  let some i := (List.finRange n).find? fun i => name i == v
    | throw "no such origin in the selected family"
  p.labels (stage i)

theorem labels_of_read {p : Part} {x : Σ i, Statement (E.stage i).program}
    (seen : E.part p = .ok x) : labels E.name E.stage p = .ok x.2.tags := by
  obtain ⟨i,place,seen⟩ := bind_ok seen
  obtain ⟨c,_,seen⟩ := bind_ok seen
  obtain ⟨tags,here,seen⟩ := bind_ok seen
  split at seen <;> try contradiction
  cases Except.ok.inj seen
  obtain ⟨v,read,place⟩ := bind_ok place
  split at place <;> try contradiction
  rename_i origin
  cases Except.ok.inj place
  simp only [labels,read,bind,Except.bind,origin]
  exact here

def slots {n : Nat} (name : Fin n → Vertex) (stage : Fin n → Submission)
    (raw : Atom) : Bool :=
  (questions raw).all fun row => (InquiryForm.parse row).toOption.any fun input =>
    input.pieces.all fun p => (labels name stage p).toOption.any (·.all Label.isSlot)

/-- A whole question has a single original telescope. For a question
assembled from parts the test concerns each piece before an image is chosen. -/
def Written.explicitSlots {s : Origins} (w : s.Written) : Prop :=
  ∀ ps, w = .parts ps → ∀ x ∈ ps, x.2.tags.all Label.isSlot

theorem checked_parts {raw : Atom} (ok : slots E.name E.stage raw)
    {ws : List E.Written} (read : E.batch raw = .ok ws) : ∀ w ∈ ws, w.explicitSlots := by
  intro w mem
  obtain ⟨row,inside,seen⟩ := Mettapedia.Data.List.mapM_success_origin _ _ _ read w mem
  have localTest := List.all_eq_true.mp ok row inside
  obtain ⟨input,form,seen⟩ := bind_ok seen
  rw [form] at localTest
  obtain ⟨way,chosen,seen⟩ := bind_ok seen
  cases way with
  | none =>
    obtain ⟨ps,arrive,seen⟩ := bind_ok seen
    cases Except.ok.inj seen
    rintro _ eq x member
    cases eq
    obtain ⟨p,part,found⟩ := Mettapedia.Data.List.mapM_success_origin _ _ _ arrive x member
    have test := List.all_eq_true.mp localTest p part
    rw [E.labels_of_read found] at test
    exact test
  | some known =>
    cases Except.ok.inj seen
    unfold Origins.whole at chosen
    split at chosen <;> try cases Except.ok.inj chosen
    split at chosen <;> try cases Except.ok.inj chosen
    obtain ⟨i,_,chosen⟩ := bind_ok chosen
    split at chosen <;> try cases Except.ok.inj chosen
    obtain ⟨q,_,chosen⟩ := bind_ok chosen
    cases Option.some.inj (Except.ok.inj chosen)
    exact fun _ h => nomatch h

#print axioms checked_parts

end Mettapedia.GSLT.FamilyInterpretation.Positive.Family.Origins
