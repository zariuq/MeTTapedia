module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMapReplay
public import Mettapedia.GSLT.Core.InferenceColimits

/-!
# The public inference theory of a dependent language

A public fact is a formed sequent, including its local assumptions.
The premises of an inference are a list of such sequents. The
translation keeps every list position, even when two images coincide.
Open proofs identify exactly the relative consequence relation. A
closed fact has a checked declaration and a replayable execution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open _root_.CategoryTheory

namespace Public

variable (L : Language)

abbrev Fact := {x : Request L.judgments // Valid L.entry x.guards}

abbrev theory : InferenceTheory where
  Judgment := Fact L
  rule x ps := ∃ c : Citation L, (activate L c).result = x.val ∧
    (activate L c).obligations.children = ps.map Subtype.val ∧
    Valid L.entry (activate L c).obligations.checks

private theorem lift_list (xs : List (Request L.judgments))
    (ok : ∀ q ∈ xs, Valid L.entry q.guards) :
    ∃ ys : List (Fact L), ys.map Subtype.val = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons q qs ih =>
    obtain ⟨ys,same⟩ := ih (fun x mem => ok x (List.mem_cons_of_mem _ mem))
    exact ⟨⟨q,ok _ List.mem_cons_self⟩ :: ys,congrArg (q :: ·) same⟩

def leaves (P : Fact L → Prop) (x : Request L.judgments) := ∃ h, P ⟨x,h⟩

theorem open_iff (P : Fact L → Prop) (x : Fact L) :
    (theory L).Derives P x ↔ OpenProof L (leaves L P) x.val := by
  constructor
  · intro proof
    refine InferenceTheory.Derives.rec (S := theory L) (Γ := P)
      (motive := fun y _ => OpenProof L (leaves L P) y.val) ?_ ?_ proof
    · intro y h
      exact .premise y.val ⟨y.property,h⟩ y.property
    · intro y ps rule _ ih
      obtain ⟨id,out,children,ok⟩ := rule
      rw [← out]
      cases id with
      | hypothesis Γ hs i => exact .hypothesis Γ hs _ (List.get_mem hs i) ok
      | rule i Γ hs σ =>
        refine .rule i Γ hs σ ok ?_
        intro q mem
        obtain ⟨z,inside,rfl⟩ := List.mem_map.mp (children ▸ mem)
        exact ih z inside
  · suffices ∀ q : Request L.judgments, OpenProof L (leaves L P) q →
        ∀ h, (theory L).Derives P ⟨q,h⟩ by
      exact fun proof => this _ proof x.property
    intro q proof
    induction proof with
    | premise q avail _ =>
      obtain ⟨_,given⟩ := avail
      exact fun _ => .hyp given
    | hypothesis Γ hs j mem ok =>
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
      intro _
      exact .infer (ps := []) ⟨.hypothesis Γ hs i,rfl,rfl,ok⟩ (by simp)
    | rule i Γ hs σ valid _ ih =>
      intro _
      let result := instantiate (atIndex L i) Γ hs σ
      obtain ⟨ps,ordered⟩ := lift_list L result.obligations.children
        (fun q mem c test => valid c (instance_covers _ _ _ _ q mem c test))
      refine .infer (ps := ps) ⟨.rule i Γ hs σ,rfl,ordered.symm,valid⟩ ?_
      intro p mem
      exact ih p.val (ordered ▸ List.mem_map_of_mem mem) p.property

theorem closed_iff (x : Fact L) : (theory L).Holds x ↔ Derives L x.val := by
  rw [InferenceTheory.Holds,open_iff]
  have empty : leaves L (fun _ => False) = fun _ => False := by
    funext q
    exact propext ⟨fun ⟨_,h⟩ => h,fun no => no.elim⟩
  rw [empty]

/-- A stage is selected only after every declaration has been checked.
Nothing here limits the number of declarations of a later stage. -/
structure Stage where
  language : Language
  checked : Formed language

abbrev Arrow (X Y : Stage) :=
  {f : Templates X.language.judgments Y.language.judgments //
    Realizes (L := X.language) (K := Y.language) f}

instance : Category Stage where
  Hom := Arrow
  id X := ⟨Templates.identity _,Realizes.identity X.language⟩
  comp f g := ⟨f.val.thenMap g.val,f.property.compose g.property⟩
  id_comp f := Subtype.ext (Templates.identity_left f.val)
  comp_id f := Subtype.ext (Templates.identity_right f.val)
  assoc f g h := Subtype.ext (Templates.associative f.val g.val h.val)

variable {X Y : Stage}

def interpret (f : X ⟶ Y) (x : Fact X.language) : Fact Y.language :=
  ⟨f.val.request x.val,f.property.toTyped.guards x.property⟩

def onProofs (f : X ⟶ Y) : theory X.language ⟶ theory Y.language where
  map := interpret f
  realize := by
    intro x ps step Γ accepted
    have proof : (theory X.language).Derives (· ∈ ps) x :=
      .infer step (fun q mem => .hyp mem)
    apply (open_iff Y.language Γ (interpret f x)).mpr
    apply f.property.transport ((open_iff X.language _ x).mp proof)
    rintro q ⟨valid,mem⟩ _
    exact (open_iff Y.language Γ (interpret f ⟨q,valid⟩)).mp (accepted _ mem)

def systems : Stage ⥤ InferenceTheory where
  obj X := theory X.language
  map := onProofs
  map_id _ := InferenceTheory.Translation.ext (funext fun x =>
    Subtype.ext (Templates.identity_request x.val))
  map_comp f g := InferenceTheory.Translation.ext (funext fun x =>
    Subtype.ext (Templates.composite_request f.val g.val x.val))

theorem accepted (X : Stage) (x : Fact X.language) :
    (systems.obj X).Holds x ↔ ∃ evidence log, accept X.language x.val evidence log := by
  rw [accept_iff,and_iff_right X.checked]
  exact closed_iff _ _

end Public

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.open_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.systems
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.accepted
