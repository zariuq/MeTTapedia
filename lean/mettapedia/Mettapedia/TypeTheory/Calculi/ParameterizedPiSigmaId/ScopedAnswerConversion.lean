module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedAnswerGraphs
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveConversionFibres
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.SupportPacking

/-!
# Interpreting occurrence graphs modulo native conversion

The interpretation keeps both the term and its annotation in a
conversion class. Illegally annotated entries contribute no meaning.
This last operation commutes with substitution on admitted data,
but generally not on the ambient space of arbitrary graphs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedComputation.Answers

open _root_.CategoryTheory Opposite FormationSensitiveContextual
open Mettapedia.CategoryTheory.OccurrenceGraphs

variable {H : Type} {R : Rules H} {Γ Δ : Context R}

def Denotes (Γ : Context R) (a : PairAt Γ) (q : QTerm Γ) : Prop :=
  ∃ A : TypeOver Γ, A.code = a.1 ∧ ∃ x : Term Γ A, x.code = a.2 ∧ QTerm.mk x = q

def meaning (Γ : Context R) (g : Set (ℕ × PairAt Γ)) : Set (ℕ × QTerm Γ) :=
  {e | ∃ a, (e.1,a) ∈ g ∧ Denotes Γ a e.2}

variable (regular : FormationSensitive.UniverseRegularity R)

theorem Denotes.admitted {a : PairAt Γ} {q : QTerm Γ} (h : Denotes Γ a q) :
    FormationSensitive.Typing R Γ.raw a.2 a.1 := by
  obtain ⟨A,ty,x,val,_⟩ := h
  rw [← ty, ← val]
  exact x.typed

theorem Denotes.unique {a : PairAt Γ} {q r : QTerm Γ}
    (h : Denotes Γ a q) (e : Denotes Γ a r) : q = r := by
  obtain ⟨A,u,x,v,rfl⟩ := h
  obtain ⟨B,i,y,j,rfl⟩ := e
  apply (QTerm.mk_eq_iff x y).mpr
  rw [u,i,v,j]
  exact ⟨.refl _,.refl _⟩

theorem Denotes.map {a : PairAt Γ} {q : QTerm Γ}
    (h : Denotes Γ a q) (f : Δ ⟶ Γ) :
    Denotes Δ (reindexPair f a) (q.reindex f) := by
  obtain ⟨A,u,x,v,rfl⟩ := h
  exact ⟨A.reindex f, congrArg (subst f.substitution) u,
    x.reindex f,congrArg (subst f.substitution) v,rfl⟩

include regular in
theorem denotes_iff (a : PairAt Γ) :
    (∃ q, Denotes Γ a q) ↔ FormationSensitive.Typing R Γ.raw a.2 a.1 := by
  constructor
  · exact fun ⟨_,h⟩ => h.admitted
  · intro h
    obtain ⟨A,ty,x,val⟩ := (judgment_iff_term Γ regular a.2 a.1).mp ⟨Γ.formed,h⟩
    exact ⟨QTerm.mk x,A,ty,x,val,rfl⟩

def Reflects (f : Δ ⟶ Γ) (a : PairAt Γ) : Prop :=
  FormationSensitive.Typing R Δ.raw (subst f.substitution a.2) (subst f.substitution a.1) →
    FormationSensitive.Typing R Γ.raw a.2 a.1

theorem forward (f : Δ ⟶ Γ) (g : Set (ℕ × PairAt Γ)) :
    push (fun q => QTerm.reindex q f) (meaning Γ g) ⊆ meaning Δ (push (reindexPair f) g) := by
  rintro _ ⟨⟨i,q⟩,⟨a,ha,ok⟩,rfl⟩
  exact ⟨reindexPair f a,⟨(i,a),ha,rfl⟩,ok.map f⟩

include regular in
theorem commute (f : Δ ⟶ Γ) (g : Set (ℕ × PairAt Γ))
    (back : ∀ i a, (i,a) ∈ g → Reflects f a) :
    push (fun q => QTerm.reindex q f) (meaning Γ g) = meaning Δ (push (reindexPair f) g) := by
  apply Set.Subset.antisymm (forward f g)
  rintro ⟨i,q⟩ ⟨a,⟨⟨j,b⟩,mem,e⟩,h⟩
  change (j,reindexPair f b) = (i,a) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨r,hr⟩ := (denotes_iff regular b).mpr (back _ _ mem h.admitted)
  exact ⟨(j,r),⟨b,mem,hr⟩,Prod.ext rfl ((hr.map f).unique h)⟩

include regular in
theorem commute_iff (f : Δ ⟶ Γ) :
    (∀ g, push (fun q => QTerm.reindex q f) (meaning Γ g) =
      meaning Δ (push (reindexPair f) g)) ↔ ∀ a, Reflects f a := by
  constructor
  · intro test a after
    obtain ⟨q,h⟩ := (denotes_iff regular (reindexPair f a)).mpr after
    have mem : (0,q) ∈ meaning Δ (push (reindexPair f) {(0,a)}) :=
      ⟨_,⟨(0,a),rfl,rfl⟩,h⟩
    rw [← test] at mem
    obtain ⟨⟨i,r⟩,⟨b,hb,hr⟩,_⟩ := mem
    have eq : (i,b) = (0,a) := hb
    exact (Prod.mk.inj eq).2 ▸ hr.admitted
  · intro back g
    exact commute regular f g (fun _ a _ => back a)

include regular in
theorem legal_commutes (f : Δ ⟶ Γ) (g : Set (ℕ × PairAt Γ)) (admitted : Legal Γ g) :
    push (fun q => QTerm.reindex q f) (meaning Γ g) = meaning Δ (push (reindexPair f) g) := by
  obtain ⟨A,h⟩ := admitted.2
  exact commute regular f g (fun i a mem _ => (h i _ _ mem).2)

def points (R : Rules H) : (Context R)ᵒᵖ ⥤ Type where
  obj Γ := QTerm Γ.unop
  map f := TypeCat.ofHom (fun q => q.reindex f.unop)
  map_id Γ := by
    apply ConcreteCategory.hom_ext
    exact fun q => QTerm.reindex_id q
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    exact fun q => QTerm.reindex_comp q _ _

def classes (regular : FormationSensitive.UniverseRegularity R) :
    batches R ⟶ graphs (points R) where
  app Γ := TypeCat.ofHom (fun a => meaning Γ.unop (graph a.entries))
  naturality {X Y} f := by
    apply ConcreteCategory.hom_ext
    intro a
    refine Eq.trans (congrArg (meaning Y.unop) (NatTrans.naturality_apply (toSets R) f a)) ?_
    exact (legal_commutes regular f.unop _ (legal a)).symm

def Related (Γ : Context R) (a b : PairAt Γ) : Prop :=
  Conv R.headEq a.1 b.1 R.computation ∧ Conv R.headEq a.2 b.2 R.computation

theorem Denotes.eq_iff {a b : PairAt Γ} {q r : QTerm Γ}
    (h : Denotes Γ a q) (e : Denotes Γ b r) : q = r ↔ Related Γ a b := by
  obtain ⟨A,u,x,v,rfl⟩ := h
  obtain ⟨B,i,y,j,rfl⟩ := e
  rw [QTerm.mk_eq_iff,u,v,i,j]
  rfl

def Covered (Γ : Context R) (g h : Set (ℕ × PairAt Γ)) : Prop :=
  ∀ i x, (i,x) ∈ g → ∃ y, (i,y) ∈ h ∧ Related Γ x y

include regular in
theorem subset_iff {g h : Set (ℕ × PairAt Γ)} (lg : Legal Γ g) (lh : Legal Γ h) :
    meaning Γ g ⊆ meaning Γ h ↔ Covered Γ g h := by
  obtain ⟨_,good⟩ := lg.2
  obtain ⟨_,fine⟩ := lh.2
  constructor
  · intro incl i x hx
    obtain ⟨q,hq⟩ := (denotes_iff regular x).mpr (good i _ _ hx).2
    obtain ⟨y,hy,hr⟩ := incl (show (i,q) ∈ meaning Γ g from ⟨x,hx,hq⟩)
    exact ⟨y,hy,(hq.eq_iff hr).mp rfl⟩
  · rintro cover ⟨i,q⟩ ⟨x,hx,hq⟩
    obtain ⟨y,hy,same⟩ := cover i x hx
    obtain ⟨r,hr⟩ := (denotes_iff regular y).mpr (fine i _ _ hy).2
    exact ⟨y,hy,((hq.eq_iff hr).mpr same).symm ▸ hr⟩

include regular in
theorem equality_iff (a b : Answers Γ) :
    meaning Γ (graph a.entries) = meaning Γ (graph b.entries) ↔
      Covered Γ (graph a.entries) (graph b.entries) ∧ Covered Γ (graph b.entries) (graph a.entries) :=
  Set.Subset.antisymm_iff.trans
    ((subset_iff regular (legal a) (legal b)).and (subset_iff regular (legal b) (legal a)))

/-- For raw answers it suffices to agree on the coordinates on
which a previously indistinguishable test pair already agreed. -/
theorem refine_test {Θ : Context R} (a : Answers Γ) (f g : Δ ⟶ Γ)
    (h k : Θ ⟶ Γ) (same : a.reindex f = a.reindex g)
    (more : ∀ i, f.substitution i = g.substitution i → h.substitution i = k.substitution i) :
    a.reindex h = a.reindex k := by
  have term (t : Tm H Γ.arity) (agree : subst f.substitution t = subst g.substitution t) :
      subst h.substitution t = subst k.substitution t := by
    rw [subst_eq_iff_agree_freeVariables] at agree ⊢
    exact fun i hi => more i (agree i hi)
  refine ext (term a.type (congrArg Answers.type same)) ?_
  have eq : a.rows.map (subst f.substitution) = a.rows.map (subst g.substitution) :=
    congrArg Answers.rows same
  exact List.map_congr_left (fun x mem => term x (List.map_inj_left.mp eq x mem))

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedComputation.Answers
