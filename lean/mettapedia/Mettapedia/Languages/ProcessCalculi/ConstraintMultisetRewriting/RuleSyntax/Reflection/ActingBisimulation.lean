module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.PairedFirings

/-!
# Moving a program into the space

For transforms that inspect and make only data, putting their descriptions
into the space preserves and reflects complete firings. The comparison
beside the space has an inventory of sites, one per copy. It retires one
site for an `await`, leaving every `whenever` available. A permanently
fixed program with no such retirement cannot model `await`.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Acting

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (mem_fire)
open Relation (ReflTransGen)

universe u v w e i
variable {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}
  {X : Frames Tm Hom} {O : Type i} {E : Extensions.{u,w,e} Hom}
  {L : Language X} {t : Transform X} [DecidableEq O]

/-- Every transform has data patterns and makes data. -/
structure DataOnly (L : Language X) : Prop where
  patterns : ∀ t ∈ L.reads, DataPatterns L t.rule
  makes : ∀ t ∈ L.reads, ∀ x ∈ t.rule.body.produce, Data L x

def DataSpace (L : Language X) (s : State Tm O) : Prop :=
  ∀ o ∈ s.present, Data L (s.label o)

theorem data_result {s : State Tm O} {P : Program Tm} (f : Firing O E P s.frame)
    (ad : f.Admits X s) (data : DataSpace L s)
    (makes : ∀ x ∈ f.rule.body.produce, Data L x) :
    DataSpace L (f.result X s) := by
  intro o h
  rcases mem_fire.mp h with ⟨old,_⟩ | born
  · have spare : o ∉ f.selection.made :=
      fun m => Finset.disjoint_left.mp ad.2.1.fresh (List.mem_toFinset.mpr m) old
    rw [f.result_label_other (X := X) spare]
    intro b σ
    exact Data.act (data o old) (E.weaken f.ext) σ
  · have lengths : f.selection.made.length = (f.opened X).produce.length := by
      simp only [Firing.opened, RuleInstance.map, List.length_map]
      exact ad.1.2.2.2.2.2.1.symm
    have mem : o ∈ (f.selection.made.zip (f.opened X).produce).map Prod.fst := by
      rw [List.map_fst_zip lengths.le]
      exact List.mem_toFinset.mp born
    obtain ⟨⟨o',x⟩,pair,eq⟩ := List.mem_map.mp mem
    obtain rfl : o' = o := eq
    rw [f.result_label_made ad.1 pair]
    obtain ⟨source,inside,rfl⟩ := List.mem_map.mp (List.of_mem_zip pair).2
    intro b σ
    exact Data.act (makes source inside) f.opening σ

/-- On the outside the transforms occupy reserved sites. Only the data
are present for matching, collecting and asking about absence or counts. -/
def BesideStep (L : Language X) (E : Extensions.{u,w,e} Hom)
    (a b : State Tm O × Finset O) : Prop :=
  ∃ t ∈ L.reads, ∃ d : t.Choice O E a.1.frame,
    d.own ∈ a.2 ∧ a.1.label d.own = t.atom a.1.frame ∧
    d.beside.Admits X a.1 ∧ (∀ o ∈ d.selection.made, o ∉ a.2) ∧
    b = (d.beside.result X a.1, Pair.remaining a.2 d.own t.mode)

/-- An actual witness that the only observable difference is the
inventory and the harmless equations of previous self-clauses. -/
def Encodes (L : Language X) (a : State Tm O × Finset O) (w : State Tm O) : Prop :=
  ∃ p : Pair L O, DataSpace L p.outside ∧ a = (p.outside, p.hidden) ∧ w = p.inside

/-- Place the initial inventory in the space. -/
theorem encode (s : State Tm O) (hidden : Finset O) (data : DataSpace L s)
    (apart : Disjoint s.present hidden)
    (inventory : ∀ o ∈ hidden, ∃ t ∈ L.reads, s.label o = t.atom s.frame) :
    Encodes L (s, hidden) {s with present := s.present ∪ hidden} :=
  ⟨⟨s.frame,s.label,s.present,hidden,apart,s.knowledge,s.knowledge,.refl _,inventory⟩,data,rfl,rfl⟩

namespace Pair

variable (p : Pair L O) (d : t.Choice O E p.frame)

/-- An inside firing determines which outside site it used. In particular
the extra clause cannot obtain a site by instantiating an ordinary datum. -/
theorem site (data : DataSpace L p.outside) (read : t ∈ L.reads)
    (known : t.Known p.inside d.own) (ad : d.firing.Admits X p.inside) :
    d.own ∈ p.hidden ∧ p.label d.own = t.atom p.frame := by
  obtain ⟨b, σ, solved, eq⟩ := d.possible (s := p.inside) ad
  rcases Finset.mem_union.mp (d.present (s := p.inside) ad) with old | coded
  · exact absurd ((X.equivalence _).symm eq) (data d.own old σ t read)
  · obtain ⟨r, hr, label⟩ := p.code d.own coded
    have same := reading_unique (s := p.inside) ⟨b, σ, solved⟩ read hr known (r.literal label)
    exact ⟨coded, same.symm ▸ label⟩

theorem encodes_after (data : DataSpace L p.outside) (rules : DataOnly L) (read : t ∈ L.reads)
    (own : d.own ∈ p.hidden) (self : p.label d.own = t.atom p.frame)
    (ad : d.beside.Admits X p.outside) (reserved : p.Reserved d) :
    Encodes L (d.beside.result X p.outside, remaining p.hidden d.own t.mode)
      (d.firing.result X p.inside) := by
  have pair := p.results d own self ad reserved
  refine ⟨p.after d self reserved, ?_, ?_, pair.2.symm⟩
  · rw [pair.1]
    exact data_result _ ad data (rules.makes t read)
  · rw [pair.1]
    rfl

end Pair

variable {a a' : State Tm O × Finset O} {w w' : State Tm O}

/-- One step in either representation, with the same data selection,
local opening and claimed collect results. -/
theorem bisimulation (rules : DataOnly L) (related : Encodes L a w) :
    (∀ a', BesideStep L E a a' → ∃ w', Step E ∅ L.reads w w' ∧ Encodes L a' w') ∧
    (∀ w', Step E ∅ L.reads w w' → ∃ a', BesideStep L E a a' ∧ Encodes L a' w') := by
  obtain ⟨p, data, rfl, rfl⟩ := related
  constructor
  · rintro _ ⟨t, read, d, own, label, ad, safe, rfl⟩
    have admitted := (p.admits d (rules.patterns t read) own label).mpr ⟨ad,safe⟩
    exact ⟨_, .inr ⟨t,read,d,t.literal label,admitted,rfl⟩,
      p.encodes_after d data rules read own label ad safe⟩
  · rintro _ (⟨f,_,_⟩ | ⟨t, read, d, known, ad, rfl⟩)
    · exact absurd f.member Program.notMem_empty
    · obtain ⟨own, label⟩ := p.site d data read known ad
      obtain ⟨admitted, safe⟩ := (p.admits d (rules.patterns t read) own label).mp ad
      exact ⟨_, ⟨t,read,d,own,label,admitted,safe,rfl⟩,
        p.encodes_after d data rules read own label admitted safe⟩

theorem runs_inside (rules : DataOnly L) (related : Encodes L a w)
    (run : ReflTransGen (BesideStep L E) a a') :
    ∃ w', ReflTransGen (Step E ∅ L.reads) w w' ∧ Encodes L a' w' := by
  induction run with
  | refl => exact ⟨_, .refl, related⟩
  | tail _ step ih =>
    obtain ⟨_, earlier, link⟩ := ih
    obtain ⟨_, next, link'⟩ := (bisimulation rules link).1 _ step
    exact ⟨_, earlier.tail next, link'⟩

theorem runs_beside (rules : DataOnly L) (related : Encodes L a w)
    (run : ReflTransGen (Step E ∅ L.reads) w w') :
    ∃ a', ReflTransGen (BesideStep L E) a a' ∧ Encodes L a' w' := by
  induction run with
  | refl => exact ⟨_, .refl, related⟩
  | tail _ step ih =>
    obtain ⟨_, earlier, link⟩ := ih
    obtain ⟨_, next, link'⟩ := (bisimulation rules link).2 _ step
    exact ⟨_, earlier.tail next, link'⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Acting
