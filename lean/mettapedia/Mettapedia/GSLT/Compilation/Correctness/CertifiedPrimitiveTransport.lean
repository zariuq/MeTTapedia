module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveProviders

/-!
# Checked transport with primitive proof records

The same records feed both the typed judgment program and the
ordered operational reader.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Mettapedia.OSLF.MeTTaIL Syntax
open AuthoredStages.Derived.Ordered
open ModuleGrammar (Files)
open Paths (Mode)

def Carries (A B : Catalog) (f : Image A.mode B.mode) (ps : List (Record A.mode)) : Prop :=
  ∀ p ∈ ps, Linked A B f p

def Acts (v : Native.View) (A B : Catalog) (f : Image A.mode B.mode)
    (ps : List (Record A.mode)) (c : Call) : Prop :=
  Carries A B f ps ∧
  Native.Linked v f.change.image (A.provider ps) A.source.language
    (B.provider (ps.map f.send)) B.source.language c

def transport (v : Native.View) (A B : Catalog) (f : Image A.mode B.mode)
    (ps : List (Record A.mode)) (c : Call) :=
  ps.all (linked A B f) &&
    Native.accepts v f.change.image (A.provider ps) A.source.language
      (B.provider (ps.map f.send)) B.source.language c

variable {A B C : Catalog} {f : Image A.mode B.mode} {g : Image B.mode C.mode}
    {v : Native.View} {ps : List (Record A.mode)} {c : Call}

theorem transport_iff : transport v A B f ps c ↔ Acts v A B f ps c := by
  simp only [transport,Acts,Carries,Bool.and_eq_true,List.all_eq_true,linked_iff,Native.accepts_iff]

theorem Carries.active (h : Carries A B f ps) : A.Active ps ∧ B.Active (ps.map f.send) := by
  constructor
  · intro p hp
    obtain ⟨_,yes,_⟩ := (h p hp).output
    exact Option.isSome_of_eq_some yes
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    obtain ⟨_,_,yes⟩ := (h p hp).output
    exact Option.isSome_of_eq_some yes

theorem Carries.erase (h : Carries A B f ps) :
    Inference.Carries f.change A.family B.family (ps.map Record.receipt) := by
  intro r hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  exact (h p hp).1

theorem Carries.factor (h : Carries A B f ps) :
    Carries A C (f.comp g) ps ↔ Carries B C g (ps.map f.send) := by
  simp only [Carries,List.forall_mem_map]
  exact forall_congr' fun p => forall_congr' fun hp => (h p hp).factor

theorem Acts.erase (h : Acts v A B f ps c) :
    Inference.Acts v f.change A.family A.source.language B.family B.source.language
      (ps.map Record.receipt) c := by
  obtain ⟨a,b⟩ := h.1.active
  obtain ⟨old,new⟩ := h
  rw [A.erase_provider a,B.erase_provider b,List.map_map] at new
  rw [Inference.Acts,List.map_map]
  exact ⟨old.erase,new⟩

theorem Acts.factor (left : Acts v A B f ps c) :
    Acts v A C (f.comp g) ps c ↔ Acts v B C g (ps.map f.send) (f.change.image.plan.send c) := by
  have listEq : ps.map (f.comp g).send = (ps.map f.send).map g.send := by
    rw [List.map_map]
    exact List.map_congr_left fun p _ => f.send_comp g p
  rw [Acts,left.1.factor,listEq,Acts]
  exact and_congr_right (fun _ => left.2.factor)

theorem Acts.compose (left : Acts v A B f ps c)
    (right : Acts v B C g (ps.map f.send) (f.change.image.plan.send c)) :
    Acts v A C (f.comp g) ps c := left.factor.mpr right

theorem self :
    Acts v A A .identity ps c ↔ A.Active ps ∧
      ReferenceStep.checkStep (A.provider ps) A.source.language c.start c.proof = some c.finish := by
  rw [Acts,← Native.accepts_iff,
    show (Image.identity (m := A.mode)).send = id from funext Image.send_id,List.map_id,
    show (Image.identity (m := A.mode)).change.image = Native.Image.identity from rfl,Native.identity_iff]
  simp only [Carries,identity,Catalog.Active]

/-- Every checked firing from an inference batch has a lift to
one primitive record per offered proof, with unchanged row order. -/
theorem lift_firing {ds : List Receipt}
    (used : ∀ p ∈ ds, (A.family.check p).isSome)
    (yes : ReferenceStep.checkStep (A.family.provider ds) A.source.language
      c.start c.proof = some c.finish) :
    ∃ ps, ps.map Record.receipt = ds ∧ Acts v A A .identity ps c := by
  obtain ⟨ps,ok,same,rows⟩ := A.lift used
  exact ⟨ps,same,self.mpr ⟨ok,by rw [rows]; exact yes⟩⟩

def install {s : Files String} {i : CertifiedStages.Request} (X : ModuleAt s i)
    (E : Engine.RelationEnv) (m : Mode) (os : m.Offers) : Catalog :=
  ⟨selectedSteps X E m,os⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
