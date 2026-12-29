module

public import Mettapedia.Languages.Lean.Spec.Versions.EvidenceFootprints

/-!
# Every successful judgment has a finite transport witness

The witness records the declarations, permissions and enabled
equations used by the derivation. It need not include failed searches.
This is a finite-support theorem about the typed relation. Extracting a
witness from specific proof-producing code is a separate operation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open Evidence
open _root_.Lean (Name DefinitionSafety)
open Lean4Lean

variable {t u : Theory} {s : DefinitionSafety} {U : Nat}
    {Γ : List LocalDecl} {x y T : Expr} {n : Name} {ci : ConstInfo}

private theorem stored (s : DefinitionSafety) (found : t.visible.lookup n = some ci) :
    Supports t s (fun u => u.visible.lookup n = some ci) :=
  Supports.single (d := .declaration n ci) found

private theorem typeRead (found : t.visible.lookup n = some ci) (ok : constAllowed s ci) :
    Supports t s (fun u => ∃ c, u.visible.lookup n = some c ∧ constAllowed s c ∧
      c.uvars = ci.uvars ∧ c.type = ci.type) :=
  Supports.single (d := .signature n ci.uvars ci.type) ⟨ci,found,ok,rfl,rfl⟩

private theorem projectRead (s : DefinitionSafety) (ok : t.allow Features.projections n) :
    Supports t s (fun u => u.allow Features.projections n) :=
  Supports.single (d := .project n) ok

private theorem etaRead (s : DefinitionSafety) (ok : t.allow Features.eta n) :
    Supports t s (fun u => u.allow Features.eta n) :=
  Supports.single (d := .eta n) ok

theorem Derives.support (proof : Derives t U s Γ x y T) :
    Supports t s (fun u => Derives u U s Γ x y T) := by
  induction proof with
  | bvar h => exact .pure fun _ _ => .bvar h
  | symm _ ih => exact ih.map fun _ _ j => .symm j
  | trans _ _ left right => exact (left.both right).map fun _ _ p => .trans p.1 p.2
  | sortDF hu hv same => exact .pure fun _ _ => .sortDF hu hv same
  | constDF read ok scope ls ls' count equal =>
    apply (typeRead read ok).map
    rintro u _ ⟨c,seen,allowed,size,ty⟩
    rw [← ty]
    exact .constDF seen allowed (by rwa [ty,size]) ls ls' (by rwa [size]) equal
  | appDF _ _ f a => exact (f.both a).map fun _ _ p => .appDF p.1 p.2
  | lamDF _ _ a b => exact (a.both b).map fun _ _ p => .lamDF p.1 p.2
  | forallEDF _ _ a b => exact (a.both b).map fun _ _ p => .forallEDF p.1 p.2
  | defeqDF _ _ a b => exact (a.both b).map fun _ _ p => .defeqDF p.1 p.2
  | beta _ _ b a => exact (b.both a).map fun _ _ p => .beta p.1 p.2
  | eta _ ih => exact ih.map fun _ _ p => .eta p
  | proofIrrel _ _ _ a b c =>
    exact (a.both (b.both c)).map fun _ _ p => .proofIrrel p.1 p.2.1 p.2.2
  | delta found ok value scope body valid arity =>
    exact (stored s found).map fun _ _ read => .delta read ok value scope body valid arity
  | @extra _ df _ law ok left right ty levels length =>
    have fact := Supports.single (t := t) (s := s) (d := .equation df) law
    exact fact.map fun _ _ seen => .extra seen ok left right ty levels length
  | bvarZeta h => exact .pure fun _ _ => .bvarZeta h
  | letDF _ _ _ a b c => exact (a.both (b.both c)).map fun _ _ p => .letDF p.1 p.2.1 p.2.2
  | zeta _ _ a b => exact (a.both b).map fun _ _ p => .zeta p.1 p.2
  | natLitDF found _ ih => exact ((stored s found).both ih).map fun _ _ p => .natLitDF p.1 p.2
  | strLitDF rev st _ ih =>
    obtain ⟨ci,seen,allowed⟩ := st
    apply ((typeRead seen allowed).both ih).map
    rintro _ profile ⟨⟨c,found,ok,_⟩,typed⟩
    exact .strLitDF (profile.revision.symm.trans rev) ⟨c,found,ok⟩ typed
  | projDF grant hl hlc hΓT _ hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hstepDoms hstepBodies hr0 hsteps hrnext _ hfinal _ hallowed
      ihT ihsort ihs ihdep ihfield =>
    have metadata := (projectRead s grant).both ((stored s hl).both (stored s hlc))
    have deps := Supports.finite fun i => Supports.when _ fun j =>
      Supports.when _ fun h => Supports.when _ fun uses => ihdep i j h uses
    have named := Supports.when _ ihT
    apply (metadata.both (named.both (ihsort.both (ihs.both (deps.both ihfield))))).map
    rintro u profile ⟨⟨permission,family,ctor⟩,equal,sort,object,prior,field⟩
    exact .projDF permission family ctor hΓT equal hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope
      sort object hrTys hstepDoms hstepBodies hr0 hsteps hrnext
      (by rw [← profile.projection]; exact prior) hfinal field (profile.field.mp hallowed)
  | projBeta grant hl hlc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext
      _ _ _ ihargs ih1 ih2 =>
    have metadata := (projectRead s grant).both ((stored s hl).both (stored s hlc))
    apply (metadata.both ((Supports.finite ihargs).both (ih1.both ih2))).map
    rintro u _ ⟨⟨permission,family,ctor⟩,args,proj,val⟩
    exact .projBeta permission family ctor hΔC hls hi hargs hval haTys haDoms haBodies ha0
      hasteps hanext args proj val
  | structEta grant hl hlc hΔC hls hparams _ _ ihe ihs =>
    have metadata := (etaRead s grant).both ((stored s hl).both (stored s hlc))
    apply (metadata.both (ihe.both ihs)).map
    rintro _ _ ⟨⟨permission,family,ctor⟩,left,right⟩
    exact .structEta permission family ctor hΔC hls hparams left right
  | unique rev _ _ _ lhs rhs generic =>
    exact (lhs.both (rhs.both generic)).map fun _ p h =>
      .unique (p.revision.symm.trans rev) h.1 h.2.1 h.2.2

end Mettapedia.Languages.Lean.Spec.Revision
