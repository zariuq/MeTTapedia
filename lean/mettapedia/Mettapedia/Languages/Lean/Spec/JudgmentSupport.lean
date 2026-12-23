module

public import Mettapedia.Languages.Lean.Spec.NameSupport

/-!
# Where the names in a conversion judgment come from

Both endpoints and their type use only the names supported by the
constant table, its accessible equations and the local context.
A projection inherits its family name from the type of its receiver.
This argument includes conversion through intermediate expressions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open _root_.Lean (Name)
open Lean4Lean (VLevel)


open _root_.Lean (DefinitionSafety)

def NameAvailable (E : Env) (safety : DefinitionSafety) (c : Name) : Prop :=
  ∃ ci, E.lookup c = some ci ∧ constAllowed safety ci

/-- Only accessible signatures, unfoldings and extra equations need to
satisfy the bound. The predicate may include other names. -/
structure NameSources (P : Name → Prop) (E : Env) (eqs : Equation → Prop)
    (safety : DefinitionSafety) : Prop where
  constant : ∀ {c ci}, E.lookup c = some ci → constAllowed safety ci → P c ∧ ci.type.NamesIn P
  value : ∀ {c ci v}, E.lookup c = some ci → constAllowed safety ci →
    ci.deltaValue? = some v → v.NamesIn P
  equation : ∀ {df}, eqs df → eqAllowed safety df →
    df.lhs.NamesIn P ∧ df.rhs.NamesIn P ∧ df.type.NamesIn P

variable {E : Env} {eqs : Equation → Prop} {safety : DefinitionSafety}
  {P Q : Name → Prop} {ext : Bool} {pg : ProjGuardPolicy} {u : Nat}
  {Γ : List LocalDecl} {x y T : Expr}

theorem NameSources.mono (h : NameSources P E eqs safety) (more : ∀ c, P c → Q c) :
    NameSources Q E eqs safety where
  constant lookup safe := by
    obtain ⟨known,signature⟩ := h.constant lookup safe
    exact ⟨more _ known,signature.mono more⟩
  value lookup safe body := (h.value lookup safe body).mono more
  equation member safe := by
    obtain ⟨l,r,ty⟩ := h.equation member safe
    exact ⟨l.mono more,r.mono more,ty.mono more⟩

theorem NameAvailable.more {E' : Env} {c : Name}
    (seen : NameAvailable E safety c)
    (keep : ∀ {name ci}, E.lookup name = some ci → E'.lookup name = some ci) :
    NameAvailable E' safety c := by
  obtain ⟨ci,found,permitted⟩ := seen
  exact ⟨ci,keep found,permitted⟩

theorem TypedDefEq.namesIn (H : TypedDefEq ext pg E eqs u safety Γ x y T)
    (sources : NameSources P E eqs safety) :
    ContextNamesIn P Γ → x.NamesIn P ∧ y.NamesIn P ∧ T.NamesIn P := by
  induction H with
  | bvar lookup =>
    intro h
    exact ⟨trivial,trivial,lookup.namesIn h⟩
  | symm _ ih =>
    intro h
    obtain ⟨l,r,ty⟩ := ih h
    exact ⟨r,l,ty⟩
  | trans _ _ left right =>
    intro h
    exact ⟨(left h).1,(right h).2.1,(left h).2.2⟩
  | sortDF => intro _; exact ⟨trivial,trivial,trivial⟩
  | constDF lookup safe =>
    intro _
    obtain ⟨name,ty⟩ := sources.constant lookup safe
    exact ⟨name,name,(Expr.namesIn_instL _ _ _).mpr ty⟩
  | appDF _ _ fn arg =>
    intro h
    obtain ⟨l,r,_,body⟩ := fn h
    obtain ⟨a,b,_⟩ := arg h
    exact ⟨⟨l,a⟩,⟨r,b⟩,body.inst a 0⟩
  | lamDF _ _ domain body =>
    intro h
    obtain ⟨a,b,_⟩ := domain h
    obtain ⟨l,r,ty⟩ := body ⟨h,a⟩
    exact ⟨⟨a,l⟩,⟨b,r⟩,a,ty⟩
  | forallEDF _ _ domain body =>
    intro h
    obtain ⟨a,b,_⟩ := domain h
    obtain ⟨l,r,_⟩ := body ⟨h,a⟩
    exact ⟨⟨a,l⟩,⟨b,r⟩,trivial⟩
  | defeqDF _ _ types terms =>
    intro h
    exact ⟨(terms h).1,(terms h).2.1,(types h).2.1⟩
  | beta _ _ body arg =>
    intro h
    obtain ⟨a,_,domain⟩ := arg h
    obtain ⟨l,_,ty⟩ := body ⟨h,domain⟩
    exact ⟨⟨⟨domain,l⟩,a⟩,l.inst a 0,ty.inst a 0⟩
  | eta _ fn =>
    intro h
    obtain ⟨l,r,domain,body⟩ := fn h
    exact ⟨⟨domain,(Expr.namesIn_liftN _ _ _ _).mpr l,trivial⟩,r,domain,body⟩
  | proofIrrel _ _ _ _ left right =>
    intro h
    exact ⟨(left h).1,(right h).1,(left h).2.2⟩
  | delta lookup safe body =>
    intro _
    obtain ⟨name,ty⟩ := sources.constant lookup safe
    exact ⟨name,(Expr.namesIn_instL _ _ _).mpr (sources.value lookup safe body),
      (Expr.namesIn_instL _ _ _).mpr ty⟩
  | extra member safe =>
    intro _
    simp only [Expr.namesIn_instL]
    exact sources.equation member safe
  | bvarZeta _ lookup =>
    intro h
    exact ⟨trivial,lookup.namesIn h⟩
  | letDF _ _ _ _ domain val body =>
    intro h
    obtain ⟨a,b,_⟩ := domain h
    obtain ⟨v,w,_⟩ := val h
    obtain ⟨l,r,ty⟩ := body ⟨h,a,v⟩
    exact ⟨⟨a,v,l⟩,⟨b,w,r⟩,ty.inst v 0⟩
  | zeta _ _ _ val body =>
    intro h
    obtain ⟨v,_,domain⟩ := val h
    obtain ⟨l,_,ty⟩ := body ⟨h,domain,v⟩
    exact ⟨⟨domain,v,l⟩,l.inst v 0,ty.inst v 0⟩
  | natLitDF _ _ _ ctor | strLitDF _ _ _ ctor =>
    intro h
    exact ⟨trivial,(ctor h).1,(ctor h).2.2⟩
  | projDF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ receiver _ field =>
    intro h
    obtain ⟨l,r,ty⟩ := receiver h
    exact ⟨⟨ty.fn,l⟩,⟨ty.fn,r⟩,(field h).1⟩
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ proj field =>
    intro h
    exact ⟨(proj h).1,(field h).1,(field h).2.2⟩
  | structEta _ _ _ _ _ _ _ _ _ obj fields =>
    intro h
    exact ⟨(obj h).1,(fields h).1,(obj h).2.2⟩

theorem TypedDefEq.type_available {c : Name} {ls : List VLevel}
    (H : TypedDefEq ext pg E eqs u safety Γ x y (.const c ls))
    (sources : NameSources (NameAvailable E safety) E eqs safety)
    (context : ContextNamesIn (NameAvailable E safety) Γ) : NameAvailable E safety c :=
  (H.namesIn sources context).2.2

end Mettapedia.Languages.Lean.Spec
