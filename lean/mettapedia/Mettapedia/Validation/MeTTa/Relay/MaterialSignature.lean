module

public import Mettapedia.Validation.MeTTa.Relay.TransparentComparison
public import Mettapedia.Languages.MeTTa.Relay.IndexExpansion
public import Mettapedia.Languages.MeTTa.Relay.MaterialList
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyAssembly

/-!
# A formation check and a material reading of the same constructor

One signature, one parameter count, one level and one order of fields
are used for both questions. A material member recovers its constructor
arguments, not a quoted term. This statement does not assert that every
semantic argument can be defined in the source language.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.MaterialSignature

open Mettapedia.Languages.MeTTa.Relay
open InductionArticle (Article)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily IndexedSource
open Mettapedia.TypeTheory.MaterialSets.Hypersets
open SignatureFormation (ReviewOptions Stop)
open Mettapedia.Languages.MeTTa.Relay.SignatureFormation
open TypedEquality TypedEquality.Normalization

variable (config : ReviewOptions)
local notation "R" => NumbersWithIdentity.rules config.levels

/-- A list operation in an index is licensed by a previous declaration,
not by reserving the spelling of the operation in user programs. -/
inductive Basis : Option Article → Frame → Prop where
  | natural : Basis none .empty
  | lists {t} (checked : Family R .empty MaterialList.source t) :
      Basis (some MaterialList.source) t

theorem Basis.formed {prior s} (ok : Basis config prior s) : CtxFormed R s.context := by
  cases ok with
  | natural => exact .nil
  | lists h => exact h.formed (NumbersWithIdentity.setting config.levels).levels .nil


open Mettapedia.Languages.MeTTa.Relay.TransparentComparison
open Mettapedia.Languages.MeTTa.Relay.IndexExpansion

/-- A projection of checked definitions and one indexed family.
The calculation keeps both the source and its opened reading. -/
structure Receipt (prior : Option Article) (defs : List Binding) (d : Article) (space : Nat) where
  start : Frame
  basis : Basis config prior start
  context : Frame
  interpretation : Reading context
  derived : Expand R start (.initial start) defs context interpretation
  result : Frame
  formed : Family R context d result
  within : cost d (fun _ => 1) defs ≤ space
  reading : MaterialFormation.Compiled (openArticle d defs)

def fromBasis {prior s} (ok : Basis config prior s) (defs : List Binding) (d : Article)
    (space : Nat) : Except Stop (Option (Receipt config prior defs d space)) := do
  if limit : cost d (fun _ => 1) defs ≤ space then
    let ctx ← Mettapedia.Validation.MeTTa.Relay.TransparentComparison.expand config s (ok.formed config) (.initial s) defs
    let origin := ctx.derived.library.formed (NumbersWithIdentity.setting config.levels).levels
        (ok.formed config)
    let checked ← SignatureFormation.family config ctx.context origin d
    let some model := MaterialFormation.compile (openArticle d defs) | return none
    return some ⟨s,ok,ctx.context,ctx.reading,ctx.derived,checked.val,checked.property,limit,model⟩
  else return none

def check (d : Article) (prior : Option Article) (defs : List Binding) (space : Nat) :
    Except Stop (Option (Receipt config prior defs d space)) :=
  match prior with
  | none => fromBasis config .natural defs d space
  | some a => do
    if h : a = MaterialList.source then
      let start ← SignatureFormation.family config .empty .nil MaterialList.source
      have ok : Basis config (some a) start.val := by rw [h]; exact .lists start.property
      fromBasis config ok defs d space
    else return none

theorem telescope_ceiling {p n : ℕ} {Γ : Context p n} (d : Telescope Γ) :
    ceiling d.raw = some d.level := by
  induction d with
  | sort => rfl
  | more _ _ ih => exact ih

theorem block_ceiling {n k : ℕ} (a : Block n k) (t : IndexedSource.Term (k+n)) :
    ceiling (a.wrap t) = ceiling t := by
  have preserve {i j : ℕ} (h : i = j) (v : IndexedSource.Term i) :
      ceiling (move h v) = ceiling v := by subst j; rfl
  induction a with
  | endAt => exact preserve _ _
  | bind a r ih => rw [Block.wrap,ceiling,ih,preserve]


variable {config} {d : Article} {prior : Option Article} {defs : List Binding} {space : Nat}
    (c : Receipt config prior defs d space)

include c in
theorem exposed_size :
    written Tm.const defs + extent (openArticle d defs) ≤ space := by
  rw [← estimate]
  exact c.within

theorem level : ceiling (openArticle d defs).kind = some c.reading.inputs.level := by
  rw [← c.reading.source.2.1,Header.raw,block_ceiling,telescope_ceiling,Header.level]

def original (tag : MaterialFormation.Case (openArticle d defs)) : MaterialFormation.Case d :=
  ⟨tag.val,by simpa only [openArticle,present,List.length_map] using tag.isLt⟩

theorem row_at (tag : MaterialFormation.Case (openArticle d defs)) :
    c.reading.inputs.block.wrap ((c.reading.rows tag).raw d.name) =
       (entry (compile Tm.const defs) d.constructors[original tag]).body ∧
    (c.reading.rows tag).shapes = d.constructors[original tag].printed := by
  obtain ⟨_,row,shape⟩ := c.reading.source.2.2.2 tag
  have e : (openArticle d defs).constructors[tag] =
      entry (compile Tm.const defs) d.constructors[original tag] := by
    exact List.getElem_map ..
  rw [e] at row shape
  exact ⟨row,shape⟩

open ConstructorFormation

theorem level_before {k : Nat} (h : ceiling d.kind = some k) :
    k = c.reading.inputs.level := by
  have go {n : Nat} {t : Tm Nat n} (found : ceiling t = some k) :
      ceiling (ConstantExpansion.expand (compile Tm.const defs) t) = some k := by
    induction t with
    | pi _ _ _ ih => exact ih found
    | head => exact found
    | _ => contradiction
  exact Option.some.inj ((go h).symm.trans (level c))

/-- The public constructor in any later typed signature, with the
field count taken from its compiled interpretation. -/
theorem typed_row (tag : MaterialFormation.Case (openArticle d defs)) {t : Frame}
    (after : Extension c.result t) {m : ℕ} {σ : Sub Tower.Head t.size m} {Γ : Ctx Tower.Head m}
    (env : SubstMor R t.context Γ σ) :
    ∃ i U, resolve t.names d.constructors[original tag].label = some (.var i) ∧
      read t.names d.constructors[original tag].body = some U ∧
      Typed R Γ (σ i) (subst σ U) ∧
      Sized R (sortAt c.reading.inputs.level) d.params (c.reading.rows tag).shapes.length
        Γ (subst σ U) := by
  obtain ⟨_,i,U,l,found,parsed,atLevel,typed,sized⟩ :=
    c.formed.realize after (List.getElem_mem (original tag).isLt) env
  rw [level_before c atLevel] at sized
  rw [(row_at c tag).2]
  exact ⟨i,U,found,parsed,typed,sized⟩

/-- Reading this particular row after opening the definitions agrees
with substitution in the typed ambient context, including the slot
for the family being defined. -/
theorem interpreted_row (tag : MaterialFormation.Case (openArticle d defs)) :
    ∃ (names : Names c.interpretation.size) (K : Tm Tower.Head c.context.size)
      (U : Tm Tower.Head (c.context.size+1)),
       read c.context.names d.kind = some K ∧
       read (push c.context.names d.name) d.constructors[original tag].body = some U ∧
       read names (openArticle d defs).kind = some (subst c.interpretation.assign K) ∧
       read (push names d.name) (c.reading.inputs.block.wrap ((c.reading.rows tag).raw d.name)) =
         some (subst (liftSub c.interpretation.assign) U) ∧
       Sized R (sortAt c.reading.inputs.level) d.params (c.reading.rows tag).shapes.length
         (.snoc c.interpretation.target (subst c.interpretation.assign K))
         (subst (liftSub c.interpretation.assign) U) := by
  obtain ⟨env,K,U,l,kind,old,top,opened,fresh,size⟩ :=
    row_sized (c.basis.formed config) c.derived c.formed (List.getElem_mem (original tag).isLt)
  rw [level_before c top] at size
  rw [(row_at c tag).1,(row_at c tag).2]
  exact ⟨env,K,U,kind,old,opened,fresh,size⟩

universe u

theorem represented (b : Base.{u} d.params) (i : Indices b c.reading.inputs.axes)
    (x : HSet.{u}) :
    x ∈ (c.reading.model b i).carrier ↔ ∃! a, (IndexedSource.Rows.members b c.reading.rows i a).val = x :=
  IndexedSource.Rows.unique_arguments b c.reading.rows _

end Mettapedia.Validation.MeTTa.Relay.MaterialSignature
