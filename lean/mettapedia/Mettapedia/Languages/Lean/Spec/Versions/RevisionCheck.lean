module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionContainers

/-!
# Checking reconstructed revised families in the common fragment

Use the existing executable search with the extended term rules off.
This ensures that no projection, structure eta or literal enters through
unguarded premises. Every equation search uses only the supplied list of
previously enabled rules. Successful checks embed in the revised judgment.
The fragment is deliberately incomplete, so a failed check grants nothing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Core

open Theory Layout Block Check
open _root_.Lean (DefinitionSafety)

variable {policy : AxiomPolicy} {t : Theory} {r : Request} {U : Nat}
    {s : DefinitionSafety} {df : Equation}
    {x y T : Expr} {Γ : List LocalDecl} {eqL : List Equation} {fuel : Nat} {prior : List Request}

theorem lift (proof : TypedDefEq false t.guard t.visible t.equations U s Γ x y T) :
    Derives t U s Γ x y T := by
  induction proof with
  | bvar h => exact .bvar h
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | constDF h1 h2 h3 h4 h5 h6 h7 => exact .constDF h1 h2 h3 h4 h5 h6 h7
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
  | defeqDF _ _ ihAB ihe => exact .defeqDF ihAB ihe
  | beta _ _ ihe iha => exact .beta ihe iha
  | eta _ ihe => exact .eta ihe
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | delta h1 h2 h3 h4 h5 h6 h7 => exact .delta h1 h2 h3 h4 h5 h6 h7
  | extra h1 h2 h3 h4 h5 h6 h7 => exact .extra h1 h2 h3 h4 h5 h6 h7
  | bvarZeta h | letDF h | zeta h | natLitDF h | strLitDF h | projDF h | projBeta h
  | structEta h => contradiction

theorem typed (laws : ∀ df ∈ eqL, t.equations df)
    (yes : check false t.guard t.visible eqL [] U s fuel Γ x y T = true) :
    Derives t U s Γ x y T :=
  lift (check_sound (arithL := []) laws (fun _ m => nomatch m) yes)

def targets (t : Theory) (eqL : List Equation) (fuel : Nat) (df : Equation) : Bool :=
  let checkSide (x : Expr) := check false t.guard t.visible eqL [] df.uvars
    (if df.isUnsafe then .unsafe else .safe) fuel [] x x df.type
  levelWFB df.uvars df.lhs && levelWFB df.uvars df.rhs && levelWFB df.uvars df.type &&
    checkSide df.lhs && checkSide df.rhs

theorem targets_sound (laws : ∀ df ∈ eqL, t.equations df)
    (yes : targets t eqL fuel df) : RuleTyped t df := by
  simp only [targets,Bool.and_eq_true,levelWFB,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,l⟩,r⟩ := yes
  exact ⟨⟨a,b,c⟩,typed laws l,typed laws r⟩

def insert (t : Theory) (cs : List ConstInfo) : Theory :=
  { t with env := cs.foldl extendN t.env }

theorem insert_eq (t : Theory) (cs : List ConstInfo) : insert t cs = t.append cs := by
  rw [insert,extendN_eq]
  rfl

def checkFamily (p : AxiomPolicy) (t : Theory) (eqL : List Equation)
    (fuel : Nat) (r : Request) (prior : List Request := []) : Bool :=
  let heads := insert t (typeInfos r.d r.isUnsafe)
  let data := insert t r.base
  r.agrees .v438 && r.inheritedB t.index && r.known (r.extend t.index) && (!r.isUnsafe || p.allowUnsafe) &&
  r.records.all (fun ci => !quotNameB ci.name && (t.env.lookup ci.name).isNone) &&
  namesNodupB (r.records.map ConstInfo.name) &&
  laidOutB (present t eqL r.safety prior) (prior.map Request.d) r.d &&
  stages t heads eqL r.safety prior fuel r.d &&
  r.recs.all fun ci => levelWFB ci.uvars ci.type &&
    (sortChecked false data.guard data.visible eqL [] ci.uvars r.safety fuel ci.type).isSome

theorem family_sound (laws : ∀ df ∈ eqL, t.equations df)
    (yes : checkFamily policy t eqL fuel r prior) : Family policy t r := by
  simp only [checkFamily,Bool.and_eq_true,Request.agrees_iff,Request.inherited_iff,Bool.or_eq_true,Bool.not_eq_true',
    List.all_eq_true,Option.isNone_iff_eq_none,Option.isSome_iff_exists,insert_eq] at yes
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨shape,inherited⟩,known⟩,allowed⟩,names⟩,distinct⟩,laid⟩,wf⟩,recs⟩ := yes
  have fresh (ci) (m : ci ∈ r.records) := (names ci m).2
  have nd := nodup_of_namesNodupB distinct
  have extend {cs : List ConstInfo} (sub : cs.Sublist r.records) : Grows t (t.append cs) :=
    grows_append (fun ci m => fresh ci (sub.subset m)) (nd.sublist (sub.map ConstInfo.name))
  have base : r.base.Sublist r.records := List.sublist_append_left _ _
  have heads : (typeInfos r.d r.isUnsafe).Sublist r.records := by
    apply List.Sublist.trans _ base
    rw [shape.1]
    exact List.sublist_append_left _ _
  refine ⟨shape,inherited,known,fun h => allowed.resolve_left (by simp [h]),fresh,nd,
    fun ci m => (isQuotFamily_eq ci.name).trans (names ci m).1,?_,
    laidOut_of_B (present_sound laws) laid,?_⟩
  · have formed : Formation .v438 _ _ _ _ _ := stages_sound laws wf
    rw [r.marked] at formed
    refine formed.mono (fun _ _ _ _ _ proof => lift proof) (fun _ => id) ?_
    intro U Γ x y T h
    exact lift (TypedDefEq.ofView (Env.View.refl _) (fun _ a => (extend heads).laws a) h)
  · intro ci m
    obtain ⟨levels,u,checked⟩ := recs ci m
    exact ⟨levelWF_of_B levels,u,lift (sortChecked_sound (arithL := [])
      (fun df m => (extend base).laws (laws df m)) (fun _ m => nomatch m) checked)⟩

def checkBlock (p : AxiomPolicy) (t : Theory) (eqL : List Equation)
    (fuel : Nat) (r : Request) (prior : List Request := []) : Bool :=
  let sig := { insert t r.records with index := r.extend t.index }
  checkFamily p t eqL fuel r prior && r.computations.all (targets sig eqL fuel)

theorem block_sound (valid : Valid t) (laws : ∀ df ∈ eqL, t.equations df)
    (yes : checkBlock policy t eqL fuel r prior) : Step policy t (addFamily t r) := by
  simp only [checkBlock,Bool.and_eq_true,List.all_eq_true,insert_eq] at yes
  have checked := family_sound laws yes.1
  refine .inductiveBlock checked ?_
  intro df mem
  exact targets_sound (fun df m => (checked.grows valid).laws (laws df m)) (yes.2 df mem)

theorem quotient_sound (prior : Valid t) (ready : t.revision.Ready t.env)
    (yes : targets (quotientSignature t) [] fuel quotEqn) :
    Step policy t (addQuotient t) := by
  exact .quotient ready ⟨targets_sound (eqL := []) (fun _ m => nomatch m) yes,
    ⟨prior.revision,ready.installed,rfl⟩⟩

end Mettapedia.Languages.Lean.Spec.Revision.Core
