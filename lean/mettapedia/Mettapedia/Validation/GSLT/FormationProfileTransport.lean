module

public import Mettapedia.Validation.GSLT.FormationProfiles

/-!
# Consequences of successful formation-profile checks

The shared map supplies images for arbitrary derivations, including
proofs with assumptions. In the scoped ordinary interpreter we can
also recover the actual typed assignments, the ordered proof and the
target replay at the tested budget.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationProfiles

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open ModuleGrammar (Files)
open LbnfDecode (Decode)
open LanguageDef.LF (Srt)
open LanguageDef.LFProfile (ProductRule Profile typeTypeType typeKindKind kindKindKind)
open FormationLaws.Transport (Stage Plan Arrow Certified)
open FormationLaws.Patterns.Closed (Proposal)
open Compilation.Correctness.DependentJudgments
open FormationActions.Inventory (receipt word)
open FormationLaws.Patterns.Closed (issue Checked)
open ModuleGrammar.Proofs (linked)

theorem shared_sound {x y : Snapshot} (ok : sharedImage x y = .ok ()) :
    ∃ d : Direct x.shared.language y.shared.language,
      Direct.read x.shared.language y.shared.language (inclusion x.shared.language) = some d ∧
      x.shared.Formed ∧ y.shared.Formed ∧
      ∀ q, x.shared.Derives q → y.shared.Derives (d.templates.request q) := by
  unfold sharedImage at ok
  dsimp only at ok
  split at ok
  swap
  · contradiction
  rename_i d read
  refine ⟨d,read,?_⟩
  iterate 9
    split at ok
    swap
    · contradiction
  rename_i moved
  obtain ⟨map,source,target,_⟩ := d.transferred moved
  exact ⟨source.1,target.1,fun _ => map.preserves⟩

theorem typed_receipt {P Q : Stage} {f : Arrow P Q} {c : Claim} {target : Q.receipt}
    (ok : receipt f c.head c.args c.proof = .ok target) :
    ∃ i source, Judgments.Meaning.declIndex P.heads c.head = some i ∧
      issue P.program .empty 1 [] c.proof = some source ∧
      Checked P.program .empty [] source ∧ Checked Q.program .empty [] target ∧
      P.replay source ⟨(0:Nat),[],(i,c.args)⟩ ∧
      Q.replay target (f.goal ⟨(0:Nat),[],(i,c.args)⟩) ∧ target = f.forward 1 source := by
  unfold receipt at ok
  split at ok
  swap
  · contradiction
  rename_i i used
  dsimp only at ok
  split at ok
  swap
  · contradiction
  rename_i result sent
  obtain ⟨_,source,made,mapped,typed,received,before,after,_⟩ := f.submitted sent
  repeat' first | contradiction | (split at ok)
  cases ok
  exact ⟨i,source,used,made,typed,received,before,after,mapped⟩

theorem inherited {x y : Snapshot} {f : Arrow x.stage y.stage}
    (seen : extension x y = .ok f) :
    (∀ i : Fin x.stage.rules.length, f.index i.val = i.val) ∧
    ∃ d : Direct x.shared.language y.shared.language,
      ∀ q, x.shared.Derives q → y.shared.Derives (d.templates.request q) := by
  unfold extension at seen
  split at seen <;> try contradiction
  split at seen <;> split at seen <;> try contradiction
  rename_i kept
  obtain ⟨u,ok,result⟩ := linked seen
  obtain rfl := Except.ok.inj result
  obtain ⟨d,_,_,_,moves⟩ := shared_sound ok
  exact ⟨fun i => beq_iff_eq.mp (List.all_eq_true.mp kept i.val
    (List.mem_range.mpr i.isLt)),d,moves⟩

theorem layer_verified {x : Snapshot} {p : Layer} {n : Nat}
    (seen : checkLayer p x = .ok n) :
    aligned x p ∧ inventory x.stage p ∧ x.verify p := by
  unfold checkLayer at seen
  split at seen <;> split at seen <;> try contradiction
  rename_i verified aligned
  exact ⟨aligned,Bool.and_eq_true_iff.mp verified⟩

#print axioms shared_sound
#print axioms inherited
#print axioms typed_receipt

/-- Successful inspection certifies the actual three readings and
the existence of all three concrete extensions used in the test. -/
theorem inspected {files : Files Atom} {n : Nat} (ok : inspect files = .ok n) :
    ∃ a b c, load files .lf = .ok a ∧ load files .polymorphic = .ok b ∧
      load files .coc = .ok c ∧
      (aligned a .lf ∧ inventory a.stage .lf ∧ a.verify .lf) ∧
      (aligned b .polymorphic ∧ inventory b.stage .polymorphic ∧ b.verify .polymorphic) ∧
      (aligned c .coc ∧ inventory c.stage .coc ∧ c.verify .coc) ∧
      ∃ f g h, extension a b = .ok f ∧ extension b c = .ok g ∧ extension a c = .ok h ∧
        carry f common = .ok () ∧ carry g (common ++ overTypes) = .ok () ∧
        carry h common = .ok () ∧ carry (f.comp g) common = .ok () := by
  obtain ⟨a,la,more⟩ := linked ok
  obtain ⟨b,lb,more⟩ := linked more
  obtain ⟨c,lc,more⟩ := linked more
  obtain ⟨_,va,more⟩ := linked more
  obtain ⟨_,vb,more⟩ := linked more
  obtain ⟨_,vc,more⟩ := linked more
  obtain ⟨f,ab,more⟩ := linked more
  obtain ⟨g,bc,more⟩ := linked more
  obtain ⟨h,ac,more⟩ := linked more
  obtain ⟨_,one,more⟩ := linked more
  obtain ⟨_,two,more⟩ := linked more
  obtain ⟨_,three,more⟩ := linked more
  obtain ⟨_,four,_⟩ := linked more
  exact ⟨a,b,c,la,lb,lc,layer_verified va,layer_verified vb,layer_verified vc,
    f,g,h,ab,bc,ac,one,two,three,four⟩

#print axioms inspected

/-- Every checked example, including a repeated or locally bound
premise, uses the same ordered citation sequence in the target. -/
theorem carried {P Q : Stage} {f : Arrow P Q} {claims : List Claim}
    (seen : carry f claims = .ok ()) :
    ∀ c ∈ claims, ∃ src dst,
      issue P.program .empty 1 [] c.proof = some src ∧
      receipt f c.head c.args c.proof = .ok dst ∧ word dst = word src := by
  induction claims with
  | nil => simp
  | cons c cs ih =>
    rw [carry,List.forIn_cons] at seen
    cases made : issue P.program .empty 1 [] c.proof with
    | none => rw [made] at seen; contradiction
    | some src =>
      rw [made] at seen
      cases sent : receipt f c.head c.args c.proof with
      | error e => rw [sent] at seen; contradiction
      | ok dst =>
        rw [sent] at seen
        dsimp only [bind,Except.bind,pure,Except.pure] at seen
        by_cases same : (word dst == word src) = true
        · rw [ite_eq_left same] at seen
          exact List.forall_mem_cons.mpr ⟨⟨src,dst,made,sent,beq_iff_eq.mp same⟩,ih seen⟩
        · rw [ite_eq_right same] at seen
          contradiction

#print axioms carried

end Mettapedia.Validation.GSLT.FormationProfiles
