module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportRules
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpeningCertificates

/-! # Runs that export and later consume names below binders
An event label selects the original recipe and a concrete export scope.
Private matcher scopes may be chosen separately by the host. First
certify exchanges with original labels; then transport the whole reached
run through one permutation. Never align each printed result separately. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export
open Mettapedia.OSLF.Binding
open Activation (decl Program View PublicEvent Machine project)
open ScopedEncoding (Scope)
variable {S : Signature} {L C O I : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "D" => decl locals captures

structure Catalogue (locals : L → MetaArity S) (captures : C → MetaArity S) (O I : Type) where
  localOf : I → L
  recipe : (i : I) → Recipe locals captures O (localOf i)

variable (P : Catalogue locals captures O I)

def indexed : Program locals captures O (I × Nat) :=
  ⟨fun z => P.localOf z.1,fun z => specialize (P.recipe z.1) z.2⟩

def renamed (π : Equiv.Perm Nat) : Catalogue locals captures O I :=
  ⟨P.localOf,fun i => transport π (P.recipe i)⟩

def tag (π : Equiv.Perm Nat) (z : I × Nat) := (z.1,π z.2)

def event (π : Equiv.Perm Nat) (e : PublicEvent (indexed P)) : PublicEvent (indexed (renamed P π)) :=
  ⟨tag π e.1,record π e.2⟩

def view (π : Equiv.Perm Nat) (v : View (indexed P) outer) : View (indexed (renamed P π)) outer :=
  (roots π v.1,v.2.map (event P π))

variable [DecidableEq S.Srt] [DecidableEq O]
set_option backward.isDefEq.respectTransparency false in
theorem read_step (π : Equiv.Perm Nat) (v : View (indexed P) outer) (z : I × Nat) :
    Activation.readStep (indexed (renamed P π)) (view P π v) (tag π z) =
    (Activation.readStep (indexed P) v z).map (view P π) := by
  unfold Activation.readStep
  change (direct (roots π v.1) (specialize (transport π (P.recipe z.1)) (π z.2))).map _ = _
  rw [direct_action]
  simp only [indexed]
  cases direct v.1 (specialize (P.recipe z.1) z.2) with
  | none => rfl
  | some en => rfl

theorem reached (π : Equiv.Perm Nat) (v : View (indexed P) outer) (w : List (I × Nat)) :
    JointRound.run (Activation.readStep (indexed (renamed P π))) (view P π v) (w.map (tag π)) =
    (JointRound.run (Activation.readStep (indexed P)) v w).map (view P π) := by
  induction w generalizing v with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons,JointRound.run,read_step]
    cases first : Activation.readStep (indexed P) v i with
    | none => rfl
    | some mid => exact ih mid

variable [DecidableEq L] [DecidableEq C]

/-- Every checked swap is a real two-sided firing at its original prefix.
The target can allocate different private match slots *and* different
export scopes. Caller-visible terms and each ordered read word are
transported; the presentation here forgets only cross-event chronology. -/
theorem exchanged (π : Equiv.Perm Nat) (s t : Machine D outer (I × Nat))
    (initial : project (indexed (renamed P π)) t = view P π (project (indexed P) s))
    (scL scR : C → Finset Nat) (l r : Machine D outer (I × Nat) → I × Nat → Nat)
    {word exchangedWord : List (I × Nat)} {swaps : List Nat} {last : Machine D outer (I × Nat)}
    (source : JointRound.run (Activation.next (indexed P) scL l) s word = some last)
    (accepted : PrefixExchange.liveCertificate (Activation.readStep (indexed P)) (Activation.certify (indexed P))
      (project (indexed P) s) word swaps = some exchangedWord) :
    ∃ out, JointRound.run (Activation.next (indexed (renamed P π)) scR r) t (exchangedWord.map (tag π)) = some out ∧
      out.roots = roots π last.roots ∧
      ((project (indexed (renamed P π)) out).2).Perm (((project (indexed P) last).2).map (event P π)) := by
  have original := Activation.word_exact (indexed P) scL l s word
  rw [source,Option.map_some] at original
  rw [PrefixExchange.live_certificate_eq] at accepted
  have path := (PrefixExchange.certificate_exact ..).mp ⟨_,accepted⟩
  have result := PrefixExchange.class_preserves (Activation.licence (indexed P)) (Set.mem_univ _) path
  rw [← original] at result
  cases mid : JointRound.run (Activation.readStep (indexed P)) (project (indexed P) s) exchangedWord with
  | none => simp [mid] at result
  | some v =>
    have same : Activation.observation (indexed P) (project (indexed P) last) = Activation.observation (indexed P) v := by
      simpa only [mid,Option.map_some,Option.some.injEq] using result
    have eqR : last.roots=v.1 := (Prod.mk.inj same).1
    have eqH := Multiset.coe_eq_coe.mp (Prod.mk.inj same).2
    have hits := Activation.word_exact (indexed (renamed P π)) scR r t (exchangedWord.map (tag π))
    rw [initial,reached,mid,Option.map_some] at hits
    obtain ⟨out,run_,hv⟩ := Option.map_eq_some_iff.mp hits
    exact ⟨out,run_,(Prod.mk.inj hv).1.trans (congrArg (roots π) eqR.symm),
      (List.Perm.of_eq (Prod.mk.inj hv).2).trans (eqH.symm.map (event P π))⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export
