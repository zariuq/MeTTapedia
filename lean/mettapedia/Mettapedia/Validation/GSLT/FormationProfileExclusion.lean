module

public import Mettapedia.Validation.GSLT.FormationProfileReceipts
public import Mettapedia.GSLT.Compilation.Correctness.FormationLawTyping

/-!
# Exclusion by the domain sort of a product

Invert arbitrary closed derivations in the ordinary judgment language.
The domain of a product over Type forces the sort Kind. Its product
premise must have the same result level as the enclosing product.
Only the two unscoped premises are inspected. The body, its hypotheses,
all remaining derivations and all replay bounds are arbitrary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationProfiles.Inversion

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
open Judgments (Call Inference Declaration)
open Judgments.Meaning (Assign Judgment readCall slots Instance)
open FormationLaws (Answer Fired answered declaration_at)
open FormationLaws.Patterns (model Guards)
open FormationLaws.Patterns.Fields (Field get same equal projected evaluate)
open FormationLaws.Patterns.Exclusion (head rigid root produced)

def first : Field := ⟨0,none⟩
def second : Field := ⟨1,none⟩
def third : Field := ⟨2,none⟩
def domain : Field := ⟨0,some 0⟩
def levelField : Field := ⟨1,some 0⟩

def fits (c : Call) (f : Field) (op : String) : Bool :=
  ((get c.args f).bind head).all (· == op)

def asks (r : Inference) (test : Call → Bool) : Bool :=
  (slots r).any fun l => l.scope.isEmpty && l.facts.isEmpty && test l.call

def sortRule (r : Inference) : Bool :=
  asks r fun c => c.head == "sortAxiom" && same r.conclusion levelField c second

def productRule (r : Inference) : Bool :=
  asks r fun d => d.head == "typing" && same r.conclusion domain d first &&
    asks r fun c => c.head == "productSort" && same d levelField c first &&
      same r.conclusion levelField c third

/-- This covers every matching head in the selected program.
No rule ordinal or assignment is prescribed. -/
def Layout (rs : List Inference) : Prop :=
  (∀ r ∈ rs, r.conclusion.head = "sortAxiom" → get r.conclusion.args second = some large) ∧
  (∀ r ∈ rs, r.conclusion.head = "typing" → fits r.conclusion first "Sort" → sortRule r) ∧
  (∀ r ∈ rs, r.conclusion.head = "typing" → fits r.conclusion first "Pi" → productRule r)

def name : Srt → String
  | .type => "Type"
  | .kind => "Kind"

def Missing (rs : List Inference) (s : Srt) : Prop :=
  ∀ r ∈ rs, r.conclusion.head = "productSort" → fits r.conclusion first "Kind" →
    ¬ fits r.conclusion third (name s)

instance (rs : List Inference) : Decidable (Layout rs) := by unfold Layout; infer_instance
instance (rs : List Inference) (s : Srt) : Decidable (Missing rs s) := by unfold Missing; infer_instance

variable {g : Guards} {ds : List Declaration} {rs : List Inference}
  {a : Assign Pattern} {n : Nat} {v : Judgment (model g) ds}

theorem symbol {c : Call} (seen : readCall (model g) ds [] a c = some v) :
    (ds.get v.1).name = c.head := by
  erw [readCall] at seen
  obtain ⟨_,pos,rest⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp rest
  exact declaration_at pos

theorem compatible {c : Call} {f : Field} {op : String} {x : Pattern}
    (seen : readCall (model g) ds [] a c = some v)
    (value : get v.2 f = some x) (actual : head x = some op) : fits c f op := by
  unfold fits
  cases h : get c.args f with
  | none => rfl
  | some p =>
    obtain ⟨y,atY,ok⟩ := projected seen h
    obtain rfl := Option.some.inj (atY.symm.trans value)
    cases hp : head p with
    | none => simp [hp]
    | some label =>
      have fixed := rigid (A := .base "Expr") (scope := []) (a := a) ok hp
      have eq := Option.some.inj (fixed.symm.trans actual)
      simp [hp,eq]

theorem child {i : Fin rs.length} {u : Instance (model g) ds (rs.get i) v}
    (ran : Fired (model g) ds rs ⟨n,[],v⟩ i u) {test : Call → Bool}
    (needed : asks (rs.get i) test) :
    ∃ c, test c ∧ ∃ w, readCall (model g) ds [] u.assign c = some w ∧
      Answer (model g) ds rs ⟨n,[],w⟩ := by
  obtain ⟨⟨Γ,hs,c⟩,atC,ok⟩ := List.any_eq_true.mp needed
  simp only [Bool.and_eq_true,List.isEmpty_iff] at ok
  obtain ⟨⟨rfl,rfl⟩,valid⟩ := ok
  obtain ⟨w,read⟩ := Option.isSome_iff_exists.mp (u.premises _ atC)
  exact ⟨c,valid,w,read,answered ran atC read⟩

theorem sort_level (layout : Layout rs) (yes : Answer (model g) ds rs ⟨n,[],v⟩)
    (label : (ds.get v.1).name = "typing") (input : get v.2 first = some carrier) :
    get v.2 levelField = some large := by
  obtain ⟨i,u,ran⟩ := root yes
  have required := layout.2.1 _ (List.get_mem rs i) ((symbol u.concl).symm.trans label)
    (compatible u.concl input rfl)
  obtain ⟨c,used,w,read,answer⟩ := child ran required
  obtain ⟨h,s⟩ := Bool.and_eq_true_iff.mp used
  rw [equal u.concl read s]
  obtain ⟨r,found,b,typed⟩ := produced answer
  have kind := layout.1 r found ((symbol typed).symm.trans ((symbol read).trans (beq_iff_eq.mp h)))
  obtain ⟨z,atZ,declared⟩ := projected typed kind
  have fixed : evaluate b large = some large := rfl
  exact atZ.trans (declared.symm.trans fixed)

theorem excludes (layout : Layout rs) {s : Srt} (missing : Missing rs s)
    (j : Fin ds.length) (label : (ds.get j).name = "typing") (body : Pattern) :
    ¬ Answer (model g) ds rs ⟨n,[],(j,[pi carrier body,sort s])⟩ := by
  intro yes
  obtain ⟨i,u,ran⟩ := root yes
  have required := layout.2.2 _ (List.get_mem rs i) ((symbol u.concl).symm.trans label)
    (compatible (x := pi carrier body) u.concl rfl rfl)
  obtain ⟨d,used,w,read,answer⟩ := child ran required
  simp only [Bool.and_eq_true,beq_iff_eq] at used
  obtain ⟨⟨typing,shared⟩,uses⟩ := used
  have input : get w.2 first = some carrier := (equal u.concl read shared).symm
  have forced := sort_level layout answer ((symbol read).trans typing) input
  obtain ⟨c,needed,z,edge,supported⟩ := child ran uses
  simp only [Bool.and_eq_true,beq_iff_eq] at needed
  obtain ⟨⟨asked,firstSort⟩,resultSort⟩ := needed
  have entry := (equal read edge firstSort).symm.trans forced
  have last : get z.2 third = some (level s) := (equal u.concl edge resultSort).symm
  obtain ⟨r,found,_,typed⟩ := produced supported
  exact missing r found ((symbol typed).symm.trans ((symbol edge).trans asked))
    (compatible typed entry rfl) (compatible typed last (by cases s <;> rfl))

/-- An empty-context receipt at any replay budget would produce the
derivation just excluded. -/
theorem no_receipt (P : Stage) (layout : Layout P.rules) {s : Srt} (missing : Missing P.rules s)
    (j : Fin P.heads.length) (label : (P.heads.get j).name = "typing") (body : Pattern)
    (c : P.receipt) :
    ¬ P.replay c ⟨n,[],(j,[pi carrier body,sort s])⟩ := by
  intro verified
  exact excludes layout missing j label body (FormationLaws.Replay.sound _ _ verified)

def checks (p : Layer) (P : Stage) : Bool :=
  decide (Layout P.rules) && (Judgments.Meaning.declIndex P.heads "typing").isSome &&
    (decide (Missing P.rules .type) == (p == .lf)) &&
    (decide (Missing P.rules .kind) == (p != .coc))

theorem excludes_at {p : Layer} {P : Stage} (verified : checks p P) {s : Srt}
    (earlier : (s = .type ∧ p = .lf) ∨ (s = .kind ∧ p ≠ .coc)) :
    ∃ j : Fin P.heads.length, (P.heads.get j).name = "typing" ∧
      ∀ (n : Nat) body (c : P.receipt), ¬ P.replay c ⟨n,[],(j,[pi carrier body,sort s])⟩ := by
  simp only [checks,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at verified
  obtain ⟨⟨⟨layout,known⟩,lo⟩,hi⟩ := verified
  obtain ⟨j,found⟩ := Option.isSome_iff_exists.mp known
  have label := FormationLaws.declaration_at found
  have absent : Missing P.rules s := by
    apply of_decide_eq_true
    rcases earlier with ⟨rfl,rfl⟩ | ⟨rfl,ne⟩
    · exact lo
    · exact hi.trans (bne_iff_ne.mpr ne)
  exact ⟨j,label,fun _ => no_receipt P layout absent j label⟩

def inspect (files : Files Atom) : Decode Unit := do
  for p in layers do
    let x ← load files p
    unless checks p x.stage do throw s!"unexpected domain or product support in {p.name}"

#print axioms excludes_at
#print axioms sort_level
#print axioms excludes

end Mettapedia.Validation.GSLT.FormationProfiles.Inversion
