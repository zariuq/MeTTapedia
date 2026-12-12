module

public import Mettapedia.GSLT.Dedukti.Typing
public import Mettapedia.Logic.TierZero.ScopedFrames
public import Mettapedia.Logic.TierZero.ScopedFlat

/-! Scoped checking for finite λΠ-modulo signatures. A conversion witness
identifies the contracted position, the declared rule and its finite
substitution. Typing, conversion and their ordered children share the
ordinary Tier-0 replay machinery. The theorem is relative to the selected
signature and rewrite declarations. -/


@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.Dedukti
open Mettapedia.GSLT.LanguageDef
open LF LFTyping LFProfile
open Mettapedia.GSLT.Dedukti
open Mettapedia.GSLT.LanguageDef.LFContextualBetaEta (Context)
open Scoped

inductive Goal where
  | typing (term type : Term)
  | convert (source target : Term)
  deriving DecidableEq, Repr

inductive Rule where
  | sort (s : Srt)
  | constant (name : String)
  | pi (a b : Term) (r : ProductRule)
  | lam (a b t : Term) (r : ProductRule)
  | app (f x a b : Term)
  | conversion (t a b : Term) (s : Srt)
  | beta (pos : Context) (a b x : Term)
  | delta (pos : Context) (name : String)
  | rewrite (pos : Context) (index : Nat) (args : List Term)
  | refl (a : Term)
  | symm (a b : Term)
  | trans (a b c : Term)

def assign (xs : List Term) (i : Nat) := xs[i]?.getD (.srt .type)

def step (pos : Context) (a b : Term) : Option (List (Ctx × Goal) × Goal) :=
  some ([], .convert (pos.plug a) (pos.plug b))

abbrev theory (p : Profile) (sig : Sig) (rules : List RewriteRule) : Scoped.Theory where
  Decl := Term
  J := Goal
  Rule := Rule
  lookupLocal ctx i := (ctxLookup ctx i).map (Goal.typing (.var i))
  instanceAt _ := fun
    | .sort s => (p.sortAxiom s).map fun t => ([], .typing (.srt s) (.srt t))
    | .constant c => (sigT sig c).map fun t => ([], .typing (.con c) t)
    | .pi a b r => if r ∈ p.products then some
        ([([],.typing a (.srt r.domain)),([a],.typing b (.srt r.codomain))],
          .typing (.pi a b) (.srt r.result)) else none
    | .lam a b t r => if r ∈ p.products then some
        ([([],.typing a (.srt r.domain)),([a],.typing t (.srt r.codomain)),([a],.typing b t)],
          .typing (.lam a b) (.pi a t)) else none
    | .app f x a b => some ([([],.typing f (.pi a b)),([],.typing x a)], .typing (.app f x) (subst0 x b))
    | .conversion t a b s => some ([([],.typing t a),([],.convert a b),([],.typing b (.srt s))], .typing t b)
    | .beta pos a b x => step pos (.app (.lam a b) x) (subst0 x b)
    | .delta pos c => (lookupBody sig c).bind fun b => step pos (.con c) b
    | .rewrite pos i args => rules[i]?.bind fun r => step pos (inst (assign args) r.lhs) (inst (assign args) r.rhs)
    | .refl a => some ([], .convert a a)
    | .symm a b => some ([([],.convert a b)], .convert b a)
    | .trans a b c => some ([([],.convert a b),([],.convert b c)], .convert a c)

def Meaning (p : Profile) (sig : Sig) (rs : List RewriteRule) (ctx : Ctx) : Goal → Prop
  | .typing t a => HasType p (Theory.ofSig sig rs) ctx t a
  | .convert a b => Conv (Theory.ofSig sig rs) a b

private theorem rule_sound {p sig rs ctx r ps g}
    (used : (theory p sig rs).instanceAt ctx r = some (ps,g))
    (kids : ∀ q ∈ ps, Meaning p sig rs (q.1 ++ ctx) q.2) : Meaning p sig rs ctx g := by
  cases r with
  | sort s =>
    cases h : p.sortAxiom s <;> simp [theory,h] at used
    obtain ⟨rfl,rfl⟩ := used
    exact .sort h
  | constant n =>
    cases h : sigT sig n <;> simp [theory,h] at used
    obtain ⟨rfl,rfl⟩ := used
    exact .con h
  | pi a b pr =>
    by_cases h : pr ∈ p.products <;> simp [theory,h] at used
    obtain ⟨rfl,rfl⟩ := used
    simp [Meaning] at kids
    exact .pi kids.1 kids.2 h
  | lam a b t pr =>
    by_cases h : pr ∈ p.products <;> simp [theory,h] at used
    obtain ⟨rfl,rfl⟩ := used
    simp [Meaning] at kids
    exact .lam kids.1 kids.2.1 h kids.2.2
  | app f x a b =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj used
    simp [Meaning] at kids
    exact .app kids.1 kids.2
  | conversion t a b s =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj used
    simp [Meaning] at kids
    exact .conv kids.1 kids.2.1 kids.2.2
  | beta pos a b x =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj used
    exact .rel _ _ (.inContext pos (.beta a b x))
  | delta pos n =>
    cases h : lookupBody sig n <;> simp [theory,h,step] at used
    obtain ⟨rfl,rfl⟩ := used
    exact .rel _ _ (.inContext pos (.delta h))
  | rewrite pos i args =>
    cases h : rs[i]? <;> simp [theory,h,step] at used
    obtain ⟨rfl,rfl⟩ := used
    exact .rel _ _ (.inContext pos (.rule _ (List.mem_of_getElem? h)))
  | refl a =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj used
    exact .refl _
  | symm a b =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj used
    simp [Meaning] at kids
    exact .symm _ _ kids
  | trans a b c =>
    obtain ⟨rfl,rfl⟩ := Option.some.inj used
    simp [Meaning] at kids
    exact .trans _ _ _ kids.1 kids.2

private theorem sound_at {p sig rs} {s : Sequent (theory p sig rs)} (h : Scoped.Derives (theory p sig rs) [] s) :
    Meaning p sig rs s.1 s.2 := by
  induction h with
  | imported hm => contradiction
  | localAt h =>
    obtain ⟨t,found,rfl⟩ := Option.map_eq_some_iff.mp h
    exact .var found
  | applyRule used _ ih => exact rule_sound used ih

theorem sound {p sig rs ctx g} (h : Scoped.Derives (theory p sig rs) [] (ctx,g)) :
    Meaning p sig rs ctx g := sound_at h

private def width : Term → Nat
  | .var i => i + 1
  | .con _ | .srt _ => 0
  | .app a b | .lam a b | .pi a b => max (width a) (width b)

private theorem instantiate_prefix (f : Nat → Term) (t : Term) (d n : Nat)
    (bound : width t ≤ n) :
    instantiate (assign (List.ofFn (fun j : Fin n => f j))) d t = instantiate f d t := by
  induction t generalizing d with
  | var i =>
    have h : i-d < n := by simp [width] at bound; omega
    simp [instantiate,assign,h]
  | srt | con => rfl
  | app a b ia ib | lam a b ia ib | pi a b ia ib =>
    change max _ _ ≤ n at bound
    simp only [instantiate,ia _ (le_trans (Nat.le_max_left ..) bound),
      ib _ (le_trans (Nat.le_max_right ..) bound)]

private theorem conv_complete {p sig rs a b} (ctx : Ctx) (h : Conv (Theory.ofSig sig rs) a b) :
    Scoped.Derives (theory p sig rs) [] (ctx,.convert a b) := by
  induction h with
  | rel _ _ st =>
    cases st with
    | inContext pos h =>
      cases h with
      | beta dom body x =>
        exact .applyRule (r := Rule.beta pos dom body x) rfl (by simp)
      | @delta name body found =>
        change lookupBody sig _ = some _ at found
        exact .applyRule (r := Rule.delta pos name) (ps := [])
          (by simp [theory,found,step]) (by simp)
      | @rule decl f mem =>
        change decl ∈ rs at mem
        obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
        let n := max (width decl.lhs) (width decl.rhs)
        let args := List.ofFn fun j : Fin n => f j
        apply Scoped.Derives.applyRule (r := Rule.rewrite pos i args) (ps := [])
        · simp [theory,hi,step,inst,args,
            instantiate_prefix f decl.lhs 0 n (Nat.le_max_left ..),
            instantiate_prefix f decl.rhs 0 n (Nat.le_max_right ..)]
        · simp
  | refl a => exact .applyRule (r := Rule.refl a) rfl (by simp)
  | symm x y _ ih => exact .applyRule (r := Rule.symm x y) rfl (by simpa [under] using ih)
  | trans x y z _ _ l r => exact .applyRule (r := Rule.trans x y z) rfl (by simpa [under] using And.intro l r)

theorem typing_complete {p sig rs ctx term ty} (h : HasType p (Theory.ofSig sig rs) ctx term ty) :
    Scoped.Derives (theory p sig rs) [] (ctx,.typing term ty) := by
  induction h with
  | @sort Γ s t ax =>
    exact .applyRule (r := Rule.sort s) (ps := []) (by simp [theory,ax]) (by simp)
  | @var Γ i a v => exact .localAt (i := i) (by simp [theory,v])
  | @con Γ n ty h =>
    change sigT sig n = some ty at h
    exact .applyRule (r := Rule.constant n) (ps := []) (by simp [theory,h]) (by simp)
  | @pi Γ a b i j k _ _ prod left right =>
    apply Scoped.Derives.applyRule (r := Rule.pi a b ⟨i,j,k⟩) (ps := [([],Goal.typing a (.srt i)),([a],Goal.typing b (.srt j))])
    · simp [theory,prod]
    · simpa [under] using And.intro left right
  | @lam Γ a b t i j k _ _ prod _ left middle right =>
    apply Scoped.Derives.applyRule (r := Rule.lam a b t ⟨i,j,k⟩) (ps := [([],Goal.typing a (.srt i)),([a],Goal.typing t (.srt j)),([a],Goal.typing b t)])
    · simp [theory,prod]
    · simpa [under] using And.intro left (And.intro middle right)
  | @app Γ f x a b _ _ l r =>
    exact .applyRule (r := Rule.app f x a b) rfl (by simpa [under] using And.intro l r)
  | @conv Γ t a b s _ cv _ l r =>
    exact .applyRule (r := Rule.conversion t a b s) rfl
      (by simpa [under] using And.intro l (And.intro (conv_complete Γ cv) r))

theorem derives_iff {p sig rs ctx goal} :
    Scoped.Derives (theory p sig rs) [] (ctx,goal) ↔ Meaning p sig rs ctx goal := by
  refine ⟨sound,?_⟩
  cases goal with
  | typing => exact typing_complete
  | convert => exact conv_complete _

theorem dag_iff (p sig rs ctx goal) :
    (∃ g root, checkGraph (T := theory p sig rs) [] g root (ctx,goal) = true) ↔
      Meaning p sig rs ctx goal := (graph_iff (T := theory p sig rs) [] (ctx,goal)).trans derives_iff

theorem frames_iff (p sig rs ctx goal) :
    (∃ cs, Frames.exec (T := theory p sig rs) [] [[(ctx,goal)]] cs = some []) ↔
      Meaning p sig rs ctx goal := (Frames.frames_iff (T := theory p sig rs) [] (ctx,goal)).trans derives_iff

theorem flat_iff (p sig rs ctx goal) :
    (∃ keys tape root, check (P := Flat.machine (Flat.install (theory p sig rs) keys))
        [] (Flat.code _ tape) root (ctx,goal) = true) ↔ Meaning p sig rs ctx goal :=
  (Flat.flat_iff (T := theory p sig rs) [] (ctx,goal)).trans derives_iff

/-- A licensed reduction of a checked term remains derivable at the original
type when the selected rewrite theory preserves types. -/
theorem reduct_has_dag {p sig rs ctx term ty next}
    (preserved : SubjectReduction p (Theory.ofSig sig rs))
    {g root} (checked : checkGraph (T := theory p sig rs) [] g root (ctx,Goal.typing term ty) = true)
    (steps : Reduces (Theory.ofSig sig rs) term next) :
    ∃ dag addr, checkGraph (T := theory p sig rs) [] dag addr (ctx,Goal.typing next ty) = true :=
  (dag_iff ..).mpr (HasType.reduces preserved ((dag_iff ..).mp ⟨g,root,checked⟩) steps)

/-- A decision by common reducts uses confluence. The certificate format above
also represents explicit zigzags without running a normalizer. -/
theorem conversion_iff_joinable (p sig rs ctx a b)
    (confluent : Mettapedia.Logic.Relation.Confluent (Mettapedia.GSLT.Dedukti.Step (Theory.ofSig sig rs))) :
    (∃ g root, checkGraph (T := theory p sig rs) [] g root (ctx,Goal.convert a b) = true) ↔
      Joinable (Theory.ofSig sig rs) a b :=
  (dag_iff ..).trans (conv_iff_joinable confluent)

end Mettapedia.Logic.TierZero.Adequacy.Dedukti
