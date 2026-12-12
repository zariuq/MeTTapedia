module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiScopedObligations
public import Mettapedia.Logic.TierZero.ScopedTransform

/-! Transform producers for the constant-head premise of Dedukti pattern obligations.
A persistent subterm occurrence supplies the operands. A completed head proof can
be cited across pattern roots. Positions descend through either application port,
whereas evidence for the head descends only through the function port. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiHeadEvidence

open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.Dedukti (headConst)
open DeduktiScopedObligations (AppSite)

inductive Fact where
  | part (root term : Term)
  | head (term : Term)
  deriving DecidableEq

inductive Producer where
  | root (r : Term)
  | function (r f x : Term)
  | argument (r f x : Term)
  | constant (r : Term) (name : String)
  | application (r f x : Term)

def row : Producer → List Fact × Fact
  | .root r => ([], .part r r)
  | .function r f x => ([.part r (.app f x)], .part r f)
  | .argument r f x => ([.part r (.app f x)], .part r x)
  | .constant r n => ([.part r (.con n)], .head (.con n))
  | .application r f x => ([.part r (.app f x), .head f], .head (.app f x))

abbrev theory : Scoped.Theory where
  Decl := Empty
  J := Fact
  Rule := Producer
  lookupLocal _ _ := none
  instanceAt _ p := some ((row p).1.map (fun x => ([],x)), (row p).2)

def Valid : Fact → Prop
  | .part r t => AppSite r t
  | .head t => ∃ n, headConst t = some n

private theorem below {r a b : Term} (first : AppSite r a) (next : AppSite a b) : AppSite r b := by
  induction first with
  | here => exact next
  | fn _ ih => exact .fn (ih next)
  | arg _ ih => exact .arg (ih next)

theorem row_valid (p : Producer) (premises : ∀ f ∈ (row p).1, Valid f) : Valid (row p).2 := by
  cases p with
  | root => exact .here _
  | function r f x => exact below (premises (.part r (.app f x)) (by simp [row])) (.fn (.here _))
  | argument r f x => exact below (premises (.part r (.app f x)) (by simp [row])) (.arg (.here _))
  | constant r n => exact ⟨n,rfl⟩
  | application r f x => exact premises (.head f) (by simp [row])

theorem sound {s : Scoped.Sequent theory} (h : Scoped.Derives theory [] s) : Valid s.2 := by
  induction h with
  | imported h => cases h
  | localAt h => cases h
  | @applyRule _ p _ _ inst _ ih =>
    cases inst
    exact row_valid p fun f mem => ih ([],f) (List.mem_map.mpr ⟨f,mem,rfl⟩)

protected abbrev Derives (f : Fact) := Scoped.Derives theory [] ([],f)

private theorem issue (p : Producer) (premises : ∀ f ∈ (row p).1, Mettapedia.Logic.TierZero.Adequacy.DeduktiHeadEvidence.Derives f) :
    Mettapedia.Logic.TierZero.Adequacy.DeduktiHeadEvidence.Derives (row p).2 := by
  apply Scoped.Derives.applyRule (T := theory) (r := p) rfl
  intro q hq
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hq
  exact premises f hf

private theorem mark (t : Term) : Mettapedia.Logic.TierZero.Adequacy.DeduktiHeadEvidence.Derives (.part t t) :=
  issue (.root t) (by simp [row])

theorem expand {t : Term} {n : String} (ok : headConst t = some n) : Mettapedia.Logic.TierZero.Adequacy.DeduktiHeadEvidence.Derives (.head t) := by
  induction t with
  | con c =>
    apply issue (.constant (.con c) c)
    simpa [row] using mark (.con c)
  | app f x ih _ =>
    apply issue (.application (.app f x) f x)
    simpa [row] using And.intro (mark (.app f x)) (ih ok)
  | _ => cases ok

/-- Agreement on every source term, including refusals. Unfolding an installed
proof into local steps requires only the finite specializations used by that proof. -/
theorem transform_iff (t : Term) :
    (∃ keys, Scoped.Physical.Observes (Scoped.Flat.install theory keys) [] ([],Fact.head t)) ↔
      (∃ n, headConst t = some n) :=
  (Scoped.Physical.scoped_iff (T := theory) [] ([],Fact.head t)).trans
    ⟨sound, fun ⟨_,h⟩ => expand h⟩

theorem graph_iff (t : Term) :
    (∃ g root, Scoped.checkGraph (T := theory) [] g root ([],Fact.head t) = true) ↔
      (∃ n, headConst t = some n) :=
  (Scoped.graph_iff (T := theory) [] ([],Fact.head t)).trans ⟨sound, fun ⟨_,h⟩ => expand h⟩

example : Mettapedia.Logic.TierZero.Adequacy.DeduktiHeadEvidence.Derives (.head (.app (.app (.con "F") (.var 0)) (.var 1))) := expand rfl
example : ¬ Mettapedia.Logic.TierZero.Adequacy.DeduktiHeadEvidence.Derives (.head (.app (.var 0) (.con "F"))) := by
  intro h
  obtain ⟨_,eq⟩ := sound h
  cases eq

end Mettapedia.Logic.TierZero.Adequacy.DeduktiHeadEvidence
