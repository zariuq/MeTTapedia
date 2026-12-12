module

public import Mettapedia.Languages.Megalodon.ComparisonSourceFirings

@[expose] public section

/-! # Inverting the physical constructor at a particular source placement

The fixed type field is read in its parent placement. The body of a binder
is read in the extended placement of the appropriate namespace.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.SourceFirings
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.Compilation
open EvaluationLocalWords.Payload (raw args opt raw_injective)
open EvaluationLocalWords.PortRules (cells str)
open AuthoredTerms (Spelling typeOf termOf)
open AuthoredConversion (Places)
open RuleModuleBindings (Name Tm Tp)
open RuleModuleLazyConv (tmBindClosed)
open TermDecoder (inScope coversType Vocabulary)

abbrev written (s : Spelling) (w : Places) (t : Tm) := raw (w.write s t)
abbrev writtenType (s : Spelling) (w : Places) (a : Tp) := raw (typeOf s w.types a)

theorem written_injective (s : Spelling) (w : Places) : Function.Injective (written s w) :=
  raw_injective.comp (AuthoredTerms.termOf_injective w.terms_injective w.types_injective)

theorem writtenType_injective (s : Spelling) (w : Places) : Function.Injective (writtenType s w) :=
  raw_injective.comp (AuthoredTerms.typeOf_injective w.types_injective)

variable {s : Spelling} {w : Places} {t : Tm}
local macro "read_constructor" : tactic => `(tactic|
  (cases t <;> simp [written,writtenType,Places.write,Places.underTerm,Places.underType,termOf,
    app,typeApp,lam,typeLam,imp,all,typeAll,con,ap,cells,raw,args,opt,form_eq,str_eq]))

theorem read_app {f x : Atom} : app f x = written s w t ↔ ∃ p a, t = .app p a ∧ f = written s w p ∧ x = written s w a := by read_constructor

theorem read_typeApp {f x : Atom} : typeApp f x = written s w t ↔ ∃ p a, t = .typeApp p a ∧ f = written s w p ∧ x = writtenType s w a := by read_constructor

theorem read_lam {d y : Atom} : lam d y = written s w t ↔ ∃ a b, t = .lam a b ∧ d = writtenType s w a ∧ y = written s w.underTerm b := by read_constructor

theorem read_typeLam {y : Atom} : typeLam y = written s w t ↔ ∃ b, t = .typeLam b ∧ y = written s w.underType b := by read_constructor

theorem read_imp {x y : Atom} : imp x y = written s w t ↔ ∃ p q, t = .imp p q ∧ x = written s w p ∧ y = written s w q := by read_constructor

theorem read_all {d y : Atom} : all d y = written s w t ↔ ∃ a b, t = .all a b ∧ d = writtenType s w a ∧ y = written s w.underTerm b := by read_constructor

theorem read_typeAll {y : Atom} : typeAll y = written s w t ↔ ∃ b, t = .typeAll b ∧ y = written s w.underType b := by read_constructor

theorem read_named {n : Name} (same : raw (.apply "Named" [.fvar (s.name n)]) = written s w t) : t = .named n :=
  (written_injective s w (a₁ := .named n) same).symm

variable {v : Vocabulary}

theorem ready_app {f a} : Ready v (.app f a) ↔ Ready v f ∧ Ready v a := by
  simp only [Ready,inScope,tmBindClosed,Bool.and_eq_true]; tauto

theorem ready_imp {p q} : Ready v (.imp p q) ↔ Ready v p ∧ Ready v q := by
  simp only [Ready,inScope,tmBindClosed,Bool.and_eq_true]; tauto

theorem ready_typeApp {f a} : Ready v (.typeApp f a) ↔ Ready v f ∧ coversType v v.bound a := by
  simp only [Ready,inScope,tmBindClosed]; tauto

def deeper (v : Vocabulary) := {v with bound := v.bound+1}

private theorem term_body {b} (fits : inScope v (v.bound+1) v.bound b) (closed : tmBindClosed b = true) : Ready (deeper v) b :=
  ⟨(TermDecoder.inScope_withBound ..).mpr (TermDecoder.inScope_mono le_rfl (Nat.le_succ _) fits),closed⟩

private theorem type_body {b} (fits : inScope v v.bound (v.bound+1) b) (closed : tmBindClosed b = true) : Ready (deeper v) b :=
  ⟨(TermDecoder.inScope_withBound ..).mpr (TermDecoder.inScope_mono (Nat.le_succ _) le_rfl fits),closed⟩

theorem ready_lam {d b} (value : Ready v (.lam d b)) : coversType v v.bound d ∧ Ready (deeper v) b :=
  ⟨value.1.1,term_body value.1.2 value.2⟩
theorem ready_all {d b} (value : Ready v (.all d b)) : coversType v v.bound d ∧ Ready (deeper v) b :=
  ⟨value.1.1,term_body value.1.2 value.2⟩
theorem ready_typeLam {b} (value : Ready v (.typeLam b)) : Ready (deeper v) b :=
  type_body value.1 (Bool.and_eq_true_iff.mp value.2).2
theorem ready_typeAll {b} (value : Ready v (.typeAll b)) : Ready (deeper v) b :=
  type_body value.1 (Bool.and_eq_true_iff.mp value.2).2

end Mettapedia.Languages.Megalodon.ComparisonText.SourceFirings
