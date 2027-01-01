module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionViews
public import Mathlib.Data.List.Sections

/-!
# Enumerating source choices of collection carriers

A pass over a declaration can list the available carriers without
resolving a single occurrence. The checker reads the choices from the
front of a list in the same order. A successful read therefore always
lies in the product of those finite lists, even for nested premises and
collection occurrences in explicit arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CollectionViews

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource

variable {l : LanguageDef.Source} {A B C D : Type}

abbrev Plan := StateM (List CollType)

def record : Walk Plan :=
  ⟨fun _ _ => pure (),fun k => do modify (k :: ·); return none⟩

/-- State on the left consumes one choice, state on the right emits its kind. -/
def Aligned (m : Read l A) (p : Plan B) : Prop :=
  ∀ input x rest, m.run input = .ok (x,rest) → ∀ prev,
    ∃ (cs : List (Choice l)) (ks : List CollType), input = cs ++ rest ∧ (p.run prev).2 = ks.reverse ++ prev ∧
      List.Forall₂ (fun c menu => c ∈ menu) cs (ks.map (candidates l))

theorem pure_aligned (a : A) (b : B) : Aligned (l := l) (pure a) (pure b) := by
  intro xs x rest success prev
  change Except.ok (ε := String) (a,xs) = _ at success
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj success)
  exact ⟨[],[],rfl,rfl,.nil⟩

theorem Aligned.bind {m : Read l A} {p : Plan B}
    {f : A → Read l C} {g : B → Plan D}
    (first : Aligned m p) (later : ∀ a b, Aligned (f a) (g b)) :
    Aligned (m >>= f) (p >>= g) := by
  intro xs x rest success prev
  rw [StateT.run_bind] at success
  cases h : m.run xs with
  | error msg => rw [h] at success; contradiction
  | ok pair =>
    obtain ⟨a,mid⟩ := pair
    rw [h] at success
    obtain ⟨cs,ks,hcs,hks,given⟩ := first _ _ _ h prev
    obtain ⟨ds,ls,hds,hls,used⟩ := later a (p.run prev).1 mid x rest success (p.run prev).2
    refine ⟨cs ++ ds,ks ++ ls,?_,?_,?_⟩
    · simp [hcs,hds]
    · change ((g (p.run prev).1).run (p.run prev).2).2 = _
      rw [hls,hks,List.reverse_append,List.append_assoc]
    · rw [List.map_append]
      exact List.rel_append given used

theorem Aligned.mapM {f : A → Read l B} {g : A → Plan C}
    (ok : ∀ a, Aligned (f a) (g a)) (xs : List A) :
    Aligned (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact pure_aligned _ _
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons]
    exact (ok x).bind (fun _ _ => ih.bind (fun _ _ => pure_aligned _ _))

variable {operations : List GrammarRule}

theorem operation_aligned (name : String) (xs : List Pattern) :
    Aligned ((read l operations).operation name xs) (record.operation name xs) := by
  intro cs v rest ok prev
  have same : cs = rest := by
    simp only [read] at ok
    split at ok
    · split at ok
      · contradiction
      · split at ok
        · exact congrArg Prod.snd (Except.ok.inj ok)
        · contradiction
    · exact congrArg Prod.snd (Except.ok.inj ok)
  exact ⟨[],[],same,rfl,.nil⟩

theorem choose_aligned (k : CollType) :
    Aligned ((read l operations).choose k) (record.choose k) := by
  intro cs v rest ok prev
  cases cs with
  | nil => contradiction
  | cons c cs =>
    change (select (l := l) k c).map (fun x => (x,cs)) = _ at ok
    cases checked : select (l := l) k c with
    | error msg => rw [checked] at ok; contradiction
    | ok y =>
      rw [checked] at ok
      have same : cs = rest := congrArg Prod.snd (Except.ok.inj ok)
      refine ⟨[c],[k],congrArg (List.cons c) same,rfl,.cons ?_ .nil⟩
      cases c with
      | none => exact List.mem_cons_self ..
      | some i =>
        rw [candidates_iff]
        rw [select] at checked
        split at checked
        · assumption
        · contradiction

mutual
theorem term_aligned : ∀ x, Aligned (term (read l operations) x) (term record x)
  | .bvar _ => pure_aligned _ _
  | .fvar _ => pure_aligned _ _
  | .apply f xs => by
    rw [term,term]
    exact (operation_aligned f xs).bind fun _ _ =>
      (terms_aligned xs).bind fun _ _ => pure_aligned _ _
  | .lambda _ b | .multiLambda _ _ b => by
    rw [term,term]
    exact (term_aligned b).bind fun _ _ => pure_aligned _ _
  | .subst b x => by
    rw [term,term]
    exact (term_aligned b).bind fun _ _ =>
      (term_aligned x).bind fun _ _ => pure_aligned _ _
  | .collection k xs _ => by
    rw [term,term]
    exact (choose_aligned k).bind fun _ _ =>
      (terms_aligned xs).bind fun _ _ => pure_aligned _ _
termination_by structural x => x

theorem terms_aligned : ∀ xs, Aligned (terms (read l operations) xs) (terms record xs)
  | [] => pure_aligned _ _
  | x :: xs => by
    rw [terms,terms]
    exact (term_aligned x).bind fun _ _ =>
      (terms_aligned xs).bind fun _ _ => pure_aligned _ _
termination_by structural xs => xs
end

theorem premise_aligned : ∀ p, Aligned (premise (read l operations) p) (premise record p)
  | .freshness c => by
    rw [premise,premise]
    exact (term_aligned c.term).bind fun _ _ => pure_aligned _ _
  | .congruence s t => by
    rw [premise,premise]
    exact (term_aligned s).bind fun _ _ =>
      (term_aligned t).bind fun _ _ => pure_aligned _ _
  | .scopedStep p => by
    rw [premise,premise]
    exact (term_aligned p.source).bind fun _ _ =>
      (term_aligned p.target).bind fun _ _ => pure_aligned _ _
  | .relationQuery _ args => by
    rw [premise,premise]
    exact (Aligned.mapM term_aligned args).bind fun _ _ => pure_aligned _ _
  | .forAll _ _ p => by
    rw [premise,premise]
    exact (premise_aligned p).bind fun _ _ => pure_aligned _ _

theorem rule_aligned (p : Body) :
    Aligned (rule (read l operations) p) (rule record p) := by
  unfold rule
  refine (Aligned.mapM premise_aligned p.1.premises).bind fun _ _ => ?_
  refine (term_aligned p.1.left).bind fun _ _ => ?_
  refine (term_aligned p.1.right).bind fun _ _ => ?_
  refine Aligned.bind (Aligned.mapM ?_ p.2) fun _ _ => pure_aligned _ _
  intro site
  exact (Aligned.mapM term_aligned site.arguments).bind fun _ _ => pure_aligned _ _

def choices (l : LanguageDef.Source) (p : Body) : List (List (Choice l)) :=
  List.sections ((kinds p).map (candidates l))

/-- Restrict alternatives before constructing assignments. The structural
value belongs to the collection sort itself, at every declaration. -/
def visible (l : LanguageDef.Source) (scope : Option (List String)) : Choice l → Bool
  | none => true
  | some i => scope.all (·.contains (l.terms.get i).label)

def choicesAt (l : LanguageDef.Source) (scope : Option (List String)) (p : Body) :=
  List.sections (((kinds p).map (candidates l)).map (·.filter (visible l scope)))

private theorem filtered {test : A → Bool} {cs : List A} {menus : List (List A)} :
    List.Forall₂ (· ∈ ·) cs (menus.map (·.filter test)) ↔
      List.Forall₂ (· ∈ ·) cs menus ∧ cs.all test := by
  induction menus generalizing cs with
  | nil => cases cs <;> simp
  | cons menu rest ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      simp only [List.map_cons, List.forall₂_cons, List.mem_filter, ih, List.all_cons, Bool.and_eq_true]
      exact ⟨fun ⟨⟨a,b⟩,d,e⟩ => ⟨⟨a,d⟩,b,e⟩,fun ⟨⟨a,d⟩,b,e⟩ => ⟨⟨a,b⟩,d,e⟩⟩

theorem mem_choicesAt {scope : Option (List String)} {cs : List (Choice l)} {p : Body} :
    cs ∈ choicesAt l scope p ↔ cs ∈ choices l p ∧ cs.all (visible l scope) := by
  simp only [choicesAt, choices, List.mem_sections, filtered]

theorem mem_choices {p out : Body} {cs : List (Choice l)}
    (ok : resolve (l := l) operations p cs = .ok out) : cs ∈ choices l p := by
  unfold resolve at ok
  cases h : (rule (read l operations) p).run cs with
  | error msg => rw [h] at ok; contradiction
  | ok pair =>
    obtain ⟨x,rest⟩ := pair
    rw [h] at ok
    cases rest with
    | cons => contradiction
    | nil =>
      obtain ⟨ys,ks,eq,seen,given⟩ := rule_aligned p _ _ _ h []
      rw [List.append_nil] at eq seen
      have shape : kinds p = ks := by
        change ((rule record p).run []).2.reverse = ks
        rw [seen,List.reverse_reverse]
      rw [choices,shape,eq,List.mem_sections]
      exact given

def options (l : LanguageDef.Source) (p : DeclaredApplications.Prepared) := choices l (prepared p)

theorem mem_options {p out : DeclaredApplications.Prepared} {cs : List (Choice l)}
    (ok : apply (l := l) p cs = .ok out) : cs ∈ options l p := by
  unfold apply at ok
  cases h : resolve (l := l) l.terms (prepared p) cs with
  | error msg => rw [h] at ok; contradiction
  | ok pair => exact mem_choices h

end Mettapedia.GSLT.Compilation.Correctness.CollectionViews
