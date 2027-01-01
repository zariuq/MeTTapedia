module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordDataOrigin

/-! # Lookup agrees with enumeration for authored strategy plans

Source evaluation looks up one word by mode and constructor; the physical
program emits a fact for each word in the entire catalogue. Successful
source compilation gives unique mode keys and unique constructor keys in
each table. This licenses the reverse reading of a plan fact.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.PlanKeys
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.LocalStrategy (Declaration Word explain)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Publication (form)
open PortRules (str)

structure Unique (p : Program) : Prop where
  modes : (p.catalogue.map Prod.fst).Nodup
  heads : ∀ entry ∈ p.catalogue, (entry.2.rows.map Prod.fst).Nodup

private theorem resolved {l all d r} (got : resolve l all d = .ok r) :
    r.rows.map Prod.fst = l.terms.map GrammarRule.label := by
  unfold resolve at got
  simp only [bind,Except.bind] at got
  repeat' first | (split at got) | (contradiction)
  all_goals cases got; simp [explain,List.map_map,Function.comp_def]

private def read (l : LanguageDef.Source) (all : List String) (d : Declaration) : Except String (String × Resolved) := do
  return (d.key,← resolve l all d)

private theorem catalogue {l all} {ds : List Declaration} {rs : List (String × Resolved)} (success : ds.mapM (read l all) = .ok rs) :
    rs.map Prod.fst = ds.map Declaration.key ∧ ∀ entry ∈ rs, entry.2.rows.map Prod.fst = l.terms.map GrammarRule.label := by
  induction ds generalizing rs with
  | nil => cases success; simp
  | cons d ds ih =>
    cases x : resolve l all d with
    | error err => simp [List.mapM_cons,read,x,bind,Except.bind] at success
    | ok r =>
      have head : read l all d = .ok (d.key,r) := by simp [read,x,bind,Except.bind,pure,Except.pure]
      cases xs : ds.mapM (read l all) with
      | error err => simp [List.mapM_cons,head,xs,bind,Except.bind] at success
      | ok rest =>
        obtain rfl : (d.key,r) :: rest = rs := by simpa [List.mapM_cons,head,xs,bind,Except.bind,pure,Except.pure] using success
        obtain ⟨keys,heads⟩ := ih xs
        exact ⟨by simp [keys],fun entry h => by
          obtain rfl | later := List.mem_cons.mp h
          · exact resolved x
          · exact heads _ later⟩

private theorem scanned_catalogue {S : Strategies} {p : Program} (scanned : S.withRootScan = .ok p) :
    p.catalogue = S.catalogue := by
  simp only [Strategies.withRootScan] at scanned
  split at scanned
  · split at scanned
    · cases scanned; rfl
    · split at scanned
      · cases scanned; rfl
      · cases scanned
  · cases scanned

private theorem resolved_keys {l ds} {S : Strategies} (success : resolveStrategies l ds = .ok S) :
    (S.catalogue.map Prod.fst).Nodup ∧ ∀ entry ∈ S.catalogue, (entry.2.rows.map Prod.fst).Nodup := by
  let keys := ds.map Declaration.key
  by_cases unique : keys.Nodup
  · have yes : (ds.map Declaration.key).Nodup := unique
    unfold resolveStrategies at success
    simp [yes,bind,Except.bind,pure,Except.pure] at success
    generalize rs : List.mapM (m := Except String) (β := String × Resolved) _ ds = answer at success
    cases answer with
    | error err => contradiction
    | ok rows =>
      have written : ds.mapM (read l keys) = .ok rows := by
        change ds.mapM (fun d => read l keys d) = .ok rows
        simpa only [read,keys,bind,Except.bind,pure,Except.pure] using rs
      obtain ⟨same,each⟩ := catalogue written
      dsimp only at success
      repeat' first | (split at success) | contradiction
      cases success
      constructor
      · rw [same]; exact unique
      · intro entry h; rw [each entry h]; exact l.constructorLabels_nodup_of_validate_eq_nil (by assumption)
  · have no : ¬(ds.map Declaration.key).Nodup := unique
    simp [resolveStrategies,no,bind,Except.bind,throw] at success

private theorem unique_of_resolved {l ds} {S : Strategies} {p : Program} (resolved : resolveStrategies l ds = .ok S)
    (scanned : S.withRootScan = .ok p) : Unique p := by
  obtain ⟨modes,heads⟩ := resolved_keys resolved
  rw [← scanned_catalogue scanned] at modes heads
  exact ⟨modes,heads⟩

theorem compiled {l ds p} (success : compile l ds = .ok p) : Unique p := by
  unfold compile at success
  cases resolved : resolveStrategies l ds with
  | error err => simp [resolved,bind,Except.bind] at success
  | ok S =>
    simp only [resolved,bind,Except.bind] at success
    exact unique_of_resolved resolved success

private theorem bind_ok {E A B : Type} {x : Except E A} {f : A → Except E B} {y} (h : (x >>= f) = .ok y) :
    ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

theorem authored {lib doc key target p} (loaded : compileLocal lib doc key target = .ok p) : Unique p := by
  unfold compileLocal at loaded
  obtain ⟨⟨theoryName,l⟩,_,at_⟩ := bind_ok loaded
  change compileAt doc theoryName l key = .ok p at at_
  unfold compileAt at at_
  obtain ⟨strategies,resolvedAt,scanned⟩ := bind_ok at_
  unfold resolveAt at resolvedAt
  obtain ⟨decls,_,resolved⟩ := bind_ok resolvedAt
  exact unique_of_resolved resolved scanned

theorem checked {lib doc mode name text image} (checked : Frames.verifyReading lib doc mode name text = .ok image) :
    Unique image.source.program := by
  unfold Frames.verifyReading at checked
  obtain ⟨p,loaded,rest⟩ := bind_ok checked
  obtain ⟨n,_,rest⟩ := bind_ok rest
  obtain ⟨src,qualified,rest⟩ := bind_ok rest
  obtain ⟨installed,_,returned⟩ := bind_ok rest
  cases returned
  have original := authored loaded
  unfold SestoftAgreement.qualify at qualified
  split at qualified <;> try contradiction
  split at qualified <;> try contradiction
  cases qualified; exact original

private theorem lookup_of_member {A : Type} {xs : List (String × A)} {key value}
    (keys : (xs.map Prod.fst).Nodup) (member : (key,value) ∈ xs) : xs.lookup key = some value := by
  induction xs with
  | nil => cases member
  | cons hd tl ih =>
    obtain ⟨k,v⟩ := hd
    have ⟨fresh,tail⟩ := List.nodup_cons.mp keys
    obtain eq | later := List.mem_cons.mp member
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; simp [List.lookup]
    · have inKeys : key ∈ tl.map Prod.fst := List.mem_map.mpr ⟨_,later,rfl⟩
      have diff : key ≠ k := fun eq => fresh (eq ▸ inKeys)
      simpa [List.lookup,beq_eq_false_iff_ne.mpr diff] using ih tail later

theorem emitted_word {p m h word} (unique : Unique p)
    (held : form "w-plan" [str m,str h,word] ∈ Inventory.expectedPlans p) (xs : List Pattern) :
    word = Sites.word m (p.interface.word m (.apply h xs)) := by
  obtain ⟨⟨key,c⟩,listed,found⟩ := List.mem_flatMap.mp held
  obtain ⟨⟨head,items⟩,member,eq⟩ := List.mem_map.mp found
  change form "w-plan" [str key,str head,Sites.word key items] = form "w-plan" [str m,str h,word] at eq
  obtain ⟨rfl,rfl,rfl⟩ := (by simpa [form,str] using eq : key = m ∧ head = h ∧ Sites.word key items = word)
  simp [Program.interface,Program.strategies,Strategies.interface,Strategies.word,
    lookup_of_member unique.modes listed,lookup_of_member (unique.heads _ listed) member]

/-- Every declaration selected from a live raw store by an authored machine
reconstructs the exact source word for the same constructor and mode. -/
theorem live_word {lib doc mode name text image} (verified : Frames.verifyReading lib doc mode name text = .ok image)
    (loaded : Pattern) (budget k : Nat) (m h : String) (word : Atom) (xs : List Pattern) :
    let start := RootExecution.eval (str mode.key) (Payload.publicObject loaded) (.symbol "halt") (Payload.nat budget) (.symbol "nil")
    form "w-plan" [str m,str h,word] ∈ SetExecution.rounds (SetExecution.consequence (code := image.installed.rows)) {start} k →
      word = Sites.word m (image.source.program.interface.word m (.apply h xs)) := by
  intro start held
  have lic : ∀ a ∈ ({start} : Finset Atom), Publication.Supported (↑({start} : Finset Atom) : Set Atom) a := by
    intro a h; obtain rfl := Finset.mem_singleton.mp h; trivial
  have src := DataOrigin.origin image {start} lic k _ held (by rfl)
  rcases src with inSeed | beta | plan
  · have eq := Finset.mem_singleton.mp inSeed
    simp [start,RootExecution.eval,form] at eq
  · change form "w-plan" _ = form "w-beta" _ at beta
    simp [form] at beta
  · exact emitted_word (checked verified) plan xs

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.PlanKeys
