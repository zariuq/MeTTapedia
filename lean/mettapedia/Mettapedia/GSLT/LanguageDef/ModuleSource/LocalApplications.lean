module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryArguments
public import Mettapedia.GSLT.LanguageDef.ModuleSource.SortReadback
public import Mettapedia.Data.List.ExceptMapM

/-!
# Agreement of the two readers of local theory applications

The application reader resolves imported parameters in their declaring
file. The telescope reader can instead expand closed imports when it
reaches them. Inside one module the two compilation methods give the
same instance graph, including shared arguments and unused lets.

The comparison starts from the module text tree. It works for every
subsequent block reader, so formation directives and movement clauses
keep the same order and the same declaration addresses.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryArguments

open LbnfDecode (Decode)
open SortReadback (bind_ok)
open ParametricAssembly (Plan Source environment invoke resolve)
open MovementTelescopes (BlockAt Site Selection selected choosing numbered)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Data.List (mapM_success_forall₂)

private theorem unchanged {α : Type} {xs ys : List α} {read : α → Decode α}
    (seen : xs.mapM read = .ok ys) (same : ∀ x y, read x = .ok y → x = y) : xs = ys := by
  have paired := mapM_success_forall₂ _ _ _ seen
  clear seen
  induction paired with
  | nil => rfl
  | cons h _ ih => rw [same _ _ h,ih]

/-- Every local binding uses its local name as its interface. -/
def Local (s : Scope) := ∀ p b, s.lookup p = some b → b.key = p

theorem Local.parameter {s : Scope} (keys : Local s) (x y : Param)
    (read : requirement s x = .ok y) : x = y := by
  obtain ⟨b,found,ok⟩ := bind_ok read
  cases Except.ok.inj ok
  have here : s.lookup x.theory = some b := by
    unfold find at found
    split at found
    · contradiction
    · cases Except.ok.inj found; assumption
  rw [keys _ _ here]

theorem Local.add {s s' : Scope} (keys : Local s) {earlier : List Theory}
    (agrees : calls s = environment [] earlier)
    {t : Theory} (next : bindTheory ParametricAssembly.invoke none s t = .ok s') :
    Local s' ∧ calls s' = environment [] (t :: earlier) := by
  unfold bindTheory at next
  obtain ⟨ps,formed,ok⟩ := bind_ok next
  cases unchanged formed keys.parameter
  split at ok <;> try contradiction
  cases Except.ok.inj ok
  constructor
  · intro p b known
    by_cases same : p = [t.name]
    · subst p
      simp only [List.lookup_cons_self,Option.some.injEq] at known
      subst b
      rfl
    · exact keys _ _ (by simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr same] using known)
  · funext p args
    rw [environment]
    by_cases same : p = [t.name]
    · simp [calls,same,agrees]
    · rw [← agrees]
      simp [calls,List.lookup_cons,beq_eq_false_iff_ne.mpr same,same]

private theorem accumulated (ts : List Theory) {s s' : Scope} (keys : Local s)
    {prior : List Theory} (compiled : calls s = environment [] prior)
    (seen : ts.foldlM (bindTheory ParametricAssembly.invoke none) s = .ok s') :
    Local s' ∧ calls s' = environment [] (ts.reverse ++ prior) := by
  induction ts generalizing s prior with
  | nil =>
    cases seen
    exact ⟨keys,compiled⟩
  | cons t ts ih =>
    rw [List.foldlM_cons] at seen
    obtain ⟨mid,registered,rest⟩ := bind_ok seen
    obtain ⟨names,call⟩ := keys.add compiled registered
    simpa using ih names call rest

/-- Resolving every parameter in its declaration scope gives exactly
the local application interpreter, on every argument and counter. -/
theorem local_environment {m : ModuleData} (localFile : m.imports = []) {s : Scope}
    (ok : bindings [] 1 none m = .ok s) :
    (m.theories.map Theory.name).Nodup ∧ calls s = environment [] m.theories.reverse := by
  rw [bindings,bindingsWith,localFile] at ok
  by_cases unique : (m.theories.map Theory.name).Nodup
  · have folded : m.theories.foldlM (bindTheory ParametricAssembly.invoke none) [] = .ok s := by
      simpa [unique] using ok
    have result := accumulated m.theories (s := []) (prior := [])
      (by intro p b impossible; cases impossible) (by funext p args; rfl) folded
    exact ⟨unique,by simpa using result.2⟩
  · simp [unique] at ok
    contradiction

private theorem numbered_lookup (bs : List (String × List Atom)) (name : String) :
    (bs.map (fun (t,rows) => (t,MovementTelescopes.numberBlocks t rows))).lookup name =
      (bs.lookup name).map (MovementTelescopes.numberBlocks name) := by
  induction bs with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨t,rows⟩ := head
    by_cases same : t = name
    · subst t; simp
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm same),ih]

abbrev Contribution := ParametricAssembly.Link × ParametricAssembly.Layer BlockAt

/-- Local component expansion commutes with numbering the source blocks. -/
theorem numbered_node (src : Source Atom) (pick : Option String)
    (i : ParametricAssembly.Instance) (out : Contribution)
    (read : node [] src i = .ok out) :
    (∃ t, i.target = [t]) ∧ (numbered src pick).component i = .ok out := by
  unfold node at read
  split at read <;> try contradiction
  · rename_i name own
    simp only [bind,pure,Except.bind,Except.pure] at read
    split at read <;> try contradiction
    rename_i blocks found
    cases Except.ok.inj read
    refine ⟨⟨name,own⟩,?_⟩
    simp [ParametricAssembly.Source.component,own,numbered,numbered_lookup,found]
    rfl

private theorem nodes (src : Source Atom) (pick : Option String)
    {xs : List ParametricAssembly.Instance} {ys : List Contribution}
    (read : xs.mapM (node [] src) = .ok ys) :
    (∀ i ∈ xs, ∃ t, i.target = [t]) ∧
    xs.mapM (numbered src pick).component = .ok ys := by
  have paired := mapM_success_forall₂ _ _ _ read
  clear read
  induction paired with
  | nil => exact ⟨by simp,rfl⟩
  | cons head _ ih =>
    obtain ⟨here,next⟩ := numbered_node src pick _ _ head
    refine ⟨List.forall_mem_cons.mpr ⟨here,ih.1⟩,?_⟩
    simp only [List.mapM_cons,next,ih.2,bind,pure,Except.bind,Except.pure]

theorem local_positions {p : Plan} (own : ∀ i ∈ p.parts, ∃ t, i.target = [t])
    {sites named : List Site} (ok : sites.mapM (located p) = .ok named) :
    sites = named := by
  refine unchanged ok ?_
  intro x y locatedHere
  unfold located at locatedHere
  split at locatedHere
  · rename_i i found
    obtain ⟨t,at_t⟩ := own i (List.mem_of_find?_eq_some found)
    rw [at_t] at locatedHere
    exact Except.ok.inj locatedHere
  · contradiction

variable {tree : Atom} {pick : Option String} {src : Source Atom}

private theorem application {scope : Scope} {p : Plan} {target : Path} {args : List Expr}
    (own : src.spine.imports = [])
    (entry : (choosing src.spine pick).entry = some (target,args))
    (seen : bindings [] 1 none src.spine = .ok scope)
    (done : (resolve (calls scope) [] (.apply target args)).run' 0 = .ok p) :
    ParametricAssembly.applications (choosing src.spine pick) = .ok (target,p) := by
  obtain ⟨unique,agrees⟩ := local_environment own seen
  have imports : (choosing src.spine pick).imports = [] := own
  have theories : (choosing src.spine pick).theories = src.spine.theories := rfl
  rw [agrees] at done
  simp only [ParametricAssembly.applications,imports,theories,entry,unique,
    List.map_nil,List.nodup_nil,↓reduceIte,done,bind,Except.bind]
  rfl

private theorem selected_from_plan {p : Plan} {plan : ParametricAssembly.Entry BlockAt}
    {read : Reader} {s : Selection} (own : ∀ i ∈ p.parts, ∃ t, i.target = [t])
    (same : selected tree pick = .ok plan)
    (ok : fromPlan p plan read = .ok s) :
    MovementTelescopes.selectUsing read [] tree pick = .ok s := by
  obtain ⟨ds,gathered,ok⟩ := bind_ok ok
  obtain ⟨names,qualified,ok⟩ := bind_ok ok
  obtain ⟨sites,locatedAt,ok⟩ := bind_ok ok
  cases local_positions own locatedAt
  simpa [MovementTelescopes.selectUsing,same,gathered,qualified,bind,Except.bind] using ok

/-- If the imported-argument algorithm reads a module with no imports,
closed selection finds the same blocks. Any successful interpretation
of the blocks gives the same ordered sites and complete provenance in
the telescope reader. This includes nested applications and joins. -/
theorem local_agreement {s : Selected} (source : ParametricAssembly.decompose tree = .ok src)
    (own : src.spine.imports = []) (ok : select [] tree pick = .ok s) :
    ∃ c, closed [] tree pick = .ok c ∧ s.blocks = c.blocks ∧
      ∀ read x, s.read read = .ok x → c.read read = .ok x := by
  unfold select at ok
  simp only [List.map_nil,List.nodup_nil,↓reduceIte,List.mapM_nil,
    bind,pure,Except.bind,Except.pure] at ok
  cases chosen : MovementTelescopes.scopedSource tree pick
  · simp [chosen] at ok
  rename_i visible
  have localFile : visible.spine.imports = [] := by
    unfold MovementTelescopes.scopedSource at chosen
    rw [ParametricAssembly.headers_of_decompose source] at chosen
    simp only [bind,pure,Except.bind,Except.pure] at chosen
    split at chosen <;> try contradiction
    split at chosen <;> try contradiction
    split at chosen <;> try contradiction
    cases chosen
    exact own
  rw [chosen] at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i target args entry
  obtain ⟨scope,bound,ok⟩ := bind_ok ok
  obtain ⟨p,ran,ok⟩ := bind_ok ok
  obtain ⟨layers,computed,ok⟩ := bind_ok ok
  obtain ⟨bs,read,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  obtain ⟨origins,same⟩ := nodes visible pick computed
  have used := application localFile entry bound ran
  let plan := ParametricAssembly.Entry.mk target layers p.checks
  have chosen : selected tree pick = .ok plan := by
    unfold selected
    rw [chosen]
    change ParametricAssembly.plan (numbered visible pick) = _
    unfold ParametricAssembly.plan
    rw [show (numbered visible pick).spine = choosing visible.spine pick from rfl,used]
    simp only [bind,Except.bind,same]
    rfl
  refine ⟨⟨bs,fun reader => MovementTelescopes.selectUsing reader [] tree pick⟩,
    ?_,rfl,fun _ _ result => selected_from_plan origins chosen result⟩
  simp only [closed,chosen,List.length_nil,bind,Except.bind]
  erw [read]
  rfl

/-- Agreement also holds across files whenever the closed traversal
itself is available. The declaration reader here may gather additional
formation information at each block. -/
theorem closed_reader {lib : JudgmentTelescopes.Library} {c : Selected}
    (ok : closed lib tree pick = .ok c) (read : Reader) :
    c.read read = MovementTelescopes.selectUsing read lib tree pick := by
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  rfl

#print axioms local_agreement
#print axioms closed_reader
#print axioms local_environment
#print axioms local_positions

end Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryArguments
