module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ReadGenerators
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitution

/-!
# Reading paths, changes of index and their operator substitutions
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits (Test)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open PresentedRoutes IndCompiler IndCompiler.Contextual
open LbnfDecode (Decode)
open DependentJudgments

abbrev Doc := FamilyReading.Document

section SyntacticHops

/-- Map a written operation or keep its head when the declaration is
implicit. Arguments have already been interpreted in the same scope. -/
def hopApplication (h : Receiving.Hop) (names : List (Option String))
    (head : String) (args : List Atom) : Decode Atom :=
  match h.ops.lookup head with
  | none => .ok (.expression (text head :: args))
  | some op => OperatorSubstitution.imageAt names op args

/-- Only a declared sort can change a sort name. A nominal word, even
one with the same spelling as a bound variable, remains data. -/
def hopSortName (h : Receiving.Hop) (name : String) : String :=
  (h.sorts.lookup name).getD name

mutual

/-- Interpret the operands in their actual telescope before applying a
template. Both the explicit group form and a unary lambda preserve the
binders on their bodies. A collection header is a type, not a member. -/
def hopObjectAt (h : Receiving.Hop) (names : List (Option String)) : Atom → Decode Atom
  | .expression (.grounded (.string head) :: xs) => do
    hopApplication h names head (← xs.mapM (hopObjectAt h names))
  | .expression [.expression [.symbol "Free", s], word] => do
    let sort := match s with
      | .grounded (.string a) => text (hopSortName h a)
      | .symbol a => Atom.symbol (hopSortName h a)
      | other => other
    return .expression [.expression [.symbol "Free", sort], word]
  | .expression (.expression [.symbol k,ty] :: xs) => do
    let elem ← hopTypeAt h names ty
    return .expression (.expression [.symbol k,elem] :: (← xs.mapM (hopObjectAt h names)))
  | .expression [.symbol tag, body] => do
    let under := match SourceOperands.binder tag with
      | .ok name => name :: names
      | .error _ => names
    return .expression [.symbol tag, ← hopObjectAt h under body]
  | .expression xs => do return .expression (← xs.mapM (hopObjectAt h names))
  | v => return v

/-- Dependent sort arguments are terms. In a product the domain is
outside the new scope and the result sort is inside it. -/
def hopTypeAt (h : Receiving.Hop) (names : List (Option String)) : Atom → Decode Atom
  | .grounded (.string name) => return text (hopSortName h name)
  | .expression (.grounded (.string name) :: args) => do
    return .expression (text (hopSortName h name) :: (← args.mapM (hopObjectAt h names)))
  | .expression [.symbol "Pi", a, .expression [.symbol tag, b]] => do
    let hint ← SourceOperands.binder tag
    return .expression [.symbol "Pi", ← hopTypeAt h names a,
      .expression [.symbol tag, ← hopTypeAt h (hint :: names) b]]
  | .expression xs => do return .expression (← xs.mapM (hopTypeAt h names))
  | x => return x

end

def hopObject (h : Receiving.Hop) := hopObjectAt h []
def hopTypeImage (h : Receiving.Hop) := hopTypeAt h []

/-- One syntactic step of syntax transport along a single parsed `Receiving.Hop`. -/
def hopStep (link : Receiving.Hop) (image : Atom) : Decode Atom :=
  match image with
  | .expression [.symbol "endpoint", s, v] => do
    pure (.expression [.symbol "endpoint", ← hopTypeImage link s, ← hopObject link v])
  | .expression (.symbol pred :: args) => do
    let actual ← args.mapM (hopObject link)
    match link.modes.lookup pred with
    | none => pure (.expression (.symbol pred :: actual))
    | some h => do
      unless h.arity == actual.length do throw "wrong number of judgment arguments"
      let ports ← match h.terms with
        | none => pure actual
        | some ts => ts.mapM fun op => OperatorSubstitution.image op actual
      pure (.expression (.symbol h.name :: ports))
  | _ => throw "malformed observation"

/-- Sequential syntax transport along a list of parsed `Receiving.Hop`s. -/
def throughHops (path : List Receiving.Hop) (field : Atom) : Decode Atom :=
  path.foldlM (fun acc link => hopStep link acc) field

/-- Checked route resolution inside a parsed `Receiving.Plan`, splitting any `along`
reindexing prefix `lead` from the internal cone path `path`. -/
def planRoute {n : Nat} (plan : Receiving.Plan n) (start leg : Atom) :
    Decode (List Receiving.Hop) := do
  let source ← vertex start
  let some (_, i, lead) := plan.origins.find? (fun row => row.1 == source)
    | throw "unknown source stage"
  let path ← (plan.square.route i).mapM fun j => do
    let some link := plan.maps[j]? | throw "missing generator"
    pure link
  let actions := lead ++ path
  let hops ← fields "via" leg
  unless actions.length == hops.length do throw "the visit changes the length of the route"
  let mut current := source
  for (link, hop) in actions.zip hops do
    let [t, m] ← fields "to" hop | throw "expected a receiving stage and its map"
    unless link.before == current && link.after == (← vertex t) && link.label == m do
      throw "the visit changed a stage or an interpretation"
    current := link.after
  unless current == plan.square.vertices.entries[plan.square.tip] do
    throw "the visit missed the common stage"
  return actions

theorem through_nil (field : Atom) :
    throughHops [] field = .ok field := rfl

theorem through_cons (h : Receiving.Hop) (hs : List Receiving.Hop) (field : Atom) :
    throughHops (h :: hs) field = (hopStep h field >>= throughHops hs) := by
  unfold throughHops
  rw [List.foldlM_cons]

theorem through_singleton (h : Receiving.Hop) (field : Atom) :
    throughHops [h] field = hopStep h field := by
  rw [through_cons]
  cases hopStep h field with
  | error msg => rfl
  | ok next => rfl

theorem through_append (p q : List Receiving.Hop) (field : Atom) :
    throughHops (p ++ q) field = (throughHops p field >>= throughHops q) := by
  induction p generalizing field with
  | nil =>
    rw [List.nil_append, through_nil]
    rfl
  | cons h hs ih =>
    rw [List.cons_append, through_cons, through_cons]
    cases hopStep h field with
    | error msg => rfl
    | ok next => exact ih next

theorem through_endpoint (h : Receiving.Hop) (s v : Atom) :
    throughHops [h] (.expression [.symbol "endpoint", s, v]) =
      (do
        let s' ← hopTypeImage h s
        let v' ← hopObject h v
        pure (.expression [.symbol "endpoint", s', v'])) := by
  rw [through_singleton]
  rfl

theorem readSquare_check {input : Atom} {n : Nat} {d : Square n}
    (ok : readSquare input = .ok ⟨n, d⟩) : d.check = true := by
  unfold readSquare at ok
  obtain ⟨rows, _, ok⟩ := SortReadback.bind_ok ok
  match rows with
  | [stages, edges, goal] =>
    obtain ⟨rawStages, _, ok⟩ := SortReadback.bind_ok ok
    obtain ⟨vs, _, ok⟩ := SortReadback.bind_ok ok
    match vs with
    | [] => contradiction
    | a :: more =>
      dsimp only at ok
      split at ok
      · obtain ⟨s, _, ok⟩ := SortReadback.bind_ok ok
        split at ok
        · rename_i checked
          have eq := Except.ok.inj ok
          cases eq
          exact checked
        · contradiction
      · contradiction
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => contradiction

/-- Structural data extracted directly from a successful `Receiving.diagram` parse:
the verified cone certificate, the installed `Readings` at every stage vertex of the
receiving `Square`, and the exact alignment of every generating link with its parsed
`Receiving.Hop`. -/
structure DiagramWitness (r : ModuleGrammar.Reader) (lookup : String → Option Doc)
    (n : Nat) (plan : Receiving.Plan n) where
  cone : plan.square.check = true
  readings : plan.square.readings r lookup
  maps_length : plan.maps.length = plan.square.shape.arrows.length
  maps_parsed : ∀ {i j : plan.square.shape.graph.Index}
      (u : plan.square.shape.graph.Link i j),
      ∃ h : Receiving.Hop,
        plan.maps[u.site]? = some h ∧
        h.before = plan.square.vertices.entries[i.name] ∧
        h.after = plan.square.vertices.entries[j.name] ∧
        h.label = u.payload ∧
        Receiving.readHop r h.before h.after
          (readings.input i.name).program (readings.input j.name).program u.payload = .ok h

private theorem submit_program_ok {r : ModuleGrammar.Reader}
    {lookup : String → Option Doc} {v : Vertex} {p : Program}
    (ok : (do return (← submit r lookup v.site).program) = .ok p) :
    ∃ s : Submission, submit r lookup v.site = .ok s ∧ s.program = p := by
  obtain ⟨s, hs, eq⟩ := SortReadback.bind_ok ok
  exact ⟨s, hs, Except.ok.inj eq⟩

private def extractReadings {r : ModuleGrammar.Reader}
    {lookup : String → Option Doc} {n : Nat} (d : Square n)
    (installed : List Program)
    (ok : d.vertices.entries.toList.mapM
      (fun v => do return (← submit r lookup v.site).program) = .ok installed) :
    { R : d.readings r lookup //
      installed.length = n + 1 ∧
      ∀ (i : Fin (n + 1)), installed[i.val]? = some (R.input i).program } := by
  have rel := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ ok
  have hlen : installed.length = n + 1 := by
    have h1 := rel.length_eq
    have h2 : d.vertices.entries.toList.length = n + 1 := by simp
    omega
  have eachOk : ∀ i : Fin (n + 1), ∃ s : Submission,
      submit r lookup d.vertices.entries[i].site = .ok s ∧
      installed[i.val]? = some s.program := by
    intro i
    have hi1 : i.val < d.vertices.entries.toList.length := by simpa using i.isLt
    have hi2 : i.val < installed.length := by omega
    have step := (List.forall₂_iff_get.mp rel).2 i.val hi1 hi2
    obtain ⟨s, hs, hprog⟩ := submit_program_ok step
    simp only [List.get_eq_getElem] at hs hprog
    have hget : d.vertices.entries.toList[i.val] = d.vertices.entries[i] := by simp
    rw [hget] at hs
    refine ⟨s, hs, ?_⟩
    rw [List.getElem?_eq_getElem hi2, hprog]
  let inputFn : Fin (n + 1) → Submission := fun i =>
    match h : submit r lookup d.vertices.entries[i].site with
    | .ok s => s
    | .error msg =>
      False.elim (by
        obtain ⟨s, hs, _⟩ := eachOk i
        rw [h] at hs
        contradiction)
  have selectedFn : ∀ i : Fin (n + 1),
      submit r lookup d.vertices.entries[i].site = .ok (inputFn i) := by
    intro i
    obtain ⟨s, hs, _⟩ := eachOk i
    dsimp only [inputFn]
    split
    · rename_i s' hs'
      exact hs'
    · rename_i msg hm
      rw [hm] at hs
      contradiction
  refine ⟨⟨inputFn, selectedFn⟩, hlen, ?_⟩
  intro i
  obtain ⟨s, hs, hinst⟩ := eachOk i
  have hEq : s = inputFn i := Except.ok.inj (hs.symm.trans (selectedFn i))
  simpa [hEq] using hinst

private theorem bind_pure_plan {α : Type} {n n' : Nat} {d : Square n} {maps : List Receiving.Hop}
    {plan : Receiving.Plan n'} {f : α → List (Vertex × Fin (n + 1) × List Receiving.Hop)}
    {m : Decode α}
    (ok : (m >>= fun x => pure (⟨n, ⟨d, f x, maps⟩⟩ : Σ k, Receiving.Plan k)) = .ok ⟨n', plan⟩) :
    ∃ h : n = n', h ▸ d = plan.square ∧ maps = plan.maps := by
  obtain ⟨_, _, eq⟩ := SortReadback.bind_ok ok
  cases Except.ok.inj eq
  exact ⟨rfl, rfl, rfl⟩

private theorem match_edge_readHop {r : ModuleGrammar.Reader} {n : Nat} {d : Square n}
    {installed : List Program} {edge : Generator (Fin (n + 1)) Atom}
    {src dst : Fin (n + 1)} {lbl : Atom} {px py : Program} {h : Receiving.Hop}
    (hedge : edge = ⟨src, dst, lbl⟩)
    (hx : installed[src.val]? = some px)
    (hy : installed[dst.val]? = some py)
    (hok : (match installed[edge.source.val]? with
      | some x => match installed[edge.target.val]? with
        | some y => Receiving.readHop r d.vertices.entries[edge.source]
            d.vertices.entries[edge.target] x y edge.label
        | none => throw "missing target stage"
      | none => throw "missing source stage") = .ok h) :
    Receiving.readHop r d.vertices.entries[src] d.vertices.entries[dst] px py lbl = .ok h := by
  subst hedge
  rw [hx, hy] at hok
  exact hok

private theorem diagram_spec_of_parts {r : ModuleGrammar.Reader} {lookup : String → Option Doc}
    {base : Atom} {n : Nat} {plan : Receiving.Plan n} {installed : List Program}
    (hsq : readSquare base = .ok ⟨n, plan.square⟩)
    (hinst : plan.square.vertices.entries.toList.mapM
      (fun v => do return (← submit r lookup v.site).program) = .ok installed)
    (hmaps : plan.square.shape.arrows.mapM (fun edge =>
      match installed[edge.source.val]? with
      | some x =>
        match installed[edge.target.val]? with
        | some y => Receiving.readHop r plan.square.vertices.entries[edge.source]
            plan.square.vertices.entries[edge.target] x y edge.label
        | none => throw "missing target stage"
      | none => throw "missing source stage") = .ok plan.maps) :
    plan.square.check = true ∧
    plan.maps.length = plan.square.shape.arrows.length ∧
    (∀ i : Fin (n + 1), ∃ s : Submission,
      submit r lookup plan.square.vertices.entries[i].site = .ok s) ∧
    (∀ {i j : plan.square.shape.graph.Index}
      (u : plan.square.shape.graph.Link i j)
      (si : Submission) (sj : Submission),
      submit r lookup plan.square.vertices.entries[i.name].site = .ok si →
      submit r lookup plan.square.vertices.entries[j.name].site = .ok sj →
      ∃ h : Receiving.Hop,
        plan.maps[u.site]? = some h ∧
        h.before = plan.square.vertices.entries[i.name] ∧
        h.after = plan.square.vertices.entries[j.name] ∧
        h.label = u.payload ∧
        Receiving.readHop r h.before h.after si.program sj.program u.payload = .ok h) := by
  have hcone : plan.square.check = true := readSquare_check hsq
  have hExR : ∃ R : plan.square.readings r lookup,
      installed.length = n + 1 ∧
      ∀ (i : Fin (n + 1)), installed[i.val]? = some (R.input i).program :=
    ⟨(extractReadings plan.square installed hinst).1, (extractReadings plan.square installed hinst).2⟩
  obtain ⟨R, _, hInstAt⟩ := hExR
  have hMapsRel := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ hmaps
  refine ⟨hcone, hMapsRel.length_eq.symm, fun i => ⟨R.input i, R.selected i⟩, ?_⟩
  intro i j u si sj hsi hsj
  have hsiEq : R.input i.name = si := Except.ok.inj ((R.selected i.name).symm.trans hsi)
  have hsjEq : R.input j.name = sj := Except.ok.inj ((R.selected j.name).symm.trans hsj)
  subst hsiEq
  subst hsjEq
  have hDecl : plan.square.shape.arrows[u.site]? = some ⟨i.name, j.name, u.payload⟩ := u.declared
  obtain ⟨hlt, hEdgeEq⟩ := List.getElem?_eq_some_iff.mp hDecl
  have hltMaps : u.site < plan.maps.length := by rw [hMapsRel.length_eq.symm]; exact hlt
  have hStep := (List.forall₂_iff_get.mp hMapsRel).2 u.site hlt hltMaps
  simp only [List.get_eq_getElem] at hStep
  have hRead := match_edge_readHop hEdgeEq (hInstAt i.name) (hInstAt j.name) hStep
  have hFields := (Receiving.readHop_source hRead).endpoints
  exact ⟨plan.maps[u.site], List.getElem?_eq_getElem hltMaps, hFields.1, hFields.2.1, hFields.2.2,
    by rw [hFields.1, hFields.2.1]; exact hRead⟩

theorem diagram_spec {r : ModuleGrammar.Reader} {lookup : String → Option Doc}
    {raw : Atom} {n : Nat} {plan : Receiving.Plan n}
    (ok : Receiving.diagram r lookup raw = .ok ⟨n, plan⟩) :
    plan.square.check = true ∧
    plan.maps.length = plan.square.shape.arrows.length ∧
    (∀ i : Fin (n + 1), ∃ s : Submission,
      submit r lookup plan.square.vertices.entries[i].site = .ok s) ∧
    (∀ {i j : plan.square.shape.graph.Index}
      (u : plan.square.shape.graph.Link i j)
      (si : Submission) (sj : Submission),
      submit r lookup plan.square.vertices.entries[i.name].site = .ok si →
      submit r lookup plan.square.vertices.entries[j.name].site = .ok sj →
      ∃ h : Receiving.Hop,
        plan.maps[u.site]? = some h ∧
        h.before = plan.square.vertices.entries[i.name] ∧
        h.after = plan.square.vertices.entries[j.name] ∧
        h.label = u.payload ∧
        Receiving.readHop r h.before h.after si.program sj.program u.payload = .ok h) := by
  rcases plan with ⟨sq, origs, ms⟩
  unfold Receiving.diagram at ok
  dsimp only at ok
  split at ok
  · obtain ⟨⟨_, src⟩, _, ok⟩ := SortReadback.bind_ok ok
    obtain ⟨legs, _, ok⟩ := SortReadback.bind_ok ok
    split at ok
    · obtain ⟨⟨base, prior⟩, hbp, ok⟩ := SortReadback.bind_ok ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hbp)
      dsimp only at ok
      obtain ⟨⟨n0, d⟩, hsq, ok⟩ := SortReadback.bind_ok ok
      obtain ⟨installed, hinst, ok⟩ := SortReadback.bind_ok ok
      obtain ⟨maps, hmaps, ok⟩ := SortReadback.bind_ok ok
      obtain ⟨rfl, hsqEq, hmapsEq⟩ := bind_pure_plan (f := List.reverse) ok
      clear ok
      dsimp only at hsqEq hmapsEq
      subst hsqEq
      subst hmapsEq
      exact diagram_spec_of_parts (plan := ⟨d, origs, maps⟩) hsq hinst (by
        convert hmaps using 2
        funext edge
        cases installed[edge.source.val]? with
        | none => rfl
        | some x => cases installed[edge.target.val]? <;> rfl)
    · contradiction
  · obtain ⟨⟨base, prior⟩, hbp, ok⟩ := SortReadback.bind_ok ok
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hbp)
    dsimp only at ok
    obtain ⟨⟨n0, d⟩, hsq, ok⟩ := SortReadback.bind_ok ok
    obtain ⟨installed, hinst, ok⟩ := SortReadback.bind_ok ok
    obtain ⟨maps, hmaps, ok⟩ := SortReadback.bind_ok ok
    obtain ⟨rfl, hsqEq, hmapsEq⟩ := bind_pure_plan (f := List.reverse) ok
    clear ok
    dsimp only at hsqEq hmapsEq
    subst hsqEq
    subst hmapsEq
    exact diagram_spec_of_parts (plan := ⟨d, origs, maps⟩) hsq hinst (by
      convert hmaps using 2
      funext edge
      cases installed[edge.source.val]? with
      | none => rfl
      | some x => cases installed[edge.target.val]? <;> rfl)

/-- Any successful `Receiving.diagram` parse yields a certified `Square`, its full
`Readings` installation table, and the verified `Receiving.Hop` on every generating link. -/
def diagramWitness {r : ModuleGrammar.Reader} {lookup : String → Option Doc}
    {raw : Atom} {n : Nat} {plan : Receiving.Plan n}
    (ok : Receiving.diagram r lookup raw = .ok ⟨n, plan⟩) :
    DiagramWitness r lookup n plan :=
  let spec := diagram_spec ok
  let inputFn : Fin (n + 1) → Submission := fun i =>
    match h : submit r lookup plan.square.vertices.entries[i].site with
    | .ok s => s
    | .error _ =>
      False.elim (by
        obtain ⟨s, hs⟩ := spec.2.2.1 i
        rw [h] at hs
        contradiction)
  have selectedFn : ∀ i : Fin (n + 1),
      submit r lookup plan.square.vertices.entries[i].site = .ok (inputFn i) := by
    intro i
    obtain ⟨s, hs⟩ := spec.2.2.1 i
    dsimp only [inputFn]
    split
    · rename_i s' hs'; exact hs'
    · rename_i msg hm; rw [hm] at hs; contradiction
  { cone := spec.1
    readings := ⟨inputFn, selectedFn⟩
    maps_length := spec.2.1
    maps_parsed := fun u =>
      spec.2.2.2 u (inputFn _) (inputFn _) (selectedFn _) (selectedFn _) }

/-- Any route accepted by `planRoute` splits cleanly into its reindexing prefix
`lead` from `plan.origins` and its internal cone route `path` in `plan.square`, and
`throughHops` factors sequentially across the split. -/
theorem route_through_split {n : Nat} (plan : Receiving.Plan n) {start leg : Atom}
    {actions : List Receiving.Hop} (ok : planRoute plan start leg = .ok actions) :
    ∃ (source orig : Vertex) (i : Fin (n + 1)) (lead path : List Receiving.Hop),
      vertex start = .ok source ∧
      plan.origins.find? (fun row => row.1 == source) = some (orig, i, lead) ∧
      (plan.square.route i).mapM (fun j => match plan.maps[j]? with
        | some link => (pure link : Decode Receiving.Hop)
        | none => throw "missing generator") = .ok path ∧
      actions = lead ++ path ∧
      ∀ field, throughHops actions field =
        (throughHops lead field >>= throughHops path) := by
  unfold planRoute at ok
  obtain ⟨source, hsrc, ok⟩ := SortReadback.bind_ok ok
  cases hfind : plan.origins.find? (fun row => row.1 == source) with
  | none =>
    simp only [hfind] at ok
    contradiction
  | some triple =>
    rcases triple with ⟨orig, i, lead⟩
    simp only [hfind] at ok
    obtain ⟨path, hpath, ok⟩ := SortReadback.bind_ok ok
    obtain ⟨hops, _, ok⟩ := SortReadback.bind_ok ok
    split at ok
    · obtain ⟨_, _, ok⟩ := SortReadback.bind_ok ok
      split at ok
      · cases Except.ok.inj ok
        refine ⟨source, orig, i, lead, path, hsrc, hfind, ?_, rfl,
          fun field => through_append lead path field⟩
        convert hpath using 2
        funext j
        cases plan.maps[j]? <;> rfl
      · contradiction
    · contradiction

end SyntacticHops

end Mettapedia.GSLT.FamilyInterpretation
