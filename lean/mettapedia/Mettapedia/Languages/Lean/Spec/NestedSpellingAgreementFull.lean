module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingProjection

/-!
# Agreement with the ordinary expander on recoverable inputs

The input supplies all needed source spellings. Across the public
and installed signatures, every encountered key has a unique spelling.
These conditions are on the input rows and their specialization.
They do not require either expansion to succeed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling

open Lean4Lean

variable {input : Input} {E : Env} {src : InductDecl} {χ : Decoder}
    {q q' : Book} {fuel n i : Nat} {b : Batch} {p : Expansion} {ext : Bool}
    {safety : _root_.Lean.DefinitionSafety} {eqL : List Equation} {pg : ProjGuardPolicy}
    {prior : List InductDecl}

namespace Complete

variable (h : Complete input E src χ)
include h

theorem finish_support (valid : Valid E src q) (past : q.supported χ)
    (ok : finish input E src fuel n i q = .ok q') : q'.supported χ := by
  induction n generalizing q i with
  | zero =>
    rw [finish] at ok
    split at ok
    · cases ok; exact past
    · contradiction
  | succ n ih =>
    rw [finish] at ok
    split at ok
    · cases ok; exact past
    · rename_i e atRow
      obtain ⟨d,loaded,step⟩ := bind_ok.mp ok
      obtain ⟨ys,written,step⟩ := bind_ok.mp step
      obtain ⟨mid,issued,rest⟩ := bind_ok.mp step
      have mem := List.mem_of_getElem? atRow
      obtain ⟨ts,texts,clear⟩ := h.installed e (valid.paired e mem) (past e mem) d loaded
      obtain rfl := Except.ok.inj (written.symm.trans texts)
      have next := (track_agrees (fuel := fuel) past clear
        (later_body valid mem loaded written)).2 _ issued
      exact ih ((track_growth issued).2 valid) next rest

theorem support (ok : discover input E src fuel = .ok q) : q.supported χ := by
  obtain ⟨xs,texts,next⟩ := bind_ok.mp ok
  obtain ⟨first,issued,rest⟩ := bind_ok.mp next
  obtain ⟨ts,written,clear⟩ := h.stated
  obtain rfl := Except.ok.inj (texts.symm.trans written)
  have empty : ({} : Book).supported χ := fun _ bad => nomatch bad
  exact h.finish_support ((track_growth issued).2 initial)
    ((track_agrees (fuel := fuel) empty clear (first_body texts)).2 _ issued) rest

theorem injective (ok : discover input E src fuel = .ok q) :
    Unambiguous (q.entries.map Entry.pair) := by
  refine (decoder_iff _).mpr ⟨χ,?_⟩
  intro entry member
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp member
  exact h.support ok e m

theorem readable (batch : Prepared input E src fuel b) {s : Script} (m : s ∈ b.scripts) :
    Readable χ E src s.bodies := by
  rcases List.mem_append.mp m with own | later
  · obtain ⟨ty,site,eq,bodies⟩ := batch.stated.forall_exists_r _ own
    obtain ⟨all,raw,covered⟩ := h.stated
    intro x here
    obtain ⟨c,ctor,formed⟩ := (mapM_ok.mp bodies).forall_exists_r x here
    have root : c ∈ declaredBodies src := List.mem_flatMap.mpr
      ⟨_,List.mem_map.mpr ⟨ty,site,eq.symm⟩,ctor⟩
    obtain ⟨a,used,read⟩ := (mapM_ok.mp raw).forall_exists_l c root
    obtain rfl := Except.ok.inj (read.symm.trans formed)
    exact covered _ used
  · obtain ⟨item,slot,rfl⟩ := List.mem_map.mp later
    obtain ⟨e,member,loaded,raw⟩ := batch.acquired.forall_exists_r _ slot
    obtain ⟨ts,written,covered⟩ := h.installed e (batch.valid.paired e member)
      (h.support batch.issued e member) _ loaded
    rw [Except.ok.inj (written.symm.trans raw)] at covered
    exact covered

omit h in
private theorem collect {α β : Type} {xs : List α} {f : α → Except Error β}
    (ready : ∀ a ∈ xs, ∃ b, f a = .ok b) : ∃ ys, xs.mapM f = .ok ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a xs ih =>
    obtain ⟨b,ok⟩ := ready a List.mem_cons_self
    obtain ⟨ys,tail⟩ := ih (fun x mem => ready x (.tail _ mem))
    exact ⟨b::ys,mapM_ok.mpr (.cons ok (mapM_ok.mp tail))⟩

theorem available {rs : List Request} {ds : List Loaded}
    (discovered : gather E src fuel = .ok rs)
    (loaded : rs.mapM (load E src) = .ok ds) :
    ∃ b, prepare input E src fuel = .ok b := by
  obtain ⟨q,yes,rfl⟩ := (discover_iff h).mp discovered
  obtain ⟨xs,initialRows,_⟩ := h.stated
  have originalRows (t : InductiveType) (m : t ∈ src.types) :
      ∃ s, original input src t = .ok s := by
    have ready (a) (mem : a ∈ (sourceRow src t).ctors) :
        ∃ x, input.source src a = .ok x := by
      have site : a ∈ declaredBodies src :=
        List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem m,mem⟩
      obtain ⟨x,_,ok⟩ := (mapM_ok.mp initialRows).forall_exists_l a site
      exact ⟨x,ok⟩
    obtain ⟨ts,all⟩ := collect ready
    exact ⟨⟨sourceRow src t,ts⟩,bind_ok.mpr ⟨ts,all,rfl⟩⟩
  have additional (e : Entry) (m : e ∈ q.entries) :
      ∃ d, imported input E src e = .ok d := by
    obtain ⟨d,_,ok⟩ := (mapM_ok.mp loaded).forall_exists_l e.request (List.mem_map_of_mem m)
    obtain ⟨ts,all,_⟩ := h.installed e ((discover_valid yes).1.paired e m)
      (h.support yes e m) d ok
    exact ⟨(d,ts),bind_ok.mpr ⟨d,ok,bind_ok.mpr ⟨ts,all,rfl⟩⟩⟩
  obtain ⟨own,first⟩ := collect originalRows
  obtain ⟨later,rest⟩ := collect additional
  exact ⟨⟨q,own,later⟩,bind_ok.mpr ⟨q,yes,bind_ok.mpr ⟨own,first,bind_ok.mpr ⟨later,rest,rfl⟩⟩⟩⟩

omit h in
private theorem mapped {α β γ : Type} (xs : List α) (view : α → β)
    (f : α → Except Error γ) (g : β → Except Error γ)
    (each : ∀ x ∈ xs, f x = g (view x)) : xs.mapM f = (xs.map view).mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.mapM_cons,List.mapM_cons,each a List.mem_cons_self,
      ih (fun x m => each x (.tail _ m))]

theorem agrees (present : prepare input E src fuel = .ok b) :
    expand input E fuel src ext safety eqL pg = Nested.expand E fuel src ext safety eqL pg := by
  have batch := prepared present
  have issued : gather E src fuel = .ok (requests b.book) :=
    (discover_iff h).mpr ⟨_,batch.issued,rfl⟩
  have compare := mapped b.scripts Script.row (b.reader E src fuel ext safety eqL pg).realize
    (readRow E src (requests b.book) ((inputs src b.loaded).map Row.name)
      (fieldSorts E fuel src ext safety eqL pg b.loaded)
      (fieldWhnf E fuel src ext safety eqL pg b.loaded) (decide (safety = .unsafe)) fuel)
    (fun s m => Reader.realize_agrees (s := b.reader E src fuel ext safety eqL pg)
      (h.support batch.issued) (h.readable batch m) (batch.bodies m))
  rw [batch.rows] at compare
  unfold expand Nested.expand
  split
  · simp only [present,issued,Bind.bind,Except.bind,batch.loaded,build,compare]
    rfl
  · rfl

/-- On the complete single-valued domain both readers generate the
very same ordered declaration and copy table, at the same budget. -/
theorem expand_iff :
    expand input E fuel src ext safety eqL pg = .ok p ↔
      Nested.expand E fuel src ext safety eqL pg = .ok p := by
  constructor
  · intro ok
    have done := ok
    unfold expand at done
    split at done
    · obtain ⟨batch,prep,_⟩ := bind_ok.mp done
      rw [← h.agrees prep]
      exact ok
    · contradiction
  · intro ok
    have done := ok
    unfold Nested.expand at done
    split at done
    · obtain ⟨rs,gathered,more⟩ := bind_ok.mp done
      obtain ⟨ds,loaded,_⟩ := bind_ok.mp more
      obtain ⟨_,prep⟩ := h.available gathered loaded
      rw [h.agrees prep]
      exact ok
    · contradiction

theorem check_agrees :
    Spelling.check input E eqL prior src fuel fuel ext pg = .ok (.ok p) ↔
      Nested.check E eqL prior src fuel ext pg = .ok (.ok p) := by
  rw [Spelling.check_iff,Nested.check_iff,h.expand_iff]

end Complete

end Mettapedia.Languages.Lean.Spec.Nested.Spelling
