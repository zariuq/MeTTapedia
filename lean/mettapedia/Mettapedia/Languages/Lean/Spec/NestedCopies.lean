module

public import Mettapedia.Languages.Lean.Spec.NestedSpecialization

/-!
# The installed declarations underlying every generated family
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean Expr

/-- One key in the discovery queue. Its parameters live directly over
the declared parameter telescope, with no constructor-local variables. -/
structure Request where
  container : Container
  temporary : Name

/-- The copy table and its corresponding telescope row are produced
together from one installed inductive declaration. -/
structure Loaded where
  copy : Copy
  row : Row

/-- Read one constructor at its installed ordinal. Its result still
refers to the old family until the same traversal visits this row. -/
def loadCtor (E : Env) (src : InductDecl) (r : Request) (p : Name × Nat) :
    Except Error Telescope :=
  match E.lookup p.1 with
  | some (.ctorInfo n U T I i np nf _) =>
    if nameEqB n p.1 = true ∧ nameEqB I r.container.name = true ∧
        U = r.container.levels.length ∧ i = p.2 ∧ np = r.container.args.length ∧
        T.ClosedN 0 ∧ T.LevelWF U ∧ reserved T = false ∧
        reservedName (n.replacePrefix I r.temporary) = true then
      match specialize r.container T with
      | some b => .ok ⟨n.replacePrefix I r.temporary, src.params, nf, b⟩
      | none => .error .constructor
    else .error .constructor
  | _ => .error .constructor

/-- Read the installed family at exactly the key's universe and parameter
arity. The indices are the remaining telescope after simultaneous substitution. -/
def load (E : Env) (src : InductDecl) (r : Request) : Except Error Loaded :=
  match E.lookup r.container.name with
  | some (.inductInfo n U T np ni _ _ cs _ _ _) =>
    if nameEqB n r.container.name = true ∧ U = r.container.levels.length ∧
        np = r.container.args.length ∧ T.ClosedN 0 ∧ T.LevelWF U ∧ reserved T = false ∧
        reservedName r.temporary = true ∧ Copy.Scoped src.uvars src.nparams ⟨r.container,cs⟩ then
      match (specialize r.container T).bind (peelForall ni) with
      | some (indices, .sort l) => do
        let ctors ← cs.zipIdx.mapM (loadCtor E src r)
        return ⟨⟨r.container,cs⟩, ⟨r.temporary,
          forallTel (src.params ++ indices) (.sort l), indices, l, ctors⟩⟩
      | _ => .error .container
    else .error .container
  | _ => .error .container

/-- The installed constructor type determines the whole telescope and
field count. The restored name and ordinal belong to that same lookup. -/
def InstalledCtor (E : Env) (src : InductDecl) (C : Container) (temp : Name)
    (p : Name × Nat) (c : Telescope) : Prop :=
  ∃ T unsafeFlag, E.lookup p.1 = some (.ctorInfo p.1 C.levels.length T C.name p.2
      C.args.length c.nfields unsafeFlag) ∧
    T.ClosedN 0 ∧ specialize C T = some c.body ∧ c.params = src.params ∧
    c.name = p.1.replacePrefix C.name temp ∧ reservedName c.name = true

/-- A copy retains the installed universe and parameter arities, constructor
order and names. Its type is the specialized original wrapped in the new
parameter telescope. -/
structure Installed (E : Env) (src : InductDecl) (c : Copy) (t : Row) : Prop where
  scope : Copy.Scoped src.uvars src.nparams c
  temporary : reservedName t.name = true
  header : ∃ T nn all recFlag reflFlag unsafeFlag,
    E.lookup c.container.name = some (.inductInfo c.container.name c.container.levels.length T
      c.container.args.length t.indices.length nn all c.ctors recFlag reflFlag unsafeFlag) ∧
    specialize c.container T = some (forallTel t.indices (.sort t.level)) ∧
    t.type = forallTel (src.params ++ t.indices) (.sort t.level)
  constructors : List.Forall₂ (InstalledCtor E src c.container t.name) c.ctors.zipIdx t.ctors

variable {E : Env} {src : InductDecl} {r : Request}

theorem loadCtor_sound {p : Name × Nat} {c : Telescope}
    (h : loadCtor E src r p = .ok c) :
    InstalledCtor E src r.container r.temporary p c := by
  unfold loadCtor at h
  split at h
  · next n U T I i np nf unsafeFlag lookup =>
    split at h
    · next valid =>
      obtain ⟨hn, hI, rfl, rfl, rfl, closed, _, _, reserved⟩ := valid
      obtain rfl := nameEqB_iff.mp hn
      obtain rfl := nameEqB_iff.mp hI
      split at h
      · next b spec =>
        cases h
        exact ⟨T, unsafeFlag, lookup, closed, spec, rfl, rfl, reserved⟩
      · contradiction
    · contradiction
  · contradiction

theorem load_sound {d : Loaded} (h : load E src r = .ok d) :
    d.copy.container = r.container ∧ d.row.name = r.temporary ∧
    Installed E src d.copy d.row := by
  unfold load at h
  split at h
  · next n U T np ni nn all cs recFlag reflFlag unsafeFlag lookup =>
    split at h
    · next valid =>
      obtain ⟨hn, rfl, rfl, _, _, _, temp, scope⟩ := valid
      obtain rfl := nameEqB_iff.mp hn
      split at h
      · next indices l peel =>
        obtain ⟨body, spec, hbody⟩ := Option.bind_eq_some_iff.mp peel
        obtain ⟨rfl, rfl⟩ := peelForall_sound hbody
        obtain ⟨ctors, hc, heq⟩ := bind_ok.mp h
        cases pure_ok.mp heq
        exact ⟨rfl, rfl, scope, temp, ⟨T, nn, all, recFlag, reflFlag, unsafeFlag,
          lookup, spec, rfl⟩, (mapM_ok.mp hc).imp fun _ _ h' => loadCtor_sound h'⟩
      · contradiction
    · contradiction
  · contradiction

theorem Installed.ctor_count {c : Copy} {t : Row} (h : Installed E src c t) :
    t.ctors.length = c.ctors.length := by
  simpa using h.constructors.length_eq.symm

end Mettapedia.Languages.Lean.Spec.Nested
