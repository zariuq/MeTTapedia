module

public import Mettapedia.GSLT.Compilation.Correctness.Families.SampledDefinitions
public import Mettapedia.GSLT.Compilation.Correctness.Families.FixedQuestions

/-!
# Which parts of a family depend on the index

A family is read at one index at a time. A definition keeps its value from
one index to the next unless it contains `each` or uses a definition that
does. This is decided on the source. The value at index zero then holds
at every index at which the family can be read.

The fields of a record are read in the scope of its own definition, so a
listing can be written directly in a question or named before it.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Value
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open FamilySyntax (Value Row Declaration)
open LbnfDecode (Decode)
open SortReadback (bind_ok)
open Mettapedia.Data.List (mapM_success_forall₂)

/-! ### Definitions of names -/

/-- Follow a name to its definition, which has the rows before it in
scope. -/
def resolve : List Row → Value → List Row × Value
  | .define x d :: before,.ref n => if n = x then resolve before d else resolve before (.ref n)
  | .ask .. :: before,.ref n => resolve before (.ref n)
  | before,v => (before,v)

theorem resolve_read {file : String} {i : Nat} {rows : List Row} {v : Value} {env : Scope}
    (ok : scope file i rows = .ok env) :
    ∃ env', scope file i (resolve rows v).1 = .ok env' ∧
      evaluate file i env v = evaluate file i env' (resolve rows v).2 := by
  induction rows generalizing v env with
  | nil => exact ⟨env,by cases v <;> exact ok,by cases v <;> rfl⟩
  | cons row before ih =>
    cases v with
    | ref n =>
      cases row with
      | ask => exact ih ok
      | define x d =>
        obtain ⟨e,a,first,value,rfl⟩ := scope_define ok
        rw [resolve]
        split
        · subst n
          obtain ⟨e',here,same⟩ := ih (v := d) first
          refine ⟨e',here,?_⟩
          rw [← same,value]
          simp only [evaluate,Values.read_list,List.lookup_cons_self]
        · rename_i other
          obtain ⟨e',here,same⟩ := ih (v := .ref n) first
          refine ⟨e',here,?_⟩
          rw [← same]
          simp only [evaluate,Values.read_list,List.lookup_cons,beq_false_of_ne other]
    | _ => exact ⟨env,by cases row <;> exact ok,by cases row <;> rfl⟩

/-! ### Values without names

A generator can be written with other names, with its parts defined
before it or in place, and next to definitions that it does not use. All
these forms have the same expansion. -/

/-- The name of the variable that is bound at this depth. -/
def mark (depth : Nat) : String := .ofList (List.replicate (depth+1) '#')

theorem mark_inj {i j : Nat} : mark i = mark j ↔ i = j := by
  constructor
  · intro same
    have := congrArg List.length (congrArg String.toList same)
    simpa [mark] using this
  · exact congrArg mark

@[simp] theorem lookup_mark (i j : Nat) (a : Atom) (env : Scope) :
    List.lookup (mark i) ((mark j,a) :: env) = if i = j then some a else env.lookup (mark i) := by
  by_cases same : i = j
  · subst same; simp
  · rw [List.lookup_cons,beq_false_of_ne fun h => same (mark_inj.mp h),ite_eq_right same]

/-- Put its definition in the place of each name, and name each bound
variable by its depth. A choice between two branches and a binder in a
record have no expansion. -/
def expand (rows : List Row) (depth : Nat) (bound : List (String × Nat)) : Value → Option Value
  | .ref n =>
    match bound.lookup n with
    | some i => some (.ref (mark i))
    | none =>
      match rows with
      | .define x d :: before =>
        if n = x then expand before depth [] d else expand before depth [] (.ref n)
      | .ask .. :: before => expand before depth [] (.ref n)
      | [] => none
  | .text t => some (.text t)
  | .nat n => some (.nat n)
  | .tuple xs => do return .tuple (← xs.mapM (expand rows depth bound))
  | .term head xs => do return .term head (← xs.mapM (expand rows depth bound))
  | .node "iter" [count,base,.abs k (.abs acc body)] => do
    return .node "iter" [← expand rows depth bound count,← expand rows depth bound base,
      .abs (mark depth) (.abs (mark (depth+1))
        (← expand rows (depth+2) ((acc,depth+1) :: (k,depth) :: bound) body))]
  | .node tag xs => do
    if tag = "iter" ∨ tag = "select" then none
    else return .node tag (← xs.mapM (expand rows depth bound))
  | .each n body => do return .each (mark depth) (← expand rows (depth+1) ((n,depth) :: bound) body)
  | .abs .. | .port _ | .step | .path | .equal => none
termination_by v => (rows.length,sizeOf v)

/-- The variables in scope have the same values under both names. All
other names stand for definitions. -/
structure Agrees (depth : Nat) (bound : List (String × Nat)) (defined env env' : Scope) : Prop where
  inside : ∀ n i, bound.lookup n = some i →
    i < depth ∧ ∃ a, env.lookup n = some a ∧ env'.lookup (mark i) = some a
  outside : ∀ n, bound.lookup n = none → env.lookup n = defined.lookup n

theorem Agrees.none (depth : Nat) (defined env : Scope) : Agrees depth [] defined defined env :=
  ⟨nofun,fun _ _ => rfl⟩

theorem Agrees.bind {depth : Nat} {bound : List (String × Nat)} {defined env env' : Scope}
    (same : Agrees depth bound defined env env') (x : String) (a : Atom) :
    Agrees (depth+1) ((x,depth) :: bound) defined ((x,a) :: env) ((mark depth,a) :: env') where
  inside n i seen := by
    rw [List.lookup_cons] at seen
    cases h : n == x with
    | true =>
      rw [h] at seen
      cases seen
      refine ⟨Nat.lt_succ_self _,a,?_,?_⟩
      · rw [List.lookup_cons,h]
      · rw [lookup_mark,ite_eq_left rfl]
    | false =>
      rw [h] at seen
      obtain ⟨less,b,left,right⟩ := same.inside n i seen
      refine ⟨Nat.lt_succ_of_lt less,b,?_,?_⟩
      · rw [List.lookup_cons,h]
        exact left
      · rw [lookup_mark,ite_eq_right (Nat.ne_of_lt less)]
        exact right
  outside n seen := by
    rw [List.lookup_cons] at seen ⊢
    cases h : n == x with
    | true => rw [h] at seen; contradiction
    | false => rw [h] at seen; exact same.outside n seen

private theorem mapM_expanded {A B : Type} {f : A → Option B} {g : A → Decode Atom}
    {g' : B → Decode Atom} : {xs : List A} → {ys : List B} → xs.mapM f = some ys →
    (∀ x ∈ xs, ∀ y, f x = some y → g x = g' y) → xs.mapM g = ys.mapM g'
  | [],ys,ok,_ => by
    simp only [List.mapM_nil] at ok
    cases ok
    rfl
  | x :: xs,ys,ok,same => by
    rw [List.mapM_cons] at ok
    obtain ⟨y,first,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ys,rest,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    rw [List.mapM_cons,List.mapM_cons,same x List.mem_cons_self y first,
      mapM_expanded rest fun z mem => same z (List.mem_cons_of_mem _ mem)]

/-- A value and its expansion are the same at every index. -/
theorem evaluate_expand {file : String} {i : Nat} (rows : List Row) (depth : Nat)
    (bound : List (String × Nat)) (v : Value) {w : Value} (ok : expand rows depth bound v = some w)
    {defined env env' : Scope} (names : scope file i rows = .ok defined)
    (same : Agrees depth bound defined env env') :
    evaluate file i env v = evaluate file i env' w := by
  rw [expand.eq_def] at ok
  split at ok
  · rename_i n
    split at ok
    · rename_i j seen
      cases ok
      obtain ⟨_,a,left,right⟩ := same.inside n j seen
      simp only [evaluate,Values.read_list,left,right]
    · rename_i unbound
      have other := same.outside n unbound
      split at ok
      · rename_i x d before
        obtain ⟨defined,a,first,value,rfl⟩ := scope_define names
        split at ok
        · subst n
          rw [← evaluate_expand before depth [] d ok first (.none ..),value]
          simp only [evaluate,Values.read_list,other,List.lookup_cons_self]
        · rename_i different
          rw [← evaluate_expand before depth [] (.ref n) ok first (.none ..)]
          simp only [evaluate,Values.read_list,other,List.lookup_cons,beq_false_of_ne different]
      · rename_i before
        rw [← evaluate_expand before depth [] (.ref n) ok names (.none ..)]
        simp only [evaluate,Values.read_list,other]
      · contradiction
  · cases ok
    simp only [evaluate]
  · cases ok
    simp only [evaluate]
  · rename_i xs
    obtain ⟨ys,each,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    simp only [evaluate]
    rw [mapM_expanded each fun x mem y eq => evaluate_expand rows depth bound x eq names same]
  · rename_i head xs
    obtain ⟨ys,each,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    simp only [evaluate]
    rw [mapM_expanded each fun x mem y eq => evaluate_expand rows depth bound x eq names same]
  · rename_i count base k acc body
    obtain ⟨count',one,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨base',two,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨body',three,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    simp only [evaluate]
    rw [evaluate_expand rows depth bound count one names same,
      evaluate_expand rows depth bound base two names same]
    have under (m : Nat) (state : Atom) :
        evaluate file i ((acc,state) :: (k,number m) :: env) body =
          evaluate file i ((mark (depth+1),state) :: (mark depth,number m) :: env') body' :=
      evaluate_expand rows (depth+2) _ body three names ((same.bind k _).bind acc _)
    simp only [Values.push_list,under]
  · rename_i tag xs _
    split at ok
    · contradiction
    · rename_i plain
      obtain ⟨one,two⟩ := not_or.mp plain
      obtain ⟨ys,each,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      rw [evaluate_node two one,evaluate_node two one,
        mapM_expanded each fun x mem y eq => evaluate_expand rows depth bound x eq names same]
  · rename_i n body
    obtain ⟨body',inner,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    simp only [evaluate]
    simp only [Values.checking_list,Values.index_list,Values.push_list,↓reduceIte]
    rw [evaluate_expand rows (depth+1) _ body inner names (same.bind n _)]
    rfl
  all_goals contradiction
termination_by (rows.length,sizeOf v)

namespace Closure

def expansion (c : Closure) : Option Value := expand c.before 0 [] c.value

/-- The value of a closure is that of its expansion, once the
definitions before it have values. -/
theorem read_expansion {c : Closure} {w : Value} (ok : c.expansion = some w) {file : String}
    {i : Nat} {defined : Scope} (names : scope file i c.before = .ok defined) :
    c.read file i = evaluate file i ([] : Scope) w := by
  rw [read,names]
  exact evaluate_expand c.before 0 [] c.value ok names (.none ..)

def steady (c : Closure) : Bool := FamilyReading.steady (fixed c.before) c.value

/-- A closure keeps only the definitions that its value uses. An
indexed definition that is never mentioned contributes no premise to
reading the next question. -/
def captured (c : Closure) : Closure := ⟨capture c.before (inputs c.value),c.value⟩

theorem captured_read {c : Closure} {file : String} {i : Nat} {a : Atom}
    (ok : c.read file i = .ok a) : c.captured.read file i = .ok a := by
  obtain ⟨env,here,value⟩ := bind_ok ok
  obtain ⟨small,kept,same⟩ := scope_capture _ (inputs c.value) here
  have eq : evaluate file i env c.value = evaluate file i small c.value := by
    apply evaluate_inputs
    rintro (n|_) mem
    · exact same n mem
    · rfl
  change (scope file i (capture c.before (inputs c.value)) >>= fun e =>
    evaluate file i e c.value) = .ok a
  rw [kept]
  exact eq.symm.trans value

theorem captured_steady {c : Closure} (ok : c.steady) :
    settled c.captured.before ∧ c.captured.steady := by
  obtain ⟨no,fixedNames⟩ := steady_iff.mp ok
  obtain ⟨kept,still⟩ := settled_capture _ _ fixedNames
  exact ⟨kept,steady_iff.mpr ⟨no,still⟩⟩

/-- Availability as well as value is independent of the sample index.
This is stronger than comparing two already successful readings. -/
theorem captured_index {c : Closure} (ok : c.steady) (file : String) (i j : Nat) :
    c.captured.read file i = c.captured.read file j := by
  obtain ⟨env,fixedNames⟩ := captured_steady ok
  unfold read
  rw [scope_settled (file := file) (i := i) (j := j) _ env]
  exact congrArg (fun f => scope file j c.captured.before >>= f)
    (funext fun _ => evaluate_steady c.captured.value (fun _ _ => rfl) fixedNames)

#print axioms captured_read
#print axioms captured_index

/-- The first index determines a value without an index. -/
theorem steady_read {c : Closure} (ok : c.steady) {file : String} {i j : Nat} {a b : Atom}
    (left : c.read file i = .ok a) (right : c.read file j = .ok b) : a = b := by
  obtain ⟨env,first,one⟩ := bind_ok left
  obtain ⟨env',second,two⟩ := bind_ok right
  have eq := evaluate_steady (file := file) (i := i) (j := j) c.value (scope_fixed _ first second) ok
  rw [one,two] at eq
  exact Except.ok.inj eq

/-- The records whose fields are kept as they are written. -/
def records := ["diagram","fragment","stages","arrows","arrow","to","indices","generated",
  "refinements","representatives","presented","equations","branches","via"]

def fields (tag : String) (c : Closure) : Option (List Closure) :=
  match resolve c.before c.value with
  | (rows,.node t xs) => if t = tag then some (xs.map (Closure.mk rows)) else none
  | _ => none

private theorem build_record {tag : String} (plain : tag ∈ records) (file : String)
    (args : List Atom) : build file tag args = .ok (.expression (.symbol tag :: args)) := by
  simp only [records,List.mem_cons,List.not_mem_nil,or_false] at plain
  rcases plain with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [build,constructors] <;> rfl

private theorem evaluate_record {tag : String} (plain : tag ∈ records) (file : String) (i : Nat)
    (env : Scope) (xs : List Value) : evaluate file i env (.node tag xs) =
      (xs.mapM (evaluate file i env)).map fun as => .expression (.symbol tag :: as) := by
  have one : tag ≠ "select" := by rintro rfl; simp [records] at plain
  have two : tag ≠ "iter" := by rintro rfl; simp [records] at plain
  rw [evaluate_node one two]
  simp only [build_record plain]
  cases xs.mapM (evaluate file i env) <;> rfl

/-- The fields of a record are read in the scope of the record. -/
theorem fields_read {tag : String} (plain : tag ∈ records) {c : Closure} {cs : List Closure}
    (ok : c.fields tag = some cs) {file : String} {i : Nat} {a : Atom}
    (read : c.read file i = .ok a) :
    ∃ as, cs.mapM (·.read file i) = .ok as ∧ a = .expression (.symbol tag :: as) := by
  obtain ⟨env,first,value⟩ := bind_ok read
  obtain ⟨env',here,same⟩ := resolve_read (v := c.value) first
  unfold fields at ok
  split at ok
  · rename_i rows t xs eq
    split at ok
    · subst t
      cases Option.some.inj ok
      rw [eq] at here same
      rw [value,evaluate_record plain] at same
      have each : (xs.map (Closure.mk rows)).mapM (·.read file i) =
          xs.mapM (evaluate file i env') := by
        rw [List.mapM_map]
        refine mapM_congr fun x _ => ?_
        change (scope file i rows >>= fun env => evaluate file i env x) = _
        rw [here]
        rfl
      rw [each]
      cases h : xs.mapM (evaluate file i env') with
      | error m =>
        rw [h] at same
        contradiction
      | ok as =>
        rw [h] at same
        exact ⟨as,rfl,Except.ok.inj same⟩
    · contradiction
  · contradiction

end Closure

/-! ### Questions by name -/

/-- The listing and the question of one name, with the rows before them. -/
def locate (request : String) : List Row → List Row → Option (Closure × Closure)
  | _,[] => none
  | before,.ask n l q :: rest =>
    if n = request then some (⟨before,l⟩,⟨before,q⟩)
    else locate request (.ask n l q :: before) rest
  | before,.define x v :: rest => locate request (.define x v :: before) rest

/-- All questions in the order of the rows, at one index. -/
def inquiries (file : String) (i : Nat) : Scope → List Row → Decode (List Inquiry)
  | _,[] => .ok []
  | env,.define x v :: rest => do inquiries file i ((x,← evaluate file i env v) :: env) rest
  | env,.ask n l q :: rest => do
    let a ← evaluate file i env l
    let b ← evaluate file i env q
    return ⟨n,a,b⟩ :: (← inquiries file i env rest)

theorem queries_inquiries (file : String) (i : Nat) (d : Declaration) :
    queries file i d = inquiries file i [] d.rows := by
  have step (rows : List Row) (env : Scope) (qs : Array Inquiry) :
      (do
        let s ← forIn rows ((env,qs) : Scope × Array Inquiry) fun row s => do
          match row with
          | .define n v => do
            let a ← evaluate file i s.1 v
            pure (ForInStep.yield ((n,a) :: s.1,s.2))
          | .ask n l q => do
            let a ← evaluate file i s.1 l
            let b ← evaluate file i s.1 q
            pure (ForInStep.yield (s.1,s.2.push (Inquiry.mk n a b)))
        pure s.2.toList : Decode (List Inquiry)) =
      (inquiries file i env rows).map (qs.toList ++ ·) := by
    induction rows generalizing env qs with
    | nil => simp [inquiries,Except.map,bind,Except.bind,pure,Except.pure]
    | cons row rest ih =>
      cases row with
      | define n v =>
        simp only [List.forIn_cons,inquiries,bind_assoc]
        cases evaluate file i env v with
        | error m => rfl
        | ok a => exact ih _ _
      | ask n l q =>
        simp only [List.forIn_cons,inquiries,bind_assoc]
        cases evaluate file i env l with
        | error m => rfl
        | ok a =>
          cases evaluate file i env q with
          | error m => rfl
          | ok b =>
            refine (ih _ _).trans ?_
            change _ = Except.map _ (inquiries file i env rest >>= fun more => pure (⟨n,a,b⟩ :: more))
            cases inquiries file i env rest with
            | error m => rfl
            | ok more => simp [Except.map,bind,Except.bind,pure,Except.pure]
  refine (step d.rows [] #[]).trans ?_
  cases inquiries file i [] d.rows <;> simp [Except.map]

theorem locate_read {file request : String} {i : Nat} {before rest : List Row} {env : Scope}
    {l q : Closure} {all : List Inquiry} (here : scope file i before = .ok env)
    (read : inquiries file i env rest = .ok all) (found : locate request before rest = some (l,q)) :
    ∃ a b, l.read file i = .ok a ∧ q.read file i = .ok b ∧
      (all.filter (·.name == request)).head? = some ⟨request,a,b⟩ := by
  induction rest generalizing before env all with
  | nil => contradiction
  | cons row rest ih =>
    cases row with
    | define x v =>
      obtain ⟨a,value,more⟩ := bind_ok read
      refine ih (before := .define x v :: before) (env := (x,a) :: env) ?_ more found
      simp only [scope,here,bind,Except.bind,value]
      rfl
    | ask n first second =>
      obtain ⟨a,one,more⟩ := bind_ok read
      obtain ⟨b,two,more⟩ := bind_ok more
      obtain ⟨others,tail,last⟩ := bind_ok more
      cases Except.ok.inj last
      rw [locate] at found
      split at found
      · subst n
        cases Option.some.inj found
        refine ⟨a,b,?_,?_,by simp⟩
        · change (scope file i before >>= fun env => evaluate file i env first) = _
          rw [here]
          exact one
        · change (scope file i before >>= fun env => evaluate file i env second) = _
          rw [here]
          exact two
      · rename_i other
        have no : (n == request) = false := beq_false_of_ne other
        simp only [List.filter_cons,no,Bool.false_eq_true,ite_false]
        exact ih (before := .ask n first second :: before) here tail found

/-! ### The parts of a listing -/

namespace Closure

/-- Follow the name of a value once and for all. The value can then be
read at an index at which a later definition fails. -/
def resolved (c : Closure) : Closure := ⟨(resolve c.before c.value).1,(resolve c.before c.value).2⟩

theorem resolved_read {c : Closure} {file : String} {i : Nat} {a : Atom}
    (read : c.read file i = .ok a) : c.resolved.read file i = .ok a := by
  obtain ⟨env,first,value⟩ := bind_ok read
  obtain ⟨env',here,same⟩ := resolve_read (v := c.value) first
  change (scope file i (resolve c.before c.value).1 >>= fun env => evaluate file i env _) = _
  rw [here]
  exact same.symm.trans value

/-- The fields in the order in which they are written, read again as one
record. -/
theorem record_read {tag : String} (plain : tag ∈ records) {c : Closure} {cs : List Closure}
    (ok : c.fields tag = some cs) {file : String} {i : Nat} {a : Atom}
    (read : c.read file i = .ok a) :
    (do return .expression (.symbol tag :: (← cs.mapM (·.read file i))) : Decode Atom) = .ok a := by
  obtain ⟨as,each,rfl⟩ := fields_read plain ok read
  rw [each]
  rfl

/-- An empty list of equations adds nothing to a listing of arrows. -/
def bare (c : Closure) : Closure :=
  match c.fields "presented" with
  | some [arrows,laws] => match laws.fields "equations" with
    | some [] => arrows.resolved
    | _ => c.resolved
  | _ => c.resolved

theorem bare_read {c : Closure} {file : String} {i : Nat} {a : Atom} (read : c.read file i = .ok a) :
    ∃ b, c.bare.read file i = .ok b ∧
      (a = b ∨ a = .expression [.symbol "presented",b,.expression [.symbol "equations"]]) := by
  unfold bare
  split
  · rename_i arrows laws parts
    obtain ⟨as,each,rfl⟩ := fields_read (by simp [records]) parts read
    obtain _ | ⟨one,_ | ⟨two,_ | _⟩⟩ := mapM_success_forall₂ _ _ _ each
    split
    · rename_i none
      obtain ⟨es,no,rfl⟩ := fields_read (by simp [records]) none two
      cases Except.ok.inj no
      exact ⟨_,resolved_read one,.inr rfl⟩
    · exact ⟨_,resolved_read read,.inl rfl⟩
  · exact ⟨a,resolved_read read,.inl rfl⟩

end Closure

/-- The receiving diagram of a question. A fragment names the arrows that
every cone has to include. A diagram includes all of its arrows. -/
inductive Target
  | fragment (stages arrows indices : Closure)
  | diagram (stages arrows : Closure)

namespace Target

def of (c : Closure) : Option Target :=
  match c.fields "fragment" with
  | some [vs,arrows,ns] => some (.fragment vs arrows ns)
  | _ => match c.fields "diagram" with
    | some [vs,arrows] => some (.diagram vs arrows)
    | _ => none

def read (file : String) (i : Nat) : Target → Decode Atom
  | .fragment vs arrows ns => do
    return .expression (.symbol "fragment" :: (← [vs,arrows,ns].mapM (·.read file i)))
  | .diagram vs arrows => do
    return .expression (.symbol "diagram" :: (← [vs,arrows].mapM (·.read file i)))

theorem of_read {c : Closure} {t : Target} (ok : of c = some t) {file : String} {i : Nat}
    {a : Atom} (read : c.read file i = .ok a) : t.read file i = .ok a := by
  unfold of at ok
  split at ok
  · cases Option.some.inj ok
    exact Closure.record_read (by simp [Closure.records]) (by assumption) read
  · split at ok
    · cases Option.some.inj ok
      exact Closure.record_read (by simp [Closure.records]) (by assumption) read
    · contradiction

def arrows : Target → Closure
  | .fragment _ arrows _ | .diagram _ arrows => arrows

/-- Everything but the arrows of a fragment has to be written once. -/
def ready (file : String) : Target → Bool
  | .fragment vs _ ns => vs.ready file && ns.ready file
  | .diagram vs arrows => vs.ready file && arrows.ready file

end Target

/-- The listing of a question. If its own stages are all that it needs,
only the arrows are written. Otherwise it has a diagram of its own and a
supply of representatives. -/
inductive Form
  | generated (arrows : Closure)
  | refinements (into : Target)
  | representatives (stages arrows supply : Closure) (into : Target)

namespace Form

def of (c : Closure) : Option Form :=
  match c.fields "generated" with
  | some [arrows] => some (.generated arrows)
  | _ => match c.fields "refinements" with
    | some [t] => (Target.of t).map .refinements
    | _ => match c.fields "representatives" with
      | some [origin,supply,t] => match origin.fields "diagram" with
        | some [vs,es] => (Target.of t).map (.representatives vs es supply)
        | _ => none
      | _ => none

def read (file : String) (i : Nat) : Form → Decode Atom
  | .generated arrows => do
    return .expression (.symbol "generated" :: (← [arrows].mapM (·.read file i)))
  | .refinements t => do return .expression [.symbol "refinements",← t.read file i]
  | .representatives vs es supply t => do
    let origin := Atom.expression (.symbol "diagram" :: (← [vs,es].mapM (·.read file i)))
    return .expression [.symbol "representatives",origin,← supply.read file i,← t.read file i]

/-- The parts are those of the written listing, at every index at which
the listing can be read. -/
theorem of_read {c : Closure} {f : Form} (ok : of c = some f) {file : String} {i : Nat}
    {a : Atom} (read : c.read file i = .ok a) : f.read file i = .ok a := by
  unfold of at ok
  split at ok
  · cases Option.some.inj ok
    exact Closure.record_read (by simp [Closure.records]) (by assumption) read
  · split at ok
    · rename_i t parts
      obtain ⟨u,into,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨as,each,rfl⟩ := Closure.fields_read (by simp [Closure.records]) parts read
      obtain _ | ⟨one,_ | _⟩ := mapM_success_forall₂ _ _ _ each
      rw [Form.read,Target.of_read into one]
      rfl
    · split at ok
      · rename_i origin supply t parts
        split at ok
        · rename_i vs es source
          obtain ⟨u,into,rfl⟩ := Option.map_eq_some_iff.mp ok
          obtain ⟨as,each,rfl⟩ := Closure.fields_read (by simp [Closure.records]) parts read
          obtain _ | ⟨one,_ | ⟨two,_ | ⟨three,_ | _⟩⟩⟩ := mapM_success_forall₂ _ _ _ each
          obtain ⟨os,ends,rfl⟩ := Closure.fields_read (by simp [Closure.records]) source one
          simp only [Form.read,ends,two,Target.of_read into three]
          rfl
        · contradiction
      · contradiction

/-- The arrows of the receiving diagram. -/
def arrows : Form → Closure
  | .generated arrows => arrows.bare.captured
  | .refinements t | .representatives _ _ _ t => t.arrows.bare.captured

/-- Only the arrows and the representatives can depend on the index. -/
def ready (file : String) : Form → Bool
  | .generated _ => true
  | .refinements t => t.ready file
  | .representatives vs es _ t => vs.ready file && es.ready file && t.ready file

/-- A presentation keeps the listing of arrows and gives equations
between words in their original positions. -/
def entries : Atom → Atom × Atom
  | .expression [.symbol "presented",rows,laws] => (rows,laws)
  | rows => (rows,.expression [.symbol "equations"])

/-- The arrow that a listing has at an index. -/
def rowAt (i : Nat) (a : Atom) : Decode Atom :=
  match a with
  | .expression [.symbol "offered",_,edge] => .ok edge
  | .expression (.symbol "arrows" :: rows) => match rows[i]? with
    | some edge => .ok edge
    | none => .error "no arrow at this index"
  | _ => .error "expected a listing of arrows"

def arrowAt (i : Nat) (a : Atom) : Decode Atom := rowAt i (entries a).1

/-- The representatives offered at an index. Without a supply, every
stage stands for itself. -/
def supply (f : Form) (file : String) (i : Nat) : Decode Atom :=
  match f with
  | .representatives _ _ supply _ => supply.sample file i
  | _ => .ok (.expression [.symbol "via"])

end Form

/-- The family of this name in a parsed file. -/
def declared (r : ModuleGrammar.Reader) (lookup : String → Option Document)
    (file family : String) : Decode Declaration := do
  let some doc := lookup file | throw s!"missing source for {file}"
  let some trees := r.fileTrees doc.input doc.parse | throw s!"invalid parse of {file}"
  selectDeclaration file family trees.main

/-- Locate a declaration once. Its two lexical environments suffice
both for fixed maps and for unbounded presentations. -/
structure Located (r : ModuleGrammar.Reader) (lookup : String → Option Document)
    (file family request : String) where
  declaration : Declaration
  declared : FamilyReading.declared r lookup file family = .ok declaration
  listing : Closure
  question : Closure
  located : locate request [] declaration.rows = some (listing,question)

namespace Located

variable {r : ModuleGrammar.Reader} {lookup : String → Option Document}
  {file family request : String}

def find (r : ModuleGrammar.Reader) (lookup : String → Option Document)
    (file family request : String) : Decode (Located r lookup file family request) :=
  match h : FamilyReading.declared r lookup file family with
  | .error m => .error m
  | .ok d => match here : locate request [] d.rows with
    | none => .error s!"no question {request}"
    | some (l,q) => .ok ⟨d,h,l,q,here⟩

/-- At every index the parts are those of the question that the family
has there under this name. -/
theorem written (p : Located r lookup file family request) {i : Nat} {x : Inquiry}
    (read : FamilyInterpretation.named r lookup file family request i = .ok x) :
    p.listing.read file i = .ok x.listing ∧ p.question.read file i = .ok x.question := by
  obtain ⟨doc,trees,all,known,parsed,here,only⟩ :=
    FamilyInterpretation.named_iff_source.mp read
  obtain ⟨d,families,rest⟩ := bind_ok here
  have same := p.declared
  simp only [FamilyReading.declared,known,parsed,families] at same
  cases Except.ok.inj same
  change queries file i p.declaration = .ok all at rest
  rw [queries_inquiries] at rest
  obtain ⟨a,b,left,right,first⟩ := locate_read (before := []) rfl rest p.located
  rw [only] at first
  cases Option.some.inj first
  exact ⟨left,right⟩

/-- Independently sampled declarations agree with a simultaneous
reading whenever all definitions have values at that index. -/
theorem sampled (p : Located r lookup file family request) {i : Nat} {x : Inquiry}
    (read : FamilyInterpretation.named r lookup file family request i = .ok x) :
    p.listing.sample file i = .ok x.listing ∧ p.question.sample file i = .ok x.question :=
  ⟨Closure.sample_of_read (p.written read).1,Closure.sample_of_read (p.written read).2⟩

/-- Inspect one of the written questions. A different supplier, even
one with no sample at all, need not have a value at this index. -/
def inquiryAt (p : Located r lookup file family request) (i : Nat) : Decode Inquiry := do
  return ⟨request,← p.listing.sample file i,← p.question.sample file i⟩

theorem inquiryAt_agrees (p : Located r lookup file family request) {i : Nat} {x : Inquiry}
    (read : FamilyInterpretation.named r lookup file family request i = .ok x) :
    p.inquiryAt i = .ok x := by
  obtain ⟨l,q⟩ := p.sampled read
  obtain ⟨_,_,all,_,_,_,only⟩ := FamilyInterpretation.named_iff_source.mp read
  have found : x ∈ all.filter (·.name == request) := by simp [only]
  have name := eq_of_beq (List.mem_filter.mp found).2
  rw [inquiryAt,l]
  simp only [q,bind,Except.bind,pure,Except.pure,← name]

#print axioms inquiryAt_agrees

end Located

/-- A question of a family whose receiving diagram can be extracted
before any arrows or representatives are offered. -/
structure Posed (r : ModuleGrammar.Reader) (lookup : String → Option Document)
    (file family request : String) extends Located r lookup file family request where
  form : Form
  shape : Form.of listing = some form
  steady : form.ready file && question.ready file

namespace Posed

variable {r : ModuleGrammar.Reader} {lookup : String → Option Document}
  {file family request : String}

def find (r : ModuleGrammar.Reader) (lookup : String → Option Document)
    (file family request : String) : Decode (Posed r lookup file family request) := do
  let p ← Located.find r lookup file family request
  match shape : Form.of p.listing with
  | none => throw "expected a listing with a receiving diagram"
  | some f =>
    if ok : f.ready file && p.question.ready file then return ⟨p,f,shape,ok⟩
    else throw "the fixed parts of a question must be readable without sampling the index"

theorem written (p : Posed r lookup file family request) {i : Nat} {x : Inquiry}
    (read : FamilyInterpretation.named r lookup file family request i = .ok x) :
    p.form.read file i = .ok x.listing ∧ p.question.read file i = .ok x.question := by
  obtain ⟨left,right⟩ := p.toLocated.written read
  exact ⟨Form.of_read p.shape left,right⟩

end Posed

#print axioms evaluate_steady
#print axioms Closure.steady_read
#print axioms Closure.fields_read
#print axioms queries_inquiries
#print axioms locate_read
#print axioms Form.of_read
#print axioms Posed.written

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading
