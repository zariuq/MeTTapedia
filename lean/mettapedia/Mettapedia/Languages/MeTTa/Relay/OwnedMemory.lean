/-!
# Intrinsically typed memory ownership

A memory is indexed by the permissions of its cells. In the closed programs,
cell names and loans are bound variables over an arbitrary type of names.
The corresponding Relay program is `examples/relay/observations/owned_memory.metta`.
-/

namespace Mettapedia.Languages.MeTTa.Relay.OwnedMemory

/-- Cell permission state in context `G`, naming pointer `p` and optional loan `l`. -/
inductive State (Name : Type) : Type where
  | owned (p : Name)
  | lent  (p : Name) (l : Name)

/-- Membership proof selecting one specific occurrence in a list. -/
inductive Occurs {A : Type} : A → List A → Type where
  | firstAt (x : A) (xs : List A) : Occurs x (x :: xs)
  | pastOne {x : A} (z : A) {xs : List A} : Occurs x xs → Occurs x (z :: xs)

/-- One-hole context zipper replacing `x` in `G` with any `y` via `F y`. -/
inductive Slot {A : Type} : A → List A → (A → List A) → Type where
  | slot0 (x : A) (G : List A) : Slot x (x :: G) (fun y => y :: G)
  | slotS {x : A} (z : A) {G : List A} {F : A → List A} :
      Slot x G F → Slot x (z :: G) (fun y => z :: F y)

/-- One-element deletion zipper dropping `x` from `G` to yield `G'`. -/
inductive Drop {A : Type} : A → List A → List A → Type where
  | drop0 (x : A) (G : List A) : Drop x (x :: G) G
  | dropS {x : A} (z : A) {G G' : List A} :
      Drop x G G' → Drop x (z :: G) (z :: G')

/-- Empty memory carrier (matching Relay's `End` with unique inhabitant `end`). -/
inductive End : Type where
  | mk : End

theorem end_unique (e : End) : e = End.mk := by
  cases e; rfl

/-- Memory matching context `G`: a `Sigma`-telescope of `Nat` cell payloads. -/
def Mem (Name : Type) : List (State Name) → Type
  | []     => End
  | _ :: t => Nat × Mem Name t

def memRestate {Name : Type} {x y : State Name} {G : List (State Name)} {F : State Name → List (State Name)} :
    Slot x G F → Mem Name G → Mem Name (F y)
  | .slot0 _ _, m     => m
  | .slotS _ s, (v, m) => (v, memRestate s m)

def memWrite {Name : Type} {x : State Name} {G : List (State Name)} :
    Occurs x G → Nat → Mem Name G → Mem Name G
  | .firstAt _ _, v, (_, m) => (v, m)
  | .pastOne _ p, v, (w, m) => (w, memWrite p v m)

def memDrop {Name : Type} {x : State Name} {G G' : List (State Name)} :
    Drop x G G' → Mem Name G → Mem Name G'
  | .drop0 _ _, (_, m) => m
  | .dropS _ d, (w, m) => (w, memDrop d m)

/-- Intrinsically typed ownership programs from context `G` to `H`.
    `H` is bound outside `new`/`lend`, so local cells and loans cannot escape. -/
inductive Prog (Name : Type) : List (State Name) → List (State Name) → Type where
  | done  {G : List (State Name)} : Prog Name G G
  | new   {G H : List (State Name)} (v : Nat)
      (k : (p : Name) → Prog Name (State.owned p :: G) H) : Prog Name G H
  | lend  {G H : List (State Name)} {F : State Name → List (State Name)} (p : Name)
      (s : Slot (State.owned p) G F)
      (k : (l : Name) → Prog Name (F (State.lent p l)) H) : Prog Name G H
  | back  {G H : List (State Name)} {F : State Name → List (State Name)} (p l : Name)
      (s : Slot (State.lent p l) G F)
      (k : Prog Name (F (State.owned p)) H) : Prog Name G H
  | write {G H : List (State Name)} (p : Name)
      (pos : Occurs (State.owned p) G) (v : Nat)
      (k : Prog Name G H) : Prog Name G H
  | free  {G G' H : List (State Name)} (p : Name)
      (d : Drop (State.owned p) G G')
      (k : Prog Name G' H) : Prog Name G H

/-- 2. Total evaluator by structural induction on `Prog`. -/
def exec {Name : Type} (tick : Name) : ∀ {G H : List (State Name)}, Prog Name G H → Mem Name G → Mem Name H
  | _, _, .done,           m => m
  | _, _, .new v k,        m => exec tick (k tick) (v, m)
  | _, _, .lend _ s k,     m => exec tick (k tick) (memRestate s m)
  | _, _, .back _ _ s k,   m => exec tick k (memRestate s m)
  | _, _, .write _ pos v k, m => exec tick k (memWrite pos v m)
  | _, _, .free _ d k,     m => exec tick k (memDrop d m)

/-- Closed leak-free specialization: `Prog G [] → Mem G → Mem []`. -/
def execClosed {Name : Type} (tick : Name) {G : List (State Name)}
    (p : Prog Name G []) (m : Mem Name G) : Mem Name [] :=
  exec tick p m

/-- 3. Small-step operational semantics on `(program, memory)` configurations. -/
inductive Cfg (Name : Type) (H : List (State Name)) : Type where
  | cfg {G : List (State Name)} (p : Prog Name G H) (m : Mem Name G) : Cfg Name H

inductive Step (Name : Type) (H : List (State Name)) (tick : Name) :
    Cfg Name H → Cfg Name H → Type where
  | stepNew {G : List (State Name)} (v : Nat)
      (k : (p : Name) → Prog Name (State.owned p :: G) H) (m : Mem Name G) :
      Step Name H tick (.cfg (.new v k) m) (.cfg (k tick) (v, m))
  | stepLend {G : List (State Name)} {F : State Name → List (State Name)} (p : Name)
      (s : Slot (State.owned p) G F)
      (k : (l : Name) → Prog Name (F (State.lent p l)) H) (m : Mem Name G) :
      Step Name H tick (.cfg (.lend p s k) m) (.cfg (k tick) (memRestate s m))
  | stepBack {G : List (State Name)} {F : State Name → List (State Name)} (p l : Name)
      (s : Slot (State.lent p l) G F)
      (k : Prog Name (F (State.owned p)) H) (m : Mem Name G) :
      Step Name H tick (.cfg (.back p l s k) m) (.cfg k (memRestate s m))
  | stepWrite {G : List (State Name)} (p : Name)
      (pos : Occurs (State.owned p) G) (v : Nat)
      (k : Prog Name G H) (m : Mem Name G) :
      Step Name H tick (.cfg (.write p pos v k) m) (.cfg k (memWrite pos v m))
  | stepFree {G G' : List (State Name)} (p : Name)
      (d : Drop (State.owned p) G G')
      (k : Prog Name G' H) (m : Mem Name G) :
      Step Name H tick (.cfg (.free p d k) m) (.cfg k (memDrop d m))

inductive Star (Name : Type) (H : List (State Name)) (tick : Name) :
    Cfg Name H → Cfg Name H → Type where
  | refl (c : Cfg Name H) : Star Name H tick c c
  | step {a b c : Cfg Name H} : Step Name H tick a b → Star Name H tick b c → Star Name H tick a c

def Progress (Name : Type) (H : List (State Name)) (tick : Name) (c : Cfg Name H) : Type :=
  Sum (PSigma fun (m : Mem Name H) => c = .cfg .done m)
      (Sigma fun (next : Cfg Name H) => Step Name H tick c next)

def reachesDone {Name : Type} (tick : Name) :
    ∀ {G H : List (State Name)} (p : Prog Name G H) (m : Mem Name G),
      Star Name H tick (.cfg p m) (.cfg .done (exec tick p m))
  | _, _, .done,            _m => .refl _
  | _, _, .new v k,        m => .step (.stepNew v k m) (reachesDone tick (k tick) (v, m))
  | _, _, .lend p s k,     m => .step (.stepLend p s k m) (reachesDone tick (k tick) (memRestate s m))
  | _, _, .back p l s k,   m => .step (.stepBack p l s k m) (reachesDone tick k (memRestate s m))
  | _, _, .write p pos v k, m => .step (.stepWrite p pos v k m) (reachesDone tick k (memWrite pos v m))
  | _, _, .free p d k,     m => .step (.stepFree p d k m) (reachesDone tick k (memDrop d m))

def reachesEmpty {Name : Type} (tick : Name) {G : List (State Name)}
    (p : Prog Name G []) (m : Mem Name G) :
    Star Name [] tick (.cfg p m) (.cfg .done End.mk) :=
  end_unique (exec tick p m) ▸ reachesDone tick p m

def progress {Name : Type} (tick : Name) {H : List (State Name)} :
    (c : Cfg Name H) → Progress Name H tick c
  | .cfg .done m           => .inl ⟨m, rfl⟩
  | .cfg (.new v k) m      => .inr ⟨_, .stepNew v k m⟩
  | .cfg (.lend p s k) m   => .inr ⟨_, .stepLend p s k m⟩
  | .cfg (.back p l s k) m => .inr ⟨_, .stepBack p l s k m⟩
  | .cfg (.write p pos v k) m => .inr ⟨_, .stepWrite p pos v k m⟩
  | .cfg (.free p d k) m   => .inr ⟨_, .stepFree p d k m⟩

def noReachableStuck {Name : Type} (tick : Name) {H : List (State Name)}
    {c1 c2 : Cfg Name H} (_ : Star Name H tick c1 c2) : Progress Name H tick c2 :=
  progress tick c2

/-- 4. Frame and separate-memory commutativity. -/
def mappend {Name : Type} : ∀ {A B : List (State Name)}, Mem Name A → Mem Name B → Mem Name (A ++ B)
  | [],     _, _,      m2 => m2
  | _ :: _, _, (v, m1), m2 => (v, mappend m1 m2)

def msplit {Name : Type} : ∀ {A B : List (State Name)}, Mem Name (A ++ B) → Mem Name A × Mem Name B
  | [],     _, m      => (End.mk, m)
  | _ :: _, _, (v, m) => let (m1, m2) := msplit m; ((v, m1), m2)

theorem msplit_mappend {Name : Type} :
    ∀ {A B : List (State Name)} (m1 : Mem Name A) (m2 : Mem Name B),
      msplit (mappend m1 m2) = (m1, m2)
  | [],     _, m1,      _m2 => by cases m1; rfl
  | _ :: _, _, (v, m1), m2  => by
      change (let (a, b) := msplit (mappend m1 m2); ((v, a), b)) = ((v, m1), m2)
      rw [msplit_mappend m1 m2]

def mswap {Name : Type} {A B : List (State Name)} (m : Mem Name (A ++ B)) : Mem Name (B ++ A) :=
  let (m1, m2) := msplit m
  mappend m2 m1

theorem mswap_mappend {Name : Type} {A B : List (State Name)} (m1 : Mem Name A) (m2 : Mem Name B) :
    mswap (mappend m1 m2) = mappend m2 m1 := by
  unfold mswap
  rw [msplit_mappend]

def slotRight {A : Type} (D : List A) :
    ∀ {x : A} {G : List A} {F : A → List A}, Slot x G F → Slot x (G ++ D) (fun y => F y ++ D)
  | _, _, _, .slot0 x tail => .slot0 x (tail ++ D)
  | _, _, _, .slotS z s    => .slotS z (slotRight D s)

def occursRight {A : Type} (D : List A) :
    ∀ {x : A} {G : List A}, Occurs x G → Occurs x (G ++ D)
  | _, _, .firstAt x tail => .firstAt x (tail ++ D)
  | _, _, .pastOne z p    => .pastOne z (occursRight D p)

def dropRight {A : Type} (D : List A) :
    ∀ {x : A} {G G' : List A}, Drop x G G' → Drop x (G ++ D) (G' ++ D)
  | _, _, _, .drop0 x tail => .drop0 x (tail ++ D)
  | _, _, _, .dropS z d    => .dropS z (dropRight D d)

theorem memRestate_append {Name : Type} {y : State Name} (D : List (State Name)) :
    ∀ {x : State Name} {G : List (State Name)} {F : State Name → List (State Name)}
      (s : Slot x G F) (m1 : Mem Name G) (m2 : Mem Name D),
      memRestate (y := y) (slotRight D s) (mappend m1 m2) = mappend (memRestate (y := y) s m1) m2
  | _, _, _, .slot0 _ _, (_, _),  _  => rfl
  | _, _, _, .slotS _ s, (v, m1), m2 => congrArg (v, ·) (memRestate_append D s m1 m2)

theorem memWrite_append {Name : Type} (D : List (State Name)) :
    ∀ {x : State Name} {G : List (State Name)}
      (pos : Occurs x G) (v : Nat) (m1 : Mem Name G) (m2 : Mem Name D),
      memWrite (occursRight D pos) v (mappend m1 m2) = mappend (memWrite pos v m1) m2
  | _, _, .firstAt _ _, _, (_, _),  _  => rfl
  | _, _, .pastOne _ p, v, (w, m1), m2 => congrArg (w, ·) (memWrite_append D p v m1 m2)

theorem memDrop_append {Name : Type} (D : List (State Name)) :
    ∀ {x : State Name} {G G' : List (State Name)}
      (d : Drop x G G') (m1 : Mem Name G) (m2 : Mem Name D),
      memDrop (dropRight D d) (mappend m1 m2) = mappend (memDrop d m1) m2
  | _, _, _, .drop0 _ _, (_, _),  _  => rfl
  | _, _, _, .dropS _ d, (w, m1), m2 => congrArg (w, ·) (memDrop_append D d m1 m2)

def frameR {Name : Type} (D : List (State Name)) :
    ∀ {G H : List (State Name)}, Prog Name G H → Prog Name (G ++ D) (H ++ D)
  | _, _, .done           => .done
  | _, _, .new v k        => .new v (fun p => frameR D (k p))
  | _, _, .lend p s k     => .lend p (slotRight D s) (fun l => frameR D (k l))
  | _, _, .back p l s k   => .back p l (slotRight D s) (frameR D k)
  | _, _, .write p pos v k => .write p (occursRight D pos) v (frameR D k)
  | _, _, .free p d k     => .free p (dropRight D d) (frameR D k)

theorem frameR_sound {Name : Type} (tick : Name) (D : List (State Name)) :
    ∀ {G H : List (State Name)} (p : Prog Name G H) (m1 : Mem Name G) (m2 : Mem Name D),
      exec tick (frameR D p) (mappend m1 m2) = mappend (exec tick p m1) m2
  | _, _, .done,           _,  _  => rfl
  | _, _, .new v k,        m1, m2 => frameR_sound tick D (k tick) (v, m1) m2
  | _, _, .lend _ s k,     m1, m2 => by
      change exec tick (frameR D (k tick)) (memRestate (slotRight D s) (mappend m1 m2)) = _
      rw [memRestate_append]; exact frameR_sound tick D (k tick) (memRestate s m1) m2
  | _, _, .back _ _ s k,   m1, m2 => by
      change exec tick (frameR D k) (memRestate (slotRight D s) (mappend m1 m2)) = _
      rw [memRestate_append]; exact frameR_sound tick D k (memRestate s m1) m2
  | _, _, .write _ pos v k, m1, m2 => by
      change exec tick (frameR D k) (memWrite (occursRight D pos) v (mappend m1 m2)) = _
      rw [memWrite_append]; exact frameR_sound tick D k (memWrite pos v m1) m2
  | _, _, .free _ d k,     m1, m2 => by
      change exec tick (frameR D k) (memDrop (dropRight D d) (mappend m1 m2)) = _
      rw [memDrop_append]; exact frameR_sound tick D k (memDrop d m1) m2

def runLeft {Name : Type} (tick : Name) {G1 H1 D : List (State Name)}
    (p : Prog Name G1 H1) (m : Mem Name (G1 ++ D)) : Mem Name (H1 ++ D) :=
  exec tick (frameR D p) m

def runRight {Name : Type} (tick : Name) {D G2 H2 : List (State Name)}
    (q : Prog Name G2 H2) (m : Mem Name (D ++ G2)) : Mem Name (D ++ H2) :=
  mswap (exec tick (frameR D q) (mswap m))

theorem runRight_sound {Name : Type} (tick : Name) {D G2 H2 : List (State Name)}
    (q : Prog Name G2 H2) (m1 : Mem Name D) (m2 : Mem Name G2) :
    runRight tick q (mappend m1 m2) = mappend m1 (exec tick q m2) := by
  unfold runRight
  rw [mswap_mappend, frameR_sound, mswap_mappend]

theorem separate_commute {Name : Type} (tick : Name) {G1 H1 G2 H2 : List (State Name)}
    (p : Prog Name G1 H1) (q : Prog Name G2 H2) (m1 : Mem Name G1) (m2 : Mem Name G2) :
    runRight tick q (runLeft tick p (mappend m1 m2)) =
    runLeft tick p (runRight tick q (mappend m1 m2)) := by
  unfold runLeft
  rw [frameR_sound, runRight_sound, runRight_sound, frameR_sound]

/-- Concrete polymorphic programs matching Relay `owned_memory.metta`. -/
def progRight : (Name : Type) → Prog Name [] [] := fun _ =>
  .new 0 fun p =>
    .lend p (.slot0 _ _) fun l =>
      .back p l (.slot0 _ _)
        (.write p (.firstAt _ _) 2
          (.free p (.drop0 _ _) .done))

def progLeftMut : (Name : Type) → (p : Name) → Prog Name [.owned p] [.owned p] := fun _ p =>
  .write p (.firstAt _ _) 3
    (.new 0 fun q =>
      .free q (.drop0 _ _) .done)

def progRightMut : (Name : Type) → (q : Name) → Prog Name [.owned q] [.owned q] := fun _ q =>
  .lend q (.slot0 _ _) fun l =>
    .back q l (.slot0 _ _)
      (.write q (.firstAt _ _) 5 .done)

-- Check ill-typed expressions without adding failed definitions to the environment.
-- Freeing a cell while it is lent.
/-- error: Application type mismatch -/
#guard_msgs (error, drop info, substring := true) in
#check (show (Name : Type) → Prog Name [] [] from fun _ =>
  .new 0 fun p =>
    .lend p (.slot0 _ _) fun _ =>
      .free p (.drop0 _ _) .done)

-- Writing before returning the loan.
/-- error: Application type mismatch -/
#guard_msgs (error, drop info, substring := true) in
#check (show (Name : Type) → Prog Name [] [] from fun _ =>
  .new 0 fun p =>
    .lend p (.slot0 _ _) fun l =>
      .write p (.firstAt _ _) 1
        (.back p l (.slot0 _ _)
          (.free p (.drop0 _ _) .done)))

-- Failing to release the first cell.
/-- error: Application type mismatch -/
#guard_msgs (error, drop info, substring := true) in
#check (show (Name : Type) → Prog Name [] [] from fun _ =>
  .new 0 fun _ =>
    .new 1 fun q =>
      .free q (.drop0 _ _) .done)

-- Giving the first cell the second loan.
/-- error: Application type mismatch -/
#guard_msgs (error, drop info, substring := true) in
#check (show (Name : Type) → Prog Name [] [] from fun _ =>
  .new 0 fun p =>
    .new 0 fun q =>
      .lend q (.slot0 _ _) fun lq =>
        .lend p (.slotS _ (.slot0 _ _)) fun _lp =>
          .back p lq (.slotS _ (.slot0 _ _))
            (.back q lq (.slot0 _ _) (.free q (.drop0 _ _) (.free p (.drop0 _ _) .done))))

-- Shadowing the first name and trying to free the new cell twice.
/-- error: Application type mismatch -/
#guard_msgs (error, drop info, substring := true) in
#check (show (Name : Type) → Prog Name [] [] from fun _ =>
  .new 0 fun p =>
    .new 1 fun p =>
      .free p (.drop0 _ _) (.free p (.drop0 _ _) .done))

-- Execution witness: both orders agree on non-empty memory `(0, (1, end))` -> `(3, (5, end))`.
example : execClosed () (progRight Unit) End.mk = End.mk := rfl
example :
    runRight () (progRightMut Unit ())
      (runLeft () (progLeftMut Unit ()) (0, (1, End.mk))) = (3, (5, End.mk)) := rfl
example :
    runLeft () (progLeftMut Unit ())
      (runRight () (progRightMut Unit ()) (0, (1, End.mk))) = (3, (5, End.mk)) := rfl

#eval (execClosed () (progRight Unit) End.mk |> fun _ => "end",
       let (a, (b, _)) := runRight () (progRightMut Unit ())
         (runLeft () (progLeftMut Unit ()) (0, (1, End.mk)))
       (a, b),
       let (a, (b, _)) := runLeft () (progLeftMut Unit ())
         (runRight () (progRightMut Unit ()) (0, (1, End.mk)))
       (a, b))

#print axioms execClosed
#print axioms reachesEmpty
#print axioms noReachableStuck
#print axioms frameR_sound
#print axioms separate_commute

/-! ## When the name determines the occurrence -/

namespace Occurs

variable {A : Type} {G : List A}

abbrev Place (G : List A) := Σ x, Occurs x G

/-- Look up a live name by the caller's test. An unsuccessful read
returns no address. A successful read carries the actual occurrence. -/
def find (test : A → Bool) : (xs : List A) → Option (Place xs)
  | [] => none
  | y :: ys =>
    if test y then some ⟨y, .firstAt y ys⟩
    else (find test ys).map fun ⟨z, p⟩ => ⟨z, .pastOne y p⟩

private theorem noHit (test : A → Bool) (xs : List A) :
    xs.filter test = [] ↔ ∀ z, Occurs z xs → test z ≠ true := by
  induction xs with
  | nil => exact ⟨fun _ _ p => (nomatch p), fun _ => rfl⟩
  | cons y ys ih =>
    cases h : test y with
    | true =>
      constructor
      · simp [h]
      · intro all
        exact False.elim (all y (.firstAt y ys) h)
    | false =>
      simp only [List.filter_cons, h, Bool.false_eq_true, ite_false, ih]
      constructor
      · intro all z p
        cases p with
        | firstAt => simp [h]
        | pastOne _ q => exact all z q
      · exact fun all z p => all z (.pastOne y p)

private def tail {y : A} : Place (y :: G) → Option (Place G)
  | ⟨_, .firstAt ..⟩ => none
  | ⟨_, .pastOne _ p⟩ => some ⟨_, p⟩

theorem absent (test : A → Bool) (xs : List A) :
    find test xs = none ↔ xs.filter test = [] := by
  induction xs with
  | nil => simp [find]
  | cons y ys ih =>
    rw [find, List.filter_cons]
    cases h : test y with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false, ← ih]
      cases find test ys <;> simp

/-- Every matching occurrence can safely be omitted exactly when there
is at most one. Equal payloads still count separately. -/
theorem recover_iff (test : A → Bool) (xs : List A) :
    (∀ y (p : Occurs y xs), test y = true → find test xs = some ⟨y, p⟩) ↔
      (xs.filter test).length ≤ 1 := by
  induction xs with
  | nil =>
    constructor
    · simp
    · intro _ _ p
      cases p
  | cons y ys ih =>
    cases h : test y with
    | true =>
      simp only [List.filter_cons, h, ite_true, List.length_cons, Nat.succ_le_succ_iff,
        Nat.le_zero, List.length_eq_zero_iff, noHit]
      constructor
      · intro all z p hit
        have bad := congrArg (·.bind tail) (all z (.pastOne y p) hit)
        simp [find, h, tail] at bad
      · intro no z p hit
        cases p with
        | firstAt => simp [find, h]
        | pastOne _ q => exact False.elim (no z q hit)
    | false =>
      simp only [List.filter_cons, h, Bool.false_eq_true, ite_false, ← ih]
      constructor
      · intro all z p hit
        have ok := congrArg (·.bind tail) (all z (.pastOne y p) hit)
        cases f : find test ys with
        | none => simp [find, h, f, tail] at ok
        | some a =>
          obtain ⟨w, q⟩ := a
          simpa [find, h, f, tail] using ok
      · intro all z p hit
        cases p with
        | firstAt => simp [h] at hit
        | pastOne _ q => simp [find, h, all z q hit]

/-- One address supplies both the replacement and deletion witnesses. -/
def slot : ∀ {x : A} {G : List A}, Occurs x G → Σ F, Slot x G F
  | _, _, .firstAt a xs => ⟨_, .slot0 a xs⟩
  | _, _, .pastOne y p => ⟨_, .slotS y p.slot.2⟩

def drop : ∀ {x : A} {G : List A}, Occurs x G → Σ H, Drop x G H
  | _, _, .firstAt a xs => ⟨_, .drop0 a xs⟩
  | _, _, .pastOne y p => ⟨_, .dropS y p.drop.2⟩

end Occurs

variable {A : Type} {x : A} {G H : List A} {F : A → List A}

def Slot.address : ∀ {x : A} {G : List A} {F : A → List A}, Slot x G F → Occurs x G
  | _, _, _, .slot0 a xs => .firstAt a xs
  | _, _, _, .slotS y s => .pastOne y s.address

def Drop.address : ∀ {x : A} {G H : List A}, Drop x G H → Occurs x G
  | _, _, _, .drop0 a xs => .firstAt a xs
  | _, _, _, .dropS y d => .pastOne y d.address

theorem Slot.recovered (s : Slot x G F) : s.address.slot = ⟨F, s⟩ := by
  induction s with
  | slot0 => rfl
  | slotS y s ih => rw [address, Occurs.slot, ih]

theorem Drop.recovered (d : Drop x G H) : d.address.drop = ⟨H, d⟩ := by
  induction d with
  | drop0 => rfl
  | dropS y d ih => rw [address, Occurs.drop, ih]

/-- At repeated names even the result of a write can depend on the
particular witness. The same entry occurs twice in the permission list. -/
theorem repeated_write (a b v : Nat) :
    let x := State.owned ()
    memWrite (.firstAt x [x]) v (a, (b, End.mk)) =
      memWrite (.pastOne x (.firstAt x [])) v (a, (b, End.mk)) ↔ a = v ∧ b = v := by
  change (v, b, End.mk) = (a, v, End.mk) ↔ _
  rw [Prod.mk.injEq, Prod.mk.injEq]
  simp [eq_comm]

#print axioms Occurs.absent
#print axioms Occurs.recover_iff
#print axioms Slot.recovered
#print axioms Drop.recovered
#print axioms repeated_write

end Mettapedia.Languages.MeTTa.Relay.OwnedMemory
