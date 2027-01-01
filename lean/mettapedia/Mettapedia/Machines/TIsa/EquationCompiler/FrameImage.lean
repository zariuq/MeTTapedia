module

public import Mettapedia.Machines.TIsa.EquationCompiler.CheckedWords
public import Mettapedia.Machines.TIsa.RegionWordsCorrectness

/-!
# Realizing the places of a turn in region words

One lexical register realizes each active register name. Spilled names
live at word indices of a writable byte region. A bound on the region
length establishes that the word index is representable before it is
converted to a machine word.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Image

open RegionWords (Store Heap)
open SourceSyntax (Region)
open WordExecution (readNumber readNumber_writeBytes_apart readNumber_writeBytes_word)

structure Window where
  region : Region
  size : Nat

def Window.view (w : Window) : RegionWords.View := ⟨w.region,.word64⟩

abbrev index (i : Nat) := BitVec.ofNat 64 i
abbrev Values := Place → Word

structure Fits (w : Window) (h : Heap) : Prop where
  write : (h.regions w.region).mode = .readWrite
  room : w.size * 8 ≤ (h.regions w.region).length.toNat

variable {n : Nat} {w : Window} {h : Heap} {i j : Nat}

theorem Fits.address (ok : Fits w h) (bound : i < w.size) :
    h.address w.view (index i) = some ((h.regions w.region).base.toNat + i * 8) := by
  have cap := (h.regions w.region).length.isLt
  have room := ok.room
  simp only [Heap.address,Window.view,SourceSyntax.Width.bytes,index,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),ite_eq_left
      (show i*8+8 ≤ (h.regions w.region).length.toNat by omega)]

theorem Fits.get (ok : Fits w h) (bound : i < w.size) :
    h.get w.view (index i) =
      readNumber h.memory ((h.regions w.region).base.toNat + i*8) 8 := by
  rw [Heap.get,ok.address bound]
  simp [Window.view,ok.write,SourceSyntax.Width.bytes]

def save (w : Window) (h : Heap) (i : Nat) (v : Word) : Heap :=
  {h with memory := writeBytes h.memory ((h.regions w.region).base.toNat + i*8) (unpackBytes 8 v)}

theorem Fits.put (ok : Fits w h) (bound : i < w.size) (v : Word) :
    h.put w.view (index i) v = some (save w h i v) := by
  rw [Heap.put,ok.address bound]
  simp [Window.view,ok.write,SourceSyntax.Width.bytes,save]

theorem Fits.readback (ok : Fits w h) (_bound : i < w.size) (v : Word)
    (other : j < w.size) :
    (save w h i v).get w.view (index j) =
      if j = i then some v else h.get w.view (index j) := by
  have next : Fits w (save w h i v) := ⟨ok.write,ok.room⟩
  rw [next.get other,ok.get other]
  by_cases same : j = i
  · subst j
    simp only [save,↓reduceIte,readNumber_writeBytes_word]
  · rw [ite_eq_right same]
    apply readNumber_writeBytes_apart
    simp only [unpackBytes_length,save]
    omega

structure Represents (w : Window) (x : Values) (s : Store n) : Prop where
  fits : Fits w s.heap
  regs : ∀ i : Fin n, s.locals i = x (.reg i.val)
  words : ∀ i < w.size, s.heap.get w.view (index i) = some (x (.frame i))

variable {x : Values} {s : Store n}

theorem Represents.update_reg (m : Represents w x s) (i : Fin n) (v : Word) :
    Represents w (Function.update x (.reg i.val) v) (s.set i v) where
  fits := m.fits
  regs := by
    intro j
    by_cases same : j = i
    · subst j; simp [Store.set]
    · have diff : Place.reg j.val ≠ .reg i.val := fun eq => same (Fin.ext (Place.reg.inj eq))
      simp only [Store.set,Function.update_of_ne same,Function.update_of_ne diff,m.regs]
  words := by
    intro j hj
    simpa [Store.set] using m.words j hj

theorem Represents.update_frame (m : Represents w x s) (hi : i < w.size) (v : Word) :
    Represents w (Function.update x (.frame i) v) {s with heap := save w s.heap i v} where
  fits := ⟨m.fits.write,m.fits.room⟩
  regs := by intro j; simpa using m.regs j
  words := by
    intro j hj
    rw [m.fits.readback hi v hj,m.words _ hj]
    by_cases eq : j = i
    · subst j; simp
    · simp [eq]

end Mettapedia.Machines.TIsa.EquationCompiler.Image
