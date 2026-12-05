import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoPairingControls

/-! Emit the verdict of the closed ρ pairing checker on every forward/drop
and live/empty layout with up to four pairs. Indices distinguish copies. -/
open Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment.Pairings

def main : IO Unit := do
  for n in [:5] do
    for forward in [:2^n] do
      for live in [:2^n] do
        IO.println s!"{n} {forward} {live} {accept (specimen n forward live)}"
