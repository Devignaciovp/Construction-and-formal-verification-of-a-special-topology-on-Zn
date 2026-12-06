/-
Copyright (c) 2026 Ignacio Vega-Páez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ignacio Vega-Páez
-/
module

public import MarcusWyse.Basic
public import MarcusWyse.Connectedness
public import MarcusWyse.DimensionOne
public import MarcusWyse.Integers
public import MarcusWyse.Lattice

/-!
# The Marcus–Wyse topology on `ℤⁿ`

A formalization in Lean 4 with Mathlib of the topology of Problem 5712 [Ma70] on the integer
lattice `ℤⁿ` and of the characterization of its connected subsets, following [VP26].

* `MarcusWyse.Basic`: the topology of a relation and a parity predicate; its basic
  neighbourhoods form a basis.
* `MarcusWyse.Connectedness`: a set is preconnected if and only if any two of its points are
  joined by a finite path inside the set (`MarcusWyse.isPreconnected_iff_consecutive`).
* `MarcusWyse.Lattice`: the theorem on `ℤⁿ`
  (`MarcusWyse.isPreconnected_iff_consecutive_latticeAdj`).
* `MarcusWyse.Integers`: the corollary on `ℤ` (`MarcusWyse.isPreconnected_iff_isIntegerInterval`).
* `MarcusWyse.DimensionOne`: the corollary on `ℤ` is the case `n = 1` of the theorem on `ℤⁿ`.

## References

* [Ma70] D. Marcus (proposer); Cleveland State University Problem Solving Group, F. Wyse
  (adviser), *A special topology for the integers*, solution to Problem 5712, Amer. Math.
  Monthly 77 (1970), no. 10, 1119.
* [VP26] I. Vega-Páez, *Construction and formal verification of a special topology on `ℤⁿ`:
  characterization of connected subsets* (2026).
-/
