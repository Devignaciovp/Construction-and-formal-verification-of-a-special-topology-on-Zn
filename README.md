# The Marcus–Wyse topology on ℤⁿ: a Lean 4 formalization

This repository contains a Lean 4 formalization, on top of
[Mathlib](https://github.com/leanprover-community/mathlib4), of the topology of Problem 5712 of
the *American Mathematical Monthly* [Ma70] on the integer lattice `ℤⁿ`, known as the Marcus–Wyse
topology, and of the characterization of its connected subsets.

It contains the statements of the paper [VP26]. The sets `U_x` (a point together with its
lattice neighbours if the sum of its coordinates is even, the point alone otherwise) form a
basis of a topology on `ℤⁿ` in which `U_x` is the smallest open neighbourhood of `x`; a subset
of `ℤⁿ` is connected if and only if any two of its points are joined by a finite path of unit
steps inside the subset; and the connected subsets of `ℤ` are the sets of consecutive integers.
The construction and the result are those of [Ma70]. Neither [VP26] nor this repository claims
them as new.

The formalization of the paper is described in Section 5 of [VP26]. The file
[`CORRESPONDENCE.md`](CORRESPONDENCE.md) lists, for each numbered statement of the paper, the
corresponding declarations, and records every difference between the text and the formal
statement.

## Main statements

The lattice `ℤⁿ` is the type `Fin n → ℤ`. `LatticeAdj n x y` says that the `ℓ¹` distance between
`x` and `y` is `1`, and `LatticeEven n x` that the sum of the coordinates of `x` is even.
`marcusTopology r even` is the topology in which a set is open if it contains every
`r`-neighbour of each of its even points, and `basicNeighborhood r even x` is the set `U_x`.
`Consecutive r s` says that any two points of `s` are joined by a finite path of `r`-adjacent
points of `s`. Mathlib's `IsPreconnected` is connectedness in the sense that includes the empty
set.

```lean
-- [VP26, Theorem 1]: the connected subsets of `ℤⁿ`.
theorem MarcusWyse.isPreconnected_iff_consecutive_latticeAdj (n : ℕ) (s : Set (Fin n → ℤ)) :
    @IsPreconnected (Fin n → ℤ)
      (marcusTopology (LatticeAdj n) (LatticeEven n)) s ↔
    Consecutive (LatticeAdj n) s

-- [VP26, Theorem 1 and Proposition 4]: the sets `U_x` form a basis.
theorem MarcusWyse.isTopologicalBasis_range_basicNeighborhood_latticeAdj (n : ℕ) :
    @TopologicalSpace.IsTopologicalBasis (Fin n → ℤ)
      (marcusTopology (LatticeAdj n) (LatticeEven n))
      (Set.range (basicNeighborhood (LatticeAdj n) (LatticeEven n)))

-- [VP26, Corollary 6]: the connected subsets of `ℤ`.
theorem MarcusWyse.isPreconnected_iff_isIntegerInterval (s : Set ℤ) :
    @IsPreconnected ℤ (marcusTopology IntegerAdj IntegerEven) s ↔
      IsIntegerInterval s

-- The corollary on `ℤ` is the case `n = 1` of the theorem on `ℤⁿ`.
theorem MarcusWyse.isPreconnected_latticeAdj_one_iff (s : Set (Fin 1 → ℤ)) :
    @IsPreconnected (Fin 1 → ℤ) (marcusTopology (LatticeAdj 1) (LatticeEven 1)) s ↔
      @IsPreconnected ℤ (marcusTopology IntegerAdj IntegerEven) (toLine '' s)
```

## Contents

| File | Contents |
|---|---|
| `MarcusWyse/Basic.lean` | The topology of a relation and a parity predicate; basic neighbourhoods; basis [VP26, (4), (6), Proposition 4] |
| `MarcusWyse/Connectedness.lean` | Paths inside a set, accessibility classes and the abstract form of the main theorem [VP26, (3), Lemma 5, proof of Theorem 1] |
| `MarcusWyse/Lattice.lean` | The lattice `ℤⁿ`: adjacency, parity and the main theorem [VP26, (1), (2), Lemma 2, Theorem 1] |
| `MarcusWyse/Integers.lean` | The integers: basic neighbourhoods, integer intervals and the corollary [VP26, (8), (9), Corollary 6] |
| `MarcusWyse/DimensionOne.lean` | The corollary on `ℤ` is the case `n = 1` of the theorem on `ℤⁿ` |

## Building

The project uses the Lean toolchain recorded in `lean-toolchain` and the Mathlib revision recorded
in `lake-manifest.json`. With [elan](https://github.com/leanprover/elan) installed:

```
lake exe cache get
lake build
```

The first command downloads the compiled Mathlib; the second compiles the 6 files of this
project.

## Verification

The sources in this repository were checked as follows.

* `lake build` completes with no errors and no warnings, with Mathlib's standard set of style
  linters enabled (`weak.linter.mathlibStandardSet` in `lakefile.toml`) and `autoImplicit`
  switched off.
* The sources contain no `sorry` and no `axiom` declaration. No file imports all of Mathlib, and
  no import of a Mathlib module can be removed.
* The environment linters of Batteries (`#lint`) report no errors.
* The files follow the [Mathlib style guide](https://mathlib.org/contribute/style.html). The
  rules that can be checked mechanically were checked by a script: file headers and module
  docstrings, line length, indentation of statements and proofs, the layout of `calc` blocks, a
  docstring on every declaration and structure field, and the allowed Unicode characters.
* `#print axioms` reports only the standard axioms `propext`, `Classical.choice` and
  `Quot.sound`, or a subset of them, for every declaration of the project that is not private.
* Every module was replayed in Lean's kernel with `leanchecker`, the verifier distributed with
  the toolchain. For the module `MarcusWyse`, whose name is a prefix of the other module names,
  the replay routine of the verifier was run on the single module by a separate script.

## References

* [Ma70] D. Marcus (proposer); Cleveland State University Problem Solving Group, F. Wyse
  (adviser), *A special topology for the integers*, solution to Problem 5712, Amer. Math.
  Monthly 77 (1970), no. 10, 1119.
* [VP26] I. Vega-Páez, *Construction and formal verification of a special topology on `ℤⁿ`:
  characterization of connected subsets* (2026),
  [arXiv:2610.39354](https://arxiv.org/abs/2610.39354).

## License

Copyright (c) 2026 Ignacio Vega-Páez. Released under the Apache 2.0 license; see the file
`LICENSE`.
