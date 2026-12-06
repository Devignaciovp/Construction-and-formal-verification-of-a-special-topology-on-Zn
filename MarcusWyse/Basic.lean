/-
Copyright (c) 2026 Ignacio Vega-Páez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ignacio Vega-Páez
-/
module

public import Mathlib.Topology.Bases

/-!
# The Marcus–Wyse topology of an adjacency relation

Let `r` be a relation on a type `V` and let `even : V → Prop` be a predicate. This file defines
the topology `marcusTopology r even`, in which the smallest open neighbourhood of a point `x` is
`basicNeighborhood r even x`: the point `x` together with its `r`-neighbours if `x` is even, and
the singleton `{x}` otherwise.

For the lattice `ℤⁿ`, with unit adjacency and the parity of the sum of the coordinates, this is
the topology of Problem 5712 [Ma70], known as the Marcus–Wyse topology; see
`MarcusWyse.Lattice`. The construction and the results of this file and of the files
`MarcusWyse.Connectedness`, `MarcusWyse.Lattice` and `MarcusWyse.Integers` are those of [Ma70],
in the exposition of [VP26]; no new mathematical result is claimed.

## Main definitions

* `basicNeighborhood r even x`: the set `U_x` of [VP26, (4)].
* `MarcusOpen r even s`: the openness condition.
* `marcusTopology r even`: the topology whose open sets are the sets satisfying `MarcusOpen`.

## Main results

* `isOpen_basicNeighborhood`: every `U_x` is open, if adjacent points have opposite parity.
* `basicNeighborhood_subset_of_marcusOpen`: `U_x` is contained in every open set that contains
  `x`.
* `isOpen_iff_forall_basicNeighborhood_subset`: the description [VP26, (6)] of the open sets.
* `exists_basicNeighborhood_subset_inter`: the intersection axiom of a basis.
* `isTopologicalBasis_range_basicNeighborhood`, `marcusTopology_eq_generateFrom`: the sets `U_x`
  form a basis, and the topology that they generate is `marcusTopology r even`
  ([VP26, Proposition 4]).

## Implementation notes

The relation and the parity predicate are explicit arguments, and the topology is a term, not an
instance: statements are written with `@IsOpen V (marcusTopology r even)`. The hypothesis that
adjacent points have opposite parity is `hParity : ∀ ⦃x y⦄, r x y → (even x ↔ ¬ even y)`; it is
assumed only where it is used. For the lattice it is [VP26, Lemma 2].

`marcusTopology` is marked `@[instance_reducible]`. Its type is the class `TopologicalSpace`, and
it is passed where an instance is expected, so it must unfold at the transparency that Lean uses
for instances. Every other definition of this file has the default transparency.

## References

* [Ma70] D. Marcus (proposer); Cleveland State University Problem Solving Group, F. Wyse
  (adviser), *A special topology for the integers*, solution to Problem 5712, Amer. Math.
  Monthly 77 (1970), no. 10, 1119.
* [VP26] I. Vega-Páez, *Construction and formal verification of a special topology on `ℤⁿ`:
  characterization of connected subsets* (2026).
-/

@[expose] public section

namespace MarcusWyse

variable {V : Type*}

/-- The basic neighbourhood `U_x` of [VP26, (4)]: the point `x` together with its `r`-neighbours if
`x` is even, and the singleton `{x}` otherwise. -/
def basicNeighborhood (r : V → V → Prop) (even : V → Prop) (x : V) : Set V :=
  {y | y = x ∨ (even x ∧ r x y)}

/-- The openness condition of the Marcus–Wyse topology: `s` contains every `r`-neighbour of each of
its even points. By `isOpen_iff_forall_basicNeighborhood_subset` this is condition [VP26, (6)]. -/
def MarcusOpen (r : V → V → Prop) (even : V → Prop) (s : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∈ s → even x → r x y → y ∈ s

/-- The Marcus–Wyse topology of the relation `r` and the parity predicate `even`: the topology whose
open sets are the sets satisfying `MarcusOpen r even`. -/
@[instance_reducible] def marcusTopology (r : V → V → Prop)
    (even : V → Prop) : TopologicalSpace V where
  IsOpen := MarcusOpen r even
  isOpen_univ := by
    intro x y hx he hr
    trivial
  isOpen_inter := by
    intro s t hs ht x y hx he hr
    exact ⟨hs hx.1 he hr, ht hx.2 he hr⟩
  isOpen_sUnion := by
    intro family hf x y hx he hr
    obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
    exact Set.mem_sUnion.mpr ⟨s, hs, hf s hs hxs he hr⟩

/-- Every point belongs to its basic neighbourhood. -/
theorem mem_basicNeighborhood_self (r : V → V → Prop) (even : V → Prop) (x : V) :
    x ∈ basicNeighborhood r even x := Or.inl rfl

/-- The basic neighbourhood of `x` is contained in every open set that contains `x`. -/
theorem basicNeighborhood_subset_of_marcusOpen (r : V → V → Prop) (even : V → Prop)
    {s : Set V} (hs : MarcusOpen r even s) {x : V} (hx : x ∈ s) :
    basicNeighborhood r even x ⊆ s := by
  intro y hy
  rcases hy with rfl | ⟨he, hxy⟩
  · exact hx
  · exact hs hx he hxy

/-- Basic neighbourhoods are open, provided that adjacent points have opposite parity. -/
theorem isOpen_basicNeighborhood (r : V → V → Prop) (even : V → Prop)
    (hParity : ∀ ⦃x y⦄, r x y → (even x ↔ ¬ even y)) (x : V) :
    @IsOpen V (marcusTopology r even) (basicNeighborhood r even x) := by
  change MarcusOpen r even (basicNeighborhood r even x)
  intro z y hz hez hzy
  rcases hz with rfl | ⟨hex, hxz⟩
  · exact Or.inr ⟨hez, hzy⟩
  · have hnz : ¬ even z := (hParity hxz).mp hex
    exact False.elim (hnz hez)

/-- A set is open if and only if it contains the basic neighbourhood of each of its points ([VP26,
(6)]). -/
theorem isOpen_iff_forall_basicNeighborhood_subset (r : V → V → Prop) (even : V → Prop)
    (s : Set V) :
    @IsOpen V (marcusTopology r even) s ↔
      ∀ x ∈ s, basicNeighborhood r even x ⊆ s := by
  constructor
  · intro hs x hx
    exact basicNeighborhood_subset_of_marcusOpen r even hs hx
  · intro hs
    change MarcusOpen r even s
    intro x y hx he hr
    exact hs x hx (Or.inr ⟨he, hr⟩)

/-- The intersection axiom of a basis: every point of `U_x ∩ U_y` has a basic neighbourhood
contained in `U_x ∩ U_y`. -/
theorem exists_basicNeighborhood_subset_inter (r : V → V → Prop) (even : V → Prop)
    (hParity : ∀ ⦃x y⦄, r x y → (even x ↔ ¬ even y))
    (x y z : V)
    (hzx : z ∈ basicNeighborhood r even x)
    (hzy : z ∈ basicNeighborhood r even y) :
    ∃ w, w ∈ basicNeighborhood r even w ∧
      z ∈ basicNeighborhood r even w ∧
      basicNeighborhood r even w ⊆
        basicNeighborhood r even x ∩ basicNeighborhood r even y := by
  refine ⟨z, mem_basicNeighborhood_self r even z, mem_basicNeighborhood_self r even z, ?_⟩
  have hxOpen : MarcusOpen r even (basicNeighborhood r even x) :=
    isOpen_basicNeighborhood r even hParity x
  have hyOpen : MarcusOpen r even (basicNeighborhood r even y) :=
    isOpen_basicNeighborhood r even hParity y
  intro w hw
  exact ⟨basicNeighborhood_subset_of_marcusOpen r even hxOpen hzx hw,
    basicNeighborhood_subset_of_marcusOpen r even hyOpen hzy hw⟩

/-! ### The basic neighbourhoods form a basis -/

/-- The basic neighbourhoods form a basis of the Marcus–Wyse topology ([VP26, Proposition 4]). -/
theorem isTopologicalBasis_range_basicNeighborhood (r : V → V → Prop) (even : V → Prop)
    (hParity : ∀ ⦃x y⦄, r x y → (even x ↔ ¬ even y)) :
    @TopologicalSpace.IsTopologicalBasis V (marcusTopology r even)
      (Set.range (basicNeighborhood r even)) := by
  let _inst : TopologicalSpace V := marcusTopology r even
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro u ⟨x, rfl⟩
    exact isOpen_basicNeighborhood r even hParity x
  · intro a u ha hu
    exact ⟨basicNeighborhood r even a, ⟨a, rfl⟩, mem_basicNeighborhood_self r even a,
      basicNeighborhood_subset_of_marcusOpen r even hu ha⟩

/-- The topology generated by the basic neighbourhoods is the Marcus–Wyse topology ([VP26,
Proposition 4]). -/
theorem marcusTopology_eq_generateFrom (r : V → V → Prop) (even : V → Prop)
    (hParity : ∀ ⦃x y⦄, r x y → (even x ↔ ¬ even y)) :
    marcusTopology r even =
      TopologicalSpace.generateFrom (Set.range (basicNeighborhood r even)) := by
  let _inst : TopologicalSpace V := marcusTopology r even
  exact (isTopologicalBasis_range_basicNeighborhood r even hParity).eq_generateFrom

end MarcusWyse
