/-
Copyright (c) 2026 Ignacio Vega-Páez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ignacio Vega-Páez
-/
module

public import MarcusWyse.Connectedness
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.NormNum.Basic

/-!
# The Marcus–Wyse topology on `ℤⁿ`

The lattice `ℤⁿ` is the type `Fin n → ℤ`. Two points are adjacent if their `ℓ¹` distance is `1`
(`LatticeAdj`), and a point is even if the sum of its coordinates is even (`LatticeEven`). The
Marcus–Wyse topology of `ℤⁿ` is `marcusTopology (LatticeAdj n) (LatticeEven n)`.

## Main results

* `latticeAdj_symm`, `latticeEven_iff_not_of_latticeAdj`: unit adjacency is symmetric and
  reverses parity ([VP26, Lemma 2]).
* `isPreconnected_iff_consecutive_latticeAdj`: a subset of `ℤⁿ` is preconnected if and only if
  any two of its points are joined by a finite path of unit steps inside it
  ([VP26, Theorem 1]; the result is due to [Ma70]).
* `isTopologicalBasis_range_basicNeighborhood_latticeAdj`: the sets `U_x` form a basis.
* `isConnected_iff_consecutive_latticeAdj`: the version with `IsConnected`.

## Implementation notes

The text assumes `n ≥ 1`. The formal statements hold for every `n : ℕ`; for `n = 0` the type
`Fin 0 → ℤ` has exactly one point.

## References

* [Ma70] D. Marcus (proposer); Cleveland State University Problem Solving Group, F. Wyse
  (adviser), *A special topology for the integers*, solution to Problem 5712, Amer. Math.
  Monthly 77 (1970), no. 10, 1119.
* [VP26] I. Vega-Páez, *Construction and formal verification of a special topology on `ℤⁿ`:
  characterization of connected subsets* (2026).
-/

@[expose] public section

namespace MarcusWyse

/-- Unit adjacency in `ℤⁿ` ([VP26, (1)]): the `ℓ¹` distance between `x` and `y` is `1`. -/
def LatticeAdj (n : ℕ) (x y : Fin n → ℤ) : Prop :=
  ∑ i, |x i - y i| = 1

/-- The sum of the coordinates of `x` is even ([VP26, (2)]). -/
def LatticeEven (n : ℕ) (x : Fin n → ℤ) : Prop :=
  Even (∑ i, x i)

/-- Unit adjacency is symmetric ([VP26, Lemma 2]). -/
theorem latticeAdj_symm (n : ℕ) {x y : Fin n → ℤ}
    (h : LatticeAdj n x y) : LatticeAdj n y x := by
  unfold LatticeAdj at *
  simpa only [abs_sub_comm] using h

/-- Adjacent lattice points have opposite parity ([VP26, Lemma 2]). -/
theorem latticeEven_iff_not_of_latticeAdj (n : ℕ) {x y : Fin n → ℤ}
    (h : LatticeAdj n x y) :
    LatticeEven n x ↔ ¬ LatticeEven n y := by
  unfold LatticeAdj at h
  unfold LatticeEven
  have hParitySum : ∀ s : Finset (Fin n),
      Even (∑ i ∈ s, |x i - y i|) ↔ Even (∑ i ∈ s, (x i - y i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        simp only [Int.even_add, even_abs, ih]
  have hDistanceOdd : ¬ Even (∑ i, |x i - y i|) := by
    rw [h]
    norm_num
  have hDifferenceOdd : ¬ Even (∑ i, (x i - y i)) := by
    exact mt (hParitySum Finset.univ).mpr hDistanceOdd
  rw [Finset.sum_sub_distrib, Int.even_sub] at hDifferenceOdd
  tauto

/-- **[VP26, Theorem 1].** A subset of `ℤⁿ` is preconnected in the Marcus–Wyse topology if and only
if any two of its points are joined by a finite path of unit steps inside the subset. The statement
holds for every `n : ℕ` and includes the empty set. -/
theorem isPreconnected_iff_consecutive_latticeAdj (n : ℕ) (s : Set (Fin n → ℤ)) :
    @IsPreconnected (Fin n → ℤ)
      (marcusTopology (LatticeAdj n) (LatticeEven n)) s ↔
    Consecutive (LatticeAdj n) s := by
  exact isPreconnected_iff_consecutive (LatticeAdj n) (LatticeEven n)
    (fun _ _ ↦ latticeAdj_symm n) (fun _ _ ↦ latticeEven_iff_not_of_latticeAdj n) s

/-- The sets `U_x` of [VP26, (4)] form a basis of the Marcus–Wyse topology of `ℤⁿ` ([VP26, Theorem
1]). -/
theorem isTopologicalBasis_range_basicNeighborhood_latticeAdj (n : ℕ) :
    @TopologicalSpace.IsTopologicalBasis (Fin n → ℤ)
      (marcusTopology (LatticeAdj n) (LatticeEven n))
      (Set.range (basicNeighborhood (LatticeAdj n) (LatticeEven n))) :=
  isTopologicalBasis_range_basicNeighborhood (LatticeAdj n) (LatticeEven n)
    (fun _ _ h ↦ latticeEven_iff_not_of_latticeAdj n h)

/-- The connected subsets of `ℤⁿ`, in the sense of `IsConnected`, are the nonempty consecutive
subsets. -/
theorem isConnected_iff_consecutive_latticeAdj (n : ℕ) (s : Set (Fin n → ℤ)) :
    @IsConnected (Fin n → ℤ) (marcusTopology (LatticeAdj n) (LatticeEven n)) s ↔
      s.Nonempty ∧ Consecutive (LatticeAdj n) s :=
  and_congr_right fun _ ↦ isPreconnected_iff_consecutive_latticeAdj n s

/-- For `n = 1`, unit adjacency is `|x 0 - y 0| = 1`. -/
theorem latticeAdj_one_iff (x y : Fin 1 → ℤ) : LatticeAdj 1 x y ↔ |x 0 - y 0| = 1 := by
  unfold LatticeAdj
  rw [Finset.sum_eq_single (0 : Fin 1)]
  · intro b _ hb
    exact absurd (Fin.fin_one_eq_zero b) hb
  · intro h
    exact absurd (Finset.mem_univ _) h

end MarcusWyse
