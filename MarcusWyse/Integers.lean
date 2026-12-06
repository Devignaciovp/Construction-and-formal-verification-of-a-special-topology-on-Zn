/-
Copyright (c) 2026 Ignacio Vega-Páez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ignacio Vega-Páez
-/
module

public import MarcusWyse.Connectedness
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.NormNum.Basic

/-!
# The Marcus–Wyse topology on `ℤ`

Two integers are adjacent if `|a - b| = 1` (`IntegerAdj`), and parity is the usual one
(`IntegerEven`). The Marcus–Wyse topology of `ℤ` is `marcusTopology IntegerAdj IntegerEven`.
This file proves [VP26, Corollary 6]: its preconnected sets are the sets of consecutive
integers. This answers Problem 5712 [Ma70].

## Main results

* `basicNeighborhood_integerAdj_of_integerEven`,
  `basicNeighborhood_integerAdj_of_not_integerEven`: the basic neighbourhoods [VP26, (9)].
* `consecutive_integerAdj_of_isIntegerInterval`, `isIntegerInterval_of_consecutive_integerAdj`:
  a set of integers is an integer interval if and only if any two of its points are joined by a
  path of unit steps inside it.
* `isPreconnected_iff_isIntegerInterval`: [VP26, Corollary 6].
* `isConnected_iff_isIntegerInterval`: the version with `IsConnected`.
* `isIntegerInterval_iff_ordConnected`, `isPreconnected_iff_ordConnected`: the same statements
  with Mathlib's `Set.OrdConnected`.

## Implementation notes

The corollary is proved directly from the abstract theorem `isPreconnected_iff_consecutive`,
without passing through the type `Fin 1 → ℤ`. The identification of this file with the case
`n = 1` of `MarcusWyse.Lattice` is in `MarcusWyse.DimensionOne`.

`IsIntegerInterval` is the condition [VP26, (8)] as it is written in the text.

## References

* [Ma70] D. Marcus (proposer); Cleveland State University Problem Solving Group, F. Wyse
  (adviser), *A special topology for the integers*, solution to Problem 5712, Amer. Math.
  Monthly 77 (1970), no. 10, 1119.
* [VP26] I. Vega-Páez, *Construction and formal verification of a special topology on `ℤⁿ`:
  characterization of connected subsets* (2026).
-/

@[expose] public section

namespace MarcusWyse

/-- Adjacency in `ℤ`: `|a - b| = 1`. -/
def IntegerAdj (a b : ℤ) : Prop := |a - b| = 1

/-- Parity in `ℤ`. -/
def IntegerEven (a : ℤ) : Prop := Even a

/-- A set of consecutive integers ([VP26, (8)]): it contains every integer that lies between two of
its elements. The empty set and the singletons are integer intervals. This is `Set.OrdConnected`
(`isIntegerInterval_iff_ordConnected`). -/
def IsIntegerInterval (s : Set ℤ) : Prop :=
  ∀ a b t : ℤ, a ∈ s → b ∈ s → a ≤ t → t ≤ b → t ∈ s

/-- Adjacency in `ℤ` is symmetric. -/
theorem integerAdj_symm {a b : ℤ} (h : IntegerAdj a b) : IntegerAdj b a := by
  unfold IntegerAdj at *
  simpa only [abs_sub_comm] using h

/-- Adjacent integers have opposite parity. -/
theorem integerEven_iff_not_of_integerAdj {a b : ℤ} (h : IntegerAdj a b) :
    IntegerEven a ↔ ¬ IntegerEven b := by
  unfold IntegerAdj at h
  unfold IntegerEven
  have hn : ¬ Even |a - b| := by
    rw [h]
    norm_num
  have hd : ¬ Even (a - b) := by
    simpa only [even_abs] using hn
  rw [Int.even_sub] at hd
  tauto

/-- In an integer interval `s`, the points `a` and `a + n` are joined by a path of unit steps in
`s`. -/
private theorem eqvGen_edgeIn_integerAdj_add_natCast (s : Set ℤ)
    (hI : IsIntegerInterval s) (a : ℤ) (n : ℕ) (ha : a ∈ s) (hb : a + (n : ℤ) ∈ s) :
    Relation.EqvGen (EdgeIn IntegerAdj s) a (a + (n : ℤ)) := by
  induction n with
  | zero =>
      simpa using (Relation.EqvGen.refl a :
        Relation.EqvGen (EdgeIn IntegerAdj s) a a)
  | succ n ih =>
      have hmid : a + (n : ℤ) ∈ s :=
        hI a (a + ((n + 1 : ℕ) : ℤ)) (a + (n : ℤ))
          ha (by simpa only [Nat.cast_add, Nat.cast_one] using hb)
          (by omega) (by omega)
      have hstep : IntegerAdj (a + (n : ℤ)) (a + ((n + 1 : ℕ) : ℤ)) := by
        unfold IntegerAdj
        have hsub : (a + (n : ℤ)) - (a + ((n + 1 : ℕ) : ℤ)) = -1 := by omega
        rw [hsub]
        norm_num
      have hlast : EdgeIn IntegerAdj s
          (a + (n : ℤ)) (a + ((n + 1 : ℕ) : ℤ)) :=
        ⟨hstep, hmid, by simpa only [Nat.cast_add, Nat.cast_one] using hb⟩
      exact Relation.EqvGen.trans _ _ _ (ih hmid)
        (Relation.EqvGen.rel _ _ hlast)

/-- An integer interval is consecutive. -/
theorem consecutive_integerAdj_of_isIntegerInterval (s : Set ℤ)
    (hI : IsIntegerInterval s) : Consecutive IntegerAdj s := by
  intro x y hx hy
  rcases le_total x y with hxy | hyx
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, y = x + (n : ℤ) :=
      ⟨(y - x).toNat, by omega⟩
    rw [hn] at hy ⊢
    exact eqvGen_edgeIn_integerAdj_add_natCast s hI x n hx hy
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, x = y + (n : ℤ) :=
      ⟨(x - y).toNat, by omega⟩
    rw [hn] at hx ⊢
    exact Relation.EqvGen.symm _ _
      (eqvGen_edgeIn_integerAdj_add_natCast s hI y n hy hx)

/-- A consecutive set of integers is an integer interval. -/
theorem isIntegerInterval_of_consecutive_integerAdj (s : Set ℤ)
    (hCon : Consecutive IntegerAdj s) : IsIntegerInterval s := by
  intro a b t ha hb hat htb
  by_contra ht
  have hEdge : ∀ ⦃x y⦄, EdgeIn IntegerAdj s x y →
      (x < t ↔ y < t) := by
    intro x y hxy
    have hxne : x ≠ t := by
      intro hxt
      exact ht (hxt ▸ hxy.2.1)
    have hyne : y ≠ t := by
      intro hyt
      exact ht (hyt ▸ hxy.2.2)
    have hstepAbs : |x - y| = 1 := hxy.1
    have hstep : x - y = 1 ∨ x - y = -1 := by
      rcases le_total 0 (x - y) with hnonneg | hnonpos
      · rw [abs_of_nonneg hnonneg] at hstepAbs
        exact Or.inl hstepAbs
      · rw [abs_of_nonpos hnonpos] at hstepAbs
        exact Or.inr (by omega)
    constructor <;> intro hlt <;> omega
  have hwalk : Relation.EqvGen (EdgeIn IntegerAdj s) a b := hCon ha hb
  have hprop : a < t ↔ b < t :=
    iff_of_eqvGen_edgeIn IntegerAdj s (fun z ↦ z < t) hEdge hwalk
  have hane : a ≠ t := by
    intro hatEq
    exact ht (hatEq ▸ ha)
  have ha_lt : a < t := by omega
  have hb_nlt : ¬ b < t := by omega
  exact hb_nlt (hprop.mp ha_lt)

/-- The basic neighbourhood of an even integer `m` is `{m - 1, m, m + 1}` ([VP26, (9)]). -/
theorem basicNeighborhood_integerAdj_of_integerEven (m : ℤ) (hm : IntegerEven m) :
    basicNeighborhood IntegerAdj IntegerEven m =
      ({m - 1, m, m + 1} : Set ℤ) := by
  have hneighbors : ∀ y : ℤ,
      IntegerAdj m y ↔ (y = m - 1 ∨ y = m + 1) := by
    intro y
    constructor
    · intro h
      have habs : |m - y| = 1 := h
      rcases le_total 0 (m - y) with hpos | hneg
      · rw [abs_of_nonneg hpos] at habs
        exact Or.inl (by omega)
      · rw [abs_of_nonpos hneg] at habs
        exact Or.inr (by omega)
    · rintro (h | h)
      · dsimp [IntegerAdj]
        rw [h]
        norm_num
      · dsimp [IntegerAdj]
        rw [h]
        norm_num
  ext y
  simp only [basicNeighborhood, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hneighbors]
  unfold IntegerEven at hm
  tauto

/-- The basic neighbourhood of an odd integer `m` is `{m}` ([VP26, (9)]). -/
theorem basicNeighborhood_integerAdj_of_not_integerEven (m : ℤ) (hm : ¬ IntegerEven m) :
    basicNeighborhood IntegerAdj IntegerEven m = ({m} : Set ℤ) := by
  ext y
  simp [basicNeighborhood, hm]

/-- **[VP26, Corollary 6].** A set of integers is preconnected in the Marcus–Wyse topology of `ℤ` if
and only if it is an integer interval. The empty set is included. -/
theorem isPreconnected_iff_isIntegerInterval (s : Set ℤ) :
    @IsPreconnected ℤ (marcusTopology IntegerAdj IntegerEven) s ↔
      IsIntegerInterval s := by
  have hMain : @IsPreconnected ℤ (marcusTopology IntegerAdj IntegerEven) s ↔
      Consecutive IntegerAdj s :=
    isPreconnected_iff_consecutive IntegerAdj IntegerEven
      (fun _ _ ↦ integerAdj_symm)
      (fun _ _ ↦ integerEven_iff_not_of_integerAdj) s
  exact hMain.trans ⟨isIntegerInterval_of_consecutive_integerAdj s,
    consecutive_integerAdj_of_isIntegerInterval s⟩

/-- The sets `U_m` of [VP26, (9)] form a basis of the Marcus–Wyse topology of `ℤ`. -/
theorem isTopologicalBasis_range_basicNeighborhood_integerAdj :
    @TopologicalSpace.IsTopologicalBasis ℤ (marcusTopology IntegerAdj IntegerEven)
      (Set.range (basicNeighborhood IntegerAdj IntegerEven)) :=
  isTopologicalBasis_range_basicNeighborhood IntegerAdj IntegerEven
    (fun _ _ h ↦ integerEven_iff_not_of_integerAdj h)

/-- The connected sets of integers, in the sense of `IsConnected`, are the nonempty integer
intervals. -/
theorem isConnected_iff_isIntegerInterval (s : Set ℤ) :
    @IsConnected ℤ (marcusTopology IntegerAdj IntegerEven) s ↔
      s.Nonempty ∧ IsIntegerInterval s :=
  and_congr_right fun _ ↦ isPreconnected_iff_isIntegerInterval s

/-! ### Integer intervals and `Set.OrdConnected` -/

/-- `IsIntegerInterval` is Mathlib's `Set.OrdConnected` for sets of integers. -/
theorem isIntegerInterval_iff_ordConnected (s : Set ℤ) : IsIntegerInterval s ↔ s.OrdConnected :=
  ⟨fun h ↦ ⟨fun a ha b hb t ht ↦ h a b t ha hb ht.1 ht.2⟩,
    fun h _ _ _ ha hb hat htb ↦ h.out ha hb ⟨hat, htb⟩⟩

/-- [VP26, Corollary 6] with `Set.OrdConnected`: a set of integers is preconnected in the
Marcus–Wyse topology of `ℤ` if and only if it is order-connected. -/
theorem isPreconnected_iff_ordConnected (s : Set ℤ) :
    @IsPreconnected ℤ (marcusTopology IntegerAdj IntegerEven) s ↔ s.OrdConnected :=
  (isPreconnected_iff_isIntegerInterval s).trans (isIntegerInterval_iff_ordConnected s)

end MarcusWyse
