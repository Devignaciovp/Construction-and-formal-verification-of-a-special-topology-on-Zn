/-
Copyright (c) 2026 Ignacio Vega-Páez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ignacio Vega-Páez
-/
module

public import MarcusWyse.Integers
public import MarcusWyse.Lattice

/-!
# The corollary on `ℤ` is the case `n = 1` of the theorem on `ℤⁿ`

The proof of [VP26, Corollary 6] in the text observes that, for `n = 1`, the adjacency
[VP26, (1)] is `|a - b| = 1` and the family [VP26, (4)] is the family [VP26, (9)]. This file
formalizes that observation: the map `toLine : (Fin 1 → ℤ) → ℤ` identifies the Marcus–Wyse
topology of the lattice `ℤ¹` of `MarcusWyse.Lattice` with the topology on `ℤ` of
`MarcusWyse.Integers`, as far as preconnected sets are concerned.

## Main results

* `latticeAdj_one_iff_integerAdj`, `latticeEven_one_iff_integerEven`: adjacency and parity
  correspond under `toLine`.
* `consecutive_latticeAdj_one_iff`: consecutive sets correspond under `toLine`.
* `isPreconnected_latticeAdj_one_iff`, `isPreconnected_integerAdj_iff_image_ofLine`: preconnected
  sets correspond under `toLine` and `ofLine`.
* `isIntegerInterval_iff_isPreconnected_image_ofLine`: the integer intervals are the sets whose
  image in `Fin 1 → ℤ` is preconnected.

## References

* [VP26] I. Vega-Páez, *Construction and formal verification of a special topology on `ℤⁿ`:
  characterization of connected subsets* (2026).
-/

@[expose] public section

namespace MarcusWyse

/-- The identification of `Fin 1 → ℤ` with `ℤ`. -/
def toLine (x : Fin 1 → ℤ) : ℤ := x 0

/-- The inverse of `toLine`. -/
def ofLine (a : ℤ) : Fin 1 → ℤ := fun _ ↦ a

/-- `ofLine` is a left inverse of `toLine`. -/
theorem ofLine_toLine (x : Fin 1 → ℤ) : ofLine (toLine x) = x :=
  funext fun j ↦ congrArg x (Fin.fin_one_eq_zero j).symm

/-- `ofLine` is a right inverse of `toLine`. -/
theorem toLine_ofLine (a : ℤ) : toLine (ofLine a) = a := rfl

/-- The image under `toLine` of the image under `ofLine` of a set of integers is that set. -/
theorem image_toLine_image_ofLine (t : Set ℤ) : toLine '' (ofLine '' t) = t := by
  ext a
  constructor
  · rintro ⟨x, ⟨b, hb, rfl⟩, rfl⟩
    exact hb
  · intro ha
    exact ⟨ofLine a, ⟨a, ha, rfl⟩, rfl⟩

/-- For `n = 1`, adjacency in the lattice is adjacency in `ℤ`. -/
theorem latticeAdj_one_iff_integerAdj (x y : Fin 1 → ℤ) :
    LatticeAdj 1 x y ↔ IntegerAdj (toLine x) (toLine y) :=
  latticeAdj_one_iff x y

/-- For `n = 1`, parity in the lattice is parity in `ℤ`. -/
theorem latticeEven_one_iff_integerEven (x : Fin 1 → ℤ) : LatticeEven 1 x ↔
    IntegerEven (toLine x) := by
  unfold LatticeEven IntegerEven toLine
  rw [Finset.sum_eq_single (0 : Fin 1)]
  · intro b _ hb
    exact absurd (Fin.fin_one_eq_zero b) hb
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `toLine` maps equivalent points of `s` to equivalent points of the image of `s`. -/
theorem eqvGen_edgeIn_image_toLine {s : Set (Fin 1 → ℤ)} {x y : Fin 1 → ℤ}
    (h : Relation.EqvGen (EdgeIn (LatticeAdj 1) s) x y) :
    Relation.EqvGen (EdgeIn IntegerAdj (toLine '' s)) (toLine x) (toLine y) := by
  induction h with
  | rel a b hab =>
    exact Relation.EqvGen.rel _ _
      ⟨(latticeAdj_one_iff_integerAdj a b).mp hab.1, ⟨a, hab.2.1, rfl⟩, ⟨b, hab.2.2, rfl⟩⟩
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- `ofLine` maps equivalent points of the image of `s` to equivalent points of `s`. -/
theorem eqvGen_edgeIn_ofLine {s : Set (Fin 1 → ℤ)} {a b : ℤ}
    (h : Relation.EqvGen (EdgeIn IntegerAdj (toLine '' s)) a b) :
    Relation.EqvGen (EdgeIn (LatticeAdj 1) s) (ofLine a) (ofLine b) := by
  induction h with
  | rel a b hab =>
    obtain ⟨hadj, ⟨x, hx, hxa⟩, ⟨y, hy, hyb⟩⟩ := hab
    refine Relation.EqvGen.rel _ _ ⟨(latticeAdj_one_iff_integerAdj _ _).mpr hadj, ?_, ?_⟩
    · rw [← hxa, ofLine_toLine]
      exact hx
    · rw [← hyb, ofLine_toLine]
      exact hy
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- A subset of `Fin 1 → ℤ` is consecutive if and only if its image in `ℤ` is consecutive. -/
theorem consecutive_latticeAdj_one_iff (s : Set (Fin 1 → ℤ)) :
    Consecutive (LatticeAdj 1) s ↔ Consecutive IntegerAdj (toLine '' s) := by
  constructor
  · rintro h a b ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact eqvGen_edgeIn_image_toLine (h hx hy)
  · intro h x y hx hy
    have := eqvGen_edgeIn_ofLine (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
    rwa [ofLine_toLine, ofLine_toLine] at this

/-- **The corollary on `ℤ` is the case `n = 1` of the theorem on `ℤⁿ`.** A subset of `Fin 1 → ℤ` is
preconnected in the Marcus–Wyse topology of the lattice if and only if its image in `ℤ` is
preconnected in the topology of [VP26, Corollary 6]. -/
theorem isPreconnected_latticeAdj_one_iff (s : Set (Fin 1 → ℤ)) :
    @IsPreconnected (Fin 1 → ℤ) (marcusTopology (LatticeAdj 1) (LatticeEven 1)) s ↔
      @IsPreconnected ℤ (marcusTopology IntegerAdj IntegerEven) (toLine '' s) :=
  (isPreconnected_iff_consecutive_latticeAdj 1 s).trans
    ((consecutive_latticeAdj_one_iff s).trans
      (isPreconnected_iff_consecutive IntegerAdj IntegerEven (fun _ _ ↦ integerAdj_symm)
        (fun _ _ ↦ integerEven_iff_not_of_integerAdj) (toLine '' s)).symm)

/-- The same statement for subsets of `ℤ`. -/
theorem isPreconnected_integerAdj_iff_image_ofLine (t : Set ℤ) :
    @IsPreconnected ℤ (marcusTopology IntegerAdj IntegerEven) t ↔
      @IsPreconnected (Fin 1 → ℤ) (marcusTopology (LatticeAdj 1) (LatticeEven 1))
        (ofLine '' t) := by
  have h := isPreconnected_latticeAdj_one_iff (ofLine '' t)
  rw [image_toLine_image_ofLine] at h
  exact h.symm

/-- The integer intervals are the sets of integers whose image in `Fin 1 → ℤ` is preconnected. -/
theorem isIntegerInterval_iff_isPreconnected_image_ofLine (t : Set ℤ) :
    IsIntegerInterval t ↔
      @IsPreconnected (Fin 1 → ℤ) (marcusTopology (LatticeAdj 1) (LatticeEven 1))
        (ofLine '' t) :=
  (isPreconnected_iff_isIntegerInterval t).symm.trans (isPreconnected_integerAdj_iff_image_ofLine t)

end MarcusWyse
