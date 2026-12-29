/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyEnergyData

/-! # The weighted energy controls each scalar spatial derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {Ω ι : Type} [Fintype ι] {u v : Ω → Profile ι}
variable {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}

variable {f : Profile ι}

omit [Fintype ι] in
theorem compact_scalar (kf : HasCompactSupport f) (i : ι) :
    HasCompactSupport (fun x => f x i) :=
  kf.comp_left (g := fun z : ι → ℝ => z i) rfl

theorem Symmetric.energy_integrable (a : Symmetric A ν)
    (cf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f) (w : List (Fin 3)) (i : ι) :
    Integrable (fun x => ν i (f x) * D w (fun y => f y i) x ^ 2) := by
  have c := (smooth_D w (contDiff_pi.mp cf i)).continuous
  have k := D_compact w (compact_scalar kf i)
  simp only [sq]
  exact (((a.metric i).continuous.comp cf.continuous).mul (c.mul c)).integrable_of_hasCompactSupport
    k.mul_left.mul_left

theorem Symmetric.energy_lower (a : Symmetric A ν)
    (cf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f) {c : ℝ} (p : 0 ≤ c)
    (b : ∀ i z, c ≤ ν i z) {w : List (Fin 3)} (s : w.length ≤ 8) (i : ι) :
    c * mass (D w (fun y => f y i)) ≤ energy ν f := by
  let B := fun (l : List (Fin 3)) (j : ι) =>
    ∫ x, ν j (f x) * D l (fun y => f y j) x ^ 2
  have z (l : List (Fin 3)) (j : ι) : 0 ≤ B l j :=
    integral_nonneg fun x => mul_nonneg (p.trans (b j (f x))) (sq_nonneg _)
  have k := mass_int (smooth_D w (contDiff_pi.mp cf i)).continuous
    (D_compact w (compact_scalar kf i))
  calc
    _ ≤ B w i := by
      rw [mass,← integral_const_mul]
      exact integral_mono (k.const_mul c) (a.energy_integrable cf kf w i)
        (fun x => mul_le_mul_of_nonneg_right (b i (f x)) (sq_nonneg _))
    _ ≤ ∑ j, B w j := Finset.single_le_sum (f := B w) (fun j _ => z w j) (Finset.mem_univ i)
    _ ≤ energy ν f := Finset.single_le_sum (f := fun l => ∑ j, B l j)
      (fun l _ => Finset.sum_nonneg fun j _ => z l j) (mem_words.mpr s)

theorem Symmetric.energy_nonneg (a : Symmetric A ν) (f : Profile ι) :
    0 ≤ energy ν f := by
  obtain ⟨_,p,b⟩ := a.lower
  exact Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun i _ =>
    integral_nonneg fun x => mul_nonneg (p.le.trans (b i (f x))) (sq_nonneg _)

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
