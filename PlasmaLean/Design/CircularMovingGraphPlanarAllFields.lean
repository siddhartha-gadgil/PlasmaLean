/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarClosure

/-! # Uniform control of the full planar fields on every prefix -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric
open Bath.Burn.Rel Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open Bath.Burn.Rel.Kernel.Local.Reaction
open Bath.Burn.Rel.Mild
open Average (V)
open scoped ENNReal
open Transfer
namespace Kinetic

variable {T t e L C A D : ℝ} {d : Calibrated} {P : Parameters} {ν : Fin 6 → Space → ℝ}
    {W : ℝ → Space} {u₀ : ℝ → Cell} {g : Fin 6 → ℝ × ℝ → Space → ℝ}

open Line in
theorem incident_bound (i : Incident W D) (z : ℝ × ℝ) :
    ‖Line.electric W 0 z‖ ≤ D ∧ ‖Line.magnetic W 0 z‖ ≤ D := by
  have r : ‖Line.electric W 0 z‖^2 + ‖Line.magnetic W 0 z‖^2 =
      (‖transverse (W (z.2 - z.1))‖^2 + ‖transverse (W (z.2 + z.1))‖^2)/2 := by
    simp [Line.electric,Line.magnetic,recoverE,recoverB,p₀,m₀,p₁,m₁,normal,mode,Line.driven,
      transverse,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    ring
  have j (x : ℝ) : ‖transverse (W x)‖^2 ≤ D^2 :=
    (transverse_bound _).trans (pow_le_pow_left₀ (norm_nonneg _) (i.2 x) _)
  have b : ‖Line.electric W 0 z‖^2 + ‖Line.magnetic W 0 z‖^2 ≤ D^2 := by
    rw [r]
    linarith [j (z.2-z.1),j (z.2+z.1)]
  have p : 0 ≤ D := (norm_nonneg _).trans (i.2 0)
  exact ⟨le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans b) p,
    le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans b) p⟩

theorem Bounds.prefix (q : Bounds T C L P u₀ g) (l : t ≤ T) : Bounds t C L P u₀ g :=
  ⟨q.phase,q.fuel.filter_mono (ae_mono (Measure.prod_mono
    (Measure.restrict_mono (Ioc_subset_Ioc_right l) le_rfl) le_rfl)),q.launch⟩

/-- The bound is uniform over all observation times for a common planar
trajectory satisfying the kinetic identity on each prefix. -/
theorem fields
    (w : ∀ t ∈ Icc 0 T, Tested t e L d P ν (Line.electric W (current e L g))
      (Line.magnetic W (current e L g)) u₀ g)
    (q : Bounds T C L P u₀ g) (i : Line.Incident W D)
    (u : ∀ᵐ x, integralTest weight (u₀ x) ≤ A) (p : 0 ≤ A)
    (n : ∀ᵐ x, integralTest (chargeTest e) (u₀ x) = 0)
    (ht : t ∈ Icc 0 T) :
    ∀ᵐ x, ‖Line.electric W (current e L g) (t,x)‖ ≤ D + ceiling e (A+D^2/2) (3899*P.rate) T ∧
      ‖Line.magnetic W (current e L g) (t,x)‖ ≤ D + ceiling e (A+D^2/2) (3899*P.rate) T := by
  have m : ceiling e (A+D^2/2) (3899*P.rate) t ≤ ceiling e (A+D^2/2) (3899*P.rate) T := by
    have r := P.nonneg.2.2.2
    have v := ht.1
    have l := ht.2
    unfold ceiling
    gcongr
  filter_upwards [(w t ht).driven (q.prefix ht.2) ht.1 i u n] with x k
  have d := incident_bound i (t,x)
  rw [(Line.split W (current e L g) (t,x)).1,(Line.split W (current e L g) (t,x)).2]
  exact ⟨(norm_add_le _ _).trans (add_le_add d.1 (k.1.trans m)),
    (norm_add_le _ _).trans (add_le_add d.2 (k.2.trans m))⟩

end Kinetic
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
