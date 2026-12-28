/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakTransfer
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailPolarDoubled
public import TauCeti.MeasureTheory.Measure.Hausdorff

/-! # Double smoothing and arbitrary timelike sensor paths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Timelike
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet MaxwellGroup.Kirchhoff Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Tail
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

variable {v : ℝ≥0} {γ : ℝ → Space} {t T B d : ℝ} {F : Space × ℝ → ℝ}


variable {k : MaxwellGroup.Kernel} {ε : ℝ}

theorem doubled_translation (k : MaxwellGroup.Kernel) (x y : Space) :
    doubled k x (x+y) = doubled k 0 y := by
  rw [doubled,doubled,mix,mix,convolution_def,convolution_def]
  apply integral_congr_ae
  filter_upwards with z
  change k.f z * k.f (x+y-z-x) = k.f z * k.f (y-z-0)
  rw [show x+y-z-x = y-z-0 by abel]

theorem shifted_reading (k : MaxwellGroup.Kernel) (x b : Space) :
    (∫ y : Space, |doubled k (x+b) (y+b)| * (∫ z, F (follow y t z) ∂coneTime t)) =
      filtered (doubled k 0) F x t := by
  rw [← integral_add_left_eq_self _ x]
  apply integral_congr_ae
  filter_upwards with z
  rw [show x+z+b = x+b+z by abel,doubled_translation]
  rfl

theorem shifted_scan {A : ℝ} {f : ℝ → Total} (unit : k.UnitAt ε) (x b : Space) (pt : 0 ≤ t)
    (m : Measurable F) (h : ∀ z, F z ∈ Icc 0 B)
    (eq : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ᵐ y : Space, mass A (f s) (y+b) = F (y,s)) :
    scan A f (doubled k (x+b)) t = filtered (doubled k 0) F x t := by
  obtain ⟨c,j,_⟩ := doubled_ok k unit (x+b)
  exact (scan_eq b pt (c.continuous.integrable_of_hasCompactSupport j) m h eq).trans
    (shifted_reading k x b)

/-- A sensor path starting at the chosen origin and moving at any
fixed speed strictly below light observes small total high mass once
the bulk tail on the enlarged ball is small. -/
theorem scan_path {A : ℝ} {f : ℝ → Total} (unit : k.UnitAt ε) (l : ε ≤ 1)
    (a : LipschitzWith v γ) (p : v < 1) (start : γ 0 = 0) (b : Space) (pt : 0 ≤ T)
    (m : Measurable F) (h : ∀ z, F z ∈ Icc 0 B)
    (eq : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ᵐ y : Space, mass A (f s) (y+b) = F (y,s))
    (pd : 0 < d)
    (small : (∫ x in ball (0:Space) (2*T+3), ∫ s in Ioc (0:ℝ) T, F (x,s)) ≤ d^3) :
    (∫ t in Ioc (0:ℝ) T, scan A f (doubled k (γ t + b)) t) ≤
      (T*sphereLaw.real univ*B + (1-(v:ℝ))⁻¹)*d := by
  obtain ⟨c,j,w⟩ := doubled_ok k unit 0
  have r : (fun t => scan A f (doubled k (γ t+b)) t) =ᵐ[volume.restrict (Ioc 0 T)]
      fun t => filtered (doubled k 0) F (γ t) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact shifted_scan unit _ _ ht.1.le m h (ae_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) eq)
  rw [integral_congr_ae r]
  refine trace_quantitative a p m h (c.continuous.integrable_of_hasCompactSupport j) w
    measure_ball_lt_top.ne ?_ pt pd small
  intro z nz t ht y hy
  have zz : ‖z‖ < 3 := by
    apply lt_of_not_ge
    intro h
    exact nz (by simpa using doubled_radius (x:=z) (y:=0) (b:=0) unit l (by simp) h)
  have s := a.dist_le_mul t 0
  rw [start,dist_zero_right,Real.dist_eq,sub_zero,abs_of_pos ht.1] at s
  have v : ‖γ t‖ ≤ t := s.trans (mul_le_of_le_one_left ht.1.le (by exact_mod_cast p.le))
  rw [mem_ball] at hy ⊢
  apply (dist_triangle y (γ t+z) _).trans_lt
  rw [dist_zero_right]
  linarith only [norm_add_le (γ t) z,hy,ht.2,v,zz]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Timelike
