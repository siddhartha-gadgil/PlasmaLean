/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailPolarScan

/-! # Doubled mollifier probes on translated sensor balls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet MaxwellGroup.Kirchhoff Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

variable {f : ℝ → Total} {K : Space → ℝ} {F : Space × ℝ → ℝ} {t B d A ε : ℝ}

theorem scan_bound (b : Space) (ht : 0 ≤ t) (hd : 0 < d) (pb : 0 ≤ B) (ck : Integrable K)
    (norm : (∫ x, |K x|) = 1)
    (off : ∀ x : Space, 3 ≤ ‖x‖ → K (x+b) = 0)
    (m : Measurable F) (h : ∀ z, F z ∈ Icc 0 B)
    (eq : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ᵐ x : Space, mass A (f s) (x+b) = F (x,s))
    (l : ∀ᵐ x ∂volume.restrict (ball (0:Space) 3), discrepancy F (x,t) ≤ ε) :
    scan A f K t ≤ sphereLaw.real univ * (B*d) + ε/d^2 := by
  rw [scan_eq b ht ck m h eq]
  have ki : Integrable (fun y => |K (y+b)|) :=
    (measurePreserving_add_right volume b).integrable_comp_of_integrable ck.abs
  let C := sphereLaw.real univ * (B*d) + ε/d^2
  refine (integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => (h _).1)) (ki.mul_const C) ?_).trans_eq ?_
  · rw [ae_restrict_iff' measurableSet_ball] at l
    filter_upwards [l] with x hx
    by_cases a : x ∈ ball (0:Space) 3
    · exact mul_le_mul_of_nonneg_left ((apex x ht hd pb m h).trans
        (add_le_add le_rfl (div_le_div_of_nonneg_right (hx a) (sq_nonneg _)))) (abs_nonneg _)
    rw [off x (le_of_not_gt (fun v => a (mem_ball_zero_iff.mpr v))),abs_zero,zero_mul,zero_mul]
  rw [integral_mul_const,integral_add_right_eq_self (fun x => |K x|) b,norm,one_mul]

theorem doubled_radius {k : MaxwellGroup.Kernel} {h : ℝ} (u : k.UnitAt h)
    (l : h ≤ 1) {x y b : Space} (c : ‖y-b‖ ≤ 1) (r : 3 ≤ ‖x‖) :
    doubled k y (x+b) = 0 := by
  rw [doubled,mix,convolution_def]
  apply integral_eq_zero_of_ae
  filter_upwards with z
  change k.f z * k.f (x+b-z-y) = 0
  by_cases p : h ≤ ‖z‖
  · rw [u.radius _ p,zero_mul]
  have a : ‖x‖ ≤ ‖x+b-z-y‖+‖z‖+‖y-b‖ := by
    nth_rw 1 [show x = (x+b-z-y)+z+(y-b) by abel]
    exact (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
  rw [u.radius _ (show h ≤ ‖x+b-z-y‖ by linarith),mul_zero]

theorem scan_doubled (b : Space) (ht : 0 ≤ t) (hd : 0 < d) (pb : 0 ≤ B)
    {k : MaxwellGroup.Kernel} {δ : ℝ} (u : k.UnitAt δ) (p : δ ≤ 1)
    {y : Space} (c : ‖y-b‖ ≤ 1)
    (m : Measurable F) (h : ∀ z, F z ∈ Icc 0 B)
    (eq : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ᵐ x : Space, mass A (f s) (x+b) = F (x,s))
    (l : ∀ᵐ x ∂volume.restrict (ball (0:Space) 3), discrepancy F (x,t) ≤ ε) :
    scan A f (doubled k y) t ≤ sphereLaw.real univ * (B*d) + ε/d^2 := by
  obtain ⟨s,v,n⟩ := doubled_ok k u y
  exact scan_bound b ht hd pb (s.continuous.integrable_of_hasCompactSupport v)
    n (fun _ => doubled_radius u p c) m h eq l

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
