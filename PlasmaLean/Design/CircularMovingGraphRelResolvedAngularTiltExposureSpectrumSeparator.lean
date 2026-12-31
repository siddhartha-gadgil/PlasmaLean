/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumFunctional

/-! # One common separating functional for a family of stress rows -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure
namespace Spectrum

open Plane

set_option maxHeartbeats 500000 in
theorem separator (w : ℝ) (p : 0 < w) (O : Set Space)
    (o : IsOpen O) (n : O.Nonempty) (b : Bornology.IsBounded O)
    (e : Space) (u : ‖e‖ = 1)
    {h g : ℝ → ℝ} {η : ℝ} (v : Weights h g η)
    {P j : Space → Space} (cp : ContDiff ℝ 1 P)
    (cj : ContDiff ℝ 1 j) (kj : HasCompactSupport j) (dj : ∀ z, fieldDiv j z = 0)
    (zj : ∀ z, fraction w O z = 0 → j z = 0)
    {a C δ : ℝ} (pa : 0 < a) (c : 0 < C) (d : 0 < δ) (q : ℝ) :
    ∃ Φ : MaxwellGroup.State →L[ℝ] ℝ,
    (∀ Y : MaxwellGroup.State, (∀ᵐ z, fraction w O z ∈ Ioc 0 η → Sensor.direction e (Y z) = 0) → Φ Y = 0) ∧
    ∀ (Q : Space → Space) (Y : MaxwellGroup.State), ContDiff ℝ 1 Q →
    (∀ z, fraction w O z ≤ δ →
      ‖P z‖ ≤ C * fraction w O z ∧ ‖Q z‖ ≤ C * fraction w O z ∧
      a * fraction w O z * h (fraction w O z) ≤
        ⟪h (fraction w O z) • Q z - g (fraction w O z) • P z,e⟫) →
    (∀ᵐ z ∂volume, fraction w O z ∈ Ioc 0 η →
      g (fraction w O z) * fieldDiv P z - h (fraction w O z) * fieldDiv Q z = ⟪e,j z⟫ +
        h (fraction w O z)/q * Sensor.direction e (Y z)) → 0 < Φ Y := by
  let κ := fraction w O
  obtain ⟨k,r,m⟩ := Plane.gas p o b
  obtain ⟨D,i,s⟩ := Plane.cap p o n b u v C (half_pos pa) d
  obtain ⟨Φ,hΦ⟩ := functional k.continuous r m v q e D
  refine ⟨Φ,?_,?_⟩
  · intro V l
    rw [(hΦ V).2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [l] with z y
    have u : sample κ η h q e V z = 0 :=
      indicator_apply_eq_zero.mpr (fun t => mul_eq_zero_of_right _ (y t))
    rw [u,mul_zero]
    rfl
  intro Q V cq bd eq
  rw [(hΦ V).2]
  have j₁ (z : Space) (l : κ z ≤ δ) : ‖P z‖ ≤ C * κ z ∧ ‖Q z‖ ≤ C * κ z :=
    ⟨(bd z l).1,(bd z l).2.1⟩
  let Y := Plane.row (a/2) κ e P Q h g
  have sign (z : Space) (l : 0 ≤ level e D z) (q : 0 < κ z) : 0 < ⟪Y z,e⟫ := by
    have u₀ : 0 < h (κ z) := v.hpos _ ⟨q,(s z l).1.le⟩
    refine (mul_pos (mul_pos (half_pos pa) q) u₀).trans_le (Plane.row_sign u ?_)
    rw [show 2 * (a/2) = a by ring]
    exact (bd z (s z l).2.1.le).2.2
  refine positive (e:=e) (D:=D) (A:=Y) cj kj dj
    (fun z l => Plane.row_smooth k r u cp cq v (half_pos pa) c
      (s z l).1 (s z l).2.1 j₁)
    (Plane.row_compact m (fun z t => j₁ z (t.trans_le d.le))) ?_ ?_
    k.continuous i (fun z l => sign z l.le) (hΦ V).1
  · intro z l
    rcases (r z).eq_or_lt with t|t
    · obtain ⟨j₁,j₂⟩ := j₁ z (s z l).2.1.le
      have y : Y z = 0 := Plane.row_zero t.symm j₁ j₂
      rw [y,inner_zero_left]
    exact (sign z l t).le
  filter_upwards [eq] with z hz
  intro l
  obtain ⟨f,i,t,g₁⟩ := s z l
  rcases (r z).eq_or_lt with y|y
  · unfold Y
    rw [Plane.div_zero k r u v (half_pos pa) y.symm i j₁,zj z y.symm,inner_zero_right,add_zero]
    have c : z ∉ κ ⁻¹' Ioc 0 η := fun h => h.1.ne y
    rw [sample,indicator_of_notMem c,add_zero]
  have j₂ : κ z ∈ Ioc 0 η := ⟨y,f.le⟩
  obtain ⟨v₁,v₂⟩ := j₁ z i.le
  unfold Y
  let J := fun y => j y + sample κ η h q e V y • e
  have d : ⟪e,J z⟫ = ⟪e,j z⟫ + sample κ η h q e V z := by
    simp only [J,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,u,
      one_pow,mul_one]
  rw [add_assoc,← d]
  have f : g (κ z)*fieldDiv P z - h (κ z)*fieldDiv Q z = ⟪e,J z⟫ := by
    rw [d,sample,indicator_of_mem (show z ∈ κ ⁻¹' Ioc 0 η from j₂)]
    exact hz j₂
  rw [Plane.div_positive k cp cq v j₂ f]
  exact Plane.absorb _ y (v.hpos _ j₂) (half_pos pa)
    (Plane.adjust_bound u (half_pos pa) y.le v₂) v₁ (t y) g₁

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
