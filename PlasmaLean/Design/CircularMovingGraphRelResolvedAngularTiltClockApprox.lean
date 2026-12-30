/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockForce
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerApprox

/-! # A uniform first-order phase expansion on the six-rate clock -/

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


/- The regular derivative has the same precision along all approximations
provided that time times the largest scattering rate is sufficiently small. -/
set_option maxHeartbeats 800000 in
theorem phase_six_approx (d₀ : BalancedPulse b W S w Λ L F hi rate) {η : ℝ} (y : 0 < η) :
    ∃ σ ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3),
    ∀ t > (0:ℝ), Angular.six α * t ≤ σ → ∀ᶠ n in atTop,
      Angular.Bound (t⁻¹ • (⇑((d.evolution.run n).f t) -
        angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (fun i z => α i/z^3) t) -
        regularSlope d₀) η := by
  obtain ⟨k,p,k₁⟩ := Angular.cost (q:=charges (chargeUnit ε)) (T:=10)
    (ρ:=b.P.loss + Sensors.shift b.P) (M:=b.P.A) (N:=b.N) (P:=b.Q)
    (Lift.physical L (Sensors.radial _ b.box F hi) v.a.p b.P)
  have q : 0 < 8*k+20 := by positivity
  let δ := η/(8*k+20)
  have m : 0 < δ := div_pos y q
  obtain ⟨ψ,j,hψ⟩ := dense_annulus (regularSlope_mem d₀) m
  obtain ⟨A,h,r,a,pa,u⟩ := moving_six d₀.profile.data (magnetic_cont d₀) m
  obtain ⟨A',h',r',a',pa',u'⟩ := j.corrector_six (chargeUnit ε) (magnetic_cont d₀) m
  obtain ⟨τ,f,g⟩ := uniform_local_force d₀ A r
  obtain ⟨τ',f',g'⟩ := uniform_local_force d₀ A' r'
  obtain ⟨T,s,z⟩ := small_time (4*k) zero_lt_one
  let σ := min (min τ τ') (min T (min (a/2) a'))
  have i : σ ∈ Ioc (0:ℝ) 1 :=
    ⟨lt_min (lt_min f.1 f'.1) (lt_min s.1 (lt_min (half_pos pa) pa')),
      (min_le_left ..).trans ((min_le_left ..).trans f.2)⟩
  refine ⟨σ,i,?_⟩
  intro α hp d t pt ht
  have l := le_mul_of_one_le_left pt.le (six_one hp)
  have ht₁ : t ∈ Ioc (0:ℝ) 1 := ⟨pt,l.trans (ht.trans i.2)⟩
  obtain ⟨⟨l₁,l₂⟩,l₃,l₄,l₅⟩ := by simpa only [σ,le_min_iff] using ht
  have n : 4*t*k ≤ 1 := (show 4*t*k = t*(4*k) by ring).trans_le (z t ⟨pt.le,l.trans l₃⟩)
  obtain ⟨ε',pε,v₁,v₂⟩ := endpoint_shift d₀.profile.data hp m pt pt
  have tend : Tendsto d.evolution.ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨d.evolution.thin,Eventually.of_forall d.evolution.pos⟩
  have eq := regular_congr d₀ d
  have app := hψ.congr (eq.sub (EventuallyEq.rfl (f:=ψ)))
  filter_upwards [g d,g' d,initial_truncated d,
    tend.eventually (mismatch_near d₀.profile.data hp pε.1 m)] with n' o o' tr e
  have trunc (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t) :=
    tr s (Ioo_subset_Icc_self (Ioo_subset_Ioo_right ht₁.2 hs))
  have b := Angular.approximate d.profile.data hp j.toSmooth.test pε.1
    (d.evolution.run n').full (d.evolution.pos n') k₁ p (initial_mem d).1
    (initial_mem d).2 d.profile.data.law trunc (reaction₀_fixed d n') m ht₁
    (ht₁.2.trans (by norm_num)) n (I:=LaunchStress.magnetic v w Λ) app v₁ v₂
  rw [show (8*k+20)*δ = η from mul_div_cancel₀ _ q.ne'] at b
  refine Angular.Bound.congr (b ?_) (EventuallyEq.rfl.sub eq.symm)
  intro s hs Y
  have hs' := hs.2.le.trans l
  let d' := d.evolution.run n'
  let E := Species.E (d.evolution.k n') (by norm_num : (0:ℝ) ≤ 10) d'.u
  let B := Species.B (d.evolution.k n') (by norm_num : (0:ℝ) ≤ 10) d'.D d'.u
  have x : 0 ≤ Angular.six α := zero_le_one.trans (six_one hp)
  have j : Angular.six α * (s+ε') ≤ a := by
    rw [mul_add]
    exact (add_le_add ((mul_le_mul_of_nonneg_left hs.2.le x).trans l₄)
      ((mul_le_mul_of_nonneg_left pε.2 x).trans l₄)).trans_eq (add_halves _)
  obtain ⟨h₁,h₂⟩ := u α hp _ (add_pos hs.1 pε.1) j _ _
    (E.diff s).continuous (B.diff s).continuous (o s ⟨hs.1.le,hs'.trans l₁⟩)
  obtain ⟨h₃,h₄⟩ := u' α hp _ hs.1.le ((mul_le_mul_of_nonneg_left hs.2.le x).trans l₅)
    _ (d.evolution.pos n') _ _ (E.diff s).continuous (B.diff s).continuous
    (o' s ⟨hs.1.le,hs'.trans l₂⟩)
  exact ⟨h₁,h₃,e _ hs.1.le,h₂,h₄⟩

end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
