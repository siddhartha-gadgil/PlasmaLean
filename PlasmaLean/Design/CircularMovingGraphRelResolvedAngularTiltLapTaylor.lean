/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapJoint

/-! # Uniform angular Taylor remainder on a compact annulus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open AngleTest Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic

namespace Lap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Space → ℝ} {K : Set E} {L ρ α : ℝ}

open Real

def shell (ρ L : ℝ) : Set Space := {x | ‖x‖ ∈ Icc ρ L}

theorem shell_compact (ρ L : ℝ) : IsCompact (shell ρ L) :=
  (isCompact_closedBall (0:Space) L).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm)
    (fun _ e => mem_closedBall_zero_iff.mpr e.2)

theorem along (i : Fin 3) (k : IsCompact K) {M : ℝ}
    (g : ∀ e ∈ K, ∀ p : Space, ‖p‖ ∈ Icc ρ L → ContDiffAt ℝ 2 (Function.uncurry F) (e,p))
    (p : 0 < M) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ (K ×ˢ shell ρ L), ∀ ν ∈ Icc 0 M,
      |axis (turns F i x) ν h - ν * deriv (deriv (turns F i x)) 0| ≤ ε := by
  have u := ((k.prod (shell_compact ρ L)).prod (isCompact_Icc (a := (-1:ℝ)) (b := 1))).uniformContinuousOn_of_continuous
    (fun x v => (joint_second g i v.1.1 v.1.2 x.2).continuousWithinAt)
  obtain ⟨δ,d,j⟩ := uniformContinuousOn_iff.mp u (ε/M) (by positivity)
  have l : Tendsto (fun h : ℝ => √(6*M*h)) (𝓝[>] 0) (𝓝 0) := by
    have b : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (b.const_mul (6*M)).sqrt
  filter_upwards [self_mem_nhdsWithin,l.eventually (gt_mem_nhds (lt_min zero_lt_one d))]
    with h ph lh
  intro x hx ν n
  change 0 < h at ph
  have pn := n.1
  have a : √(6*ν*h) < min 1 δ := lt_of_le_of_lt
    (Real.sqrt_le_sqrt (by gcongr; exact n.2)) lh
  obtain ⟨s,t,b,e,r⟩ := pair (twice g i hx.1 hx.2) pn ph
  have z : angularStep ν h ^ 2 / (6*h) = ν := by
    rw [angularStep,min_eq_right (a.le.trans (min_le_left _ _)),sq_sqrt (by positivity)]
    field_simp
  let D := deriv (deriv (turns F i x))
  have near (y : ℝ) (hy : |y| ≤ angularStep ν h) : |D y-D 0| ≤ ε/M := by
    have m := (hy.trans (min_le_right _ _)).trans_lt a
    have w := j (x,y) ⟨hx,abs_le.mp (m.le.trans (min_le_left _ _))⟩
      (x,0) ⟨hx,by norm_num⟩ (by
        simpa [Prod.dist_eq,Real.dist_eq] using m.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at w
    exact w.le
  rw [r,z,← mul_sub,abs_mul,abs_of_nonneg pn]
  refine (mul_le_mul n.2 ?_ (abs_nonneg _) p.le).trans (mul_div_cancel₀ ε p.ne').le
  change |(D s + D t)/2-D 0| ≤ _
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (near s b)).1,(abs_le.mp (near s b)).2,
    (abs_le.mp (near t e)).1,(abs_le.mp (near t e)).2]


end Lap

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
