/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityMultiplier

/-! # Neutral launches fixed on just one ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


variable {w w' : Total} {u₀ : MaxwellGroup.State}

/-- The guard implies unaltered fibres almost everywhere on its
entire anchor, even though the null set in its definition could depend
on the centre of each past cone. -/
theorem Guard.agree {η : ℝ} (k : Guard q η r)
    (init : Initialized v H x y e 1 M P₀ R Λ w u₀) (l : ∀ n, (r.run n).w = w') :
    ∀ᵐ z, SI.light • z ∈ q.Z η → ∀ᵐ y ∂Species.μ, w' (z,y) = w (z,y) := by
  have a : ⇑(r.run 0).base =ᵐ[ν] ⇑w := by
    filter_upwards [init.2.1,(r.run 0).nominal.2.1] with z j h
    by_cases i : z.1 ∈ scaledInner v Λ
    · exact (h.1 i).trans (j.1 i).symm
    by_cases o : z.1 ∈ scaledOuter v Λ
    · exact (h.2.1 ⟨o,i⟩).trans (j.2.1 ⟨o,i⟩).symm
    exact (h.2.2 o).trans (j.2.2 o).symm
  apply CompleteRun.patch_cover (D:=pulled SI.light (q.Z η))
  intro z hz
  have h := k z hz 0
  rw [l] at h
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod h),
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod a),ae_restrict_mem measurableSet_ball]
    with v i j hv
  filter_upwards [i,j] with y u m
  exact (u (ball_subset_ball (by norm_num : (1:ℝ) ≤ 12) hv)).trans m

/-- A density increase outside a ball preserves local charge. It
changes every active fibre off this ball up to a null set. -/
theorem masked (init : Initialized v H x y e 1 M P₀ R Λ w u₀)
    (p : 0 < δ) (b : Space) :
    ∃ w' : Total, Neutral (charges e) δ w w' ∧
      (∀ᵐ z ∂ν, z.1 ∈ ball b 12 → w' z = w z) ∧
      (∀ᵐ z, z ∈ scaledInner v Λ →
        (∀ᵐ y ∂Species.μ, w' (z,y) = w (z,y)) → z ∈ ball b 12) := by
  classical
  let h : Space → ℝ := (ball b 12).piecewise (fun _ => 1) (fun _ => 1+δ)
  have m : Measurable h := measurable_const.piecewise measurableSet_ball measurable_const
  have d (z) : |h z - 1| ≤ δ := by
    by_cases a : z ∈ ball b 12
    · simpa [h,a] using p.le
    simp [h,a,abs_of_pos p]
  obtain ⟨w',n,f⟩ := multiplier m d init.1.1.neutral
  refine ⟨w',n,?_,?_⟩
  · filter_upwards [f] with z i hz
    rw [i,show h z.1 = 1 by simp [h,hz],one_mul]
  filter_upwards [active_fibres init,Measure.ae_ae_of_ae_prod f] with z k j hz l
  by_contra y
  apply k hz
  filter_upwards [j,l] with v x u
  rw [show h (z,v).1 = 1+δ by simp [h,y],add_mul,one_mul,u] at x
  exact (mul_eq_zero.mp (by linarith only [x] : δ*w (z,v) = 0)).resolve_left p.ne'

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
