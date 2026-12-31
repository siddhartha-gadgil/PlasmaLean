/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOpeningClosed
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeOrigin

/-! # Uniform initial spin expansion on every measured slice -/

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
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}


/-- The whole six-slot initial layer is the explicit rotation profile
up to linear error in global phase L². The modulus is independent of
all six angular rates, including at zero, and of the weak evolution. -/
theorem opening_law (d : Loaded b W S w Λ) (q : b.Q ≤ L)
    (hi : Rel.Collision.A + 7000 ≤ F) :
    ∃ T ∈ Ioc (0:ℝ) 1, ∃ C > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 T, ∃ f : Species.Phase → ℝ,
        (∀ᵐ x, ∀ᵐ z ∂Species.μ, f (x,z) = r.cells t x z) ∧
        Bound (f - spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t) (t*C) := by
  obtain ⟨T,hT,C,hC,g⟩ := opening_mesh d q hi
  refine ⟨T,hT,C,hC,?_⟩
  intro α p K r t ht
  rcases ht.1.eq_or_lt with a|a
  · subst t
    refine ⟨launch x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))),?_,?_⟩
    · filter_upwards [d.origin_at_zero r.traces] with z e
      rw [← e]
      exact (d.origin_ae z).symm
    rw [spin,Angular.angular_zero,sub_self,zero_mul]
    exact ⟨MemLp.zero,by simp [size]⟩
  have u : t ∈ Ioc (0:ℝ) 10 := ⟨a,ht.2.trans (hT.2.trans (by norm_num))⟩
  have j := memLp_one_iff_integrable.mp (Every.env_lp b.P b.box (Λ*b.R+10) L 1)
  suffices i : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) t), ∃ f, r.Frame s f ∧
      Bound (f - spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α s) (t*C) by
    obtain ⟨f,o,e⟩ := opening_closed d p j (Every.env_lp _ b.box _ _ 2) (r.time_test p) u i
    refine ⟨f,?_,e⟩
    filter_upwards [r.identify (Ioc_subset_Icc_self u) o] with x y
    exact y.symm
  have j₀ : Ioo (0:ℝ) t ⊆ Ioc 0 10 := fun _ h => ⟨h.1,h.2.le.trans u.2⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset j₀ r.weak_frames,
    ae_restrict_mem measurableSet_Ioo] with s hs l
  obtain ⟨f,m,z⟩ := hs
  refine ⟨f,m,Opening.close d.profile.data p tendsto_const_nhds (fun _ => l.1.le)
    l.1.le (r.frame_mem m) z ?_⟩
  filter_upwards [r.evolution.sample.mono.tendsto_atTop.eventually
    (g α p r.evolution s ⟨l.1,l.2.le.trans ht.2⟩)] with n b
  exact b.mono (mul_le_mul_of_nonneg_right l.2.le hC.le)

theorem Chamber.opening (h : Chamber d L hi) :
    ∃ T ∈ Ioc (0:ℝ) 1, ∃ C > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 T, ∃ f : Species.Phase → ℝ,
        (∀ᵐ x, ∀ᵐ z ∂Species.μ, f (x,z) = r.cells t x z) ∧
        Bound (f - spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t) (t*C) :=
  opening_law d h.room.le hi

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
