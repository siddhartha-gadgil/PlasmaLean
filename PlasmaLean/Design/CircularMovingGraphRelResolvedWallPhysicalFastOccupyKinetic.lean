/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOccupyTransfer

/-! # A uniform thermal lower estimate at every interior time -/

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

namespace Occupy
open scoped Pointwise
open WallDiffusion

variable {A B D U : Set Space} {i : Fin 4} {t K : ℝ} {n : Space}

theorem rescale {C P a : ℝ} (p : 0 < P) (q : 0 < a) :
    ∃ u ≥ (1:ℝ), ∀ η b : ℝ, a * η^2 ≤ b →
      (η/u*C)^2 * P ≤ 0.0002 * b := by
  let u := C^2 * P / (0.0002 * a) + 1
  have l : 1 ≤ u := le_add_of_nonneg_left (by positivity)
  have m : 0 < u := zero_lt_one.trans_le l
  have r : C^2 * P ≤ u^2 * (0.0002 * a) := by
    apply (div_le_iff₀ (by positivity)).mp
    exact le_trans (le_add_of_nonneg_right zero_le_one) (le_self_pow₀ l (by norm_num))
  refine ⟨u,l,?_⟩
  intro η b h
  rw [mul_pow,div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).2
  linarith only [mul_le_mul_of_nonneg_left r (sq_nonneg η),
    mul_le_mul_of_nonneg_right h (sq_nonneg u)]

/-- For any fixed direction there is one transverse band shared by all sufficiently
relaxed pulses. The spatial volume may shrink at the *square* of the relaxation
scale. There is no restriction on the shape, diameter or number of components. -/
theorem kinetic (c₀ : Charged.Controlled d L hi) (h : Chamber d L hi)
    (cover : Covers b y) (f : L ≤ F) (mw : MeasurableSet W)
    (i : Fin 4) (n : Space) (hn : n ≠ 0) :
    ∃ B : Set Space, MeasurableSet B ∧ Bornology.IsBounded B ∧
    ∃ κ > (0:ℝ), (∀ p ∈ B, κ ≤ ‖p‖ ∧ κ ≤ |⟪p,n⟫|) ∧
    ∀ a > (0:ℝ), ∃ H > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H/η^2 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ {U : Set Space},
      MeasurableSet U → volume U ≠ ⊤ → U ⊆ (expand Λ W)ᶜ ∩ scaledOuter v.v Λ →
      a * η^2 ≤ volume.real U → ∀ t ∈ Icc (1:ℝ) 10,
      0.0003 * volume.real U ≤
        ∫ z in U, ∫ p in B, r.cells t z (i.castSucc.castSucc,p) := by
  obtain ⟨Y,g⟩ := h.limit
  obtain ⟨B,m,z,⟨κ,k,w⟩,l⟩ := local_band h g cover f mw i n hn
  obtain ⟨H,j,C,_,q⟩ := c₀.strong_rate h g
  refine ⟨B,m,z,κ,k,w,?_⟩
  intro a pa
  let P := 5000 * volume.real B + 1
  have v := measureReal_nonneg (μ:=volume) (s:=B)
  have p : 0 < P := by unfold P; positivity
  have big : volume.real B ≤ 0.0002 * P := by unfold P; linarith only
  obtain ⟨u,e,gap⟩ := rescale (C:=C) p pa
  have pu : 0 < u := zero_lt_one.trans_le e
  refine ⟨H*u^2,by positivity,?_⟩
  intro η hη α ha ra K r A mA fA sub vol t ht
  have hu : η/u ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hη.1 pu,(div_le_one pu).mpr (hη.2.trans e)⟩
  have dr (j) (hj : j ≠ (5:Fin 6)) : H / (η/u)^2 ≤ α j := by
    rw [div_pow,div_div_eq_mul_div]
    exact ra j hj
  obtain ⟨G,err,mG⟩ := q _ hu α ha dr r t ⟨hu.2.trans ht.1,ht.2⟩
  exact actual r (Y t) i mA fA z.measure_lt_top.ne
    ((l t ht).mono fun _ q u => q (sub u)) err mG p big (gap _ _ vol)

end Occupy

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
