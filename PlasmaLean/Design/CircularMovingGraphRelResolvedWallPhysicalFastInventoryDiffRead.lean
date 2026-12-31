/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryDiffSpace

/-! # Control of the physical trace on every regular volume -/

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


namespace Inventory
open scoped Pointwise
open WallDiffusion

variable {A D : Set Space} {i : Fin 4} {t K : ℝ}

def scale (D : Set Space) (L B : ℝ) (i : Fin 4) :=
  (10:ℝ)^20 * SI.light^3 * √(volume.real (window D)) * B *
    √(∫ p, diffTest L i p ^ 2 ∂Species.μ)

theorem scale_nonneg (D : Set Space) (L : ℝ) {B : ℝ} (j : 0 ≤ B) (i : Fin 4) :
    0 ≤ scale D L B i := by
  have := light_pos
  unfold scale
  positivity

theorem read_ae (i : Fin 4) {U : Total} (u : ⇑U =ᵐ[Species.ν] ⇑(Y t)) :
    (fun z => read i.castSucc.castSucc (diffusivity i) (atPoint U z)) =ᵐ[volume]
      (fun z => ∫ p : Space, Y t (z,i.castSucc.castSucc,p) * diffusivity i p) := by
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top U,Measure.ae_ae_of_ae_prod u] with z h k
  apply integral_congr_ae
  filter_upwards [species_ae h i.castSucc.castSucc,species_ae k i.castSucc.castSucc] with p a b
  exact congrArg (fun c => c * diffusivity i p) (a.trans b)

/-- A quantitative bound on each time slice in SI units, including
the beginning of the pulse. -/
theorem controlled_read (f : Charged.Controlled d L hi) (h : Chamber d L hi)
    (y : Isotropic d L hi Y) : ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 10, ∀ i : Fin 4,
    ∀ D : Set Space, Cuts.Regular D →
    |measured r D i t - ((10:ℝ)^20 * SI.light^3) * diffSlice (window D) i (Y t)| ≤
      scale D L B i * min t η := by
  obtain ⟨H,p,B,c,j⟩ := f.inventory_rate h y
  refine ⟨H,p,B,c,?_⟩
  intro η e α n m K r t k i D z
  obtain ⟨U,u,_⟩ := h.full y k
  have t₀ := k.1
  have e₀ := e.1
  have ni : i.castSucc.castSucc ≠ 5 := by fin_cases i <;> norm_num
  obtain ⟨q,v⟩ := j η e α n m r t k U u _ ni _ (diff_cont i) (diff_invariant i)
  have y₀ := (predicted_space h y k i).ae_eq (read_ae i u).symm
  have fi : IsFiniteMeasure (volume.restrict (window D)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (window_finite z).lt_top⟩
  have y₁ := (y₀.restrict (window D)).integrable (by norm_num)
  have y₂ := (q.restrict (window D)).integrable (by norm_num)
  have l := cut_bound q (window_open z).measurableSet (window_finite z)
  have y₃ : IntegrableOn (fun z => read i.castSucc.castSucc (diffusivity i) (r.cells t z))
      (window D) := by
    refine (y₂.add y₁).congr (ae_of_all _ fun z => ?_)
    exact sub_add_cancel _ _
  have bnd := l.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt v) (Real.sqrt_nonneg _))
  have lp := light_pos
  rw [integral_sub y₃ y₁,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (mul_nonneg (le_min t₀ e₀.le) c.le)] at bnd
  rw [measured,diffSlice,← integral_congr_ae (ae_restrict_of_ae (read_ae i u)),
    ← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (10:ℝ)^20 * SI.light^3)]
  exact (mul_le_mul_of_nonneg_left bnd (by positivity)).trans_eq
    (by unfold scale diffTest; ring)

end Inventory

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
