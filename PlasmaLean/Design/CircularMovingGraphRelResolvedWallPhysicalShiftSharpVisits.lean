/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftClocks

/-! # Sharp thermal visitation on one funded ten-second pulse -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l A C : ℝ}
    {Q : Fin 4 → Measure Book}

open WallDiffusion.Touch Fast
variable {G V J₀ : Set Space} {s t n R σ : ℝ}

open Fast.Charged

/-- All estimates on a common physical pulse, for each choice of
distance, precision and five sufficiently high charged rates. -/
def SharpPulse (d : Loaded b W S w Λ) (L : ℝ) {F : ℝ} (hi : Rel.Collision.A + 7000 ≤ F) :=
    ∀ δ > (0 : ℝ), ∀ l ≥ (4 : ℝ), 240 * WallBirth.bound b.P ≤ l →
    ∃ Y, Isotropic d L hi Y ∧ (∀ i, 0 < Inventory.diffusion (domain b.R Λ) Y i) ∧
    ∃ K ≥ (0 : ℝ), ∃ H ≥ (1 : ℝ), ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∃ D > (0 : ℝ),
    ∃ E > (0 : ℝ), ∃ P > (0 : ℝ), ∃ Z > (0 : ℝ), ∃ V > (0 : ℝ),
    ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∀ η ∈ Ioc (0 : ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    (∀ i, i ≠ 5 → (H / η) ^ 2 ≤ α i) →
    ∃ r : Physical d L hi α K, Funded r ∧ Gaussian r δ l η ∧
      Predicted r Y η B C D ∧ Wave.Release.MeasuredRate r (E * η) ∧
      PowerForecast r Y η P Z ∧ Survey r δ l η ∧
      Diffusive r Y (domain b.R Λ) (V * η) ∧
      ∀ (i : Fin 4) (t : ℝ), η ^ 2 / H ≤ t → α i.castSucc.castSucc = 1 / t ^ 2 →
        Both r i a A t

/-- The area left unchanged around the two marks can be selected
before the smoothing width, correction and choice of kinetic bounds. -/
theorem reference_visits (v : Device τ β) :
    ∃ ρ > (0 : ℝ), ∀ {c ε M w : ℝ} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} (b : Family J x (Spatial.chargeUnit ε) M 10),
    Covers b y → 0 < w →
    ∃ L₀ > b.Q + 2, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A + 7000 ≤ F,
    ∀ {Λ : ℝ} {W : Set Space} {S : ℝ → Ray.MatrixField} (d : Loaded b W S w Λ),
    W ⊆ thickening ρ (faces v) → Bornology.IsBounded W → MeasurableSet W →
    Surplus d y → WeightedReserve d → SharpPulse d L hi := by
  obtain ⟨ρ,pρ,v₀⟩ := mark_order v
  refine ⟨ρ,pρ,?_⟩
  intro c ε M w x y u J b cover pw
  obtain ⟨L₀,o,h⟩ := sharp_variance b cover pw
  obtain ⟨L₁,_,j⟩ := fixed_charged b pw
  refine ⟨max L₀ L₁,o.trans_le (le_max_left ..),?_⟩
  intro L z F f hi Λ W S d band bw mw p q δ n l a m
  obtain ⟨Y,y₀,pos,K,k,T,_,B,hb,C,hc,D,hd,E,he,P,hp,Z,hz,V,hv,g⟩ :=
    h L ((le_max_left ..).trans z) F f hi d bw mw p q δ n l a m
  obtain ⟨c₀,c₁,_⟩ := j L ((le_max_right ..).trans z) F f hi d
  obtain ⟨a,pa,A,pA,N,_,v₁⟩ := v₀ W band c₁ c₀ cover f mw k
  obtain ⟨s,sp,order⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp v₁
  obtain ⟨H,ph,one,hs,hn,ht⟩ := choose_clock s N T
  refine ⟨Y,y₀,pos,K,k,H,one,B,hb,C,hc,D,hd,E,he,P,hp,Z,hz,V,hv,a,pa,A,pA,?_⟩
  intro η e α u w
  obtain ⟨r,m₀,m₁,m₂,m₃,m₄,m₅,m₆⟩ := g η e α u (fun i b =>
    (div_le_div_of_nonneg_right ht (sq_nonneg η)).trans (by rw [← div_pow]; exact w i b))
  refine ⟨r,m₀,m₁,m₂,m₃,m₄,m₅,m₆,?_⟩
  intro i t v e₀
  have j : (H / η) ^ 2 ≤ 1 / t ^ 2 :=
    (w i.castSucc.castSucc (by fin_cases i <;> norm_num)).trans_eq e₀
  obtain ⟨q₁,q₂⟩ := clocks ph sp e hs v j
  exact order q₁ α u (fun i k =>
    (div_le_div_of_nonneg_right hn q₁.1.le).trans (q₂.trans (w i k))) r i e₀

/-- The constants for thermal visitation are fixed before all six scattering
rates. Each thermal species in the indicated range has two-sided estimates
on both internal tori under every realization of the thermal process. -/
theorem sharp_visits (b : Family J x (Spatial.chargeUnit ε) M 10) (cover : Covers b y)
    (pw : 0 < w) :
    ∃ ρ > (0 : ℝ), ∃ L₀ > b.Q + 2, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A + 7000 ≤ F,
    ∀ {Λ : ℝ} {W : Set Space} {S : ℝ → Ray.MatrixField} (d : Loaded b W S w Λ),
    W ⊆ thickening ρ (faces v) → Bornology.IsBounded W → MeasurableSet W →
    Surplus d y → WeightedReserve d →
    ∀ δ > (0 : ℝ), ∀ l ≥ (4 : ℝ), 240 * WallBirth.bound b.P ≤ l →
    ∃ Y, Isotropic d L hi Y ∧ (∀ i, 0 < Inventory.diffusion (domain b.R Λ) Y i) ∧
    ∃ K ≥ (0 : ℝ), ∃ H ≥ (1 : ℝ), ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∃ D > (0 : ℝ),
    ∃ E > (0 : ℝ), ∃ P > (0 : ℝ), ∃ Z > (0 : ℝ), ∃ V > (0 : ℝ),
    ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∀ η ∈ Ioc (0 : ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    (∀ i, i ≠ 5 → (H / η) ^ 2 ≤ α i) →
    ∃ r : Physical d L hi α K, Funded r ∧ Gaussian r δ l η ∧
      Predicted r Y η B C D ∧ Wave.Release.MeasuredRate r (E * η) ∧
      PowerForecast r Y η P Z ∧ Survey r δ l η ∧
      Diffusive r Y (domain b.R Λ) (V * η) ∧
      ∀ (i : Fin 4) (t : ℝ), η ^ 2 / H ≤ t → α i.castSucc.castSucc = 1 / t ^ 2 →
        Both r i a A t := by
  obtain ⟨ρ,h,m⟩ := reference_visits v
  exact ⟨ρ,h,m b cover pw⟩

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
