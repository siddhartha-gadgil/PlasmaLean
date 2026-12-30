/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipAdequate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassagePatchSideSurfaces
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRicePocketPaired

/-! # Scaling the physical side partition and its charge across species -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}


open Resolved.Maximal
variable {r : Measurement d} {A₀ D₀ U : Set Space} {G : ℝ → Phase → ℝ}
  {a₀ b₀ : I} {s δ η C : ℝ} {χ h : Space → ℝ} {u₀ : Jet Phase}

open IntervalTest
variable {B : Space → Space} {k : Collar B} {r₀ : Patch k U}
  {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N E H K : ℝ}

theorem scaled_alignment (e : PairedSide r₀ A) :
    ∀ᶠ Λ in atTop, Aligned (r₀.m.localize k.h) (tsupport r₀.η)
      (Gross.region A (SI.light*Λ)) (SI.light*Λ) := by
  obtain ⟨r,p,j⟩ := e
  have u : Tendsto (fun Λ : ℝ => SI.light * Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  have l := (tendsto_const_nhds (x:=SI.light * 10)).div_atTop u
  filter_upwards [l.eventually (gt_mem_nhds p),u.eventually (eventually_gt_atTop 0)]
    with Λ h q x y a b i k
  let M : Space ≃ₜ Space := Homeomorph.smulOfNeZero (SI.light * Λ) (ne_of_gt q)
  have on : Gross.region A (SI.light*Λ) = M.symm ⁻¹' A := M.image_eq_preimage_symm _
  have edge : frontier (Gross.region A (SI.light*Λ)) = M.symm ⁻¹' frontier A := by
    change frontier (M '' A) = _
    rw [← M.image_frontier,M.image_eq_preimage_symm]
  rw [edge] at i k
  rw [on]
  exact j _ (cthickening_mono (le_of_lt h) _ a) _ (cthickening_mono (le_of_lt h) _ b) i k

def SignAt (b : Family J x (Spatial.chargeUnit ε) M 10) (W U T : Set Space)
    (w Λ H : ℝ) :=
  ∀ {L F K C : ℝ} {A₀ D : Set Space} {S : ℝ → Ray.MatrixField}
    {y : Zone v.a c 0.9} {hi : Rel.Collision.A+7000 ≤ F} {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
    {r : Measurement d} {P : Measure Kinetic.Book} {i : Fin 4},
    Measured r y K C → ObservationDomain v W w Λ A₀ D → Process D r.system i P →
    Edge (Gross.region T (SI.light*Λ)) U (SI.light*Λ) →
    Cuts.Regular (Gross.region T (SI.light*Λ)) → IsOpen T → IsCompact (closure T) →
    expand Λ (closure T) ⊆ shieldInner v W w Λ → ClockData P (Gross.region T (SI.light*Λ)) i →
    ∀ σ : ℝ, |σ| = 1 → ∀ Δ ∈ Ioc (0:ℝ) 1, 1 ≤ α i.castSucc.castSucc * Δ →
      H * (SI.light*Λ)^2 * Real.sqrt Δ / Real.sqrt (α i.castSucc.castSucc) ≤
        dirTotal P (Gross.region T (SI.light*Λ)) σ Δ

theorem direction_ready (r₀ : Patch k U) {M₀ : ℝ} (s : Surface k v ε W U M₀) (j : PairedSide r₀ A)
    (b : Family J x (Spatial.chargeUnit ε) M 10) :
    ∃ H > (0:ℝ), ∀ w : ℝ, ∀ᶠ Λ in atTop, SignAt b W U A w Λ H := by
  choose L pos f using adequate_sign r₀ s.smooth s.geom x W
  obtain ⟨i,_,small⟩ := Finset.exists_min_image Finset.univ L Finset.univ_nonempty
  refine ⟨L i,pos i,?_⟩
  intro w
  have m : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  filter_upwards [s.safe w,m.eventually (eventually_ge_atTop 1),r₀.only,scaled_alignment j]
    with Λ o l tag a
  intro L F K C A₀ D S y hi α d r P j h obs p edge reg op cp sub law σ sign Δ hΔ rapid
  have u : 0 < SI.light*Λ := zero_lt_one.trans_le l
  let G : Space ≃ₜ Space := Homeomorph.smulOfNeZero (SI.light*Λ) u.ne'
  have far : closure (Gross.region A (SI.light*Λ)) ⊆ protectedSI v W w Λ := by
    change closure (G '' A) ⊆ _
    rw [← G.image_closure]
    exact physical_region d.length sub
  have lo := f j h obs o p l tag a edge reg (G.isOpenMap _ op)
    ((cp.image G.continuous).isBounded.subset (image_mono subset_closure)) far law σ sign
    Δ hΔ rapid
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (small j (Finset.mem_univ _)) (sq_nonneg _))
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) lo

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
