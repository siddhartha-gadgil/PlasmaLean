/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxReadoutCost

/-! # Simultaneous signed current control on all central subintervals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

namespace Aperture

open Conduction
variable {H h e a b u v t Λ δ : ℝ} {g : ℝ → ℝ}


variable {τ b₀ c ε : ℝ} (d : Device τ b₀)
    (x : Zone d.a c 1) (y : Zone d.a c 0.9) (P : Parameters)
    (P₀ R N Q : ℝ)


private theorem allot {ξ K : ℝ} (p : 0 < ξ) (k : 0 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ 2*δ*SI.light*K ≤ ξ/2 := by
  have l := light_pos
  refine ⟨(ξ/2)/(2*SI.light*(K+1)),by positivity,?_⟩
  field_simp
  linarith

private theorem halves {U V ξ l : ℝ} (m : |U-V| ≤ ξ/2*l) (n : |V| < ξ/2*l) : |U| < ξ*l := by
  linarith only [n,m,abs_sub_abs_le_abs_sub U V]

/-- The common rate vector is chosen before the kinetic cutoff, sensors,
solution, endpoints and readout time. The length threshold may depend on
the cutoff. No smoothness assumption is made on the interval indicator. -/
theorem intervals (cal : CollarEnergy.Reference d x y ε P P₀ R N Q)
    (he : 0 < ε) (pm : 0 ≤ P.A+10*N) :
    ∃ h : ℝ, 0 < h ∧ ∀ ξ : ℝ, 0 < ξ →
    ∃ A : Fin 6 → ℝ, (∀ i, 0 < A i) ∧ ∀ L : ℝ, ∀ᶠ Λ : ℝ in atTop,
    ∀ {C : ℝ} {s : Sensors} {α : Fin 6 → ℝ}, (∀ i, A i ≤ α i) →
    ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ,
    ∀ a b : ℝ, |a| ≤ h → |b| ≤ h →
    ∀ t ∈ Icc (0:ℝ) 10, |currentSI r (cut (sharp a b)) t| < ξ*Λ := by
  obtain ⟨H,pH,q⟩ := Relaxation.amperes d x y P P₀ R N Q cal he pm
  obtain ⟨J,pJ,j⟩ := collar_narrow d (show 0 ≤ SI.light*13 by have := light_pos; positivity)
  let h := min (H/2) J
  have h₁ : h ≤ H/2 := min_le_left _ _
  have h₂ : h ≤ J := min_le_right _ _
  have ph : 0 < h := lt_min (half_pos pH) pJ
  refine ⟨h,ph,?_⟩
  intro ξ pξ
  obtain ⟨A,pa,y⟩ := q 1 zero_le_one (ξ/2) (half_pos pξ)
  refine ⟨A,pa,?_⟩
  intro L
  obtain ⟨δ,pd,k⟩ := allot pξ (cap_nonneg ε P N L)
  obtain ⟨r,pr,x⟩ := j δ pd
  have sc : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  let e := min r (H/2)
  have pe : 0 < e := lt_min pr (half_pos pH)
  obtain ⟨g,w⟩ := step ph pe
  have u : h+e ≤ H := (add_le_add h₁ (min_le_right r (H/2))).trans (add_halves H).le
  filter_upwards [y,sc.eventually x,w.uniform u,eventually_gt_atTop (0:ℝ)]
    with Λ Y X Z pl C s α a run l m bl bm t ht
  have o : volume (collar d.v (SI.light*Λ) (SI.light*13)) ≠ ⊤ := (collar_compact d.v (mul_pos light_pos pl) (SI.light*13)).measure_ne_top
  have z := price run w pe bl bm he pl ht
    ((X l (bl.trans h₂)).decrease o (min_le_left r (H/2)))
    ((X m (bm.trans h₂)).decrease o (min_le_left r (H/2)))
  have b := Y a run _ (Z l m bl bm) t ht
  have c := z.trans (mul_le_mul_of_nonneg_right k pl.le)
  exact halves c b

end Aperture

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
