/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthLayers

/-! # The exact current-width test at each position and momentum -/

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
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

/-- Evaluation with the current term erased. The quadrupole is retained. -/
def center (m : Mixture) (q : ℝ) (d : Data) (p : Species.Phase) :=
  (m.profile q (d.scale p.1) (d.pressure p.1) 0 (d.stress p.1)).val p.2

/-- The part linear in the reference current. -/
def dipole (m : Mixture) (q : ℝ) (d : Data) (p : Species.Phase) :=
  (m.profile q (d.scale p.1) (d.pressure p.1) (d.current p.1) (d.stress p.1)).val p.2 -
    center m q d p

def Fits (m : Mixture) (q : ℝ) (d : Data) (r w : ℝ) :=
  ∀ p, r * |dipole m q d p| ≤ w * center m q d p

def flip (p : Species.Phase) : Species.Phase := (p.1,p.2.1,-p.2.2)

theorem signs (m : Mixture) (q : ℝ) (d : Data) (p : Species.Phase) :
    center m q d (flip p) = center m q d p ∧
    dipole m q d (flip p) = -dipole m q d p := by
  rcases p with ⟨x,i,z⟩
  have h := parity m q (d.scale x) (d.pressure x) 0 (d.stress x) i z
  have u := parity m q (d.scale x) (d.pressure x) (d.current x) (d.stress x) i z
  simp only [flip,center,dipole]
  constructor <;> linarith only [h,u]

/-- After spatial dilation only the dipole acquires the inverse length factor. -/
theorem evaluation {I : Input} {R M : ℝ} (z : Zone a c N)
    (q : ℝ) (pl : 0 < L) (v : Valid (w/L) R 1 32 28.8 M I) (p : Species.Phase) :
    let d := (I.sources (w/L) 32 28.8).data
    w * Matched.launch z q ((I.dilate L).sources w 32 28.8).data (L • p.1,p.2) =
      w * center (calibrated z) q d p + (w/L) * dipole (calibrated z) q d p := by
  obtain ⟨i,j,k,l⟩ := source_law pl v (L • p.1)
  rw [inv_smul_smul₀ pl.ne'] at i j k l
  dsimp only [Matched.launch,Sources.data,center,dipole]
  rw [i,j,k,l,affine]
  ring

theorem sign_iff {I : Input} {R M : ℝ} (z : Zone a c N) (q : ℝ)
    (pw : 0 < w) (pl : 0 < L) (v : Valid (w/L) R 1 32 28.8 M I) :
    (∀ p, 0 ≤ Matched.launch z q ((I.dilate L).sources w 32 28.8).data p) ↔
      Fits (calibrated z) q (I.sources (w/L) 32 28.8).data (w/L) w := by
  have eq := evaluation z q pl v
  have l := (div_pos pw pl).le
  constructor
  · intro h p
    have j := mul_nonneg pw.le (h (L • p.1,p.2))
    have k := mul_nonneg pw.le (h (L • (flip p).1,(flip p).2))
    rw [eq p] at j
    rw [eq (flip p),(signs _ _ _ p).1,(signs _ _ _ p).2] at k
    rw [← abs_of_nonneg l,← abs_mul,abs_of_nonneg l]
    exact abs_le.mpr ⟨by linarith only [j],by linarith only [k]⟩
  rintro h ⟨x,y⟩
  let p : Species.Phase := (L⁻¹ • x,y)
  have t := h p
  rw [← abs_of_nonneg l,← abs_mul,abs_of_nonneg l] at t
  have j := eq p
  rw [show L • p.1 = x from smul_inv_smul₀ pl.ne' _] at j
  apply nonneg_of_mul_nonneg_right _ pw
  rw [j]
  linarith only [(abs_le.mp t).1]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
