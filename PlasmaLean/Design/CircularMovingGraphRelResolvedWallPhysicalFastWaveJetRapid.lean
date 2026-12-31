/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetMatch

/-! # Uniform kinetic error through a short observation interval -/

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

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

variable (d₀ : Loaded b W S w Λ) {G : ℝ → PhaseHilbert} {y : ℝ}

open Spectrum (fee split_bound)

theorem compare_scaled (h : Exposure.Profile X) (k : Budget b L hi K) (p : 0 ≤ K) (e : 0 < η)
    (m : ∀ i, 0 ≤ α i) (q : 0 < y) (pt : t ∈ Ioc (0:ℝ) 1) (g : 0 < γ)
    (l : y*(t+γ) ≤ T) {K' : ℝ} {d : Physical d₀ L hi α K'} {n : ℕ}
    (a : Prepared d₀ G X T η γ t y d n)
    (i : Angular.size (Angular.discrepancy (d.evolution.run n).f (witness d₀ α y X γ) 0) ≤ t*η + |y⁻¹| * η)
    (z : Angular.Bound (corrected d₀ α y X (t+γ) - corrected d₀ α y X t) (t*η))
    (r : 4*t*K ≤ 1) (w : SourceLayer d₀ L hi G T η y α) :
    Angular.Bound (y • (⇑((d.evolution.run n).f t) - moving d₀ α t) - X (y*t))
      ((T * fee K + 12) * η) := by
  obtain ⟨A,pA,σ,qσ,x,b,c⟩ := w
  let f := (d.evolution.run n).f
  let Z s := Angular.size (Angular.discrepancy f (witness d₀ α y X γ) s)
  obtain ⟨mem,cont,diff⟩ := distance_variation (d.evolution.run n).full (d.evolution.pos n)
    (witness_smooth d₀ h g m) (witness_compact d₀ h g)
  have u : t ≤ 10 := pt.2.trans (by norm_num)
  have v : Z t ≤ 4*Z 0 + 12*t*((2*K+6)*η) + 8*(σ/y)*A := by
    refine split_bound p (by positivity) pA r pt.1.le (div_nonneg qσ q.le)
      (fun _ => size_nonneg _) (cont.mono (Icc_subset_Icc_right u)) ?_ ?_
    · intro s hs
      have j := estimate d₀ h k p m q pt g l a s hs (b _ (add_pos hs.1 g)
        ((mul_le_mul_of_nonneg_left (add_le_add_left hs.2.le γ) q.le).trans l))
      exact diff s (Ioo_subset_Ioo_right u hs) _ (j.mono (le_of_eq (by unfold Z f; ring)))
    intro s hs
    have j : s ∈ Ioo (0:ℝ) t := ⟨(div_nonneg qσ q.le).trans_lt hs.1,hs.2⟩
    have r : y*(s+γ) ∈ Icc σ T :=
      ⟨((div_lt_iff₀' q).mp hs.1).le.trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right g.le) q.le),
        (mul_le_mul_of_nonneg_left (add_le_add_left j.2.le γ) q.le).trans l⟩
    have b := estimate d₀ h k p m q pt g l a s j (c _ (add_pos j.1 g) r)
    exact diff s (Ioo_subset_Ioo_right u j) _ (b.mono (le_of_eq (by unfold Z f; ring)))
  have e₀ : Angular.Bound (Angular.discrepancy f (witness d₀ α y X γ) t)
      (4*(t*η + |y⁻¹| * η) + 12*t*((2*K+6)*η) + 8*(σ/y)*A) :=
    ⟨mem t ⟨pt.1.le,u⟩,v.trans (by unfold Z f; gcongr)⟩
  rw [Angular.discrepancy,witness_eval _ g (Ioc_subset_Icc_self pt)] at e₀
  have j := (e₀.add z).smul y
  rw [sub_add_sub_cancel,corrected,← sub_sub,smul_sub,smul_inv_smul₀ q.ne',abs_of_pos q] at j
  refine j.mono ?_
  have j₀ := le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right g.le) q.le) l
  have z₀ : 0 ≤ fee K := by unfold fee; positivity
  rw [abs_of_pos (inv_pos.mpr q)]
  calc
    _ = (y*t*fee K+4)*η + 8*(σ*A) := by unfold fee; field_simp; ring
    _ ≤ (T*fee K+4)*η + 8*η := by gcongr
    _ = _ := by ring
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
