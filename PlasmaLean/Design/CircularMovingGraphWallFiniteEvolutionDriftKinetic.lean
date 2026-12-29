/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftSpeed
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftSolution

/-! # A whole interval of small kinetic energy while the inner sheet translates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum Interior
namespace Drift

open Stress

variable {τ b : ℝ} (w : Device τ b) {ρ σ γ ε a S T : ℝ} {φ : Space → ℝ}
    {P : ℝ → Space ≃ₜ Space}

theorem small_drift (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ) (pε : 0 < ε)
    (d : Cut φ (core w.v.R w.v.z) (core w.v.S w.v.w)) :
    ∃ a > (0:ℝ), ∃ T > (0:ℝ), ∃ e > 0, ∃ P : ℝ → Space ≃ₜ Space,
      Solution w.v w.H w.W pulsePermeability 512696.52288 461426.870592 ρ σ γ
        (paths P) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, Slice φ (rise a) P t ∧
        Evolution.motionEnergy w.v pulsePermeability ρ σ (paths P) t ∈ Ico e ε := by
  obtain ⟨a,pa,m⟩ := (speed_small (inertia w.v φ pulsePermeability ρ σ) pε).exists
  obtain ⟨L,pL,P,g,z,h⟩ := solution w.wall pulsePermeability_pos (by norm_num)
    pr ps pg d (rise a)
  obtain ⟨p,k⟩ := launch_energy w.v pulsePermeability_pos pr ps _ w.wall.pressure.2.1 d
    g.motion.inner (rise_ne pa.ne') z
  let E := Evolution.motionEnergy w.v pulsePermeability ρ σ (paths P)
  have o : Ioo (E 0/2) ε ∈ 𝓝 (E 0) :=
    Ioo_mem_nhds (half_lt_self p) (k.trans_lt m)
  have g' : Continuous E := motionEnergy_continuous g.motion pulsePermeability ρ σ
  obtain ⟨T,pT,i⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (inter_mem ((g'.tendsto 0) o) (ge_mem_nhds pL)))
  have sub : Icc 0 T ⊆ Icc 0 L :=
    Icc_subset_Icc_right (i (right_mem_Icc.mpr pT.le)).2
  refine ⟨a,pa,T,pT,E 0/2,half_pos p,P,?_,fun t ht =>
    ⟨h t (sub ht),(i ht).1.1.le,(i ht).1.2⟩⟩
  have b := g.dilate one_ne_zero (I':=Icc 0 T) (fun t ht => by simpa using sub ht)
  simpa only [one_pow,div_one,Paths.dilate_one] using b

end Drift
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
